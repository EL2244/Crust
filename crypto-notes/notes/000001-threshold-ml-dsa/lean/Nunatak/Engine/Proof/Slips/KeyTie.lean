import Nunatak.Engine.Proof.Slips.KeyLabel
import Nunatak.Engine.Proof.Bound.Game
/-! # The engine over the host that keeps the keys

The engine runs over a hook whose seeds carry labels in place of keys and whose calls go to the host `lazy`. This file ties
each operation of that hook to the same operation of the hook with random seeds: equal answers, up to the labels, and related
states. -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A call of an oracle, by the forger (`true`) at the point that it names, or by an honest party of the batch `sd`, whose key is
the label of the party that lacks the seed. -/
def route : Bool → Sid → (y : Call F M) → Prog (KCall F M) (KReply F M) (Call.Reply F M y)
  | false, sd, .digest k s d => call (R := KReply F M) (.dig (dec k, sd) s d)
  | false, sd, .mac k m => call (R := KReply F M) (.mac (dec k, sd) m)
  | _, _, y => call (R := KReply F M) (.pub y)
theorem route_plain (b : Bool) (sd : Sid) (y : Call F M) (hy : keyOf y = []) :
    route b sd y = call (R := KReply F M) (.pub y) := by
  cases b <;> cases y <;> first | rfl | simp [keyOf] at hy

/-- The group of keys that a request uses of the seed of the key that party `p` lacks, at the request's own name. -/
def grpOf (p : Party) (rq : Request) : Bool := decide (pieceLackedBy rq.plan.roles p = 2)

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (Fpr : PairKey → Sid → Seed F M)
  (a : Rho × Mat) (sk : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
/-- **The hook with labels.** Its state is that of signing and the name of the request whose seeds were read last. -/
def labelled (forger : Bool) : Hook F M (Wp H E) (KCall F M) (KReply F M) (Protocol.State M × Sid) where
  ora y s := match y with
    | .inl e => Empty.elim e
    | .inr q => (·, s) <$> route forger s.2 q
  hiddenKeys _ := []
  src p rq sd s := (·, (s.1, if rq.isSome then sd else s.2)) <$> call (R := KReply F M) (.seed (p, sd) (rq.map (grpOf p)))
  sign x s := (fun r => (r.1, (r.2, s.2))) <$> (Protocol.parties (Wp H E) c a sk piece (.inr x) s.1).via
    fun e : (Wp H E).Q => Empty.elim e
  settle seedP rq sd z s := pure (let r := records c a piece seedP rq sd z s.1; ((r.1, s.2), r.2))
/-- The seed of a pair whose key the forger holds. -/
abbrev knownSeed : Place → Seed F M := fun n => Fpr (keys n.1) n.2
/-- The host below the hook with labels. -/
abbrev keyHost : (x : KCall F M) → LSt F M → PMF (KReply F M x × LSt F M) := lazy (hiddenKey c) (knownSeed Fpr keys) fun _ v => v
/-- The hook with random seeds. -/
abbrev randomHook := Hook.random (F := F) (M := M) (Wp H E) c a sk piece Fpr keys

/-- A run of a program under the oracles is below a run of a program under the host that keeps the keys, along a relation. -/
def Tied {α β : Type} (Rl : α × Tab (Call.Reply F M) → β × LSt F M → Prop)
    (p : Prog ((Wp H E).Q ⊕ Call F M) (Two (Wp H E).R (Call.Reply F M)) α) (T : Tab (Call.Reply F M))
    (q : Prog (KCall F M) (KReply F M) β) (l : LSt F M) : Prop :=
  Below Rl (lawWith (rhW H E) p T) (lawWith (keyHost c Fpr keys) q l)

namespace Tied
variable {H E c Fpr keys} {α β γ δ : Type} {Rl : α × Tab (Call.Reply F M) → β × LSt F M → Prop}
  {Rl₂ : γ × Tab (Call.Reply F M) → δ × LSt F M → Prop} {T : Tab (Call.Reply F M)} {l : LSt F M}
theorem pure {x : α} {y : β} (r : Rl (x, T) (y, l)) : Tied H E c Fpr keys Rl (Pure.pure x) T (Pure.pure y) l := Below.pure r
theorem bind {p q} {k : α → Prog _ _ γ} {k' : β → Prog _ _ δ} (h : Tied H E c Fpr keys Rl p T q l)
    (hk : ∀ x T' y l', Rl (x, T') (y, l') → Tied H E c Fpr keys Rl₂ (k x) T' (k' y) l') :
    Tied H E c Fpr keys Rl₂ (p >>= k) T (q >>= k') l := by
  unfold Tied; rw [lawWith_seq, lawWith_seq]
  exact Below.bind h fun r r' e => hk r.1 r.2 r'.1 r'.2 e
theorem map {p q} {f : α → γ} {f' : β → δ} (h : Tied H E c Fpr keys Rl p T q l)
    (hk : ∀ x T' y l', Rl (x, T') (y, l') → Rl₂ (f x, T') (f' y, l')) :
    Tied H E c Fpr keys Rl₂ (f <$> p) T (f' <$> q) l := h.bind fun x T' y l' e => pure (hk x T' y l' e)
theorem sample {A : Type} (μ : PMF A) {k : A → Prog _ _ α} {k' : A → Prog _ _ β}
    (h : ∀ x, Tied H E c Fpr keys Rl (k x) T (k' x) l) :
    Tied H E c Fpr keys Rl (Common.sample μ >>= k) T (Common.sample μ >>= k') l := Below.same_bind μ h
theorem ite {b b' : Prop} {d : Decidable b} {d' : Decidable b'} {p p' q q'} (e : b ↔ b')
    (h : b → Tied H E c Fpr keys Rl p T p' l) (h' : ¬ b → Tied H E c Fpr keys Rl q T q' l) :
    Tied H E c Fpr keys Rl (@_root_.ite _ b d p q) T (@_root_.ite _ b' d' p' q') l := by
  by_cases hb : b
  · rw [if_pos hb, if_pos (e.1 hb)]; exact h hb
  · rw [if_neg hb, if_neg fun h => hb (e.2 h)]; exact h' hb
theorem mono {Rl' : α × Tab (Call.Reply F M) → β × LSt F M → Prop} {p q} (h : Tied H E c Fpr keys Rl p T q l)
    (i : ∀ x T' y l', Rl (x, T') (y, l') → Rl' (x, T') (y, l')) : Tied H E c Fpr keys Rl' p T q l :=
  Below.mono h fun r r' e => i r.1 r.2 r'.1 r'.2 e
end Tied

/-- The states of the two hooks and of the hosts below them are related. -/
structure Tie (st : RandState F M) (T : Tab (Call.Reply F M)) (s : Protocol.State M × Sid) (l : LSt F M) : Prop where
  proto : st.proto = s.1
  seeds : st.seeds = l.seeds
  names : ∀ g ∈ l.names, g.1 ∈ st.readSeeds
  hid : st.hiddenKeys.Subperm l.hid
  table : T = l.T
/-- The host's lists grew, and each key that it gave stays. -/
structure Grew (l l' : LSt F M) : Prop where
  fk : ∀ k ∈ l.fk, k ∈ l'.fk
  hid : ∃ x, l'.hid = l.hid ++ x
  key : ∀ n j k, l.keyAt (hiddenKey c) (knownSeed Fpr keys) n j = some k → l'.keyAt (hiddenKey c) (knownSeed Fpr keys) n j = some k
/-- The host gives the keys of the seed `v.1` in the group `v.2` at the place `n`. -/
def Has (l : LSt F M) (n : Place) (v : Seed F M × Bool) : Prop :=
  ∀ j, grp j = v.2 → l.keyAt (hiddenKey c) (knownSeed Fpr keys) n j = some (getKeys v.1 j)
variable {c Fpr keys}
theorem Grew.refl (l : LSt F M) : Grew c Fpr keys l l := ⟨fun _ h => h, ⟨[], by simp⟩, fun _ _ _ h => h⟩
theorem Grew.trans {l l' l'' : LSt F M} (h : Grew c Fpr keys l l') (h' : Grew c Fpr keys l' l'') : Grew c Fpr keys l l'' :=
  ⟨fun k e => h'.fk k (h.fk k e), by
    obtain ⟨x, e⟩ := h.hid; obtain ⟨y, e'⟩ := h'.hid; exact ⟨x ++ y, by rw [e', e, List.append_assoc]⟩,
    fun n j k e => h'.key n j k (h.key n j k e)⟩
theorem Has.grew {l l' : LSt F M} {n : Place} {v : Seed F M × Bool} (h : Has c Fpr keys l n v) (g : Grew c Fpr keys l l') :
    Has c Fpr keys l' n v := fun j e => g.key n j _ (h j e)
theorem grew_note (l : LSt F M) (ks : List B32) (T : Tab (Call.Reply F M)) :
    Grew c Fpr keys l { l with fk := l.fk ++ ks, T := T } := by
  refine ⟨fun k e => List.mem_append_left _ e, ⟨[], by simp⟩, fun n j k e => ?_⟩
  unfold LSt.keyAt at e ⊢
  by_cases hH : hiddenKey c n.1
  · rw [if_pos hH] at e ⊢; exact e
  · rw [if_neg hH] at e ⊢
    split_ifs at e with h
    rw [if_pos (List.mem_append_left _ h)]; exact e
theorem grew_read (l : LSt F M) (n : Place) (own : Option Bool) (v : Seed F M) (hv : ∀ w, l.seeds n = some w → v = w) :
    Grew c Fpr keys l (l.read n own v) := by
  have fk : (l.read n own v).fk = l.fk := by unfold LSt.read; split_ifs <;> rfl
  refine ⟨fun k e => fk ▸ e, ?_, fun m j k e => ?_⟩
  · unfold LSt.read; split_ifs
    exacts [⟨_, rfl⟩, ⟨[], by simp⟩]
  unfold LSt.keyAt at e ⊢
  by_cases hH : hiddenKey c m.1
  · rw [if_pos hH] at e ⊢
    split_ifs at e with h
    have : (m, grp j) ∈ (l.read n own v).names := by
      unfold LSt.read; split_ifs
      exacts [List.mem_append_left _ h, h]
    rw [if_pos this, LSt.read_seeds]
    by_cases hm : m = n
    · subst hm
      rcases hs : l.seeds m with _ | w
      · simp [hs] at e
      · rw [hs] at e; rw [update_self, hv w hs]; exact e
    · rwa [update_of_ne hm]
  · rw [if_neg hH] at e ⊢; rw [fk]; exact e

variable {H E a sk piece} {st : RandState F M} {T : Tab (Call.Reply F M)} {s : Protocol.State M × Sid} {l : LSt F M}
/-- A call of an oracle at a point that the caller names. -/
theorem tied_pub (t : Tie st T s l) (y : Call F M) :
    Tied H E c Fpr keys (fun r r' => r.1 = r'.1 ∧ Tie st r.2 s r'.2 ∧ Grew c Fpr keys l r'.2 ∧ ∀ k ∈ keyOf y, k ∈ r'.2.fk)
      (call (R := Two (Wp H E).R (Call.Reply F M)) (.inr y)) T (call (R := KReply F M) (.pub y)) l := by
  unfold Tied
  rw [lawWith_call, lawWith_call]
  show Below _ (ro (ν F M) y T) ((ro (ν F M) y l.T).map _)
  rw [t.table, ← PMF.map_id (ro (ν F M) y l.T), PMF.map_comp]
  exact Below.same _ fun r => ⟨rfl, ⟨t.proto, t.seeds, t.names, t.hid, rfl⟩, grew_note l _ _,
    fun k hk => List.mem_append_right _ hk⟩
/-- An honest party's program, whose keys the host gives. -/
theorem tied_run {α : Type} {f : Party → Seed F M × Bool} {p p' : Ask F M α} (h : Keyed f p p') (t : Tie st T s l)
    (hf : ∀ q, Has c Fpr keys l (q, s.2) (f q)) :
    Tied H E c Fpr keys (fun r r' => r'.1 = (r.1.1, s) ∧ Tie r.1.2 r.2 s r'.2 ∧ Grew c Fpr keys l r'.2)
      ((randomHook H E c Fpr a sk piece keys).run p st) T ((labelled H E c a sk piece false).run p' s) l := by
  induction h generalizing T l with
  | ret x => exact Tied.pure ⟨rfl, t, Grew.refl l⟩
  | plain y hy _ ih =>
    refine Tied.bind (Rl := fun r r' => r.1 = (r'.1.1, st) ∧ r'.1.2 = s ∧ Tie st r.2 s r'.2 ∧ Grew c Fpr keys l r'.2) ?_ ?_
    · show Tied H E c Fpr keys _ ((·, st) <$> call (.inr y)) T ((·, s) <$> route false s.2 y) l
      rw [route_plain _ _ _ hy]
      exact (tied_pub t y).map fun x T' y l' e => ⟨congrArg (·, st) e.1, rfl, e.2.1, e.2.2.1⟩
    · rintro _ T' ⟨v, _⟩ l' ⟨rfl, rfl, t', g⟩
      exact (ih v t' fun q => (hf q).grew g).mono fun _ _ _ _ e => ⟨e.1, e.2.1, g.trans e.2.2⟩
  | dig q s' d hg _ ih =>
    refine Tied.bind (Rl := fun r r' => r.1 = (r'.1.1, st) ∧ r'.1.2 = s ∧ Tie st r.2 s r'.2 ∧ Grew c Fpr keys l r'.2) ?_ ?_
    · show Below _ (lawWith (rhW H E) ((·, st) <$> call (R := Two (Wp H E).R (Call.Reply F M))
          (Sum.inr (.digest (getKeys (f q).1 0) s' d))) T) (lawWith (keyHost c Fpr keys) ((·, s) <$> call (R := KReply F M) (.dig (dec (enc q), s.2) s' d)) l)
      rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call, dec_enc]
      simp only [lazy, hf q 0 hg, PMF.map_comp, t.table]
      exact Below.same _ fun r => ⟨rfl, rfl, ⟨t.proto, t.seeds, t.names, t.hid, rfl⟩, by simpa using grew_note l [] r.2⟩
    · rintro _ T' ⟨v, _⟩ l' ⟨rfl, rfl, t', g⟩
      exact (ih v t' fun q => (hf q).grew g).mono fun _ _ _ _ e => ⟨e.1, e.2.1, g.trans e.2.2⟩
  | mac q m hg _ ih =>
    refine Tied.bind (Rl := fun r r' => r.1 = (r'.1.1, st) ∧ r'.1.2 = s ∧ Tie st r.2 s r'.2 ∧ Grew c Fpr keys l r'.2) ?_ ?_
    · show Below _ (lawWith (rhW H E) ((·, st) <$> call (R := Two (Wp H E).R (Call.Reply F M))
          (Sum.inr (.mac (getKeys (f q).1 (macSlot m)) m))) T) (lawWith (keyHost c Fpr keys) ((·, s) <$> call (R := KReply F M) (.mac (dec (enc q), s.2) m)) l)
      rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call, dec_enc]
      simp only [lazy, hf q (macSlot m) hg, PMF.map_comp, t.table]
      exact Below.same _ fun r => ⟨rfl, rfl, ⟨t.proto, t.seeds, t.names, t.hid, rfl⟩, by simpa using grew_note l [] r.2⟩
    · rintro _ T' ⟨v, _⟩ l' ⟨rfl, rfl, t', g⟩
      exact (ih v t' fun q => (hf q).grew g).mono fun _ _ _ _ e => ⟨e.1, e.2.1, g.trans e.2.2⟩

theorem keysOf_subperm (K : Piece) (v : Seed F M) : (keysOf K v).Subperm (grpKeys (decide (K = 2)) v) := by
  fin_cases K
  · exact (List.Sublist.cons _ (List.Sublist.refl _)).subperm
  · exact (List.Perm.swap _ _ _).subperm
  · exact List.Subperm.refl _
/-- The state of the hook with random seeds after a read of a hidden seed. -/
def readRandom (st : RandState F M) (p : Party) (rq : Option Request) (sd : Sid) (v : Seed F M) : RandState F M :=
  let st := { st with seeds := update st.seeds (p, sd) (some v) }
  match rq with
  | some rq => if (p, sd) ∈ st.readSeeds then st else
      { st with readSeeds := st.readSeeds ++ [(p, sd)], hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v }
  | none => st
theorem law_src {p : Party} (hH : hiddenKey c p) (rq : Option Request) (sd : Sid) (st : RandState F M) (T : Tab (Call.Reply F M)) :
    lawWith (rhW H E) ((randomHook H E c Fpr a sk piece keys).src p rq sd st) T =
      (held (unif (Seed F M)) (st.seeds (p, sd))).map fun v => ((v, readRandom st p rq sd v), T) := by
  simp only [Hook.random, if_pos hH]
  rcases hs : st.seeds (p, sd) with _ | v
  · cases rq <;> simp only [held, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map] <;> rfl
  · have e : update st.seeds (p, sd) (some v) = st.seeds := by rw [← hs, update_eq_self]
    cases rq <;> simp only [held, PMF.pure_map, readRandom, e] <;> rfl
/-- A read of a seed. -/
theorem tied_src (t : Tie st T s l) (p : Party) (rq : Option Request) (sd : Sid) :
    Tied H E c Fpr keys (fun r r' => r'.1.1 = lab p r.1.1 ∧ r'.1.2.2 = (if rq.isSome then sd else s.2) ∧
        Tie r.1.2 r.2 r'.1.2 r'.2 ∧ Grew c Fpr keys l r'.2 ∧ ∀ x ∈ rq, Has c Fpr keys r'.2 (p, sd) (r.1.1, grpOf p x))
      ((randomHook H E c Fpr a sk piece keys).src p rq sd st) T ((labelled H E c a sk piece false).src p rq sd s) l := by
  unfold Tied
  by_cases hH : hiddenKey c p
  · rw [law_src hH]
    simp only [labelled, lawWith_map, lawWith_call, lazy, if_pos hH, PMF.map_comp, t.seeds]
    rw [show (unif (Seed F M)).map (fun v => v) = unif (Seed F M) from PMF.map_id _]
    intro G G' hG
    rw [mean_map, mean_map]
    refine mean_mono _ fun v hv => hG _ _ ⟨rfl, rfl, ?_, grew_read l _ _ v fun w hw => ?_, fun x hx j hj => ?_⟩
    · cases rq with
      | none => exact ⟨t.proto, by simp [readRandom, LSt.read, t.seeds], t.names, t.hid, t.table⟩
      | some rq =>
        simp only [readRandom, LSt.read, Function.comp, Option.map_some, Option.isSome_some, Option.getD_some, true_and,
          if_true]
        by_cases hr : (p, sd) ∈ st.readSeeds
        · rw [if_pos hr]
          split_ifs
          · exact ⟨t.proto, by simp [t.seeds], t.names, t.hid, t.table⟩
          · exact ⟨t.proto, by simp [t.seeds], fun g hg => (List.mem_append.1 hg).elim (t.names g) fun e => by
              rw [List.mem_singleton.1 e]; exact hr, t.hid.trans (List.sublist_append_left _ _).subperm, t.table⟩
        · rw [if_neg hr, if_pos fun h => hr (t.names _ h)]
          exact ⟨t.proto, by simp [t.seeds], fun g hg => (List.mem_append.1 hg).elim
              (fun h => List.mem_append_left _ (t.names g h)) fun e => by rw [List.mem_singleton.1 e]; simp,
            ((List.subperm_append_right _).2 t.hid).trans ((List.subperm_append_left _).2 (keysOf_subperm _ _)), t.table⟩
    · rw [hw] at hv; exact (PMF.mem_support_pure_iff _ _).1 hv
    · obtain rfl : rq = some x := hx
      have : ((p, sd), grp j) ∈ (l.read (p, sd) (some (grpOf p x)) v).names := by
        rw [show grp j = grpOf p x from hj]
        unfold LSt.read; split_ifs with h
        · simp
        · exact by_contra fun h' => h ⟨rfl, h'⟩
      show LSt.keyAt _ _ (l.read (p, sd) (some (grpOf p x)) v) (p, sd) j = _
      unfold LSt.keyAt
      rw [if_pos hH, if_pos this, LSt.read_seeds, update_self]; rfl
  · simp only [labelled, Hook.random, lawWith_map, lawWith_call, lazy, if_neg hH, lawWith_pure, PMF.pure_map]
    refine Below.pure ⟨rfl, rfl, ⟨t.proto, t.seeds, t.names, t.hid, t.table⟩, grew_note l _ l.T, fun x hx j hj => ?_⟩
    obtain rfl : rq = some x := hx
    unfold LSt.keyAt
    rw [if_neg hH, if_pos]
    exact List.mem_append_right _ (List.mem_map_of_mem (mem_grpSlots.2 hj))
end Nunatak.Engine.Slips
