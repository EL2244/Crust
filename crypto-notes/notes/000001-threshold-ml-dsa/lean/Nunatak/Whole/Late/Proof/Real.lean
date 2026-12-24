import Nunatak.Whole.Late.Proof.Forget
/-! # One pair at a time, for the forger that waits for the pair to meet -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead
  note_at at_note third_facts peer_of Inv Clean Collides Clash Paired)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)

/-! ## The front -/
theorem front_trim (x s) : front c D nm Mac prf expandA dg k x s = Bound.front c D nm Mac prf expandA dg k x (trim c k x s) := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> rfl
theorem front_clear (x s) (hx : Bound.isRead x = false) : (front c D nm Mac prf expandA dg k x s).Calls Bound.isGuarded 0 := by
  rw [front_trim]; exact Bound.front_clear c D nm Mac prf expandA dg k x _ hx
theorem front_length (x s) : Leaves (fun y => y.2.1.length = s.1.length + (Keygen.Bind.isStart x).toNat)
    (front c D nm Mac prf expandA dg k x s) := by
  rw [front_trim, ← Steps.trim_length x s]; exact Bound.front_length c D nm Mac prf expandA dg k x _
theorem onPair_one {W : World} (B : Forger (paired G κ L c) F M W) : (onPair c D nm Mac prf expandA dg k B).one =
    (fun r => ((if r.1.1.1 = k ∧ Met c (pairAt c k) (r.2.1.map (·.note)) then 0 else 1, r.1.1, r.2), [])) <$>
      B.one.serve (front c D nm Mac prf expandA dg k) ([], fun _ => none) := by
  have h : B.one.Calls Bound.isRead 0 :=
    Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x _ => (Bound.guard_unread x).map) (.none _ _) _
  refine (Bound.serve_idle (o := Bound.isGuarded) ?_
    (Bound.serve_clear (front_clear c D nm Mac prf expandA dg k) h _).map).trans (Functor.map_map ..)
  rintro (x | x) hx
  · exact congrArg _ (Bound.guard_idle _ _ hx)
  · cases hx
theorem onPair_rest {W : World} (B : Forger (paired G κ L c) F M W) (y pk b) : (onPair c D nm Mac prf expandA dg k B).rest y pk b =
    Prod.fst <$> (B.two y.1.1 y.1.2 pk b).serve (beside (front c D nm Mac prf expandA dg k)) y.2 := by
  simp only [onPair]
  congr 2
  funext x s
  rcases x with x | x <;> rfl
theorem onPair_two {W : World} (B : Forger (paired G κ L c) F M W) (j y pk b) : (onPair c D nm Mac prf expandA dg k B).two j y pk b =
    Prod.fst <$> (B.two y.1.1 y.1.2 pk b).serve (beside (front c D nm Mac prf expandA dg k)) y.2 := by
  have h : (B.two y.1.1 y.1.2 pk b).Calls (Sum.elim Bound.isRead fun _ => false) 0 :=
    two_calls B _ _ pk b (o := fun _ => false) Bound.guard_unread (Prog.Calls.of_le (by rintro (_ | _) h <;> exact h) (.none _ _))
  rw [Forger.two, onPair_rest]
  refine Bound.via_idle (o := Sum.elim Bound.isGuarded fun _ => false) ?_ (Bound.serve_clear ?_ h _).map
  · rintro (x | x) hx
    · exact (congrArg (Prog.via _) (Bound.guard_idle _ _ hx)).trans (via_call ..)
    · rfl
  · rintro (x | x) s hx
    exacts [calls_inl (front_clear c D nm Mac prf expandA dg k x s hx), (Prog.Calls.call_zero rfl 0).map]
theorem onPair_calls {W : World} (B : Forger (paired G κ L c) F M W) {o : Bytes.ByteCall G κ L → Bool} {l a b d q : ℕ}
    (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) (hl : ∀ x, (o (.inl x)).toNat ≤ l) (ha : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ a)
    (hb : ∀ k i bad h xs, (o (.inr (.deliver k i bad h xs))).toNat ≤ b) (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false)
    (hd : B.KeyCalls Keygen.Bind.isDeliver d) (hq : B.KeyCalls Sum.isLeft q) :
    (onPair c D nm Mac prf expandA dg k B).KeyCalls (Sum.elim o fun _ => false) (l * q + (301 * l + b) * d + (a + 2 * b)) := by
  intro pk t
  let j := min (pairAt c k (c + 1)) (pairAt c k (c + 2))
  have := Keygen.Bind.serve_budget (h := beside (Z := BatchCall F M W) (RZ := BatchReply F M W) (front c D nm Mac prf expandA dg k))
    (o' := Sum.elim (Sum.elim o fun _ => false) fun _ => false) (k₁ := l) (k₂ := 301 * l + b)
    (fun u => if u.1.length ≤ j then a + 2 * b else 0) ?_ (Bound.both_calls B (Bound.guarded_paired c _) hq pk t)
    (Bound.both_calls B (Bound.guarded_paired c _) hd pk t) ([], fun _ => none)
  · rw [serve_seq, beside_inl] at this
    have e : (do
        let (_, x) ← (onPair c D nm Mac prf expandA dg k B).first.via fun y =>
          call (R := Two (wired G κ L L').RO (BatchReply F M W)) (.inl y)
        (onPair c D nm Mac prf expandA dg k B).rest x pk t) = Prod.fst <$> (((B.one.serve (front c D nm Mac prf expandA dg k)
          ([], fun _ => none)).via fun y => call (R := Two (wired G κ L L').RO (BatchReply F M W)) (.inl y)) >>= fun r =>
            (B.two r.1.1.1 r.1.1.2 pk t).serve (beside (front c D nm Mac prf expandA dg k)) r.2) := by
      rw [map_bind]
      exact ((congrArg (· >>= _) (via_map ..)).trans (bind_map_left ..)).trans
        (congrArg _ (funext fun r => onPair_rest c D nm Mac prf expandA dg k B (r.1.1, r.2) pk t))
    rw [e]
    exact (this.mono (Nat.add_le_add_left (if_pos (Nat.zero_le _)).le _)).map
  · rintro (x | x) s
    · refine ⟨if Keygen.Bind.isStart x ∧ s.1.length = j then a + 2 * b else 0, by split_ifs <;> omega, calls_inl ?_,
        leaves_via (leaves_mono (front_length c D nm Mac prf expandA dg k x s) fun y hy => ?_) _⟩
      · rw [front_trim, ← Steps.trim_length x s]
        exact calls_inl (Keygen.Bind.others_calls c D nm Mac prf expandA dg (pairAt c k) one hl ha hb h₁ h₂ h₃ x _ _)
      · rw [hy]
        cases Keygen.Bind.isStart x <;>
          simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, true_and, false_and, if_false] <;> split_ifs <;> omega
    · exact ⟨0, Nat.zero_le _, (Prog.Calls.call_zero rfl _).map, fun _ => (zero_add _).le⟩
theorem onPair_generates {W : World} (B : Forger (paired G κ L c) F M W) (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) {d q : ℕ}
    (h : Bound.Generates c B d q) : Bytes.Generates (onPair c D nm Mac prf expandA dg k B) (d + 2) (q + 301 * d) := by
  have hd : B.KeyCalls Keygen.Bind.isDeliver d := Bytes.recount h.1 (by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl)
  have a := onPair_calls c D nm Mac prf expandA dg k B (o := fun x => x matches .inr (.deliver ..)) (l := 0) (a := 0) (b := 1) one
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hd h.2
  have b := onPair_calls c D nm Mac prf expandA dg k B (o := Sum.isLeft) (l := 1) (a := 0) (b := 0) one
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hd h.2
  refine ⟨Bytes.recount (o := Sum.elim (fun x => x matches .inr (.deliver ..)) fun _ => false) (fun pk t => (a pk t).mono (by omega)) ?_,
    Bytes.recount (o := Sum.elim Sum.isLeft fun _ => false) (fun pk t => (b pk t).mono (by omega)) ?_⟩
  all_goals rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl
theorem onPair_batches {W : World} (B : Forger (paired G κ L c) F M W) {o m} (h : B.BatchCalls o m) :
    (onPair c D nm Mac prf expandA dg k B).BatchCalls o m := fun y pk t => by
  rw [onPair_rest, ← one_mul m]
  refine ((two_calls B _ _ pk t (o₁ := fun _ => false) (fun _ => .none _ _) (h _ pk t)).serve (k := 1) ?_ _).map
  rintro (x | x) s
  · exact calls_inl (.none _ _)
  · rw [one_mul]; exact (Prog.Calls.call (o := Sum.elim (fun _ => false) o) _).map

/-! ## The reduction over the byte game -/
/-- The front over the byte game, whose run starts on `new`. -/
def beneath (new : OProg G κ (Draws κ)) (x : BindCall G κ L) (u : Kept G κ L L' × Wired G κ (Raw L) L') :
    OProg G κ (BindReply G κ L x × Kept G κ L L' × Wired G κ (Raw L) L') :=
  sideOn c D nm Mac prf expandA dg (pairAt c k) new x (trim c k x u.1, u.2)
theorem front_serve (p : Prog (BindCall G κ L) (BindReply G κ L) α) (s u) :
    (p.serve (front c D nm Mac prf expandA dg k) s).serve (Bytes.realRuns c D nm Mac prf expandA) u =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (beneath c D nm Mac prf expandA dg k draws) (s, u) := by
  rw [serve_serve_pair]
  congr 2
  funext x v
  rw [front_trim, Bound.front, Bound.lift_serve]
  exact Keygen.Bind.others_eq c D nm Mac prf expandA dg (pairAt c k) draws x (trim c k x v.1, v.2)
theorem beneath_length (new x u) : Leaves (fun y => y.2.1.1.length = u.1.1.length + (Keygen.Bind.isStart x).toNat)
    (beneath c D nm Mac prf expandA dg k new x u) := by
  rw [← Steps.trim_length x u.1]
  exact Keygen.Bind.side_length c D nm Mac prf expandA dg _ new x (trim c k x u.1, u.2)
theorem beneath_congr (new new' x) {u : Kept G κ L L' × Wired G κ (Raw L) L'}
    (e : Keygen.Bind.isStart x → u.1.1.length ≠ low c (pairAt c k)) :
    beneath c D nm Mac prf expandA dg k new x u = beneath c D nm Mac prf expandA dg k new' x u :=
  Keygen.Bind.side_congr c D nm Mac prf expandA dg _ new new' x fun h => (Steps.trim_length x u.1).trans_ne (e h)
theorem beneath_early (p : Keygen.Bind.Adversary G κ (Raw L) α) (u) : (p.serve (beneath c D nm Mac prf expandA dg k draws) u).Same
    (sample (unif (Draws κ)) >>= fun w => p.serve (beneath c D nm Mac prf expandA dg k (pure w)) u) := by
  refine Keygen.Bind.early_run _ (fun u => u.1.1.length ≤ low c (pairAt c k)) (fun x u h => ⟨fun w => ?_, ?_⟩) (fun x u _ => ?_) p u
  · exact beneath_congr c D nm Mac prf expandA dg k _ _ x fun _ => by omega
  · exact leaves_mono (beneath_length c D nm Mac prf expandA dg k _ x u) fun y e => by omega
  by_cases a : Keygen.Bind.isStart x ∧ u.1.1.length = low c (pairAt c k)
  swap
  · exact .inl fun w => beneath_congr c D nm Mac prf expandA dg k _ _ x fun e b => a ⟨e, b⟩
  obtain ⟨e, l⟩ := a
  refine .inr ⟨?_, fun w => leaves_mono (beneath_length c D nm Mac prf expandA dg k _ x u) fun y h => by
    rw [e] at h; simp at h; omega⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases e
  simp only [beneath, trim, sideOn, l, if_true, pure_bind]
  exact Keygen.Bind.draws_same _

/-! ## The pair has met -/
section Met
variable {Y : Type} {s s' : List (Keygen.Bind.Run G κ Y)} {run : Party → ℕ}
theorem grows_trans {a b d : Keygen.Bind.Note κ} (h : Keygen.Bind.Grows a b) (h' : Keygen.Bind.Grows b d) : Keygen.Bind.Grows a d :=
  ⟨h'.roles.trans h.roles, fun j x e => h'.own j x (h.own j x e), fun j x e => h'.peer j x (h.peer j x e),
    fun j g e => ⟨(h'.digest j g (h.digest j g e).1).1, (h'.digest j g (h.digest j g e).1).2.trans (h.digest j g e).2⟩,
    fun j x e => h'.passed j x (h.passed j x e), fun j e => h'.opened j (h.opened j e)⟩
/-- With no collision and no equal fresh strings, the pair of a win has met. -/
theorem wins_met (t : Inv c s) {y : ℕ × Prop} (h : Bound.Wins c y (s.map (·.note))) (nc : ¬ Collides (s.map (·.note)))
    (nl : ¬ Clash c s) : y.2 ∧ Met c (pairAt c y.1) (s.map (·.note)) := by
  obtain ⟨g, cl⟩ := Bound.wins_pair c t h fun u => (Keygen.Bind.unbound_cases t u).elim nc nl
  obtain ⟨-, i, m, e, pa, -⟩ := h
  obtain ⟨r, er, rfl⟩ := note_at e
  obtain ⟨hi, u, δ, eu, x, z⟩ := ((t r (List.mem_of_getElem? er)).2 i).2 _ pa
  refine ⟨g, cl, ⟨i, hi, _, e, pa⟩, fun a n en pn => by_contra fun ne => ?_⟩
  obtain ⟨v, ev, rfl⟩ := note_at en
  obtain ⟨h₂, v', δ', ev', x', z'⟩ := ((t v (List.mem_of_getElem? ev)).2 (c + 2)).2 _ pn
  have same {a b : Keygen.Bind.Run G κ Y} {j j' δ} (ha : a ∈ s) (hb : b ∈ s) (p : a.note.digest j = some δ)
      (p' : b.note.digest j' = some δ) : a.note.heard j = b.note.heard j' := by
    have : (a.note.roles, a.note.heard j) = (b.note.roles, b.note.heard j') := by_contra fun ne =>
      nc ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, _, _, δ, p, p', ne⟩
    exact (Prod.mk.inj this).2
  have t₂ : third (c + 2) c = c + 1 := (by decide : ∀ c : Party, third (c + 2) c = c + 1) c
  rw [t₂] at z'
  have clash (b : Keygen.Bind.Run G κ Y) (eb : s[pairAt c y.1 (c + 2)]? = some b) (db : (b.note.digest (c + 2)).isSome)
      (hb : b.note.heard (c + 2) = v'.note.heard (c + 1)) : False := by
    have a₁ := ((t v (List.mem_of_getElem? ev)).2 (c + 2)).1
    have a₂ := ((t b (List.mem_of_getElem? eb)).2 (c + 2)).1
    refine nl ⟨a, _, v, b, c + 2, ne, h₂, ev, eb, ?_⟩
    rw [← a₁.fresh _ (a₁.mine (by simp [x'])), ← a₂.fresh _ (a₂.mine db), hb,
      same (List.mem_of_getElem? ev) (List.mem_of_getElem? ev') x' z']
  rcases Keygen.Bind.honest_cases c i hi with ⟨rfl, t₁⟩ | ⟨rfl, -⟩
  · rw [t₁] at eu z
    obtain rfl := Option.some.inj (er.symm.trans ev')
    exact clash u eu (by simp [z]) (same (List.mem_of_getElem? eu) (List.mem_of_getElem? er) z x)
  · rw [t₂] at eu z
    obtain rfl := Option.some.inj (eu.symm.trans ev')
    exact clash r er (by simp [x]) (same (List.mem_of_getElem? er) (List.mem_of_getElem? eu) x z)
/-- A pair that has met at the end had met once one of its instances had passed its check. -/
theorem met_back (t : Inv c s) (m : More s s') (h : Met c run (s'.map (·.note))) {j a} {r} (er : s[run j]? = some r)
    (pa : r.note.passed j = some a) : Met c run (s.map (·.note)) ∧ ∀ i ≠ c, run i < s.length := by
  obtain ⟨hj, u, δ, eu, x, z⟩ := ((t r (List.mem_of_getElem? er)).2 j).2 a pa
  obtain ⟨r', er', g⟩ := m _ r er
  obtain rfl := (h.1 j hj _ (at_note er')).2.2.1 a (g.passed j a pa)
  have both : ∀ i ≠ c, ∃ v, s[run i]? = some v ∧ (v.note.digest i).isSome := fun i hi => by
    by_cases e : i = j
    · exact e ▸ ⟨r, er, by simp [x]⟩
    · exact peer_of j i c hj hi e ▸ ⟨u, eu, by simp [z]⟩
  refine ⟨⟨fun i hi n en => ?_, ⟨j, hj, _, at_note er, pa⟩, fun b n en pn => ?_⟩,
    fun i hi => let ⟨_, e, _⟩ := both i hi; (List.getElem?_eq_some_iff.1 e).1⟩
  · obtain ⟨v, ev, rfl⟩ := note_at en
    obtain ⟨v', ev', gv⟩ := m _ v ev
    obtain ⟨a₁, a₂, a₃, a₄⟩ := h.1 i hi _ (at_note ev')
    obtain ⟨o, eo, d⟩ := both _ (third_facts i c hi).1
    obtain ⟨o', eo', go⟩ := m _ o eo
    refine ⟨fun x => a₁ (gv.opened i x), fun x hx => ⟨_, at_note eo, ?_⟩, fun x hx => a₃ x (gv.passed i x hx), fun n' en' => ?_⟩
    · obtain ⟨n', en', ow⟩ := a₂ x (gv.peer i x hx)
      obtain rfl := Option.some.inj ((at_note eo').symm.trans en')
      have mine := ((t o (List.mem_of_getElem? eo)).2 _).1.mine d
      rw [mine, ← ow, go.own _ _ mine]
    · obtain rfl := Option.some.inj ((at_note eo).symm.trans en')
      rw [← go.roles, a₄ _ (at_note eo'), gv.roles]
  · obtain ⟨v, ev, rfl⟩ := note_at en
    obtain ⟨v', ev', gv⟩ := m _ v ev
    exact h.2.2 b _ (at_note ev') (gv.passed _ _ pn)
end Met
theorem more_stays (new) (p : Keygen.Bind.Adversary G κ (Raw L) α) {s : Instances G κ L L'} (t : Inv c s) :
    Leaves (fun y => More s y.2) (p.serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg new) s) := by
  have step (x) (u : Instances G κ L L') (hu : Inv c u ∧ More s u) :
      Leaves (fun y => Inv c y.2 ∧ More s y.2) (Keygen.Bind.hostOn c D nm Mac prf expandA dg new x u) :=
    leaves_mono (Keygen.Bind.host_next c D nm Mac prf expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x)
      fun y n => ⟨n.inv hu.1, fun j r er => by
        obtain ⟨v, ev, g⟩ := hu.2 j r er
        obtain ⟨v', ev', g'⟩ := (n.tidy fun r hr => (hu.1 r hr).1).2 j v ev
        exact ⟨v', ev', grows_trans g g'⟩⟩
  exact leaves_mono (leaves_serve (Inv := fun u => Inv c u ∧ More s u) step p ⟨t, .refl s⟩) fun _ h => h.2

/-! ## One pair -/
theorem all_started {n : ℕ} (h : ∀ i ≠ c, pairAt c k i < n) (i : Party) : pairAt c k i < n := by
  have ne : c + 2 ≠ c + 1 ∧ c + 2 ≠ c ∧ c ≠ c + 1 := (by decide : ∀ c : Party, c + 2 ≠ c + 1 ∧ c + 2 ≠ c ∧ c ≠ c + 1) c
  by_cases x : i = c
  · have := h _ ne.2.1
    simp only [pairAt, Keygen.Bind.pair, x, if_neg ne.1, if_neg ne.2.2] at this ⊢
    exact this
  · exact h i x
variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (C : Wire.Code F M L)
  (strong : Bool) [EarlyRule]
theorem after_both (p : Nunatak.Key → Bool → BothProg (paired G κ L c) F M (.plain H expandA) (Bytes × Sig)) (s : Kept G κ L L')
    (all : ∀ i, pairAt c k i < s.1.length) :
    Prod.fst <$> (after c e e' Fw H expandA C strong k p).serve (front c D nm Mac prf expandA dg k) s =
      after (X := wired G κ L L') c e e' Fw H expandA C strong 0 fun pk b =>
        Prod.fst <$> (p pk b).serve (beside (front c D nm Mac prf expandA dg k)) s := by
  let thru (x : BindCall G κ L) (s : Kept G κ L L') := Bound.through c D nm Mac prf expandA dg k x (trim c k x s)
  have P := Bound.through_passes c D nm Mac prf expandA dg k
  have ps : Passes (paired G κ L c) (wired G κ L L') thru k 0 :=
    ⟨fun i s => (serve_call ..).trans ((serve_call ..).symm.trans (P.share i s)),
      fun i p x s => (serve_call ..).trans ((serve_call ..).symm.trans (P.bytes i p x s)), fun i s => P.link i s⟩
  have eq (x) (s : Kept G κ L L') (hs : ∀ i, pairAt c k i < s.1.length) : front c D nm Mac prf expandA dg k x s = thru x s := by
    rw [front_trim]
    exact Bound.front_through c D nm Mac prf expandA dg k x _ fun i => (hs i).trans_eq (Steps.trim_length x s).symm
  have keep (x) (s : Kept G κ L L') (hs : ∀ i, pairAt c k i < s.1.length) :
      Leaves (fun r => ∀ i, pairAt c k i < r.2.1.length) (front c D nm Mac prf expandA dg k x s) :=
    leaves_mono (front_length c D nm Mac prf expandA dg k x s) fun r hr i => by have := hs i; omega
  rw [Bound.serve_congr_inv eq keep _ all, ps.after]
  congr 1
  funext pk b
  congr 1
  refine (Bound.serve_congr_inv (Inv := fun s : Kept G κ L L' => ∀ i, pairAt c k i < s.1.length) ?_ ?_ _ all).symm
  · rintro (x | x) s hs
    · simp only [beside, eq x s hs]
    · rfl
  · rintro (x | x) s hs
    exacts [leaves_via (keep x s hs) _, fun _ => hs]
variable (B : Forger (paired G κ L c) F M (.plain H expandA))
/-- The second stage over the real instances, if the named pair has met. -/
def realRest (new : Instances G κ L L' → OProg G κ (Draws κ)) (y : ((ℕ × B.σ) × List ℕ) × Instances G κ L L') : OProg G κ Prop :=
  if y.1.1.1 = k ∧ Met c (pairAt c k) (y.2.map (·.note)) ∧ ∀ i ≠ c, pairAt c k i < y.2.length then
    (fun z => z.1 ∧ Clean c (z.2.map (·.note)) (pairAt c k)) <$> (after c e e' Fw H expandA C strong k (B.two k y.1.1.2)).serve
      (Keygen.Bind.hostOn c D nm Mac prf expandA dg new) y.2
  else pure False
/-- The same over the byte game. -/
def sideRest (new : OProg G κ (Draws κ)) (y : ((ℕ × B.σ) × List ℕ) × Kept G κ L L' × Wired G κ (Raw L) L') : OProg G κ Prop :=
  if y.1.1.1 = k ∧ Met c (pairAt c k) (y.2.1.1.map (·.note)) ∧ ∀ i ≠ c, pairAt c k i < y.2.1.1.length then
    (fun z => z.1) <$> (after c e e' Fw H expandA C strong k (B.two k y.1.1.2)).serve (beneath c D nm Mac prf expandA dg k new) y.2
  else pure False
theorem real_below : ((fun y => (y.1.1 = k ∧ y.1.2) ∧ Met c (pairAt c k) (y.2.map (·.note))) <$>
      (Bound.outside c e e' Fw expandA H C strong B).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []).Below
    (B.one.serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) [] >>=
      realRest c D nm Mac prf expandA dg k e e' Fw H C strong B fun _ => draws) := by
  have o : Bound.outside c e e' Fw expandA H C strong B = B.one >>= fun r =>
      (r.1.1, ·) <$> after c e e' Fw H expandA C strong r.1.1 (B.two r.1.1 r.1.2) := rfl
  rw [o, serve_seq, map_bind]
  refine below_leaves (Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _) ?_
  rintro ⟨⟨⟨j, x⟩, opened⟩, s⟩ t
  dsimp only at t ⊢
  rw [serve_map, Functor.map_map, realRest]
  split
  · next h =>
    obtain rfl : j = k := h.1
    exact Prog.Below.map _ fun _ a => ⟨a.1.2, a.2.1⟩
  next h =>
  refine below_of_leaves.2 (leaves_map _ ?_)
  by_cases hj : j = k
  swap
  · exact leaves_all (fun _ a => hj a.1.1) _
  subst hj
  have read (i) : ((paired G κ L c).share j i).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s =
      pure (Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c j i) i, s) := by simp only [Bound.ask, serve_call]; rfl
  have dead {i v} (hv : Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c j i) i = some v)
      (p : Keygen.Bind.Adversary G κ (Raw L) Prop) :
      Leaves (fun y => ¬ ((j = j ∧ y.1) ∧ Met c (pairAt c j) (y.2.map (·.note))))
        (p.serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s) := by
    unfold Keygen.Bind.shareOf at hv
    split at hv
    · cases hv
    rw [List.getElem?_map] at hv
    rcases er : s[pairAt c j i]? with _ | r
    · rw [er] at hv; cases hv
    rw [er] at hv
    obtain ⟨a, pa⟩ := Option.isSome_iff_exists.1 (((t r (List.mem_of_getElem? er)).2 i).1.gate.resolve_right fun z => by
      rw [Option.map_some, Option.bind_some, z.2] at hv; cases hv)
    exact leaves_mono (more_stays c D nm Mac prf expandA dg _ p t) fun y m a => h ⟨rfl, met_back c t m a.2 er pa⟩
  rcases x₁ : Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c j (c + 1)) (c + 1) with _ | v₁
  · rcases x₂ : Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c j (c + 2)) (c + 2) with _ | v₂
    · simp only [after_eq, serve_seq, read, pure_bind, x₁, x₂]
      exact fun a => a.1.2
    · exact dead x₂ _
  · exact dead x₁ _
theorem planted_below (w : Draws κ) :
    (B.one.serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w)) [] >>=
      realRest c D nm Mac prf expandA dg k e e' Fw H C strong B (plant c (pairAt c k) w)).Below
    (B.one.serve (beneath c D nm Mac prf expandA dg k (pure w)) (([], fun _ => none), []) >>=
      sideRest c D nm Mac prf expandA dg k e e' Fw H C strong B (pure w)) := by
  have inv (x) (s : Instances G κ L L') (i : Left c (pairAt c k) w s) :
      Leaves (fun y => Left c (pairAt c k) w y.2 ∧ (Broken c (pairAt c k) w (s.map (·.note)) →
        Broken c (pairAt c k) w (y.2.map (·.note)))) (Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w) x s) :=
    leaves_mono (Keygen.Bind.Left.next D nm Mac prf expandA dg i x) fun _ e => ⟨e.1, fun b => b.more e.2⟩
  have inv' (x) (u : Kept G κ L L' × Wired G κ (Raw L) L') (i : Right c (pairAt c k) w u) :
      Leaves (fun y => Right c (pairAt c k) w y.2) (beneath c D nm Mac prf expandA dg k (pure w) x u) :=
    leaves_mono (Keygen.Bind.Right.next D nm Mac prf expandA dg (Steps.right_trim x i) x) fun _ e => e.1
  have step (x) (s : Instances G κ L L') (u : Kept G κ L L' × Wired G κ (Raw L) L') (i : Left c (pairAt c k) w s)
      (i' : Right c (pairAt c k) w u) (n : Near c (pairAt c k) w s u) :
      Keygen.Bind.Lock (fun y y' => y.1 = y'.1 ∧ Near c (pairAt c k) w y.2 y'.2)
          (Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w) x s) (beneath c D nm Mac prf expandA dg k (pure w) x u) ∨
        Leaves (fun y => Broken c (pairAt c k) w (y.2.map (·.note)))
          (Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w) x s) :=
    (Keygen.Bind.in_step D nm Mac prf expandA dg i (Steps.right_trim x i') (Steps.near_trim x n) x).imp_right And.left
  have second (p : Keygen.Bind.Adversary G κ (Raw L) Prop) (s u) (i : Left c (pairAt c k) w s) (i' : Right c (pairAt c k) w u)
      (n : Near c (pairAt c k) w s u) : ((fun z => z.1 ∧ Clean c (z.2.map (·.note)) (pairAt c k)) <$>
        p.serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w)) s).Below
        ((fun z => z.1) <$> p.serve (beneath c D nm Mac prf expandA dg k (pure w)) u) :=
    Keygen.Bind.until_lost (Near := Near c (pairAt c k) w) (E := fun g s => g ∧ Clean c (s.map (·.note)) (pairAt c k))
      (E' := fun g _ => g) inv inv' step (fun _ _ i b e => b.unclean i.owns e.2) (fun _ _ _ _ e => e.1) p i i' n
  refine (until_led (o := fun _ => false) (Near := Near c (pairAt c k) w) inv inv'
    (fun x s u _ i i' n => (step x s u i i' n).elim Led.of_lock Led.of_dead) (.none _ _) (s := []) (t := (([], fun _ => none), []))
    ⟨nofun, fun _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    ⟨nofun, fun _ _ _ _ e => (by cases e), fun _ => rfl, fun e => absurd e (Nat.not_lt_zero _)⟩
    ⟨⟨rfl, fun _ _ _ e => by cases e⟩, fun e => absurd e (Nat.not_lt_zero _)⟩).below ?_ ?_
  · rintro y ⟨i, b⟩
    rw [realRest, if_neg fun m => b.unclean i.owns m.2.1.1]
    exact not_false
  · rintro ⟨r, s⟩ ⟨r', u⟩ ⟨rfl, i, i', n⟩
    have no : u.1.1.map (·.note) = s.map (·.note) := n.1.notes
    have le : u.1.1.length = s.length := n.1.1
    rw [realRest, sideRest]
    dsimp only
    rw [no, le]
    split
    · generalize after c e e' Fw H expandA C strong k _ = p
      exact second p s u i i' n
    · exact false_below _
theorem realRest_plant (w : Draws κ) : realRest c D nm Mac prf expandA dg k e e' Fw H C strong B (fun _ => draws) =
    realRest c D nm Mac prf expandA dg k e e' Fw H C strong B (plant c (pairAt c k) w) := by
  funext y
  unfold realRest
  split
  · next h =>
    refine congrArg _ (Bound.serve_congr_inv (Inv := fun s : Instances G κ L L' => ∀ i ≠ c, pairAt c k i < s.length)
      (fun x s hs => Keygen.Bind.host_congr c D nm Mac prf expandA dg x fun _ => ?_)
      (fun x s hs => leaves_mono (Keygen.Bind.host_length c D nm Mac prf expandA dg _ x s) fun r hr i hi => ?_) _ h.2.2)
    · have : Keygen.Bind.planted c (pairAt c k) w s.length = id := funext fun v =>
        Prod.ext (funext fun i => if_neg fun a => (hs i a.2).ne' a.1) (Prod.ext (funext fun i => if_neg fun a => (hs i a.2).ne' a.1) rfl)
      rw [Keygen.Bind.plant, this, id_map]
    · have := hs i hi; omega
  · rfl
theorem sideRest_plant (w : Draws κ) : sideRest c D nm Mac prf expandA dg k e e' Fw H C strong B (pure w) =
    sideRest c D nm Mac prf expandA dg k e e' Fw H C strong B draws := by
  funext y
  unfold sideRest
  split
  · next h =>
    have l : low c (pairAt c k) < y.2.1.1.length :=
      (min_le_left _ _).trans_lt (h.2.2 _ ((by decide : ∀ c : Party, c + 1 ≠ c) c))
    refine congrArg _ (Bound.serve_congr_inv (Inv := fun u : Kept G κ L L' × Wired G κ (Raw L) L' => low c (pairAt c k) < u.1.1.length)
      (fun x u hu => beneath_congr c D nm Mac prf expandA dg k _ _ x fun _ => hu.ne')
      (fun x u hu => leaves_mono (beneath_length c D nm Mac prf expandA dg k _ x u) fun r hr => by omega) _ l)
  · rfl
theorem side_le : (Env.random Keygen.Call.law).Pr (B.one.serve (beneath c D nm Mac prf expandA dg k draws) (([], fun _ => none), []) >>=
      sideRest c D nm Mac prf expandA dg k e e' Fw H C strong B draws) ≤
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) := by
  have rhs : Prod.fst <$> (outer c e e' Fw H expandA C strong {0} (onPair c D nm Mac prf expandA dg k B)).serve
      (Bytes.realRuns c D nm Mac prf expandA) [] = B.one.serve (beneath c D nm Mac prf expandA dg k draws) (([], fun _ => none), []) >>=
        fun r => Prod.fst <$> (restOf c e e' Fw H expandA C strong (onPair c D nm Mac prf expandA dg k B) {0}
          ((if r.1.1.1 = k ∧ Met c (pairAt c k) (r.2.1.1.map (·.note)) then 0 else 1, r.1.1, r.2.1), [])).serve
            (Bytes.realRuns c D nm Mac prf expandA) r.2.2 := by
    have one := (congrArg (Prog.serve (Bytes.realRuns c D nm Mac prf expandA) · []) (onPair_one c D nm Mac prf expandA dg k B)).trans
      ((serve_map ..).trans ((congrArg _ (front_serve c D nm Mac prf expandA dg k ..)).trans (Functor.map_map ..)))
    exact (outer_serve c e e' Fw H expandA C strong (onPair c D nm Mac prf expandA dg k B) {0}
      (Bytes.realRuns c D nm Mac prf expandA) []).trans ((congrArg (· >>= _) one).trans (bind_map_left ..))
  rw [Bytes.chance, Bytes.realPr, rhs]
  refine Prog.Below.pr (Prog.Below.right _ ?_) _
  rintro ⟨⟨⟨j, x⟩, opened⟩, t, l⟩
  unfold sideRest
  split
  · next h =>
    obtain rfl : j = k := h.1
    rw [restOf, if_pos ⟨if_pos ⟨rfl, h.2.1⟩, nofun⟩, if_pos ⟨rfl, h.2.1⟩]
    have two := funext₂ (onPair_two c D nm Mac prf expandA dg j B 0 ((j, x), t))
    dsimp only at two ⊢
    rw [two, ← after_both c D nm Mac prf expandA dg j e e' Fw H C strong _ _ (all_started c j h.2.2), serve_map, front_serve]
    simp only [Functor.map_map]
    rfl
  · exact false_below _
theorem pair_le : (Env.random Keygen.Call.law).Pr ((fun y => (y.1.1 = k ∧ y.1.2) ∧ Met c (pairAt c k) (y.2.map (·.note))) <$>
      (Bound.outside c e e' Fw expandA H C strong B).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []) ≤
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) := by
  refine le_trans (Prog.Below.pr ((real_below c D nm Mac prf expandA dg k e e' Fw H C strong B).trans ?_) _)
    (side_le c D nm Mac prf expandA dg k e e' Fw H C strong B)
  refine (Prog.Below.of_same ((Keygen.Bind.early_left c D nm Mac prf expandA dg (pairAt c k) B.one).left _)).trans
    (Prog.Below.trans ?_ (Prog.Below.of_same ((beneath_early c D nm Mac prf expandA dg k B.one _).left _).symm))
  rw [bind_assoc, bind_assoc]
  refine Prog.Below.right _ fun w => ?_
  rw [realRest_plant c D nm Mac prf expandA dg k e e' Fw H C strong B w, ← sideRest_plant c D nm Mac prf expandA dg k e e' Fw H C strong B w]
  exact planted_below c D nm Mac prf expandA dg k e e' Fw H C strong B w
omit [EarlyRule] in
theorem reduces : Reduces := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B J n₁ n ⟨h₁, hn⟩
  have hn := Bound.outside_calls c expandA e e' Fw H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hn
  replace hn : (Bound.outside c e e' Fw expandA H C strong B).Calls Keygen.Bind.isStart n :=
    .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hn
  have fp := Bound.first_pairs c D nm Mac prf expandA dg e e' Fw H C strong B
    (h₁.of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
  have cr := Keygen.Bind.clash_rare c D nm Mac prf expandA dg _ hn
  let p := (Bound.outside c e e' Fw expandA H C strong B).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []
  let A (k : ℕ) (y : (ℕ × Prop) × Instances G κ L L') : Prop := (y.1.1 = k ∧ y.1.2) ∧ Met c (pairAt c k) (y.2.map (·.note))
  have a := Env.pr_le_add_of_imp (Env.random Keygen.Call.law) p (A := fun y => Bound.Wins c y.1 (y.2.map (·.note)) ∧ y.1.1 ∈ J)
    (B := fun y => ∃ k ∈ Bound.pairs J n₁, A k y) (C := fun y => Collides (y.2.map (·.note)) ∨ Clash c y.2) fun y hy h => by
      refine (Classical.em _).elim .inr fun nu => .inl ?_
      obtain ⟨g, m⟩ := wins_met c (Keygen.Bind.law_leaves _ (Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _) y hy) h.1
        (not_or.1 nu).1 (not_or.1 nu).2
      exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Keygen.Bind.law_leaves _ fp y hy g m.1), h.2⟩, ⟨rfl, g⟩, m⟩
  have b := (Keygen.Bind.pr_exists_le (Env.random Keygen.Call.law) p (Bound.pairs J n₁) A).trans (Finset.sum_le_sum fun k _ =>
    pair_le c D nm Mac prf expandA dg k e e' Fw H C strong B)
  have d := Env.pr_le_add_of_imp (Env.random Keygen.Call.law) p (A := fun y => Collides (y.2.map (·.note)) ∨ Clash c y.2)
    (B := fun y => Collides (y.2.map (·.note))) (C := fun y => Clash c y.2) fun _ _ h => h
  rw [Bound.chance, Bound.collides, Keygen.Bind.chance_eq, Keygen.Bind.chance_eq, add_assoc]
  exact a.trans (add_le_add b (d.trans (add_le_add le_rfl cr)))
end Nunatak.Whole.Late
