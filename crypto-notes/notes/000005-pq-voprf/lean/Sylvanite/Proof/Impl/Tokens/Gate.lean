import Sylvanite.Proof.Impl.Tokens.GateStep
import Sylvanite.Proof.Math.Tokens.Records
/-!
Behind the keeper, at a skew of at most an hour, a limit of `stores * failures * windows` on failed Finalize calls is
never reached, and no unvalidated key is loaded.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Gt
open Sylvanite.Tok Sylvanite.Tok.Gate Cl Final Final.Model machine
variable {l : Limits} {ideal : Bool} {k : Kind} {s : Keeper} {w : World}
set_option linter.unusedSectionVars false

def mem0 : Memory := ⟨false, .new _⟩
def ends : Action → Bool | .Header _ | .Count _ | .Fail _ => true | _ => false
def Within (l : Limits) (t : ℕ) : Prop := l.start ≤ t ∧ t < l.start + l.windows * (86400 - l.skew)

structure Tie (l : Limits) (ideal : Bool) (s : Keeper) (w : World) (o : Obj) (n : Seen) (r : Runs.Run) : Prop where
  mem : o.mem = r.mem
  pos : o.pos = r.pos
  todo : ∀ a, o.todo = some a → a = r.act ∧ n.last = some (redact a) ∧ n.time = r.now.val ∧
    n.drawn = r.cur.any (Runs.isRandom ·.1) ∧ Within l n.time
  check : ideal → ∀ t u, (.Check t u, .Flag true) ∈ r.cur → bytesV t.val ∈ s.sealed
  valid : ∀ key pk x, (.Validate key pk, .Bytes x) ∈ r.cur → bytesV key.val ∈ w.checked

def Fits (l : Limits) (c : ℕ → accept.Config) (w : World) : Prop :=
  (∀ i, accept.config_ok (c i) = .ok true ∧ (c i).failures.val ≤ l.failures) ∧ ∀ n o, w.objs[n]? = some o → c n = o.cfg

structure Users (l : Limits) (ideal : Bool) (k : Kind) (s : Keeper) (w : World) (c : ℕ → accept.Config)
    (u : ℕ → Shared.World) : Prop where
  reach : ∀ j, Shared.Reach c (u j)
  store : ∀ j, (u j).store.failures = s.count j ∧ ∀ i, i / 3 = j → (u j).store.wallet i = w.wallets i
  begun : ∀ j, (u j).begun.Pairwise (fun later earlier => earlier ≤ later + l.skew) ∧
    ∀ t ∈ (u j).begun, t ≤ s.clock j ∧ Within l t
  fresh : ∀ j n, w.objs.length ≤ n → (u j).obj n = { mem := mem0 }
  tie : ∀ n o x, w.objs[n]? = some o → s.objs[n]? = some x → Tie l ideal s w o x ((u (o.wallet / 3)).obj n)
  rejected : w.rejected ≤ ∑ j ∈ Finset.range l.stores, ((u j).failed c).length

structure GI (l : Limits) (ideal : Bool) (k : Kind) (s : Keeper) (w : World) : Prop where
  len : s.objs.length = w.objs.length
  obj : ∀ (n : ℕ) (o : Obj), w.objs[n]? = some o → accept.config_ok o.cfg = .ok true ∧ kindV o.cfg.kind = k ∧
    o.cfg.failures.val ≤ l.failures ∧ o.wallet / 3 < l.stores ∧ ∀ x : Seen, s.objs[n]? = some x → x.user = o.wallet / 3
  sealed : ∀ e, Client.keyText L e ∈ s.sealed → e.key ∈ w.checked
  gated : ideal → w.gated = false
  users : ∀ c, Fits l c w → ∃ u, Users l ideal k s w c u

theorem GI.fits (h : GI l ideal k s w) {n : ℕ} {o : Obj} (e : w.objs[n]? = some o) : ∃ c, Fits l c w := by
  refine ⟨fun i => (w.objs[i]?.getD o).cfg, fun i => ?_, fun i x q => by simp [q]⟩
  dsimp only
  cases q : w.objs[i]? with
  | none => exact ⟨(h.obj n o e).1, (h.obj n o e).2.2.1⟩
  | some x => exact ⟨(h.obj i x q).1, (h.obj i x q).2.2.1⟩

theorem memory_eq : memory = .ok mem0 := by simp only [memory, mem0]

theorem inv_init : GI l ideal k {} {} := by
  refine ⟨rfl, fun n o e => by simp at e, fun e h => by simp at h, fun _ => rfl, fun _ h =>
    ⟨fun _ => ⟨⟨fun _ => [], []⟩, fun _ => { mem := mem0 }, []⟩, fun _ => .init _ (fun i => (h.1 i).1) memory_eq,
      fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ => by simp [Shared.World.begun], fun _ _ _ => rfl, fun n o x e => by simp at e, Nat.zero_le _⟩⟩

theorem card_windows {δ F T} (m : ℕ) (hδ : δ ≤ 3600) (x : Multiset ℕ) (h : ∀ t, (x.filter (Client.Win δ t)).card ≤ F)
    (r : ∀ t ∈ x, T ≤ t ∧ t < T + m * (86400 - δ)) : x.card ≤ F * m := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := Multiset.eq_zero_of_forall_notMem fun t ht => by have := r t ht; omega
    simp [this]
  | succ m ih =>
    rw [← Multiset.filter_add_not (Client.Win δ (T + m * (86400 - δ))) x, Multiset.card_add, mul_add, mul_one, add_comm]
    refine Nat.add_le_add (ih _ (fun t => (Multiset.card_le_card
      (Multiset.filter_le_filter _ (Multiset.filter_le ..))).trans (h t)) fun t ht => ?_) (h _)
    obtain ⟨a, b⟩ := Multiset.mem_filter.1 ht
    have := r t a
    rw [add_mul, one_mul] at this
    simp only [Client.Win] at b; omega

theorem due_le {c u} (hδ : l.skew ≤ 3600) (f : Fits l c w) (h : Users l ideal k s w c u) (j) {w'} (r : SRel c (u j) w') (I) :
    (w'.due (fun i => cfgV (c i)) I).card ≤ l.failures * l.windows := by
  have b := r.budget (fun i => (f.1 i).2) hδ (begun_lt _) (h.begun j).1
  exact card_windows _ hδ _ (b.bound I) fun t ht => ((h.begun j).2 t (r.begun ▸ b.mem I t ht)).2

theorem GI.room (h : GI l ideal k s w) (hδ : l.skew ≤ 3600) {n : ℕ} {o : Obj} {x resp} (e : w.objs[n]? = some o)
    (e' : s.objs[n]? = some x) (ha : o.todo = some (.Finalize resp)) : w.rejected < l.stores * l.failures * l.windows := by
  obtain ⟨c, f⟩ := h.fits e
  obtain ⟨u, U⟩ := h.users c f
  have all : ∀ j, ((u j).failed c).length + (if j = o.wallet / 3 then 1 else 0) ≤ l.failures * l.windows := fun j => by
    obtain ⟨w', r⟩ := shared_rel (U.reach j)
    split
    · subst j
      have d := due_le hδ f U _ r {n}
      have a := (r.obj n).act
      rw [← ((U.tie n o x e e').todo _ ha).1] at a
      have t := ((r.budget (fun i => (f.1 i).2) hδ (begun_lt _) (U.begun _).1).tied n).2.2.1
      have : (w'.obj n).pos.isOpen = true := by
        cases q : (w'.obj n).act <;> rw [q] at a t <;> first | cases a | skip
        cases p : (w'.obj n).pos <;> rw [p] at t <;> first | rfl | cases t.2
      simpa [Client.World.due, Client.Obj.due, this, r.failed] using d
    · simpa [Client.World.due, r.failed] using due_le hδ f U _ r ∅
  have := Finset.sum_le_sum (s := Finset.range l.stores) fun j _ => all j
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (h.obj n o e).2.2.2.1),
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← mul_assoc] at this
  have := U.rejected
  omega

theorem pd_len (k) : (pd k).length = num(digestBytes) := by
  obtain ⟨a, -, e⟩ := WP.spec_imp_exists (c_parameters (U16.ofNatCore (k % 65536) (Nat.mod_lt _ (by decide))))
  have : pd k = pd (U16.ofNatCore (k % 65536) (Nat.mod_lt _ (by decide))).val := by
    simp only [pd, U16.ofNatCore_val_eq, Nat.mod_mod]
  rw [this, ← e, List.length_flatMap]
  simp [be]

theorem from_model {cur cur'} (h : List.Forall₂ PairRel cur cur') {y} (hy : y ∈ cur') : ∃ x ∈ cur, PairRel x y := by
  induction h with
  | nil => cases hy
  | cons r _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, .head _, r⟩
    · obtain ⟨x, a, b⟩ := ih hy; exact ⟨x, .tail _ a, b⟩

theorem seal_valid {c r o n} (h : Runs.Reach c r) (T : Tie l ideal s w o n r) {t} (a : r.act = .Seal t) (e)
    (q : Client.keyText L e = bytesV t.val) : e.key ∈ w.checked := by
  obtain ⟨o', R⟩ := reach_rel h
  have x := R.act
  rw [a] at x
  cases p : o'.act <;> rw [p] at x <;> cases x
  obtain ⟨e', pk, z, e1, m, -⟩ := (Client.sealOk (L := L) (N := _) (A := _) (W := _) _ o' R.reach).1 _ p
  obtain ⟨⟨b, ev⟩, m', r1, r2⟩ := from_model R.cur m
  rw [keyText_inj pd_len (q.trans e1)]
  cases b <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, Client.BAction.validate.injEq] at r1
  cases ev <;> cases r2
  exact r1.1 ▸ T.valid _ _ _ m'

theorem load_valid {c r o n} (I : GI l true k s w) (h : Runs.Reach c r) (T : Tie l true s w o n r) {key x}
    (a : r.act = .Load key x) : bytesV key.val ∈ w.checked := by
  obtain ⟨o', R⟩ := reach_rel h
  have y := R.act
  rw [a] at y
  cases p : o'.act <;> rw [p] at y <;> cases y
  obtain ⟨-, e, tag, _, e1, -, m⟩ := (Client.sealOk (L := L) (N := _) (A := _) (W := _) _ o' R.reach).2 _ _ p
  obtain ⟨⟨b, ev⟩, m, r1, r2⟩ := from_model R.cur m
  cases b <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, Client.BAction.check.injEq] at r1
  cases ev <;> cases r2
  exact (show bytesV key.val = e.key from e1) ▸ I.sealed e (r1.1 ▸ T.check rfl _ _ m)

theorem obj_reach {c u} (h : Shared.Reach c u) (i) : Runs.Reach (c i) (u.obj i) := by
  induction h generalizing i with
  | init _ a b => exact .init (a i) b
  | @begin w j _ _ _ _ _ _ e ih | @got w j _ _ _ _ _ _ e ih =>
    by_cases q : i = j
    · subst q; simpa [Shared.World.play] using (ih i).move _ e
    · simpa [Shared.World.play, q] using ih i

theorem Tie.mono {o n r s' w'} (T : Tie l ideal s w o n r) (a : s.sealed ⊆ s'.sealed) (b : w.checked ⊆ w'.checked) :
    Tie l ideal s' w' o n r :=
  ⟨T.mem, T.pos, T.todo, fun i t u m => a (T.check i t u m), fun _ _ _ m => b (T.valid _ _ _ m)⟩

/-- One move of object `n`. -/
theorem GI.move (h : GI l ideal k s w) {n : ℕ} {o : Obj} {x : Seen} {s' : Keeper} {w' : World} {o' : Obj} {x' : Seen} (e : w.objs[n]? = some o) (e' : s.objs[n]? = some x)
    (h1 : w'.objs = w.objs.set n o') (h2 : s'.objs = s.objs.set n x') (h3 : o'.cfg = o.cfg ∧ o'.wallet = o.wallet)
    (h4 : x'.user = x.user) (h5 : s.sealed ⊆ s'.sealed) (h6 : w.checked ⊆ w'.checked)
    (h7 : ∀ e, Client.keyText L e ∈ s'.sealed → e.key ∈ w'.checked) (h8 : ideal → w'.gated = false)
    (h9 : ∀ j ≠ o.wallet / 3, s'.count j = s.count j ∧ s'.clock j = s.clock j ∧ ∀ i, i / 3 = j → w'.wallets i = w.wallets i)
    (go : ∀ c u, Fits l c w → Users l ideal k s w c u → ∃ mv r t, let v := (u (o.wallet / 3)).play n mv r t
      Shared.Reach c v ∧ (t.failures = s'.count (o.wallet / 3) ∧ ∀ i, i / 3 = o.wallet / 3 → t.wallet i = w'.wallets i) ∧
      (v.begun.Pairwise (fun later earlier => earlier ≤ later + l.skew) ∧ ∀ y ∈ v.begun, y ≤ s'.clock (o.wallet / 3) ∧ Within l y) ∧
      Tie l ideal s' w' o' x' r ∧ w'.rejected + ((u (o.wallet / 3)).failed c).length ≤ w.rejected + (v.failed c).length) :
    GI l ideal k s' w' := by
  have hn : n < w.objs.length := (List.getElem?_eq_some_iff.1 e).1
  have g1 : ∀ i y, w'.objs[i]? = some y → (i = n ∧ y = o') ∨ (i ≠ n ∧ w.objs[i]? = some y) := fun i y q => by
    rw [h1, List.getElem?_set] at q
    split at q
    · exact .inl ⟨Eq.symm ‹_›, (Option.some.inj q).symm⟩
    · exact .inr ⟨fun z => ‹¬ _› z.symm, q⟩
  have g2 : s'.objs[n]? = some x' := by rw [h2, List.getElem?_set_self (h.len ▸ hn)]
  have g3 : ∀ i ≠ n, s'.objs[i]? = s.objs[i]? := fun i q => by rw [h2, List.getElem?_set_ne q.symm]
  refine ⟨by rw [h1, h2, List.length_set, List.length_set, h.len], fun i y q => ?_, h7, h8, fun c f => ?_⟩
  · rcases g1 i y q with ⟨rfl, rfl⟩ | ⟨ne, q⟩
    · obtain ⟨a, b, c, d, z⟩ := h.obj i o e
      rw [h3.1, h3.2, g2]
      exact ⟨a, b, c, d, by rintro _ ⟨⟩; exact h4.trans (z x e')⟩
    · rw [g3 i ne]; exact h.obj i y q
  · have f0 : Fits l c w := ⟨f.1, fun i y q => by
      by_cases ne : i = n
      · subst ne
        rw [f.2 i o' (by rw [h1, List.getElem?_set_self hn]), h3.1, Option.some.inj (q.symm.trans e)]
      · exact f.2 i y (by rw [h1, List.getElem?_set_ne (Ne.symm ne), q])⟩
    obtain ⟨u, U⟩ := h.users c f0
    obtain ⟨mv, r, t, a1, a2, a3, a4, a5⟩ := go c u f0 U
    refine ⟨Function.update u (o.wallet / 3) ((u (o.wallet / 3)).play n mv r t), fun j => ?_, fun j => ?_, fun j => ?_,
      fun j i q => ?_, fun i y z q q' => ?_, ?_⟩
    iterate 3
      by_cases ne : j = o.wallet / 3
      · subst ne; rwa [Function.update_self]
      · rw [Function.update_of_ne ne]
        first | exact U.reach j | exact ⟨(h9 j ne).1 ▸ (U.store j).1, fun i q => ((U.store j).2 i q).trans ((h9 j ne).2.2 i q).symm⟩ | (rw [(h9 j ne).2.1]; exact U.begun j)
    · rw [h1, List.length_set] at q
      by_cases ne : j = o.wallet / 3
      · subst ne
        simpa [Shared.World.play, show i ≠ n by omega] using U.fresh _ i q
      · rw [Function.update_of_ne ne]; exact U.fresh j i q
    · rcases g1 i y q with ⟨rfl, rfl⟩ | ⟨ne, q⟩
      · obtain rfl := Option.some.inj (q'.symm.trans g2)
        simpa [h3.2, Shared.World.play] using a4
      · have := (U.tie i y z q (g3 i ne ▸ q')).mono h5 h6
        by_cases nw : y.wallet / 3 = o.wallet / 3
        · simpa [nw, Shared.World.play, ne] using this
        · rwa [Function.update_of_ne nw]
    · have m := Finset.mem_range.2 (h.obj n o e).2.2.2.1
      have b := U.rejected
      rw [← Finset.add_sum_erase _ _ m] at b ⊢
      rw [Function.update_self, Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      omega

theorem enter_eq (w : World) (n o) {r x} (e : val r = some x) : (w.enter n o r).1 = some (redact x.1.2) ∧
    (w.enter n o r).2 = { w with
      objs := w.objs.set n { o with mem := x.2, pos := x.1.1, todo := if ends x.1.2 then none else some x.1.2
                                    opened := if ends x.1.2 then [] else o.opened }
      headers := (w.enter n o r).2.headers } := by
  obtain ⟨⟨p, a⟩, m⟩ := x
  simp only [World.enter, e, true_and]
  cases a <;> rfl

theorem todo_some {a b : Action} (h : (if ends a then none else some a) = some b) : b = a := by
  split at h <;> cases h; rfl

theorem GI.begin (h : GI l ideal k s w) {n : ℕ} {o : Obj} {op field origin} {now : U64} (e : w.objs[n]? = some o) (t : Within l now.val) :
    let r := w.enter n { o with opened := [] } (start o.cfg o.mem op field origin now)
    r.1.isSome ∧ GI l ideal k { s with objs := s.objs.modify n fun o => ⟨o.user, now.val, r.1, false⟩ } r.2 := by
  have hn : n < s.objs.length := h.len ▸ (List.getElem?_eq_some_iff.1 e).1
  have e' := List.getElem?_eq_getElem hn
  have ok : Client.ConfigOk (cfgV o.cfg) := (rel_init (h.obj n o e).1 memory_eq).ok
  obtain ⟨x, ex, -⟩ := val_ok (start_spec o.cfg ok o.mem op field origin now)
  obtain ⟨q1, q2⟩ := enter_eq w n { o with opened := [] } ex
  dsimp only
  rw [q1, q2]
  refine ⟨rfl, h.move e e' rfl (x' := ⟨_, now.val, _, false⟩) (by rw [List.modify_eq_set_getElem? , e']; rfl) ⟨rfl, rfl⟩ rfl (fun _ => id)
    (fun _ => id) h.sealed h.gated (fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩) fun c u f U => ?_⟩
  have T := U.tie n o _ e e'
  refine ⟨.begin op field origin now, _, _, (U.reach _).begin (by
    rw [f.2 n o e, Runs.Run.move, ← T.mem, ex]; rfl), U.store _, U.begun _, ⟨rfl, rfl, fun a ha => ?_, fun _ _ _ m => (List.not_mem_nil m).elim,
      fun _ _ _ m => (List.not_mem_nil m).elim⟩, le_rfl⟩
  obtain rfl := todo_some ha
  exact ⟨rfl, rfl, rfl, rfl, t⟩

theorem GI.got (h : GI l ideal k s w) {n : ℕ} {o : Obj} {x : Seen} {a ev s' ev'} {w' : World} {o' : Obj} (e : w.objs[n]? = some o) (e' : s.objs[n]? = some x)
    (ha : o.todo = some a) (K : Kept l ideal s x a ev s') (D : Done w o ev a ev' w' o') :
    let r := w'.enter n o' (step o'.cfg o'.mem o'.pos ev')
    r.1.isSome ∧ GI l ideal k { s' with objs := s'.objs.set n ⟨x.user, x.time, r.1, x.drawn || Runs.isRandom a⟩ } r.2 := by
  obtain ⟨c0, f0⟩ := h.fits e
  obtain ⟨u0, U0⟩ := h.users c0 f0
  have T0 := U0.tie n o x e e'
  have R0 := obj_reach (U0.reach (o.wallet / 3)) n
  obtain ⟨d1, d2, d3, d4⟩ := D.same
  obtain ⟨-, -, -, -, us⟩ := h.obj n o e
  have us := us x e'
  obtain ⟨y, ey⟩ : ∃ y, val (step o'.cfg o'.mem o'.pos ev') = some y := by
    have := noPanic _ _ (.got ev') R0
    rw [Runs.Run.move, Option.isSome_map, f0.2 n o e, ← T0.mem, ← T0.pos, ← d1, ← d2, ← d3] at this
    exact Option.isSome_iff_exists.1 this
  obtain ⟨q1, q2⟩ := enter_eq w' n o' ey
  have sub : s.sealed ⊆ s'.sealed := by
    rcases K.sealed with q | ⟨_, -, q⟩ <;> rw [q]
    exact List.subset_cons_self ..
  dsimp only
  rw [q1, q2]
  refine ⟨rfl, h.move e e' (congrArg (List.set · n _) D.objs) (congrArg (List.set · n _) K.objs) ⟨d1, d4⟩ rfl sub D.checked (fun z hz => D.checked ?_) (fun i => ?_)
    (fun j hj => ⟨(K.other j (us ▸ hj)).1, (K.other j (us ▸ hj)).2, fun i q => D.other i fun z => hj (z ▸ q.symm)⟩) fun c u f U => ?_⟩
  · rcases K.sealed with q | ⟨t, rfl, q⟩ <;> simp only [q] at hz
    · exact h.sealed z hz
    · rcases List.mem_cons.1 hz with q | q
      · exact seal_valid R0 T0 (T0.todo _ ha).1.symm z q
      · exact h.sealed z q
  · subst i
    rcases D.gated with q | ⟨_, _, rfl, q⟩
    · exact q.trans (h.gated rfl)
    · exact absurd (load_valid h R0 T0 (T0.todo _ ha).1.symm) q
  have T := U.tie n o x e e'
  obtain ⟨t1, -, t3, t4, t5⟩ := T.todo _ ha
  obtain ⟨s1, s2⟩ := U.store (o.wallet / 3)
  obtain ⟨t, A, A1, A2⟩ : ∃ t, Shared.Answers o.wallet (u (o.wallet / 3)).store a ev' t ∧ t.failures = s'.count (o.wallet / 3) ∧
      ∀ i, i / 3 = o.wallet / 3 → t.wallet i = w'.wallets i := by
    rcases D.wallet with ⟨a2, W⟩ | ⟨n2, W, p⟩ <;> rcases K.count with ⟨a3, C⟩ | ⟨n3, C⟩
    · rcases a2 with rfl | ⟨_, _, rfl⟩ <;> simp [On] at a3
    · obtain ⟨t, A, A1, A2, A3⟩ := W _ _ (s2 _ rfl)
      refine ⟨t, A, by rw [A1, C, s1], fun i q => ?_⟩
      by_cases z : i = o.wallet
      · rw [z, A2]
      · rw [A3 i z, s2 i q, D.other i z]
    · obtain ⟨t, A, A1, A2⟩ := C o.wallet (u (o.wallet / 3)).store (by rw [us]; exact s1)
      rw [p (by rcases a3 with rfl | ⟨_, _, rfl⟩ <;> rfl)]
      exact ⟨t, A, us ▸ A2, by rw [A1, W]; exact s2⟩
    · refine ⟨_, .other _ ?_ ?_, by rw [C, s1], by rw [W]; exact s2⟩
      · rintro r rfl (rfl | rfl); exacts [n2 (.inl rfl), n3 (.inl rfl)]
      · rintro r _ _ rfl (rfl | rfl); exacts [n2 (.inr ⟨_, _, rfl⟩), n3 (.inr ⟨_, _, rfl⟩)]
  have mv : ((u (o.wallet / 3)).obj n).move (c n) (.got ev') =
      some { (u (o.wallet / 3)).obj n with
        mem := y.2, pos := y.1.1, act := y.1.2, cur := (((u (o.wallet / 3)).obj n).act, ev') :: ((u (o.wallet / 3)).obj n).cur
        hist := (((u (o.wallet / 3)).obj n).act, some ev') :: ((u (o.wallet / 3)).obj n).hist } := by
    rw [f.2 n o e, Runs.Run.move, ← T.mem, ← T.pos, ← d1, ← d2, ← d3, ey]; rfl
  obtain ⟨c1, c2⟩ := move_got mv
  refine ⟨.got ev', _, t, (U.reach _).got (t1 ▸ A) mv, ⟨A1, A2⟩, ?_, ⟨rfl, rfl, fun b hb => ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨b1, b2⟩ := U.begun (o.wallet / 3)
    have ck := K.clock
    rw [begun_got _ _ _ _ c1, c2, ← t1, ← t3, ← t4]
    rw [us] at ck
    dsimp only
    split <;> rename_i z
    · rw [if_pos z] at ck
      refine ⟨List.pairwise_cons.2 ⟨fun v hv => ((b2 v hv).1).trans ck.1, b1⟩, fun v hv => ?_⟩
      rw [ck.2]
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨le_max_right .., t5⟩
      · exact ⟨(b2 v hv).1.trans (le_max_left ..), (b2 v hv).2⟩
    · rw [if_neg z] at ck
      rw [ck]; exact ⟨b1, b2⟩
  · obtain rfl := todo_some hb
    exact ⟨rfl, rfl, t3, by simp only [List.any_cons, ← t1, ← t4, Bool.or_comm], t5⟩
  · intro i p q m
    rcases List.mem_cons.1 m with z | m
    · obtain ⟨z1, z2⟩ := Prod.mk.inj z
      rw [← t1] at z1
      subst z1
      rcases D.wallet with ⟨a2, -⟩ | ⟨-, -, p⟩
      · simp [On] at a2
      · exact sub (K.check i _ _ rfl ((p rfl).symm.trans z2.symm))
    · exact sub (T.check i _ _ m)
  · intro key pk v m
    rcases List.mem_cons.1 m with z | m
    · obtain ⟨z1, z2⟩ := Prod.mk.inj z
      exact D.valid _ _ _ (t1.trans z1.symm) z2.symm
    · exact D.checked (T.valid _ _ _ m)
  · rw [failed_got' _ _ _ _ _ c1, List.length_append, ← t1]
    rcases D.rejected with q | ⟨q, z⟩
    · dsimp only; omega
    · rw [if_pos (z _)]; simp only [List.length_singleton]; omega

theorem GI.new (h : GI l ideal k s w) {cfg j} (a : accept.config_ok cfg = .ok true) (b : kindV cfg.kind = k)
    (d : j / 3 < l.stores ∧ cfg.failures.val ≤ l.failures) :
    GI l ideal k { s with objs := s.objs ++ [⟨j / 3, 0, none, false⟩] }
      { w with objs := w.objs ++ [⟨cfg, mem0, mem0, .Idle, none, j, none, []⟩] } := by
  have g : ∀ {α : Type} (l : List α) (x y) (i : ℕ), (l ++ [x])[i]? = some y → l[i]? = some y ∨ i = l.length ∧ y = x := by
    intro α l x y i q
    rcases Nat.lt_or_ge i l.length with z | z
    · exact .inl (List.getElem?_append_left z ▸ q)
    · rw [List.getElem?_append_right z, List.getElem?_singleton] at q
      split at q <;> cases q
      exact .inr ⟨by omega, rfl⟩
  have lt : ∀ {α : Type} {l : List α} {i : ℕ} {y}, l[i]? = some y → i < l.length := fun q => (List.getElem?_eq_some_iff.1 q).1
  have len := h.len
  refine ⟨by simp [len], fun n o q => ?_, h.sealed, h.gated, fun c f => ?_⟩
  · rcases g _ _ _ _ q with q | ⟨rfl, rfl⟩
    · obtain ⟨a, b, c, d, z⟩ := h.obj n o q
      refine ⟨a, b, c, d, fun x p => z x ((g _ _ _ _ p).resolve_right fun y => ?_)⟩
      have := lt q; omega
    · refine ⟨a, b, d.2, d.1, fun x p => ?_⟩
      rcases g _ _ _ _ p with p | ⟨-, rfl⟩
      · have := lt p; omega
      · rfl
  · obtain ⟨u, U⟩ := h.users c ⟨f.1, fun n o q => f.2 n o (by rw [← q]; exact List.getElem?_append_left (lt q))⟩
    refine ⟨u, U.reach, U.store, U.begun, fun j n q => U.fresh j n (by simp at q; omega), fun n o x q p => ?_, U.rejected⟩
    rcases g _ _ _ _ q with q | ⟨rfl, rfl⟩
    · exact (U.tie n o x q ((g _ _ _ _ p).resolve_right fun y => by have := lt q; omega)).mono (fun _ => id) fun _ => id
    · rw [U.fresh _ _ le_rfl]; exact ⟨rfl, rfl, nofun, nofun, nofun⟩

theorem GI.headers (h : GI l ideal k s w) (x) : GI l ideal k s { w with headers := x } :=
  ⟨h.len, h.obj, h.sealed, h.gated, fun c f => (h.users c f).imp fun _ U =>
    ⟨U.reach, U.store, U.begun, U.fresh, fun n o x a b => (U.tie n o x a b).mono (fun _ => id) fun _ => id, U.rejected⟩⟩

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

theorem call_bis {lim : ℕ∞} (hδ : l.skew ≤ 3600) (hl : (l.stores * l.failures * l.windows : ℕ) ≤ lim) (b q)
    (h : GI l ideal k s w) (t : S.Clients) (ht : t.rejected ≤ w.rejected) :
    Bis (fun x y => x = y ∧ GI l ideal k x.1.1.2 x.1.2 ∧ x.2.rejected ≤ x.1.2.rejected)
      (serve (S.clients lim) (wrap (tokenClients (M := M) k lim b) (keeper l ideal q s) w) t)
      (serve (S.clients ⊤) (wrap (tokenClients k ⊤ b) (keeper l ideal q s) w) t) := by
  cases q with
  | new cfg j =>
    simp only [keeper]
    split
    · simp only [wrap_map, wrap_call, tokenClients]
      refine .pure ⟨rfl, ?_⟩
      obtain ⟨r, e, -⟩ := WP.spec_imp_exists (config_ok_spec cfg)
      rw [e, show val memory = some mem0 from rfl]
      cases r
      · exact ⟨h, ht⟩
      · change GI l ideal k (if (if kindV cfg.kind = k then _ else _ : _ × _).1 = true then _ else _)
          (if kindV cfg.kind = k then _ else _ : _ × _).2 ∧ _ ≤ World.rejected (if kindV cfg.kind = k then _ else _ : _ × _).2
        split
        · exact ⟨h.new e ‹_› ‹_›, ht⟩
        · exact ⟨h, ht⟩
    · exact .pure ⟨rfl, h, ht⟩
  | start n op field origin now =>
    simp only [keeper]
    split
    · simp only [wrap_map, wrap_call, tokenClients]
      refine .pure ⟨rfl, ?_⟩
      dsimp only
      split
      · rename_i o e
        obtain ⟨a, z⟩ := h.begin (op := op) (field := field) (origin := origin) e ‹_›
        rw [if_pos a]
        refine ⟨z, ht.trans_eq ?_⟩
        unfold World.enter; split <;> rfl
      · exact ⟨h, ht⟩
    · exact .pure ⟨rfl, h, ht⟩
  | step n ev fault =>
    simp only [keeper]
    split
    · rename_i j tm a d e'
      split
      · rename_i ev' s' an
        simp only [wrap_map, wrap_call, tokenClients]
        cases e : w.objs[n]? with
        | none => exact .pure ⟨rfl, h, ht⟩
        | some o =>
          dsimp only
          cases ha : o.todo with
          | none => exact .pure ⟨rfl, h, ht⟩
          | some a' =>
            obtain ⟨c, f⟩ := h.fits e
            obtain ⟨u, U⟩ := h.users c f
            obtain rfl : a = redact a' := Option.some.inj ((U.tie n o _ e e').todo _ ha).2.1
            simp only [serve_map, Functor.map_map]
            refine (perform_done S w o ev' fault a' t ht ?_).map ?_
            · rintro r rfl
              exact (Nat.cast_lt.2 (h.room hδ e e' ha)).trans_le hl
            · rintro ⟨⟨_, ev'', w', o'⟩, t'⟩ _ ⟨rfl, D, z⟩
              obtain ⟨p, q⟩ := h.got e e' ha (answer_kept an) D
              refine ⟨rfl, ?_, z.trans_eq ?_⟩
              · dsimp only at p q ⊢
                rw [if_pos p]
                cases a'
                case Swap r _ _ => by_cases z : r = 2#u8 <;> simp only [redact, z, if_true, if_false] at q ⊢ <;> exact q
                all_goals exact q
              · dsimp only; unfold World.enter; split <;> rfl
      · exact .pure ⟨rfl, h, ht⟩
    · exact .pure ⟨rfl, h, ht⟩
  | reveal j => exact .pure ⟨rfl, h.headers _, ht⟩
  | pair j j' =>
    simp only [keeper, wrap_map, wrap_call, tokenClients]
    refine .pure ⟨rfl, ?_⟩
    dsimp only
    split
    · split
      · exact ⟨h.headers _, ht⟩
      · exact ⟨h, ht⟩
    · exact ⟨h, ht⟩

theorem game_bis {α} {lim : ℕ∞} (hδ : l.skew ≤ 3600) (hl : (l.stores * l.failures * l.windows : ℕ) ≤ lim) (b)
    (A : M.Adv UQ (UQ.Ans Leak) α) (h : GI l ideal k s w) (t : S.Clients) (ht : t.rejected ≤ w.rejected) :
    Bis (fun x y => x = y ∧ GI l ideal k x.1.1.2 x.1.2)
      (serve (S.clients lim) (wrap (tokenClients k lim b) (wrap (keeper l ideal) A s) w) t)
      (serve (S.clients ⊤) (wrap (tokenClients k ⊤ b) (wrap (keeper l ideal) A s) w) t) := by
  induction A generalizing s w t with
  | pure a => exact .pure ⟨rfl, h⟩
  | query q f ih =>
    rcases q with q | q
    · exact .query q fun r => ih r h t ht
    · rw [show Comp.query (.inr q) f = call (RG := UQ.Ans Leak) q >>= f from rfl]
      simp only [wrap_bind, wrap_call, serve_bind]
      refine (call_bis S hδ hl b q h t ht).bind ?_
      rintro x _ ⟨rfl, a, b⟩
      exact ih _ a _ b
  | sample p f ih => exact .sample p fun r => ih r h t ht

theorem kept_bis {α} {lim : ℕ∞} (hδ : l.skew ≤ 3600) (hl : (l.stores * l.failures * l.windows : ℕ) ≤ lim) (b)
    (A : M.Adv UQ (UQ.Ans Leak) α) : Bis (fun x y => x = y ∧ (ideal → x.2.gated = false))
      (game S k lim b (kept l ideal A)) (game S k ⊤ b (kept l ideal A)) := by
  simp only [game, kept, wrap_map, serve_map, Functor.map_map]
  exact (game_bis S hδ hl b A inv_init {} le_rfl).map fun _ _ e => e.1 ▸ ⟨rfl, e.2.gated⟩

theorem bis_mono {Q : Type} {R : Q → Type} {α β} {Φ Ψ : α → β → Prop} {c : Comp Q R α} {c'} (h : Bis Φ c c')
    (f : ∀ a b, Φ a b → Ψ a b) : Bis Ψ c c' := by
  induction h with
  | pure h => exact .pure (f _ _ h)
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem noLimit : NoLimit S M := fun _ _ _ _ b A hδ hl => (bis_mono (kept_bis S hδ hl b A) fun _ _ e => e.1).eq

end Sylvanite.Impl.Tok.Gt
