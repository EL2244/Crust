import Graupel.Reshare.Last.Proof.Inv
import Graupel.Reshare.Last.Proof.Logs
import Graupel.Reshare.Last.Proof.Upper
open Common.Hop
/-! # The test of the last tags: with hidden keys, the shadow gives each verdict -/
noncomputable section
namespace Graupel.Reshare.Out.Late
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Last
open Common (Tab avg avg_pure laws right)
open Common.Hop (val raise)
open Common (Nothing Layer Game via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono avg_serve)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} (F : Prims E L kem.CT) (C : Finset (Seat L))
  (G : (z : Oracles ⊕ Spot L kem.CT) → Cells L kem.CT z) (s : Seat L)
attribute [local irreducible] rings

/-! ## Tags and tests, computed -/
abbrev run (p : Steps E L kem.CT α) (u : Trace E L × Lasting L kem) := fixed G (p.serve (served F cell (keeping F C 1) s) u)
def value (key : Hidden L kem.CT) (x : TagIn) : Key := key.elim (fun y => F.prf y (.tag x)) fun n => G (.inr (.inl n, .tag x))
def passes (v : Vault L kem.CT) (key : Hidden L kem.CT) (x : TagIn) (t : Key) : Bool :=
  if ∃ n ∈ key.getRight?, (n, x) ∉ v.sent then false else decide (value F G key x = t)
theorem passes_iff {v key x t} : some (passes F G v key x t) ≠ some false ↔ (∀ n ∈ key.getRight?, (n, x) ∈ v.sent) ∧ value F G key x = t := by
  unfold passes
  split_ifs with h
  · exact iff_of_false (fun u => u rfl) fun u => let ⟨n, m, no⟩ := h; no (u.1 n m)
  · simp only [ne_eq, Option.some.injEq, decide_eq_false_iff_not, not_not]
    exact (and_iff_right fun n m => not_not.1 fun no => h ⟨n, m, no⟩).symm
theorem run_bind {β : Type} (p : Steps E L kem.CT α) (f : α → Steps E L kem.CT β) (u) :
    run F C G s (p >>= f) u = (run F C G s p u).bind fun y => run F C G s (f y.1) y.2 := by
  rw [run, Proof.Text.serve_then, fixed_bind]
theorem eval_tag (k) (key : Hidden L kem.CT) (x : TagIn) : fixed G (key.elim (fun y => pure (F.prf y (.tag x)))
    fun n => (means (kem := kem) k (hidden 1 spot)).use n none (.tag x)) = .pure (value F G key x) := by
  cases key
  · rfl
  · rename_i n
    have e : hidden 1 spot n none (.tag x) = spot (.inl n, PrfIn.tag (CT := kem.CT) x) :=
      (if_neg fun h : 2 ≤ 1 ∧ _ => absurd h.1 (by decide)).trans
        (by rw [if_neg fun h : 1 = 3 ∧ _ => absurd h.1 (by decide)])
    exact congrArg (fixed G) e
theorem run_tag (ref x l k v) : run F C G s (some <$> keys (.tag ref x)) (l, k, v) = .pure (some (value F G ((v.ring s).key ref) x), l, k,
    { v with sent := (((v.ring s).key ref).getRight?.map (·, x)).toList ++ v.sent }) := by
  refine (fixed_bind G (served F cell (keeping F C 1) s (.key (.tag ref x)) (l, k, v)) _).trans ?_
  simp only [served, keeping, vault, fixed_map]
  erw [eval_tag, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  rfl
theorem run_test (ref x t u) : run F C G s (some <$> keys (.test ref x t)) u =
    .pure (some (passes F G u.2.2 ((u.2.2.ring s).key ref) x t), u) := by
  refine (fixed_bind G (served F cell (keeping F C 1) s (.key (.test ref x t)) u) _).trans ?_
  simp only [served, keeping, vault, fixed_map, passes, le_refl, decide_true, true_and]
  split_ifs
  · erw [fixed_pure, PMF.pure_map, PMF.pure_map, PMF.pure_bind]; rfl
  · erw [fixed_map, eval_tag, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind]; rfl
theorem run_tests {n : ℕ} (p : Fin n → Prop) (ref : Fin n → Ref) (x : Fin n → TagIn) (t : Fin n → Key) (u) : run F C G s (whenever p fun j => keys (.test (ref j) (x j) (t j))) u =
    .pure (fun j => if p j then some (passes F G u.2.2 ((u.2.2.ring s).key (ref j)) (x j) (t j)) else none, u) := by
  unfold whenever
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim ..) rfl)
  | succ n ih =>
    have one : run F C G s (if p 0 then some <$> keys (.test (ref 0) (x 0) (t 0)) else pure none) u =
        .pure (if p 0 then some (passes F G u.2.2 ((u.2.2.ring s).key (ref 0)) (x 0) (t 0)) else none, u) := by
      split_ifs; exacts [run_test .., rfl]
    rw [each, run_bind, one, PMF.pure_bind, run_bind, ih (fun j => p j.succ), PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) rfl)
omit F in
theorem run_tags {n : ℕ} (p : Fin n → Prop) (ref : Fin n → Ref) (x : Fin n → TagIn) (l : Trace E L) (k v) : ∃ v' : Vault L kem.CT, v'.ring = v.ring ∧ v'.caps = v.caps ∧
    (∀ e, e ∈ v'.sent ↔ e ∈ v.sent ∨ ∃ j m, p j ∧ ((v.ring s).key (ref j)).getRight? = some m ∧ e = (m, x j)) ∧
    ∀ F : Prims E L kem.CT, run F C G s (whenever p fun j => keys (.tag (ref j) (x j))) (l, k, v) =
      .pure (fun j => if p j then some (value F G ((v.ring s).key (ref j)) (x j)) else none, l, k, v') := by
  unfold whenever
  induction n generalizing v with
  | zero => exact ⟨v, rfl, rfl, by simp, fun _ => congrArg PMF.pure (Prod.ext (Subsingleton.elim ..) rfl)⟩
  | succ n ih =>
    obtain ⟨v₁, a, b, c, one⟩ : ∃ v₁ : Vault L kem.CT, v₁.ring = v.ring ∧ v₁.caps = v.caps ∧
        (∀ e, e ∈ v₁.sent ↔ e ∈ v.sent ∨ ∃ m, p 0 ∧ ((v.ring s).key (ref 0)).getRight? = some m ∧ e = (m, x 0)) ∧
        ∀ F : Prims E L kem.CT, run F C G s (if p 0 then some <$> keys (.tag (ref 0) (x 0)) else pure none) (l, k, v) =
          .pure (if p 0 then some (value F G ((v.ring s).key (ref 0)) (x 0)) else none, l, k, v₁) := by
      by_cases h : p 0
      · refine ⟨_, ?_, ?_, fun e => ?_, fun F => by rw [if_pos h, if_pos h]; exact run_tag ..⟩ <;> try rfl
        cases ((v.ring s).key (ref 0)).getRight? <;> simp [h, or_comm]
      · exact ⟨v, rfl, rfl, by simp [h], fun F => by rw [if_neg h, if_neg h]; rfl⟩
    obtain ⟨v', a', b', c', all⟩ := ih (fun j => p j.succ) (fun j => ref j.succ) (fun j => x j.succ) v₁
    refine ⟨v', a'.trans a, b'.trans b, fun e => by rw [c', c, a, Fin.exists_fin_succ, or_assoc], fun F => ?_⟩
    rw [each, run_bind, one, PMF.pure_bind, run_bind, all, PMF.pure_bind, a]
    exact congrArg PMF.pure (Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) rfl)
/-- Code that forms and tests no tag on a handle runs alike under both functions. -/
theorem run_leaking {p : Steps E L kem.CT α} (q : Law.Calls late p 0) (u) : run (leaking F) C G s p u = run F C G s p u := by
  induction p generalizing u with
  | ret => rfl
  | draw d k ih =>
    refine PMF.ext fun y => tsum_congr fun b => ?_
    by_cases m : b ∈ d.support
    · exact congrArg (fun z : PMF _ => d b * z y) (ih b (q b m) u)
    · simp [not_not.1 (mt (PMF.mem_support_iff ..).2 m)]
  | ask x k ih =>
    have one : served (leaking F) cell (keeping (leaking F) C 1) s x u = served F cell (keeping F C 1) s x u := by
      have off := q.1
      rcases x with _ | _ | x <;> try rfl
      cases x <;> try rfl
      all_goals
        simp only [late, nonpos_iff_eq_zero, Bool.toNat_eq_zero, decide_eq_false_iff_not] at off
        simp only [served, keeping, vault, leaking, if_neg off]
    refine (fixed_bind G (served _ cell _ s x u) _).trans (Eq.trans ?_ (fixed_bind G (served F cell _ s x u) _).symm)
    rw [one]
    exact congrArg _ (funext fun y => ih y.1 ((Nat.zero_sub _) ▸ q.2 y.1) y.2)

/-! ## Round 7 -/
variable {F C G} {S : Shadow L kem.CT} {core : Seat L → Core E L} {began began' : Seat L → ℕ → Prop} {u : Dues L}
  {i : Seat L} {r : ℕ} {names : L.Place → Digest}
theorem Follows.store {v v₁ v' : Vault L kem.CT} (h : Follows C G S core began u v) (grow : ∀ j a, began j a → began' j a) (begun : began' i r)
    {o rid view share list l} (now : (core i).runs r = .listed o rid view share list) (still : Still v v₁) (ring : v'.ring = v₁.ring)
    (caps : v'.caps = v₁.caps) {c : Core E L} (runs : c.runs = update (core i).runs r .idle) :
    let handle := F.hash (.inr (.handle view l)); let P (k : Number) := o.q.New k ∧ k ≠ o.me
    let tags (F : Prims E L kem.CT) (k : Number) :=
      @ite _ (P k) (propDecidable _) (some (value F G ((v₁.ring i).key (o.ref r k)) (o.tagIn rid .stored handle k o.me))) none
    (∀ e, e ∈ v'.sent ↔ e ∈ v₁.sent ∨ ∃ j m, P j ∧ ((v₁.ring i).key (o.ref r j)).getRight? = some m ∧ e = (m, o.tagIn rid .stored handle j o.me)) →
    let z := S.after F C names i r (.inr (.inr (.lists l))) (.inr (.stored (tags (leaking F))))
    z.1 = .inr (.stored (tags F)) ∧ Follows C G z.2 (update core i c) began' (update u i (some ⟨r, o, rid, handle⟩)) v' := by
  intro handle P tags sent
  have fit := h.runs i r
  rw [now] at fit
  obtain ⟨a, ea, ⟨e1, e2, e3, named⟩, e4⟩ := fit
  have key {k} (p : P k) : (v₁.ring i).key (o.ref r k) = (v.ring i).made r k := by
    rw [Role.ref, if_pos ⟨p.2, .inl p.1⟩, Named.key, (still.2.1 i).2]
  have name {k} (p : P k) : a.names k = ((v.ring i).made r k).getRight? := (named k ⟨p.2, .inl p.1⟩).symm
  have tag (k sender) : a.tagIn handle k sender = o.tagIn rid .stored handle k sender := by rw [Shown.tagIn, e2, e3]; rfl
  have frame (j b) : (v'.ring j).sent b = (v.ring j).sent b ∧ (v'.ring j).made b = (v.ring j).made b :=
    ring ▸ ⟨congrFun (still.2.1 j).1 b, congrFun (still.2.1 j).2 b⟩
  have new (e) : e ∈ ((List.finRange 256).filterMap fun k => (a.names k).bind fun n => (tags (leaking F) k).map ((n, a.tagIn handle k a.me), ·)) ↔
      ∃ k n, P k ∧ ((v.ring i).made r k).getRight? = some n ∧ 
        e = ((n, o.tagIn rid .stored handle k o.me), G (.inr (.inl n, .tag (o.tagIn rid .stored handle k o.me)))) := by
    simp only [List.mem_filterMap, List.mem_finRange, true_and, tags, tag, e2]
    refine exists_congr fun k => ?_
    by_cases p : P k
    · rw [if_pos p, key p, name p]
      cases (v.ring i).made r k
      · simp
      · simp only [Sum.getRight?_inr, Option.bind_some, Option.map_some, Option.some.injEq, value, Sum.elim_inr, p, true_and, exists_eq_left']
        exact eq_comm
    · cases a.names k <;> simp [p]
  simp only [Shadow.after, Option.mem_def.1 ea, Option.elim, e4]
  refine ⟨congrArg (Sum.inr ∘ Reply.stored) (funext fun k => ?_), h.step grow (fun b e => by rw [runs, update_of_ne e])
    (fun j b _ => frame j b) (fun _ _ _ => rfl) (by rw [runs, update_self]; trivial) (caps ▸ still.1 ▸ h.caps) (fun n x e => ?_)
    (fun e m => ?_) (fun j e => ⟨update_of_ne e .., update_of_ne e ..⟩) ?_⟩
  · simp only [tags]
    by_cases p : P k
    swap; · rw [if_neg p, if_neg p]; rfl
    rw [if_pos p, if_pos p, key p, name p, e4]
    erw [tag]
    rw [e2]
    cases (v.ring i).made r k <;> simp [value, leaking, Role.tagIn]
  · rw [sent, still.2.2 n x e, h.tags n x e]
    simp only [List.mem_append, exists_or]
    refine or_comm.trans (or_congr_left ⟨fun ⟨k, m, p, b, z⟩ => ⟨_, (new _).2 ⟨k, m, p, key p ▸ b, by rw [z]⟩⟩, fun ⟨y, m⟩ => ?_⟩)
    obtain ⟨k, m, p, b, z⟩ := (new _).1 m
    exact ⟨k, m, p, (key p).symm ▸ b, congrArg Prod.fst z⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨k, n, -, -, z⟩ := (new _).1 m
      rw [z]
    · exact h.vals e m
  · simp only [update_self]
    refine ⟨e1, e2, e3, rfl, fun k a b => ?_, by rw [runs, update_self], begun⟩
    have p : P k := ⟨a, b⟩
    simp only [tags, if_pos p]
    rw [(frame i r).2, key p, name p]
    cases (v.ring i).made r k <;> simp [value, leaking, Role.tagIn]
/-- The verdict of the test is that of the shadow. -/
theorem Follows.check {w : Trace E L × Lasting L kem} (h : Follows C G S core began u w.2.2) {d} (e : u i = some d) (t) :
    run F C G i (d.check t) w = .pure (S.holds F i t, w) := by
  have held := h.dues i
  rw [e] at held
  cases ey : S.kept i with
  | none => rw [ey] at held; exact held.elim
  | some y =>
    rw [ey] at held
    obtain ⟨e1, e2, e3, e4, keys, -⟩ := held
    refine (run_bind ..).trans ?_
    rw [run_tests, PMF.pure_bind]
    refine congrArg (fun b => PMF.pure (b, w)) (propext ?_)
    simp only [Shadow.holds, ey, Option.mem_def, Option.some.injEq, exists_eq_left', e1, e2]
    refine and_congr_right' (forall_congr' fun k => ?_)
    by_cases p : d.o.q.New k ∧ k ≠ d.o.me
    swap; · rw [if_neg p]; exact iff_of_true nofun fun a b => (p ⟨a, b⟩).elim
    have tag : y.1.tagIn y.2.1 k k = d.o.tagIn d.rid .stored d.handle k k := by rw [Shown.tagIn, e2, e3, e4]; rfl
    rw [if_pos p, Role.ref, if_pos ⟨p.2, .inl p.1⟩, Named.key, keys k p.1 p.2, tag, passes_iff]
    simp only [p, ne_eq, not_false_eq_true, forall_const]
    cases (w.2.2.ring i).made d.run k with
    | inl key => exact and_iff_right nofun
    | inr n =>
      have sent := h.tags n (d.o.tagIn d.rid .stored d.handle k k) rfl
      refine ⟨fun ⟨z, u⟩ => ?_, fun m => ⟨fun _ e => by cases e; exact sent.2 ⟨_, m⟩, (h.vals _ m).symm⟩⟩
      obtain ⟨b, m⟩ := sent.1 (z n rfl)
      have same : b = (t k).getD 0 := (h.vals _ m).trans u
      exact same ▸ m
end Graupel.Reshare.Out.Late
