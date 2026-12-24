import Graupel.Keygen.Links.Proof.Sim.Steps
import Graupel.Keygen.Whole.Proof.Deals
/-! # After the echo of round 28, a party gathers the points that the ideal run gives it -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}

namespace Deal
theorem through_node {i x : Party} (c : Point) (s : Party → Point) (h : x ∈ follows T N i) : through T N i c s x = s x :=
  Reshare.basis_node (i := some x) (fun a _ b _ => Dealing.nodes_apart a b) (by simpa using h) (·.elim c s)
theorem through_congr {i : Party} (c : Point) {s s' : Party → Point} (h : ∀ j ∈ follows T N i, s j = s' j) :
    through T N i c s = through T N i c s' := by
  funext x
  refine sum_congr rfl ?_
  rintro (_ | j) m
  · rfl
  · rw [Option.elim_some, Option.elim_some, h j (by simpa using m)]
theorem each_still {Q α σ : Type} {R : Q → Type} {h : Hosting R σ} {s : σ} {n : ℕ} {f : Fin n → Prog Q R α} {y : Fin n → α}
    (e : ∀ j, lawWith h (f j) s = .pure (y j, s)) : lawWith h (each n f) s = .pure (y, s) := by
  induction n with
  | zero => exact congrArg (fun z => PMF.pure (z, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih (y := fun j => y j.succ) fun j => e j.succ, PMF.pure_bind]
    exact congrArg (fun z => PMF.pure (z, s)) (Fin.cons_self_tail y)
theorem sum_dealers {M : Type} [AddCommMonoid M] {i : Party} (room : T ≤ N) (hi : i ∉ C) (d e : Party → M) :
    (if i.val < T then d i else 0) + ∑ j, (if j.val < T ∧ j ≠ i then (if j ∈ C then 0 else d j) + e j else 0) =
      ∑ k ∈ honest N C with k.val < T, d k + ∑ j with j.val < T ∧ j ≠ i, e j := by
  have : (if i.val < T then d i else 0) = ∑ j, if j = i then (if j.val < T then d j else 0) else 0 := by simp
  rw [this, honest, filter_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : j = i
  · subst a; by_cases b : j.val < T <;> simp [b, hi, show j.val < T → j.val < N by omega]
  · by_cases b : j.val < T <;> by_cases c : j ∈ C <;> simp [a, b, c, show j.val < T → j.val < N by omega]
theorem sub_swap {M : Type} [AddCommGroup M] (a b c : M) : a - (b - c) = c + (a - b) := by abel
theorem stream_old {m : Mid Λ} {i j x o y} (h : j ∉ C) (e : m.read (.inl (m.t.at i j x)) = some y) :
    m.stream C v i j x o = .pure (y, m) := by
  rw [Mid.stream, if_neg h]; exact Mid.draw_old (c := ⟨.inl _, o⟩) e
theorem lower_get (i j h o) (m : Mid Λ) : lawWith (α := Point) (lower N C v) (prim (.point i j false h)) (o, m) =
    (m.stream C v i j (j, i, .point h.1 h) none).map fun r => (r.1.2.1, o, r.2) :=
  (lower_prim _ _ _).trans (PMF.map_comp ..)
theorem lower_decrypt (i j h x o) (m : Mid Λ) : lawWith (α := Point) (lower N C v) (prim (.decrypt i j h x)) (o, m) =
    (m.stream C v i j (j, i, .encrypt h.1 h) none).map fun r => (x - r.1.2.1, o, r.2) :=
  (lower_prim _ _ _).trans (PMF.map_comp ..)
end Deal
open Deal

theorem gathers : Gathers := by
  intro Λ T N C v W i J room c hi r heard
  have n := c.now i
  obtain ⟨g, e₂₄⟩ := Option.isSome_iff_exists.1 (c.logged (j := i) (ι := 24) (by omega) (by omega) (by omega))
  obtain ⟨g', e₂₅⟩ := Option.isSome_iff_exists.1 (c.logged (j := i) (ι := 25) (by omega) (by omega) (by omega))
  have dealt := ((c.sent _ _ _ e₂₄).deal rfl).1
  have hc := (mem_honest.1 hi).2
  let e (j : Party) : Point := if i ∈ follows T N j then (if j ∈ C then (W.m.t.known i j (j, i, .point g.1 g)).2.1 else 0)
    else (W.a i).sealed j - if j ∈ C then (W.m.t.known i j (j, i, .encrypt g.1 g)).2.1 else W.m.t.sealed j i
  have total : (W.a i).points + ∑ j, (if j.val < T ∧ j ≠ i then (if j ∈ C then 0 else W.s.dealing T N C j i) + e j else 0) =
      W.s.points T N C i := by
    rw [n.points (by omega) (by omega), if_neg (by omega), if_pos (by omega), Run.points, (c.sent _ _ _ e₂₅).extra rfl, dealt]
    have := sum_dealers room hc (W.s.dealing T N C · i) e
    rw [Tables.added]; convert this using 2
  rw [Seat.gather, lawWith_map, among, n.me, dealt, each_still (y := fun j =>
    if j.val < T ∧ j ≠ i then (if j ∈ C then 0 else W.s.dealing T N C j i) + e j else 0) fun j => ?_, PMF.pure_map, total]
  by_cases p : j.val < T ∧ j ≠ i
  swap
  · rw [if_neg p, if_neg p]; rfl
  rw [if_pos p, if_pos p]
  by_cases hj : j ∈ C
  · simp only [e, if_pos hj, zero_add]
    split_ifs
    · rw [lower_get, Mid.stream, if_pos hj, PMF.pure_map]
    · rw [lower_decrypt, Mid.stream, if_pos hj, PMF.pure_map]
  have mj : j ∈ honest N C := mem_honest.2 ⟨by omega, hj⟩
  obtain ⟨x, y⟩ := heard.digits J rfl j mj
  obtain ⟨g₀, a, b⟩ := c.common (κ := 24) x (heard.digits J rfl i hi).1 (by omega) (by omega)
  obtain rfl : g₀ = g := Option.some.inj (b.symm.trans e₂₄)
  have read := ((c.sent _ _ _ a).deal rfl).2.2 p.1 i (mem_erase.2 ⟨p.2.symm, hi⟩)
  have at' : W.m.t.at j i = W.m.t.at i j := by funext z; rw [Tables.at, Tables.at, y p.2, min_comm, max_comm]
  rw [at'] at read
  simp only [e, if_neg hj]
  split_ifs at read ⊢ with f
  · rw [lower_get, stream_old hj read, PMF.pure_map, add_zero, Run.dealing, through_node _ _ f, if_neg hc, c.first.2.1]
  · rw [lower_decrypt, stream_old hj read, PMF.pure_map, c.first.2.2.2]
    refine congrArg (fun z => PMF.pure (z, W.o, W.m)) ?_
    exact sub_swap _ (v (.sealed j i)).2.1 _
end Graupel.Keygen.Links
