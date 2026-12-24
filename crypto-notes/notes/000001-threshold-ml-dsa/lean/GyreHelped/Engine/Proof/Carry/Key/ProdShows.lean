import GyreHelped.Engine.Proof.Carry.Key.Defs
import GyreHelped.Engine.Proof.Hide.Takes
import GyreHelped.Engine.Proof.Hide.Tri
import GyreHelped.Engine.Proof.Key.Moves
import GyreHelped.Engine.Proof.Deal.Batch
/-! # Batch 2's shows, their moves and the views of its check

Batch 2 asks one round of kept products. When the helpers' points of the keys and of the values `Σ̂` move by `Z_{C'}` times gaps,
each product at an honest helper changes by some amount. Its mask takes the lane of that change, as `Z_{C'}` times the lane, and its
cover takes the rest, so each value less its cover stays. The logged shows then move by polynomials of degree at most `h` that are
zero on `C'`, with zero lanes, and the check's half of Hides moves the check's tape and covers. The three moves form a map in a
triangle, which is one-to-one. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

namespace KeyProd
variable {p : Setup} {L : Layer.LockField}

/-! ## The shows of batch 2 -/

section Shows
variable (sl : Key.Slots L) (N : ℕ)
/-- The holder, slot and coordinate of each show of batch 2, in order. -/
def places : List (Fin N × Fin 256 × Fin sl.d) :=
  (List.finRange N).flatMap fun i => (List.finRange 256).flatMap fun s => (List.finRange sl.d).map fun c => (i, s, c)
theorem length_places : (places sl N).length = N * 256 * sl.d := by
  simp only [places, List.length_flatMap, List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul, Nat.mul_assoc]
variable {S : Type} [AddCommGroup S] [Module Fq S]
theorem prodShows_eq (K : Fin N → Fin L.ℓ → Fin sl.d → S) (B : Fin 256 → Fin sl.d → S) :
    Key.prodShows sl N K B = (places sl N).map fun t => sl.mulShow (K t.1 (sl.slot t.2.1)) (B t.2.1) 0 t.2.2 := by
  simp [Key.prodShows, places, List.map_flatMap, Function.comp_def]
/-- The shows of batch 2's round, each less its mask. -/
def maskedShows (K : Fin N → Fin L.ℓ → Fin sl.d → S) (B : Fin 256 → Fin sl.d → S) (τ : ℕ → S) : List (Show S) :=
  (Key.prodShows sl N K B).mapIdx fun u x => ⟨x.pairs, x.lin - τ u⟩
theorem length_prodShows (K : Fin N → Fin L.ℓ → Fin sl.d → S) (B : Fin 256 → Fin sl.d → S) :
    (Key.prodShows sl N K B).length = N * 256 * sl.d := by rw [prodShows_eq, List.length_map, length_places]
theorem length_maskedShows (K : Fin N → Fin L.ℓ → Fin sl.d → S) (B : Fin 256 → Fin sl.d → S) (τ : ℕ → S) :
    (maskedShows sl N K B τ).length = N * 256 * sl.d := by rw [maskedShows, List.length_mapIdx, length_prodShows]
theorem getElem_maskedShows (K : Fin N → Fin L.ℓ → Fin sl.d → S) (B : Fin 256 → Fin sl.d → S) (τ : ℕ → S) {u : ℕ}
    (h : u < (maskedShows sl N K B τ).length) (h' : u < (places sl N).length) :
    (maskedShows sl N K B τ)[u] =
      ⟨(sl.mulShow (K (places sl N)[u].1 (sl.slot (places sl N)[u].2.1)) (B (places sl N)[u].2.1) 0 (places sl N)[u].2.2).pairs,
        -0 - τ u⟩ := by
  simp only [maskedShows, List.getElem_mapIdx, prodShows_eq, List.getElem_map]
  rfl
theorem pairs_maskedShows (K : Fin N → Fin L.ℓ → Fin sl.d → S) (B : Fin 256 → Fin sl.d → S) (τ : ℕ → S) :
    (maskedShows sl N K B τ).map (·.pairs.length) = List.replicate (N * 256 * sl.d) sl.d := by
  refine List.ext_getElem (by rw [List.length_map, length_maskedShows, List.length_replicate]) fun u h1 h2 => ?_
  have h : u < (maskedShows sl N K B τ).length := by simpa using h1
  rw [List.getElem_map, List.getElem_replicate,
    getElem_maskedShows sl N K B τ h (by rw [length_places, ← length_maskedShows sl N K B τ]; exact h)]
  simp [Key.Slots.mulShow]
/-- Batch 2's circuit asks its one round and ends. -/
theorem products_eq (pub : (Fin 1 → Fq) →ₗ[Fq] S) (K : Fin N → Fin L.ℓ → Fin sl.d → S) (B : Fin 256 → Fin sl.d → S)
    (τ : ℕ → S) : ∃ res : List (Fin 1 → Fq) → Fin N → Fin 256 → Fin sl.d → S,
    Key.products pub sl N K B τ = .ask (maskedShows sl N K B τ) fun o => .ret (res o) := ⟨_, rfl⟩
/-- The value of a show less its mask. -/
theorem value_maskedShows (K : Fin N → Fin L.ℓ → Fin sl.d → Fq) (B : Fin 256 → Fin sl.d → Fq) (τ : ℕ → Fq) {u : ℕ}
    (h : u < (maskedShows sl N K B τ).length) :
    (maskedShows sl N K B τ)[u].value = ((Key.prodShows sl N K B).getD u ⟨[], 0⟩).value - τ u := by
  have h' : u < (Key.prodShows sl N K B).length := by rw [length_prodShows, ← length_maskedShows sl N K B τ]; exact h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some]
  simp only [maskedShows, List.getElem_mapIdx, Show.value]
  ring
/-- The shows on points moved by polynomials read at `x` are the shows moved by the shows on those polynomials. -/
theorem move_maskedShows (x : Fq) (K : Fin N → Fin L.ℓ → Fin sl.d → Fq) (B : Fin 256 → Fin sl.d → Fq) (τ : ℕ → Fq)
    (KP : Fin N → Fin L.ℓ → Fin sl.d → Fq[X]) (BP : Fin 256 → Fin sl.d → Fq[X]) (TP : ℕ → Fq[X]) {u : ℕ}
    (h : u < N * 256 * sl.d) :
    Hide.moveShow x ((maskedShows sl N K B τ)[u]'(by rw [length_maskedShows]; exact h))
        ((maskedShows sl N KP BP TP)[u]'(by rw [length_maskedShows]; exact h)) =
      (maskedShows sl N (fun i a c => K i a c + (KP i a c).eval x) (fun s c => B s c + (BP s c).eval x)
        (fun v => τ v + (TP v).eval x))[u]'(by rw [length_maskedShows]; exact h) := by
  have hp : u < (places sl N).length := by rw [length_places]; exact h
  rw [getElem_maskedShows sl N _ _ _ _ hp, getElem_maskedShows sl N _ _ _ _ hp, getElem_maskedShows sl N _ _ _ _ hp]
  simp only [Hide.moveShow, Key.Slots.mulShow, List.zip_map', List.map_map, Show.mk.injEq]
  refine ⟨List.map_congr_left fun a _ => ?_, ?_⟩
  · simp only [Function.comp, eval_finset_sum, eval_smul, smul_eq_mul, Prod.mk.injEq, true_and, mul_add, sum_add_distrib]
  · simp only [neg_zero, zero_sub, eval_neg]
    ring
end Shows

/-! ## The moves -/

theorem geo_ok (hp : p.Ok) : (Key.geo p.M p.h).Ok := by
  obtain ⟨⟨h1, -, h3, h4⟩, -⟩ := hp
  unfold Geometry.D₀ at h3
  exact ⟨le_rfl, by show 1 ≤ p.h + 1; omega, by show 2 * (p.h + 1 - 1) < p.M; omega, h4⟩
theorem Ch_subset (p : Setup) : p.Ch ⊆ p.C' := subset_union_left
theorem le_filled {g : Geometry} (hg : g.Ok) (n : ℕ) : n ≤ filled g n := by
  obtain ⟨h1, -, h3, -⟩ := hg
  unfold Geometry.D₀ at h3
  have hm : 0 < g.M - g.h := by omega
  unfold filled Deal.dealings
  have h := Nat.div_add_mod (n + (g.M - g.h) - 1) (g.M - g.h)
  have h' := Nat.mod_lt (n + (g.M - g.h) - 1) hm
  omega
/-- The move of one lane by `v`: `Z_{C'} v` as a polynomial. -/
def liftAt (p : Setup) (v : Fq) : Fq[X] := Deal.lift p.C' fun _ : Fin 1 => v
theorem liftAt_eval (hp : p.Ok) (v : Fq) (j : Fin p.M) : (liftAt p v).eval (helperPt j) = zAt p j * v := Key.liftOne p hp v _
theorem liftAt_low (hp : p.Ok) (v : Fq) : Hide.LowMove (Key.geo p.M p.h) p.C' (liftAt p v) := by
  have hg := geo_ok hp
  have hc := Key.card_C' p hp
  exact ⟨(Deal.natDegree_lift hg.2.2.2 (by omega) p.C' _).trans (by show #p.C' + 1 - 1 ≤ p.h + 1 - 1; omega),
    fun j hj => Deal.lift_eval_helper hg.2.2.2 (by omega) p.C' _ hj⟩
theorem low_zero (g : Geometry) (C' : Finset (Fin g.M)) : Hide.LowMove g C' 0 := ⟨by simp, fun _ _ => eval_zero⟩
theorem low_sub {g : Geometry} {C' : Finset (Fin g.M)} {P Q : Fq[X]} (hP : Hide.LowMove g C' P) (hQ : Hide.LowMove g C' Q) :
    Hide.LowMove g C' (P - Q) :=
  ⟨(natDegree_sub_le _ _).trans (max_le hP.1 hQ.1), fun j hj => by rw [eval_sub, hP.2 j hj, hQ.2 j hj, sub_zero]⟩
theorem low_sum {g : Geometry} {C' : Finset (Fin g.M)} {ι : Type} [Fintype ι] (a : ι → Fq) {P : ι → Fq[X]}
    (hP : ∀ i, Hide.LowMove g C' (P i)) : Hide.LowMove g C' (∑ i, a i • P i) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (hP i).1,
    fun j hj => by simp [eval_finset_sum, (hP _).2 j hj]⟩
theorem maskedShows_low {g : Geometry} {C' : Finset (Fin g.M)} (sl : Key.Slots L) (N : ℕ)
    (KP : Fin N → Fin L.ℓ → Fin sl.d → Fq[X]) (BP : Fin 256 → Fin sl.d → Fq[X]) (TP : ℕ → Fq[X])
    (hK : ∀ i a c, Hide.LowMove g C' (KP i a c)) (hB : ∀ s c, Hide.LowMove g C' (BP s c)) (hT : ∀ u, Hide.LowMove g C' (TP u)) :
    ∀ s ∈ maskedShows sl N KP BP TP, Hide.LowMove g C' s.lin ∧ ∀ q ∈ s.pairs, Hide.LowMove g C' q.1 ∧ Hide.LowMove g C' q.2 := by
  intro s hs
  obtain ⟨u, hu, e⟩ := List.mem_iff_getElem.1 hs
  have hu' : u < (places sl N).length := by rw [length_places, ← length_maskedShows sl N KP BP TP]; exact hu
  rw [getElem_maskedShows sl N KP BP TP hu hu'] at e
  generalize (places sl N)[u] = t at e
  subst e
  refine ⟨low_sub (by rw [neg_zero]; exact low_zero _ _) (hT u), fun q hq => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
  exact ⟨hK _ _ _, low_sum _ fun b => hB _ b⟩

section Moves
variable (sl : Key.Slots L) (K : Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (ΔK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq)
  (B : Fin p.M → Fin 256 → Fin sl.d → Fq) (ΔB : Fin 256 → Fin sl.d → Fq)
/-- The change of product `u` at each helper, none at the corrupt ones. -/
def change (u : ℕ) (j : Fin p.M) : Fq := if j ∈ p.Ch then 0 else prodChange sl (zAt p j) (K j) ΔK (B j) ΔB u
/-- The move of cover `u` of the first take: the change of the product less the move of its mask. -/
def coverMove (j : Fin p.M) (u : ℕ) : Fq := change sl K ΔK B ΔB u j - zAt p j * prodGap sl K ΔK B ΔB u
/-- The moves of the logged shows, as polynomials. -/
def showMoves : List (Show Fq[X]) :=
  maskedShows sl p.N (fun i a c => liftAt p (ΔK i a c)) (fun s c => liftAt p (ΔB s c)) fun u => liftAt p (prodGap sl K ΔK B ΔB u)

theorem coverMove_cover (hp : p.Ok) (u : ℕ) : Hide.CoverMove (Key.geo p.M p.h) p.Ch fun j => coverMove sl K ΔK B ΔB j u := by
  have h := Deal.absorb (Key.geo p.M p.h) p.Ch p.C' (geo_ok hp) (Ch_subset p) (Key.card_C' p hp) (change sl K ΔK B ΔB u)
    fun j hj => if_pos hj
  have e : (fun j => coverMove sl K ΔK B ΔB j u) = change sl K ΔK B ΔB u -
      toHelpers p.M (Deal.lift p.C' (throughLanes 1 univ (change sl K ΔK B ΔB u))) := by
    have e1 : throughLanes 1 univ (change sl K ΔK B ΔB u) = fun _ : Fin 1 => prodGap sl K ΔK B ΔB u :=
      funext fun s => by rw [Subsingleton.elim s 0]; rfl
    funext j
    rw [Pi.sub_apply, e1]
    exact congrArg (change sl K ΔK B ΔB u j - ·) (liftAt_eval hp _ j).symm
  rw [e]
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩
theorem prodChange_past (z : Fq) (K ΔK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (B ΔB : Fin 256 → Fin sl.d → Fq) {u : ℕ}
    (hu : p.N * 256 * sl.d ≤ u) : prodChange sl z K ΔK B ΔB u = 0 := by
  unfold prodChange
  rw [List.getD_eq_default _ _ (by rw [length_prodShows]; exact hu), List.getD_eq_default _ _ (by rw [length_prodShows]; exact hu),
    sub_self]
theorem change_past {u : ℕ} (hu : p.N * 256 * sl.d ≤ u) : change sl K ΔK B ΔB u = 0 := by
  funext j
  unfold change
  rw [prodChange_past sl _ _ _ _ _ hu, ite_self]
  rfl
theorem prodGap_past {u : ℕ} (hu : p.N * 256 * sl.d ≤ u) : prodGap sl K ΔK B ΔB u = 0 := by
  show throughLanes 1 univ (change sl K ΔK B ΔB u) 0 = 0
  rw [change_past sl K ΔK B ΔB hu, map_zero]
  rfl
theorem coverMove_past (j : Fin p.M) {u : ℕ} (hu : p.N * 256 * sl.d ≤ u) : coverMove sl K ΔK B ΔB j u = 0 := by
  unfold coverMove
  rw [change_past sl K ΔK B ΔB hu, prodGap_past sl K ΔK B ΔB hu]
  simp
theorem length_showMoves : (showMoves sl K ΔK B ΔB).length = p.N * 256 * sl.d := length_maskedShows _ _ _ _ _
theorem pairs_showMoves : ((showMoves sl K ΔK B ΔB).map (·.pairs.length)).sum = p.N * 256 * sl.d * sl.d := by
  rw [showMoves, pairs_maskedShows, List.sum_replicate, smul_eq_mul]
theorem showMoves_low (hp : p.Ok) : ∀ s ∈ showMoves sl K ΔK B ΔB, Hide.LowMove (Key.geo p.M p.h) p.C' s.lin ∧
    ∀ q ∈ s.pairs, Hide.LowMove (Key.geo p.M p.h) p.C' q.1 ∧ Hide.LowMove (Key.geo p.M p.h) p.C' q.2 :=
  maskedShows_low sl p.N _ _ _ (fun _ _ _ => liftAt_low hp _) (fun _ _ => liftAt_low hp _) fun _ => liftAt_low hp _
/-- Show `u` at helper `j`, moved by its polynomials, is the show on the moved points and mask. -/
theorem move_at (hp : p.Ok) (j : Fin p.M) (τ : ℕ → Fq) {u : ℕ} (h : u < p.N * 256 * sl.d) :
    Hide.moveShow (helperPt j) ((maskedShows sl p.N (K j) (B j) τ)[u]'(by rw [length_maskedShows]; exact h))
        ((showMoves sl K ΔK B ΔB)[u]'(by rw [length_showMoves]; exact h)) =
      (maskedShows sl p.N (K j + zAt p j • ΔK) (B j + zAt p j • ΔB) fun v => τ v + zAt p j * prodGap sl K ΔK B ΔB v)[u]'(by
        rw [length_maskedShows]; exact h) := by
  have e := move_maskedShows sl p.N (helperPt j) (K j) (B j) τ (fun i a c => liftAt p (ΔK i a c)) (fun s c => liftAt p (ΔB s c))
    (fun u => liftAt p (prodGap sl K ΔK B ΔB u)) h
  simp only [liftAt_eval hp] at e
  exact e
/-- At an honest helper, each value of the round moves by the move of its cover. -/
theorem value_moved {j : Fin p.M} (hj : j ∉ p.Ch) (τ : ℕ → Fq) {u : ℕ} (h : u < p.N * 256 * sl.d) :
    ((maskedShows sl p.N (K j + zAt p j • ΔK) (B j + zAt p j • ΔB) fun v => τ v + zAt p j * prodGap sl K ΔK B ΔB v)[u]'(by
        rw [length_maskedShows]; exact h)).value =
      ((maskedShows sl p.N (K j) (B j) τ)[u]'(by rw [length_maskedShows]; exact h)).value + coverMove sl K ΔK B ΔB j u := by
  rw [value_maskedShows, value_maskedShows, coverMove, change, if_neg hj, prodChange]
  ring
end Moves

/-! ## The views of the check -/

section Views
variable (n : ℕ)
/-- The lanes that the round of a view opened, if the view begins with the dealing, the take and a round of `n` shows; else
zeros. -/
def roundOf : List (Input 1) → List (Fin 1 → Fq)
  | .dealt :: .taken :: .shown o :: _ => if o.length = n then o else List.replicate n 0
  | _ => List.replicate n 0
/-- The rest of such a view, the check's part; else nothing. -/
def checkOf : List (Input 1) → List (Input 1)
  | .dealt :: .taken :: .shown o :: V => if o.length = n then V else []
  | _ => []
theorem length_roundOf (U : List (Input 1)) : (roundOf n U).length = n := by
  unfold roundOf
  split
  · split_ifs with h
    exacts [h, List.length_replicate]
  · exact List.length_replicate
variable {n}
theorem checkOf_ne {U : List (Input 1)} (h : checkOf n U ≠ []) :
    ∃ o, o.length = n ∧ U = .dealt :: .taken :: .shown o :: checkOf n U := by
  unfold checkOf at h ⊢
  split at h
  · split_ifs at h with ho
    · exact ⟨_, ho, by simp [ho]⟩
    · exact absurd rfl h
  · exact absurd rfl h
theorem prefix_checkOf {o : List (Fin 1 → Fq)} {W U : List (Input 1)} (ho : o.length = n)
    (h : .dealt :: .taken :: .shown o :: W <+: U) : W <+: checkOf n U ∧ roundOf n U = o := by
  obtain ⟨R, rfl⟩ := h
  simp [checkOf, roundOf, ho]
theorem ne_nil_of_prefix {W V : List (Input 1)} {i : Input 1} (h : W ++ [i] <+: V) : V ≠ [] := by
  rintro rfl
  simp at h
variable {M : ℕ} {Ch : Finset (Fin M)} {U : Fin M → List (Input 1)}
theorem echoBound_checkOf (hE : Hide.EchoBound Ch U) : Hide.EchoBound Ch fun j => checkOf n (U j) := by
  intro j hj j' hj' W hW
  obtain ⟨o, ho, e⟩ := checkOf_ne (ne_nil_of_prefix hW)
  have h1 : (.dealt :: .taken :: .shown o :: W) ++ [.echoed] <+: U j := by rw [e]; simpa using hW
  exact (prefix_checkOf ho (hE j hj j' hj' _ h1)).1
theorem coinBound_checkOf (hE : Hide.EchoBound Ch U) (hC : Hide.CoinBound Ch U)
    (hA : ∀ j ∉ Ch, ∀ W c, W ++ [.coin c] <+: U j → ∃ W₀, W₀ ++ [.echoed] <+: W ∧ 2 ≤ takesIn W₀) :
    Hide.CoinBound Ch fun j => checkOf n (U j) := by
  intro j hj j' hj' W r r' hW hW'
  obtain ⟨o, ho, e⟩ := checkOf_ne (ne_nil_of_prefix hW)
  obtain ⟨o', ho', e'⟩ := checkOf_ne (ne_nil_of_prefix hW')
  have h1 : (.dealt :: .taken :: .shown o :: W) ++ [.coin r] <+: U j := by rw [e]; simpa using hW
  have h2 : (.dealt :: .taken :: .shown o' :: W) ++ [.coin r'] <+: U j' := by rw [e']; simpa using hW'
  obtain ⟨W₀, h3, h4⟩ := hA j hj _ r h1
  have h5 : W₀ <+: U j' := hE j hj j' hj' W₀ (h3.trans ((List.prefix_append _ _).trans h1))
  have h6 : W₀ <+: .dealt :: .taken :: .shown o :: W := (List.prefix_append _ _).trans h3
  have eo : o = o' := by
    rw [e'] at h5
    rcases W₀ with _ | ⟨a, _ | ⟨b, _ | ⟨c, W₁⟩⟩⟩
    · simp [takesIn] at h4
    · obtain rfl : a = .dealt := (List.cons_prefix_cons.1 h6).1
      simp [takesIn] at h4
    · obtain ⟨rfl, h7⟩ := List.cons_prefix_cons.1 h6
      obtain rfl : b = .taken := (List.cons_prefix_cons.1 h7).1
      simp [takesIn] at h4
    · have c1 := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h6).2).2).1
      have c2 := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h5).2).2).1
      exact Input.shown.inj (c1.symm.trans c2)
  subst eo
  exact hC j hj j' hj' _ r r' h1 h2
end Views
end KeyProd
end GyreHelped.Engine
