import WordProgramProof.Completeness
import TowerProofs.UniformCellCoins
/-! A run on fixed coins in closed form; counting along triangular maps. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
section
variable {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
/-- ψ of a uniform point takes every value in G with the uniform chance -/
def UG (ψ : A → V) (G : V → Prop) : Prop := ∀ v, G v → #{a | ψ a = v} * Fintype.card V = Fintype.card A
theorem UG.unit : UG (fun _ : A => ()) fun _ => True := fun _ _ => by simp
theorem UG.step {ψ : A → V} {G} (h : UG ψ G) (φ : A → B → U) (n : Fintype.card B = Fintype.card U) (i : ∀ a, G (ψ a) → Function.Injective (φ a)) : UG (fun x : A × B => (ψ x.1, φ x.1 x.2)) fun y => G y.1 := fun ⟨v, u⟩ g => by
  rw [Fintype.card_prod, Fintype.card_prod, ← h v g, n, ← mul_assoc]; congr 2
  refine card_bij (fun x _ => x.1) (fun x m => by simp at m ⊢; exact m.1) (fun ⟨a, b⟩ m ⟨a', b'⟩ m' e => ?_) fun a m => ?_
  · cases e; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at m m' ⊢; exact i a (m.1 ▸ g) (m.2.trans m'.2.symm)
  · have m := (mem_filter.1 m).2
    obtain ⟨b, e⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨i a (m ▸ g), n⟩).2 u
    exact ⟨(a, b), by simp [m, e], rfl⟩
theorem UG.mono {ψ : A → V} {G G'} (h : UG ψ G) (g : ∀ v, G' v → G v) : UG ψ G' := fun v x => h v (g v x)
theorem UG.pr [Nonempty A] {ψ : A → V} {G} (h : UG ψ G) {p : V → Prop} (g : ∀ v, p v → G v) : pr (fun a => p (ψ a)) = pr p := by
  have c : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have : Nonempty V := ⟨ψ (Classical.arbitrary _)⟩
  have d : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold TowerProofs.pr; rw [div_eq_div_iff c.ne' d.ne']; norm_cast
  rw [card_eq_sum_card_fiberwise (f := ψ) (t := {u | p u}) fun ω m => by simpa using m, sum_mul, sum_congr rfl (g := fun _ => Fintype.card A) fun u m => ?_]; · simp
  rw [← h u (g u (mem_filter.1 m).2)]; congr 2; ext ω; simp only [mem_filter, mem_univ, true_and] at m ⊢; exact ⟨fun z => z.2, fun z => ⟨z ▸ m, z⟩⟩
end
variable {K Msg Cell Qq S α X : Type} [Field K]
def tr (M : List K → List K) : List K → List K → List (List K)
  | _, [] => []
  | rs, r :: l => M rs :: [] :: tr M (rs ++ [r]) l
def cn (π : Cell → Option K) (cs : ℕ → Cell) : ℕ → ℕ → Option (List K)
  | 0, _ => some []
  | n + 1, k => (π (cs (k + 2))).bind fun r => (cn π cs n (k + 2)).map (r :: ·)
omit [Field K] in
theorem cn_len {π : Cell → Option K} {cs} : ∀ {n k l}, cn π cs n k = some l → l.length = n
  | 0, _, _, e => by cases e; rfl
  | n + 1, _, _, e => by simp only [cn, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; obtain ⟨_, -, _, e, rfl⟩ := e; exact congrArg (· + 1) (cn_len e)
omit [Field K]
theorem tr_len (M : List K → List K) : ∀ rs l, (tr M rs l).length = 2 * l.length
  | _, [] => rfl
  | _, _ :: l => by simp [tr, tr_len M _ l, mul_add]
theorem trfs {M M' : List K → List K} : ∀ l rs, (∀ j < l.length, M (rs ++ l.take j) = M' (rs ++ l.take j)) → tr M rs l = tr M' rs l ∧ ∀ st s, fv st M rs s l = fv st M' rs s l
  | [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | r :: l, rs, h => by
    have a : M rs = M' rs := by simpa using h 0 (by simp)
    have b := trfs l (rs ++ [r]) fun j x => by simpa using h (j + 1) (by simpa using x)
    simp only [tr, fv, a, b, implies_true, and_self]
theorem pl_chal (cs) (π : Cell → Option X) (k : X → PT K Cell α) (h) : play (fx cs) (chal π k) h = (π (cs (h.length + 1))).bind fun c => play (fx cs) (k c) (h ++ [[]]) := by
  simp only [chal, play, fx, List.length_append, List.length_singleton]; cases π _ <;> rfl
theorem pl_check (St c) (k : PT K Cell α) (h) : play St (check c k) h = if c then play St k h else none := by unfold check; split <;> rfl
theorem pl_rP (cs) {π st M} (k : _ → PT K Cell α) : ∀ n rs s h, play (fx cs) ((rP π st M n rs s).bind k) h = (cn π cs n h.length).bind fun l => play (fx cs) (k (rs ++ l, fv st M rs s l)) (h ++ tr M rs l)
  | 0, _, _, _ => by simp [rP, PT.bind, cn, fv, tr]
  | n + 1, _, _, _ => by simp [rP, PT.bind, play, chal_bind, pl_chal, pl_rP cs k n, cn, fv, tr, Option.bind_assoc, Option.bind_map, Function.comp_def]
theorem play_fx (St) (p : PT K Cell α) (o) : play St p [] = some o ↔ play (fx fun n => St (o.1.take n)) p [] = some o :=
  ⟨play_congr p o (fun h y => by simp only [fx, ← List.prefix_iff_eq_take.mp y]) _, play_congr p o (fun h y => by simp only [fx, ← List.prefix_iff_eq_take.mp y]) _⟩
namespace Fr
variable [Field K] (F : Fr K Msg Cell) {C : PC K Qq Msg Cell S}
def ser (M : Ms C) (s : Sds C) (c : Co K) (q : Qq) : List (List K) := [vec (C.k + C.r) (M.g s)] ++ [[]] ++ tr (mm M c 2 1) [] c.rho ++ tr (mm M c 2 2) [] c.s ++ [vec 2 (M.m 3 (c.cut 2 c.s))] ++ [[]] ++
  tr (mm M c 2 4) [] c.r ++ tr (mm M c 1 5) [] c.sg ++ tr (mm M c 2 6) [] c.u ++ [vec 3 (M.m 7 (c.cut 6 c.u))] ++ [[]] ++ [vec C.k (M.Y c (F.sv M c))] ++ [[]] ++
  [(List.ofFn fun j => vec (C.w + 1) (M.col s c (F.sv M c) (C.pt (C.ps q j)) j)).flatten]
theorem gp_eq (M : Ms C) : F.gp M = .coin fun y => .send (vec (C.k + C.r) (M.g (C.seed y))) <| chal F.cta fun t => (rP (F.ch 1) (stE gd (F.ta t)) (mm M ⟨F.ta t, [], [], [], [], [], 0, 0, 0, 0⟩ 2 1) 9 [] 0).bind fun a =>
    (rP (F.ch 1) (stP gd) (mm M ⟨F.ta t, a.1, [], [], [], [], 0, 0, 0, 0⟩ 2 2) 6 [] a.2).bind fun b => .send (vec 2 (M.m 3 ⟨F.ta t, a.1, b.1, [], [], [], 0, 0, 0, 0⟩)) <| chal (F.ch 1) fun th =>
    let c := fun r d u be => put M ⟨F.ta t, a.1, b.1, r, d, u, 0, 0, th, be⟩
    (rP (F.ch 1) (stP gd) (mm M (c [] [] [] 0) 2 4) 7 [] (b.2 + (c [] [] [] 0).ab * ((c [] [] [] 0).bb + th) + th ^ 2 * (c [] [] [] 0).bb + F.P.pubK (eqT a.1) (F.gW b.1 th) F.u)).bind fun r =>
    (rP (F.ch 0) (stS gd) (mm M (c r.1 [] [] 0) 1 5) 7 [] r.2).bind fun d => (rP (F.ch 1) (stP gd) (mm M (c r.1 d.1 [] 0) 2 6) F.LR [] d.2).bind fun u =>
    check (F.T1 (c r.1 d.1 u.1 0)) <| .send (vec 3 (M.m 7 (c r.1 d.1 u.1 0))) <| chal (F.ch 2) fun be => check (F.T2 (c r.1 d.1 u.1 be)) <| .send (vec C.k (M.Y (c r.1 d.1 u.1 be) u.2)) <| chal C.qch fun q =>
    .send (List.ofFn fun j => vec (C.w + 1) (M.col (C.seed y) (c r.1 d.1 u.1 be) u.2 (C.pt (C.ps q j)) j)).flatten (.ret q) := rfl
/-- the coins do not depend on the messages -/
theorem runs (cs) : (∀ M : Ms C, play (fx cs) (F.gp M) [] = none) ∨ ∃ c q, F.Len c ∧ ∀ M : Ms C, play (fx cs) (F.gp M) [] = if F.T1 (put M c) ∧ F.T2 (put M c) then some (F.ser M (C.seed (cs 0)) (put M c) q, q) else none := by
  simp (maxSteps := 9000000) only [gp_eq, play, pl_chal, pl_rP, pl_check, List.length_append, List.length_cons, List.length_nil, tr_len, List.nil_append]
  generalize F.cta (cs _) = o; obtain _ | t := o; exact .inl fun _ => rfl
  generalize e1 : cn (F.ch 1) cs 9 _ = o; obtain _ | a := o; exact .inl fun _ => rfl
  simp only [Option.bind_some]
  generalize e2 : cn (F.ch 1) cs 6 _ = o; obtain _ | b := o; exact .inl fun _ => rfl
  simp only [Option.bind_some]
  generalize F.ch 1 (cs _) = o; obtain _ | th := o; exact .inl fun _ => rfl
  generalize e3 : cn (F.ch 1) cs 7 _ = o; obtain _ | r := o; exact .inl fun _ => rfl
  simp only [Option.bind_some]
  generalize e4 : cn (F.ch 0) cs 7 _ = o; obtain _ | d := o; exact .inl fun _ => rfl
  simp only [Option.bind_some]
  generalize e5 : cn (F.ch 1) cs F.LR _ = o; obtain _ | u := o; exact .inl fun _ => rfl
  simp only [Option.bind_some]
  generalize F.ch 2 (cs _) = o; obtain _ | be := o; exact .inl fun _ => ite_self _
  generalize C.qch (cs _) = o; obtain _ | q := o; exact .inl fun _ => by simp
  exact .inr ⟨⟨F.ta t, a, b, r, d, u, 0, 0, th, be⟩, q, ⟨by simp [ta], cn_len e1, cn_len e2, cn_len e3, cn_len e4, cn_len e5⟩, fun M => by rw [ite_and]; rfl⟩
end Fr
end TowerProofs.SlotPrograms
