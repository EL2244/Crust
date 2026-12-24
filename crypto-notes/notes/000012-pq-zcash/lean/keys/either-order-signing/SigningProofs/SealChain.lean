import SigningProofs.SealLaneImage
/-! The seal: sealMT and sealML from the first step to the claim on which the continuation starts. -/
namespace EitherOrderSigning.SignatureRows
open DecisionTreeGames Round RoundByRound RingIntegerLemmas RoundingExtraction Polynomial Finset Function
section
variable {V F R M : Type} [DecidableEq V] [CommRing F] [CommRing R] {φ : Wo → F} {k : (V → F) → F → Prop}
theorem ml_at (T : ℕ → R) (x : V → R) (l : List V) (n : l.Nodup) (j) (h : j < 2 ^ l.length) : ∃ y, (∀ i ∉ l, y i = x i) ∧ ml (l.map y) T = T j := by
  induction l generalizing T x j with
  | nil => obtain rfl : j = 0 := by simpa using h
           exact ⟨x, fun _ _ => rfl, by simp [ml, eqL]⟩
  | cons a l ih =>
    obtain ⟨na, n⟩ := List.nodup_cons.1 n
    obtain ⟨y, p, q⟩ := ih (fun i => T (2 * i + j % 2)) (update x a (j % 2 : ℕ)) n (j / 2) (by rw [List.length_cons, pow_succ] at h; omega)
    refine ⟨y, fun i m => by rw [p i fun r => m (.tail _ r), update_of_ne fun r : i = a => m (r ▸ .head _)], ?_⟩
    rw [Nat.div_add_mod] at q
    rw [List.map_cons, ml_cons, p a na, update_self, ← q]
    rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [e]
omit [CommRing F] in
/-- a nonzero multilinear form over a domain R survives coins read through an injection L, one value a round -/
theorem rounds_alive [IsDomain R] {g} {up : F → F → M → F → F} (hit : Hit φ 1 (2 ^ g / 2 ^ 128)) {L : F → R} (inj : Injective L) {f : (V → R) → R}
    (h : ∀ i, At i 1 f) (hk : ∀ y v, f (L ∘ y) ≠ 0 → k y v) (l) : ∀ x v, (∃ y, (∀ i ∉ l, y i = L (x i)) ∧ f y ≠ 0) → rounds φ g up k l x v := by
  have hit' : Hit (L ∘ φ) 1 (2 ^ g / 2 ^ 128) := fun S c => le_trans (Pr_mono fun a m => by simpa using m)
    (hit (S.preimage L inj.injOn) ((card_le_card_of_injOn L (fun _ m => mem_preimage.1 m) inj.injOn).trans c))
  induction l with
  | nil => exact fun x v ⟨y, a, b⟩ => hk x v (by rwa [← show y = L ∘ x from funext fun i => a i nofun])
  | cons i l ih =>
    rintro x v ⟨y, a, b⟩ m
    obtain ⟨p, d, e⟩ := h i y
    refine .of (root_le hit' (q := 0) (fun z => b (by rw [← update_eq_self i y, e, z, eval_zero])) d (by simp)) fun c q =>
      ih _ _ ⟨update y i (L (φ c)), fun j n => ?_, by simpa [e] using q⟩
    by_cases r : j = i
    · simp [r]
    · rw [update_of_ne r, update_of_ne r, a j fun m => (List.mem_cons.1 m).elim r n]
theorem layers_last {ord p} (h) : ∀ j, (∀ x v, layers φ ord p k 1 (j + h) x v) → ∀ x v, layers φ ord p k (h + 1) j x v := by
  induction h with
  | zero => exact fun _ a => a
  | succ h ih => exact fun j a => rounds_any _ fun _ _ _ _ _ => .all fun _ => ih _ (by rwa [add_right_comm]) ..
theorem layers_any {ord p} (a : ∀ x v, k x v) (h) : ∀ j x v, layers φ ord p k h j x v := by
  induction h with
  | zero => exact fun _ => a
  | succ h ih => exact fun j => rounds_any _ fun _ _ _ _ _ => .all fun _ => ih ..
end
variable {Ce K' K : Type} [Fintype Ce] (I : Img Ce) (b : ℕ → ℕ → Bool) [CommRing K'] [CommRing K] (F : Fld I.LN I.LW K' K)
/-- a (NRB coins) and mu in one draw; k gets th, the points, a, mu and the claim mu V(th) -/
def drawStep (NRB : ℕ) (k : K → List K' → List K' → List K' → List K → K → K → Prop) (th : K) (cj rz rw : List K') (v : K) : Prop :=
  Coin 5 fun c : (Fin NRB → Wo) × Wo => k th cj rz rw (List.ofFn fun t => F.φ (c.1 t)) (F.φ c.2) (F.φ c.2 * v)
/-- row i j = the error of the program's row i at slot j; the continuation is doomed on every false claim -/
def NextS (row : ℕ → ℕ → K) (k : K → List K' → List K' → List K' → List K → K → K → Prop) : Prop := ∀ th cj rz rw a mu v,
  let ph x := (F.lift x).eval₂ F.ι th; v ≠ mu * lane I b ph cj rz rw - ml a (fun i => ml (cj.map ph) (row i)) → k th cj rz rw a mu v
variable [IsDomain K'] [CharP K' 2] [IsDomain K] {NRB : ℕ} {row : ℕ → ℕ → K} {k : K → List K' → List K' → List K' → List K → K → K → Prop}
omit [Fintype Ce] [IsDomain K'] [CharP K' 2] in
theorem draw_ok (nr : NRB ≤ 32) (hk : NextS I b F row k) (th cj rz rw v) (h : v ≠ lane I b (fun x => (F.lift x).eval₂ F.ι th) cj rz rw ∨
    ∃ i < 2 ^ NRB, ml (cj.map fun x => (F.lift x).eval₂ F.ι th) (row i) ≠ 0) : drawStep I F NRB k th cj rz rw v := by
  have h1 : Hit F.φ 1 (1 / 2 ^ 128) := by simpa using F.hit 1
  by_cases e : v = lane I b (fun x => (F.lift x).eval₂ F.ι th) cj rz rw
  · refine .of (B := fun c => ml (List.ofFn fun t => F.φ (c.1 t)) (fun i => ml (cj.map fun x => (F.lift x).eval₂ F.ι th) (row i)) =
      ml (List.ofFn fun t => F.φ (c.1 t)) fun _ => 0) ?_ fun c q => hk _ _ _ _ _ _ _ fun r => q (by rw [ml_const]; linear_combination r - F.φ c.2 * e)
    rw [Pr, avg_prod]; simp only [avg_const]
    refine (ml_sep h1 (by positivity) NRB _ _ (h.resolve_left (· e))).trans ?_
    rw [mul_one_div]; gcongr; exact_mod_cast nr
  · exact .of (s3 h1 (sub_ne_zero.2 e) fun a : Fin NRB → Wo => ml (List.ofFn fun t => F.φ (a t)) fun i =>
      ml (cj.map fun x => (F.lift x).eval₂ F.ι th) (row i)) fun c q => hk _ _ _ _ _ _ _ fun r => not_not.1 q (by linear_combination r)
omit [Fintype Ce] [IsDomain K'] [CharP K' 2] in
theorem tail_row {k} {ρ : ℕ → K} {j} (l : j < 2 ^ I.LN) (ne : ρ j ≠ 0)
    (hk : ∀ th cj rz rw v, ml (cj.map fun x => (F.lift x).eval₂ F.ι th) ρ ≠ 0 → k th cj rz rw v) (ka y v1) : tail I F k ka y v1 := by
  have nj := pts_nodup (p := Vr.cj) (fun _ _ => Vr.cj.inj) I.LN
  unfold tail; intro cj nv B _ _
  refine .all fun c => layers_any (fun x v => rounds_any _ (fun x v _ _ _ => .all fun t => ?_) _ _) ..
  rw [show 5 + I.LW = 4 + I.LW + 1 by omega]
  refine layers_last _ _ (fun x v => rounds_alive (Hit.mono (F.hit' 1) (by norm_num)) (L := fun a => (F.lift a).map F.ι)
    (fun a a' e => by rw [← (F.lr a).1, map_injective _ F.ι.injective e, (F.lr a').1]) (At.tab nj fun j => Polynomial.C (ρ j))
    (fun u v n _ _ _ => .all fun t => rounds_any _ (fun _ _ V _ _ => ?_) _ _) _ _ _ ?_) _ _
  swap
  · have L := I.ok
    refine .of ((root_le (F.hit (128 * nv - 1)) n (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_mul_C_le ..).trans ((eqL_deg _ (fun p m =>
      let ⟨_, _, e⟩ := List.mem_map.1 m; e ▸ natDegree_map_le.trans (F.lr _).2) j).trans (by simp only [List.length_map, pts_len]; omega))) (by simp)).trans ?_)
      fun c q => hk _ _ _ _ _ fun r => q ?_
    · gcongr; exact_mod_cast show 128 * nv - 1 ≤ 2 ^ (if 16 < nv then 12 else 11) by split <;> omega
    · rw [List.map_congr_left (g := u) fun a m => update_of_ne (by obtain ⟨_, _, rfl⟩ := mem_pts.1 m; nofun) ..] at r
      rw [eval_zero, ← r, ← coe_evalRingHom]
      simp only [ml, map_sum, map_mul, eqL_map, List.map_map, List.length_map, coe_evalRingHom, eval_C, Function.comp_def, eval_map, cj]
  · obtain ⟨u, p, q⟩ := ml_at (fun j => Polynomial.C (ρ j)) (fun i => (F.lift (x i)).map F.ι) _ nj j (by rwa [pts_len])
    exact ⟨u, fun i n => p i fun m => n ((F.perm.1 _).2.symm.subset (List.mem_append_left _ m)), q ▸ C_ne_zero.2 ne⟩
omit [IsDomain K'] [CharP K' 2] in
theorem row_doomed (nr : NRB ≤ 32) (hk : NextS I b F row k) : (∃ i < 2 ^ NRB, ∃ j < 2 ^ I.LN, row i j ≠ 0) →
    head I fun e rho rn rm v => n1 v fun ri et v => fRead I rho rn rm ri et e v (tail I F (drawStep I F NRB k)) := fun ⟨i, li, _, lj, n⟩ =>
    .all fun _ _ _ => .all fun _ => rounds_any _ (fun _ _ _ _ => rounds_any _ (fun _ _ _ => rounds_any _ (fun _ _ => .all fun _ => rounds_any _
      (fun _ _ _ _ _ _ _ => .all fun _ => tail_row I F lj n (fun _ _ _ _ _ q => draw_ok I b F nr hk _ _ _ _ _ (.inr ⟨i, li, q⟩)) _ _ _) ..) ..) ..) ..
/-- a false ring, form, norm or program row dooms the run, every round erring at most 2^g / 2^128 -/
theorem sealMT (nr : NRB ≤ 32) (hk : NextS I b F row k) (hE : ∀ r j i, |I.E b r j i| ≤ 2 ^ 51) (hD : ∀ r, |I.D b r| ≤ 2 ^ 65)
    (bad : ((∃ r j i, I.live r ∧ ¬ 8380417 ∣ I.E b r j i) ∨ ∃ r, I.live r ∧ I.D b r ≠ 0) ∨ ∃ i < 2 ^ NRB, ∃ j < 2 ^ I.LN, row i j ≠ 0) :
    head I fun e rho rn rm v => n1 v fun ri et v => fRead I rho rn rm ri et e v (tail I F (drawStep I F NRB k)) :=
  bad.elim (lane_many_sound _ I b _ _ F _ (fun _ _ _ _ _ n => draw_ok I b F nr hk _ _ _ _ _ (.inl n)) hE hD) (row_doomed I b F nr hk)
/-- on the words of the k 6, l 10 image and the real fields -/
theorem sealMany (p : ManyImage.Par) {row k} (nr : NRB ≤ 32) (hk : NextS (ManyImage.img p) b (fld _ _) row k)
    (bad : (∃ r, (ManyImage.img p).live r ∧ ¬ ManyImage.R' p ((ManyImage.img p).val b r)) ∨ ∃ i < 2 ^ NRB, ∃ j < 2 ^ p.LN, row i j ≠ 0) : head (ManyImage.img p) fun e rho rn rm v =>
      n1 v fun ri et v => fRead (ManyImage.img p) rho rn rm ri et e v (tail (ManyImage.img p) (fld _ _) (drawStep (ManyImage.img p) (fld _ _) NRB k)) :=
  bad.elim (ManyImage.lane_many_words p b fun _ _ _ _ _ n => draw_ok _ b _ nr hk _ _ _ _ _ (.inl n)) (row_doomed _ b _ nr hk)
theorem sealML (nr : NRB ≤ 32) (hk : NextS I b F row k) (hE : ∀ r j i, |I.E b r j i| ≤ 2 ^ 51)
    (bad : (∃ r j i, I.live r ∧ ¬ 8380417 ∣ I.E b r j i) ∨ ∃ i < 2 ^ NRB, ∃ j < 2 ^ I.LN, row i j ≠ 0) :
    head I fun e rho rn rm v => fRead I rho rn rm [] 0 e v (tail I F (drawStep I F NRB k)) :=
  bad.elim (lane_one_sound _ I b _ _ F _ (fun _ _ _ _ _ n => draw_ok I b F nr hk _ _ _ _ _ (.inl n)) hE) fun ⟨i, li, _, lj, n⟩ =>
    .all fun _ _ _ => .all fun _ => rounds_any _ (fun _ _ _ _ => rounds_any _ (fun _ _ => rounds_any _
      (fun _ _ _ _ _ _ _ => .all fun _ => tail_row I F lj n (fun _ _ _ _ _ q => draw_ok I b F nr hk _ _ _ _ _ (.inr ⟨i, li, q⟩)) _ _ _) ..) ..) ..
/-- doomed is not vacuous: a coin ground below 128 bits cannot doom a state whose every successor accepts -/
theorem coin_live {Ω : Type} [Fintype Ω] [Nonempty Ω] {g} (h : g < 128) : ¬ Coin g fun _ : Ω => False := fun c => by
  rw [Coin, Pr, show (fun _ : Ω => ind ¬ False) = fun _ => 1 from funext fun _ => ind_pos not_false, avg_const, le_div_iff₀ (by positivity), one_mul] at c
  exact absurd ((pow_le_pow_iff_right₀ one_lt_two).1 c) (by omega)
end EitherOrderSigning.SignatureRows
#print axioms EitherOrderSigning.SignatureRows.sealMT
#print axioms EitherOrderSigning.SignatureRows.sealMany
#print axioms EitherOrderSigning.SignatureRows.sealML
#print axioms EitherOrderSigning.SignatureRows.coin_live
