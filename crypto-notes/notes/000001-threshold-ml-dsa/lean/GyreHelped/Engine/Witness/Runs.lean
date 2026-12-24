import GyreHelped.Engine.Witness.Nonces
import GyreHelped.Engine.Proof.Deal.Points
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Check.Field
/-! # Controls for runs, covers, split coins and void lanes

* **One reply to a round, and one process of a party in a run.** A cover masks one message. If a helper answers round 2 of the key's
  circuit twice on one tape, after lanes of round 1 that differ by one at a kept square, its two messages differ by its point of the
  draw behind a trit of the key (`two_runs_show`). Two processes of one helper in one run of the model (`keygenLoose_two`) hold the
  same tapes when driven alike (`held_same`). With the test, a second start is refused (`keygen_refused`).
* **Covers.** Without a cover, the `M` messages for a square and one nonzero point fix the whole sharing (`uncovered_shows`).
* **Extraction.** With one output more than there are honest dealers, a known combination of the outputs reads the corrupt dealings
  alone (`extra_output`).
* **The echo on the coin of the test of form.** Let one helper open its combination at a coin `δ'` while the others open at `δ`. The
  others' entries give its point at `δ`, so the blinds cancel and a combination of its points of the keys shows (`split_coin_shows`); for
  one dealt value this is the point itself (`one_value_shown`). At one coin a blind absorbs any change of the keys (`Key.absorbs`).
* **The echo on the last fold's coin.** Two helpers can accept two lists for that coin (`two_accepted`). Openings of a last fold of one
  chunk at two coins fix its entry of the data (`two_coins_show`).
* **Void lanes.** On one lane, a draw of zero for a bit, or a character test that opens zero, gives the value `1/2` in place of a bit
  (`zero_draw`, `zero_test`, `half_no_bit`). A signer does not start an attempt on a void lane (`void_refused`).
* **The range test.** For a number of 23 bits from `q` on, the residue is below 8,191 and its high bits are not the number's
  (`range_needed`).
* **Round 2 is answered once** (`round2_refused`), the twin of `Locks.twice_shows`. -/
noncomputable section
namespace GyreHelped.Engine.Witness.Runs
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField}

/-! ## One process of a party in a run -/

/-- The start of key generation without the test that the party has no process in the run. -/
def keygenLoose (x : Role p) (r : Run p) (s : State p L) : State p L :=
  if ¬ x.Bad ∧ (p.settingA = true → x.isLeft) ∧ s.keys.length < p.procs then
    { s with keys := s.keys ++ [Proc.start x r 0 (fun _ => 0, 0)] } else s
/-- **The control.** Two starts give two processes of one party in one run. -/
theorem keygenLoose_two {x : Role p} (r : Run p) {s : State p L} (hx : ¬ x.Bad) (hA : p.settingA = true → x.isLeft)
    (hl : s.keys.length + 1 < p.procs) : (keygenLoose x r (keygenLoose x r s)).keys =
      s.keys ++ [Proc.start x r 0 (fun _ => 0, 0), Proc.start x r 0 (fun _ => 0, 0)] := by
  have e : keygenLoose x r s = { s with keys := s.keys ++ [Proc.start x r 0 (fun _ => 0, 0)] } := if_pos ⟨hx, hA, by omega⟩
  rw [e, keygenLoose, if_pos ⟨hx, hA, by simpa using hl⟩]
  simp
/-- The show of round 2 of the key's circuit for draw `i`, after the lanes `o` of round 1: the draw times its kept square. -/
def cubeShow {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S) (o : List (Fin 1 → Fq)) (i : ℕ) :
    Show S := ⟨[(τ (Key.tritPlace i), kept pub (τ (Key.maskPlace i)) (o.getD (264 + i) 0))], 0⟩
theorem circuit_round2 {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S) :
    ∃ v k, Key.circuit pub τ = .ask v k ∧ ∀ o, ∃ k', k o = .ask ((List.range 5640).map (cubeShow pub τ o)) k' :=
  ⟨_, _, rfl, fun _ => ⟨_, rfl⟩⟩
theorem pubAt_one (j : Fin p.M) : pubAt j (1 : Fin 1 → Fq) = 1 := by simp [pubAt, At, lanePoly, laneBasis, evalAt]
/-- **What two processes show.** On one tape and one cover `cv`, the two messages differ by the helper's point of the draw. -/
theorem two_runs_show (j : Fin p.M) (τ : ℕ → Fq) (cv : Fq) {o o' : List (Fin 1 → Fq)} {i : ℕ}
    (h : o'.getD (264 + i) 0 = o.getD (264 + i) 0 + 1) :
    ((cubeShow (pubAt j) τ o' i).value - cv) - ((cubeShow (pubAt j) τ o i).value - cv) = τ (Key.tritPlace i) := by
  simp only [cubeShow, Show.value, kept, h, map_add, pubAt_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

section Twin
variable {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}
/-- **The twin.** A party with a process in the run starts no other. -/
theorem keygen_refused {Q : Type} {R : Q → Type} (H : Bytes → Out) {s : State p L} {x : Role p} {r : Run p}
    (h : (s.keyProc x r).isSome) : answer (Q := Q) (R := R) H expandA sl ω (.keygen x r) s = pure (none, s) := by
  simp only [answer, answerWith]
  rw [if_neg fun h' => by simp [Option.isNone_iff_eq_none.1 h'.2.2.1] at h]
/-- A signer that has answered round 2 of an attempt sends nothing on a second reply. -/
theorem round2_refused {Q : Type} {R : Q → Type} (H : Bytes → Out) {s : State p L} {a : Name p} {j : Fin p.N} {e : Fin 308 → Fq}
    (h : s.e2 a j = some e) (e' : Fin 308 → Fq) : answer (Q := Q) (R := R) H expandA sl ω (.round2 a j e') s = pure (none, s) := by
  simp only [answer, answerWith, h]
  split
  · rw [if_neg (by simp)]
  · rfl
/-- A signer sends nothing for an attempt on a void lane. -/
theorem void_refused {Q : Type} {R : Q → Type} (H : Bytes → Out) (s : State p L) {a : Name p} {d : Vec 6 Fq}
    (h : a.pub = some (true, d)) (j : Fin p.N) (msg : Bytes) :
    answer (Q := Q) (R := R) H expandA sl ω (.round1 a j msg) s = pure (none, s) := by
  simp only [answer, answerWith, h]
  split
  · rename_i e; cases e
  · rfl
end Twin

/-! ## Covers and extraction -/

/-- **No cover.** If two sharings of degree `d` with `2d < M` have the same squares at all helpers and the same nonzero point at one, they
are the same sharing. -/
theorem uncovered_shows {M d : ℕ} (hM : M ≤ 1024) (hd : 2 * d < M) {P Q : Fq[X]} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (h : ∀ a : Fin M, P.eval (helperPt a) * P.eval (helperPt a) = Q.eval (helperPt a) * Q.eval (helperPt a)) {c : Fin M}
    (hc : P.eval (helperPt c) = Q.eval (helperPt c)) (h0 : P.eval (helperPt c) ≠ 0) : P = Q := by
  have e : P * P = Q * Q := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Deal.helper_inj hM) (by simpa using h) (by
    rw [Fintype.card_fin]
    exact max_lt (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)))
  rcases mul_self_eq_mul_self_iff.1 e with e | e
  · exact e
  · have : 2 * P.eval (helperPt c) = 0 := by rw [two_mul]; nth_rewrite 2 [e]; rw [eval_neg, ← hc, add_neg_cancel]
    exact absurd ((mul_eq_zero.1 this).resolve_left (by decide)) h0
/-- **One output too many.** For honest dealers `J`, some combination of the outputs `∑ᵢ xᵢ^o pᵢ` for `o ≤ |J|`, with weight one on the last,
reads no honest dealer's point. -/
theorem extra_output {M : ℕ} (J : Finset (Fin M)) : ∃ w : ℕ → Fq, w #J = 1 ∧ ∃ u : Fin M → Fq, ∀ pts : Fin M → Fq,
    ∑ o ∈ range (#J + 1), w o * ∑ i, helperPt i ^ o * pts i = ∑ i ∈ univ \ J, u i * pts i := by
  have hm : (∏ a ∈ J, (X - C (helperPt a))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hd : (∏ a ∈ J, (X - C (helperPt a))).natDegree = #J := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
  refine ⟨(∏ a ∈ J, (X - C (helperPt a))).coeff, hd ▸ hm.coeff_natDegree, fun i => (∏ a ∈ J, (X - C (helperPt a))).eval (helperPt i),
    fun pts => ?_⟩
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm, ← sum_sdiff (subset_univ J), sum_eq_zero (s := J) fun i hi => ?_, add_zero]
  · exact sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← hd, ← eval_eq_sum_range]
  · rw [← Finset.sum_mul, ← hd, ← eval_eq_sum_range, eval_prod, prod_eq_zero hi (by simp), zero_mul]

/-! ## Split coins -/

theorem flat_map {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] (f : S →ₗ[Fq] S') {N ℓ d : ℕ}
    (x : Fin N → Fin ℓ → Fin d → S) : f ∘ Key.flat x = Key.flat fun i a c => f (x i a c) := by
  funext u; simp only [comp_apply, Key.flat]; split_ifs <;> simp

/-- **A split coin in the test of form.** The helpers hold the points of the dealings `F`, whose share combination at `δ` fits degree
`h < M - 1`. Helper `j` opens at `δ'` and the others at `δ`. Then `j`'s entry, less the value at its point of the polynomial through the
other entries, is a combination of `j`'s points of the keys with no blind in it. -/
theorem split_coin_shows {N M ℓ d h : ℕ} (hM : M ≤ 1024) (hh : h + 1 < M) (F : Key.Forms Fq[X] N M ℓ d) (δ δ' : Ext Fq) (j : Fin M)
    (k : Fin 16) (hF : (F.shareComb δ k).natDegree ≤ h) :
    let sent (b : Fin M) : Fq := (F.map (evalAt (helperPt b))).shareComb (if b = j then δ' else δ) k
    let keys := Key.flat (F.map (evalAt (helperPt j))).key
    sent j - (Lagrange.interpolate (univ.erase j) helperPt sent).eval (helperPt j) =
      (combine 0 keys (N * ℓ * d) δ' - combine 0 keys (N * ℓ * d) δ) k := by
  intro sent keys
  have e : ∀ b : Fin M, (F.map (evalAt (helperPt b))).shareComb δ k = (F.shareComb δ k).eval (helperPt b) := fun b => by
    have := congrFun (lift_combine (evalAt (helperPt b)) (∑ a, F.blind a) (Key.flat F.key) (N * ℓ * d) δ) k
    rw [flat_map, map_sum] at this
    exact this.symm
  rw [Deal.interpolate_eq_of_agree _ _ (Deal.helper_inj hM).injOn (F.shareComb δ k)
    (Deal.degree_lt_of_natDegree_le hF (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega))
    fun b hb => by simp only [sent, if_neg (ne_of_mem_erase hb), e], ← e]
  simp only [sent, if_true, Key.Forms.shareComb, combine, keys, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  ring
/-- For one dealt value and two different coins, that combination fixes the point. -/
theorem one_value_shown {δ δ' : Ext Fq} (hδ : δ ≠ δ') {y y' : Fq}
    (h : combine 0 (fun _ => y) 1 δ' - combine 0 (fun _ => y) 1 δ = combine 0 (fun _ => y') 1 δ' - combine 0 (fun _ => y') 1 δ) :
    y = y' := by
  have e := congrArg Ext.ev h
  simp only [combine, zero_add, range_one, sum_singleton, Ext.ev_sub, Ext.ev_scale, Ext.ev_pow, pow_one] at e
  have hne : δ'.ev - δ.ev ≠ 0 := sub_ne_zero.2 fun e' => hδ (Ext.ev_injective e').symm
  exact (algebraMap Fq F16).injective (mul_left_cancel₀ hne (by linear_combination e))

/-- **Two coins at the last fold.** For a fold of one chunk, the values of `f` at two different coins fix the entry of the data. -/
theorem two_coins_show {ρ ρ' : Ext Fq} (hρ : ρ ≠ ρ') {u u' : ℕ → Ext Fq} {a a' : Ext Fq}
    (h : interp 0 2 (fun c => chunk 1 1 u a c 0) ρ = interp 0 2 (fun c => chunk 1 1 u' a' c 0) ρ)
    (h' : interp 0 2 (fun c => chunk 1 1 u a c 0) ρ' = interp 0 2 (fun c => chunk 1 1 u' a' c 0) ρ') : u 0 = u' 0 := by
  have f : ∀ (w : ℕ → Ext Fq) (b r : Ext Fq), (interp 0 2 (fun c => chunk 1 1 w b c 0) r).ev = (1 - r.ev) * b.ev + r.ev * (w 0).ev :=
    fun w b r => by
      rw [interp, show Ico 0 (0 + 2) = {0, 1} by decide, sum_pair (by decide), Ext.ev_add, Ext.ev_act, Ext.ev_act, ev_weight,
        ev_weight, show (Ico 0 (0 + 2)).erase 0 = {1} by decide, show (Ico 0 (0 + 2)).erase 1 = {0} by decide]
      simp [chunk]
  have e := congrArg Ext.ev h
  have e' := congrArg Ext.ev h'
  rw [f, f] at e e'
  have hne : ρ.ev - ρ'.ev ≠ 0 := sub_ne_zero.2 fun e' => hρ (Ext.ev_injective e')
  exact Ext.ev_injective (mul_left_cancel₀ hne (by linear_combination (1 - ρ'.ev) * e - (1 - ρ.ev) * e'))

/-! ## Void lanes and the range test -/

/-- A draw of zero gives `1/2`, whatever weight the helpers take. -/
theorem zero_draw (δ : Fin 1 → Fq) : (Circuit.bitLin (0 : Fin 1 → Fq) δ 1).eval1 LinearMap.id one_pos = fun _ => 2⁻¹ := by
  funext s; simp [Circuit.bitLin, Circuit.Lin.eval1]
/-- A character test that opens zero gives `1/2`, whatever its bit was. -/
theorem zero_test (a : Fin 1 → Fq) (β δ : Fq) :
    (Circuit.bitLin a (fun _ => Circuit.charStep 0 β δ) 1).eval1 LinearMap.id one_pos = fun _ => 2⁻¹ := by
  funext s; simp [Circuit.bitLin, Circuit.Lin.eval1, Circuit.charStep, Circuit.chi]
theorem half_no_bit : (2 : Fq)⁻¹ ≠ 0 ∧ (2 : Fq)⁻¹ ≠ 1 :=
  ⟨inv_ne_zero (by decide), fun h => absurd (inv_eq_one.1 h) (by decide)⟩
/-- For a number of 23 bits from `q` on, the residue is below 8,191, and the bits from the fourth on are not those of the residue. -/
theorem range_needed {V : ℕ} (h1 : q ≤ V) (h2 : V < 2 ^ 23) : (V : Fq).val < 8191 ∧ (V : Fq).val / 8 ≠ V / 8 := by
  rw [ZMod.val_natCast]
  unfold q at *
  omega
end GyreHelped.Engine.Witness.Runs
