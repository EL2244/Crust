import Sylvanite.Proof.Math.Protocol.Bytes.FactsCorrect
/-! What a malicious server can do to one session, for any fixed hash functions. -/
namespace Sylvanite.Suite
open Params
open _root_.Sylvanite.Comp hiding pure
variable {S : Suite}

/-- The reply to slot values `z` with output `i` multiplied by `δ i`. The server bets that the check
value of group `γ` picks up the factor `pat γ`. -/
noncomputable def shifted (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) (z : S.P.Slot → S.P.F)
    (δ : Fin S.P.nMain → S.P.F) (pat : Fin S.P.nGrp → S.P.F) : S.M S.Response :=
  let y := fun i => δ i * S.P.chi (z (S.P.main i))
  if S.P.nChk = 0 then pure ⟨y, none⟩ else do
  let hc ← hash (.hc kid tag ct y fun γ => S.P.chi (S.P.fold (fun j => z (S.P.chk j)) γ) * pat γ)
  pure ⟨y, some hc⟩

/-- The factors that the deviation `δ` causes in the client's check values. -/
noncomputable def pattern (sel : Fin S.P.nChk → Option (Fin S.P.nMain)) (δ : Fin S.P.nMain → S.P.F) :
    Fin S.P.nGrp → S.P.F := S.P.fold fun j => ((sel j).map δ).getD 1

/-- The slot values of an honest request under tag key `k`. -/
noncomputable def slotVals (k : S.P.F) (x : Fin S.P.nMain → S.P.F)
    (sel : Fin S.P.nChk → Option (Fin S.P.nMain)) (γ : S.P.Slot → S.P.F) (j : S.P.Slot) : S.P.F := S.muOf (S.slotX x sel) γ j * k + γ j

theorem slotVals_main {k x sel γ} (i) (hx : x i ≠ 0) :
    slotVals (S := S) k x sel γ (S.P.main i) = γ (S.P.main i) / x i * (k + x i) := by
  simp only [slotVals, muOf, slotX, Fin.addCases_left]; field_simp

theorem fold_mul (a b : Fin S.P.nChk → S.P.F) (γ) :
    S.P.fold (fun j => a j * b j) γ = S.P.fold a γ * S.P.fold b γ := by
  simp only [fold, mul_pow, Finset.prod_mul_distrib]

section
variable {kid : S.H.Kid} {tag : S.H.Tag} {inputs : S.Inputs} {ct : S.P.Ct} {sel k}
  {x δ : Fin S.P.nMain → S.P.F} {γ : S.P.Slot → S.P.F}
  (hx : ∀ i, x i ≠ 0 ∧ k + x i ≠ 0) (hγ : ∀ j, γ j ≠ 0)
include hx hγ

theorem unblind_shifted :
    S.unblind ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩
      (fun i => δ i * S.P.chi (slotVals k x sel γ (S.P.main i))) = fun i => δ i * S.P.chi (k + x i) := by
  funext i
  have : S.P.chi (γ (S.P.main i) / x i) ≠ 0 := by simp [hγ, (hx i).1]
  simp only [unblind, slotVals_main i (hx i).1, chi_mul, blindOf, slotX, Fin.addCases_left]
  field_simp

/-- The client expects the honest check values times `pattern sel δ`, so that pattern is the right bet. -/
theorem expected_shifted :
    S.expected ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩
      (fun i => δ i * S.P.chi (slotVals k x sel γ (S.P.main i)))
      = fun g => S.P.chi (S.P.fold (fun j => slotVals k x sel γ (S.P.chk j)) g) * pattern sel δ g := by
  funext g
  rw [chi_fold, expected, unblind_shifted hx hγ, pattern, ← fold_mul]
  congr 1; funext j
  simp only [slotVals, blindOf, muOf, slotX, Fin.addCases_right]
  cases hj : sel j with
  | none => simp
  | some i =>
    have := (hx i).1
    simp only [Option.map_some, Option.getD_some]
    rw [mul_left_comm, ← chi_mul, mul_comm]
    congr 2; field_simp

/-- **A right bet is accepted** if the deviation passes the test `δ i ^ l = 1`, and output `i` is the hash of
`δ i χ(k + x i)`. -/
theorem finalize_shifted (H : ∀ q, S.R q) (hδ : ∀ i, δ i ^ S.P.l = 1) :
    ∃ r, (shifted kid tag ct (slotVals k x sel γ) δ (pattern sel δ)).val H = some r ∧
      (S.finalize ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩ r).val H =
        some (some fun i => H (.inl (.h2 kid tag (inputs i) (δ i * S.P.chi (k + x i))))) := by
  set st : S.ClientState := ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩
  set y := fun i => δ i * S.P.chi (slotVals k x sel γ (S.P.main i))
  have hl : ¬ ∃ i, y i ^ S.P.l ≠ 1 := by
    simp only [not_exists, not_not, y, mul_pow, hδ, one_mul]
    exact fun i => S.P.chi_pow_l (by simp [slotVals_main i (hx i).1, hγ, (hx i).1, (hx i).2])
  have hf : ∀ hc, (S.accept st ⟨y, hc⟩).val H = some true → (S.finalize st ⟨y, hc⟩).val H =
      some (some fun i => H (.inl (.h2 kid tag (inputs i) (δ i * S.P.chi (k + x i))))) := fun hc ha => by
    rw [finalize, val_bind, ha, Option.bind_some, if_pos rfl, val_map, unblind_shifted hx hγ,
      val_forFin (v := fun i => H (.inl (.h2 kid tag (inputs i) (δ i * S.P.chi (k + x i)))))
        fun i => rfl, Option.map_some]
  by_cases h0 : S.P.nChk = 0
  · exact ⟨_, by simp only [shifted, if_pos h0]; rfl, hf none (by rw [accept, if_neg hl, if_pos h0]; simp)⟩
  · refine ⟨_, by simp only [shifted, if_neg h0, val_bind]; rfl, hf _ ?_⟩
    rw [accept, if_neg hl, if_neg h0, expected_shifted hx hγ]
    simp [st, y]

omit hx hγ in
/-- Finalize without the test `y ^ l = 1`. -/
noncomputable def finalizeNoRoot (st : S.ClientState) (r : S.Response) : S.M (Option S.Outputs) := do
  let hc ← hash (.hc st.kid st.tag st.ct r.y (S.expected st r.y))
  if r.hc = some hc then
    some <$> forFin fun i => hash (.h2 st.kid st.tag (st.inputs i) (S.unblind st r.y i))
  else pure none

/-- Without that test, in a suite with check slots, a right bet is accepted for every `δ`. -/
theorem finalizeNoRoot_shifted (H : ∀ q, S.R q) (h0 : S.P.nChk ≠ 0) :
    ∃ r, (shifted kid tag ct (slotVals k x sel γ) δ (pattern sel δ)).val H = some r ∧
      (finalizeNoRoot ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩ r).val H =
        some (some fun i => H (.inl (.h2 kid tag (inputs i) (δ i * S.P.chi (k + x i))))) := by
  refine ⟨_, by simp only [shifted, if_neg h0, val_bind]; rfl, ?_⟩
  simp only [finalizeNoRoot, val_bind, val_hash, Option.bind_some]
  rw [expected_shifted hx hγ, unblind_shifted hx hγ, if_pos rfl, val_map, val_forFin (v := fun i => H (.inl (.h2 kid tag (inputs i) (δ i * S.P.chi (k + x i)))))
    fun i => rfl, Option.map_some]
end

end Sylvanite.Suite

namespace Sylvanite.Seeding
open Params _root_.Sylvanite.Comp Suite
variable {S : Suite} {Z : Seeding S} {H : ∀ q, Z.R q}

/-- The selector of a session is read from some tape. -/
theorem sel_mem {ck tag inputs rnd} {req : S.Request} {st : S.ClientState}
    (hb : (Z.blind ck tag inputs rnd).val H = some (some (req, st))) : ∃ t, st.sel = Z.sel t := by
  rw [blind, val_map, val_blindN] at hb
  generalize List.ofFn _ = ts at hb
  simp only [blindOn, val_bind, val_hash, Option.bind_some] at hb
  split at hb
  · have hx : (forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (inputs i))).val (induced H)
        = some fun i => S.H.toX (induced H (.inl (.h1 ck.kid tag (inputs i)))) :=
      val_forFin fun i => by simp
    simp only [val_bind, hx, Option.bind_some] at hb
    split_ifs at hb with h0
    · simp at hb
    rw [val_liftCl, val_firstSomeN_snd] at hb
    obtain ⟨t, -, hb⟩ := mem_of_val_firstSome hb
    simp only [blindAttempt] at hb
    split at hb
    · split at hb
      · simp only [val_bind, Option.bind_eq_some_iff] at hb
        obtain ⟨_ | π, -, hb⟩ := hb
        · simp at hb
        split_ifs at hb
        · simp at hb
          obtain ⟨-, rfl⟩ := hb
          exact ⟨t, rfl⟩
        · simp at hb
      · simp at hb
    · simp at hb
  · simp at hb

/-- What a server that holds the secrets `c` of the key sees in a request: the client's state, and
slot values `μ k + γ`. -/
theorem request_facts (hZ : Z.Supported) (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
    {c : S.P.KeyCoins} (hK : c.K2) {kid A tag inputs rnd} {req : S.Request} {st : S.ClientState}
    (hb : (Z.blind ⟨kid, ⟨c.pub A, A⟩⟩ tag inputs rnd).val H = some (some (req, st))) :
    ∃ h x sel γ, S.H.toH (induced H (.inl (.ht kid tag))) = some h ∧
      (∀ i, x i = S.H.toX (induced H (.inl (.h1 kid tag (inputs i)))) ∧ x i ≠ 0) ∧ (∀ j, γ j ≠ 0) ∧
      decrypt c.S req.ct = slotVals (S.P.tagKey c.k h) x sel γ ∧
      st = ⟨kid, tag, inputs, req.ct, sel, S.blindOf (S.slotX x sel) γ⟩ := by
  obtain ⟨h, x, sel, e, hh, hx, he, hct, hs, -, rfl⟩ := blindFacts hZ hb
  refine ⟨h, x, sel, _, hh, hx, (mem_encCoins he).2.1, funext fun j => ?_, rfl⟩
  rw [hct]
  exact decrypt_honest hB he hN hK (S.H.toH_short _ _ hh) (by rw [← hct]; exact hs) j

/-- **A server whose tag key is `-x` recognises the requests on `x`.** -/
theorem decrypt_eq_zero_iff (hZ : Z.Supported) (hN : S.P.NoWrap) {wMax βMax : ℕ}
    (hB : S.Bounded wMax βMax) {c : S.P.KeyCoins} (hK : c.K2) {kid A tag inputs rnd h}
    {req : S.Request} {st : S.ClientState}
    (hb : (Z.blind ⟨kid, ⟨c.pub A, A⟩⟩ tag inputs rnd).val H = some (some (req, st)))
    (hh : S.H.toH (induced H (.inl (.ht kid tag))) = some h) (i) :
    decrypt c.S req.ct (S.P.main i) = 0 ↔
      S.P.tagKey c.k h + S.H.toX (induced H (.inl (.h1 kid tag (inputs i)))) = 0 := by
  obtain ⟨h', x, sel, γ, hh', hx, hγ, hd, -⟩ := request_facts hZ hN hB hK hb
  obtain rfl := Option.some.inj (hh.symm.trans hh')
  rw [hd, slotVals_main i (hx i).2, ← (hx i).1]
  simp [hγ, (hx i).2]

end Sylvanite.Seeding
