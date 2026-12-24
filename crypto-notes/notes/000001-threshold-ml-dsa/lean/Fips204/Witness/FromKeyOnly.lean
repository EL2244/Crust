import Fips204.FromKeyOnly
import Fips204.Proof.RoundTrips
import Common.KeyOnly.Main
import Common.Tools.Calls
import Common.Tools.Norm
/-! # The step from key-only forgery, at two forgers
One forger holds the key, since work is not counted, and signs strings that Algorithms 2 and 3 never form. The other hands in an empty signature. -/
noncomputable section
namespace Fips204.Witness
open Common Common.Ladder Classical

/-- A short preimage of t, where there is one. -/
def keyBehind (k : (Rho × Mat) × Vec 6 Fq) : World.rom.Prog Common.Pair :=
  pure (if h : ∃ s : Common.Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image k.1.2 s = k.2 then h.choose else 0)
/-- Signs a random string that begins with 255. -/
def holder : KeyOnly .rom := KeyOnly.signWith .rom [255] (2 ^ 17) keyBehind
/-- Hands in an empty signature. -/
def idle : KeyOnly .rom := fun _ => pure ([], ⟨[], 0, fun _ => false⟩)
/-- A key-only forger with under `2^19` calls never outputs a string of Algorithms 2 and 3, and the forger built on it wins against these
two nearly always. The forger built on an idle one never wins. -/
def BothEnds : Prop := (∀ k, Law.Calls (fun _ => true) (holder k) (2 ^ 19) ∧ Law.Spends (fun _ => false) (holder k) 0 fun r _ => ¬ Formed r.1) ∧
  ∀ τ : Target, 1 - 1 / 2 ^ 170 ≤ τ.chance holder ∧ τ.chance idle = 0

section
variable {Q Q' α σ : Type} {A : Q → Type} {A' : Q' → Type} {P : α → Prop} {p : Prog Q A α}
theorem leaves_via (h : Leaves P p) (g : (x : Q) → Prog Q' A' (A x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (h r)
theorem leaves_serve (h : Leaves P p) (g : (x : Q) → σ → Prog Q' A' (A x × σ)) (s) : Leaves (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r.1 (h r.1) r.2
theorem pr_never (E : Env Q A) {p : Prog Q A Prop} (h : Leaves Not p) : E.Pr p = 0 := by
  have z (s) : win E.answer p s = 0 := win_eq_zero _ fun r hr => lawWith_leaves h s r hr
  simp only [pr_eq, z, mul_zero, tsum_zero, ENNReal.toReal_zero]
end
theorem sure {α β : Type} (μ : PMF α) (χ : PMF β) (F : α → β → Prop) (h : ∀ a, ∀ s ∈ χ.support, F a s) :
    World.rom.Pr (.draw μ fun a => .draw χ fun s => .ret (F a s)) = 1 := by
  refine (World.rom_pr _).trans ((congrArg ENNReal.toReal (?_ : Rename.ev _ _ = 1)).trans ENNReal.toReal_one)
  exact (Rename.ev_draw ..).trans ((mean_congr _ fun a _ => (Rename.ev_draw ..).trans ((mean_congr _ fun s hs =>
    (PMF.pure_apply ..).trans (if_pos (eq_true (h a s hs)).symm)).trans (mean_const _ 1))).trans (mean_const _ 1))
theorem holder_eq (k) : ∃ s, holder k = .draw (LowBits.message [255]) fun m =>
    (fun σ => (m, σ.getD ⟨[], 0, fun _ => false⟩)) <$> (Stock.sign call 55 (2 ^ 17) k.1 s m : P _) := ⟨_, rfl⟩
theorem holder_calls (k) : Law.Calls (fun _ => true) (holder k) (2 ^ 19) := by
  obtain ⟨s, e⟩ := holder_eq k
  rw [e]
  exact fun m _ => Law.calls_map.2 (Law.calls_mono (law_calls (Prog.Calls.sign (k := 1) (fun _ => Prog.Calls.call_one _) ..)) (by norm_num))
theorem short_sig (s : Sig) (h : s.ct = []) : (encodeSig s).length ≠ ml65.sigLen := by
  have b := zWidth (p := ml65) (.inr (.inl rfl))
  have m := length_flatMap_const (ofVec (centred s.z)).toList (bitPack · (ml65.gamma1 - 1) ml65.gamma1) _ fun w => by
    rw [bitPack_length, b.1]
  rw [Vector.length_toList] at m
  rw [encodeSig, sigEncode, List.length_append, List.length_append, m, h, hintBitPack_length, Params.sigLen]
  decide
set_option exponentiation.threshold 600 in
theorem bothEnds : BothEnds := by
  refine ⟨fun k => ⟨holder_calls k, ?_⟩, fun τ => ⟨?_, ?_⟩⟩
  · obtain ⟨s, e⟩ := holder_eq k
    rw [e]; intro m hm
    have n : ¬ Formed m := by
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
      exact limitIsNeeded.2 _
    beta_reduce
    generalize (Stock.sign call 55 (2 ^ 17) k.1 s m : P _) = u
    exact spends_result (P := fun r : Bytes × Sig => ¬ Formed r.1) (Hop.leaves_map (P := fun r : Bytes × Sig => ¬ Formed r.1) u fun _ => n)
  · have one : KeyOnly.recovery .rom Stock.key keyBehind = 1 := by
      refine sure (unif _) Stock.key _ fun a s hs => ?_
      have e : ∃ s' : Common.Pair, size s'.1 ≤ 4 ∧ size s'.2 ≤ 4 ∧ image a.2 s' = image a.2 s :=
        ⟨s, (Stock.key_short hs).1, (Stock.key_short hs).2, rfl⟩
      simp only [dif_pos e]; exact e.choose_spec
    have r := Common.KeyOnly.recovered_key_forges.1 Stock.key [255] (2 ^ 17) keyBehind fun _ => Stock.key_short
    have f := Common.KeyOnly.stock_signer_answers.2 [255]
    have j := (fromKeyOnly τ holder _ holder_calls).1
    have z := (keyOnlySize τ (2 ^ 19)).2
    have e : World.rom.nma true Stock.key 55 (KeyOnly.signWith .rom [255] (2 ^ 17) keyBehind) = World.rom.nma65 true holder := rfl
    rw [one, e] at r
    have t : (2.001 : ℝ) * (2 ^ 19 : ℕ) / 2 ^ 256 + 1 / 2 ^ 179 + 1 / 2 ^ 171 ≤ 1 / 2 ^ 170 := by norm_num
    rw [sub_le_iff_le_add]
    exact (r.trans (add_le_add (j.trans (add_le_add le_rfl z)) f)).trans ((add_assoc ..).trans_le (add_le_add le_rfl t))
  · have l0 (k) : Leaves (fun r => r.2.ct = []) (LowBits.reduce .rom [0, 0] τ.S (2 ^ 38) (LowBits.silent .rom (emptyContext idle)) k) :=
      Hop.leaves_bind (Hop.leaves_true _) fun _ _ => leaves_via (P := fun r : Bytes × Sig => r.2.ct = []) (by exact fun _ => rfl) _
    have l1 (G k) : Leaves (fun r => r.2.length ≠ ml65.sigLen) (probing [0, 0] τ.S G τ.b (LowBits.silent .rom (emptyContext idle)) k) :=
      Hop.leaves_bind (leaves_via (leaves_via (l0 _) _) _) fun r h => short_sig r.2 h
    have l (G k) : Leaves (fun r => r.2.length ≠ ml65.sigLen) (τ.forger idle G k) :=
      Hop.leaves_bind (leaves_via (l1 G k) _) fun _ h => h
    have z (G) : outerChance false false G τ.b (τ.forger idle G) = 0 := by
      have n (T) : (Env.fixed T).Pr (outerGame false (xofOf T G) τ.b (standard false G τ.b T).keygen (τ.forger idle G)) = 0 := by
        refine pr_never _ (Hop.leaves_bind (Hop.leaves_true _) fun k _ => Hop.leaves_bind (leaves_serve (l G _) _ _) ?_)
        rintro ⟨⟨⟨ctx, M | ⟨n, d⟩⟩, s⟩, log⟩ h ⟨v, -⟩ <;>
          simp only [Outer.Verifies, verify, hashVerify, verifyInternal, verifyMu, if_pos (Or.inr h)] at v <;>
          split_ifs at v <;> cases v
      simp only [outerChance, n, ENNReal.ofReal_zero, MeasureTheory.lintegral_zero, ENNReal.toReal_zero]
    simp only [Target.chance, z, ENNReal.ofReal_zero, mean_const, ENNReal.toReal_zero]
end Fips204.Witness
