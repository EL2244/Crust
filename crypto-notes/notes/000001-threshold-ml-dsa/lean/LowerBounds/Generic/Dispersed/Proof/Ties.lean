import LowerBounds.Generic.Dispersed.Proof.Decode
import LowerBounds.Generic.Dispersed.Proof.Standard
import LowerBounds.Generic.Dispersed.Proof.Tables
import LowerBounds.Generic.Dispersed.Proof.Tools
/-! # The ties to the standard's interface, the test `Signed`, and a passed loop bound -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal

theorem isInterface : IsInterface := by
  intro X b pk sk M ctx σ h msg
  have hf : Formatted msg := ⟨ctx, M, h, rfl⟩
  refine ⟨hf, ?_, ?_⟩
  · refine (if_pos hf).trans ?_
    refine congrArg (Prog.draw _) (funext fun rnd => congrArg Prog.ret ?_)
    simp only [Fips204.sign, if_neg (not_lt.2 h)]
    generalize Fips204.signInternal _ _ _ _ _ _ = r
    cases r <;> rfl
  · show Prog.ret (_ ∧ _) = Prog.ret _
    congr 1
    simp only [Fips204.verify, if_neg (not_lt.2 h), hf, and_true]
    generalize Fips204.verifyInternal _ _ _ _ _ _ = r
    rcases r with _ | r <;> simp

theorem toRaw : ToRaw := by
  intro X b B B'
  refine ⟨?_, fun pk n h => (Prog.Calls.via (k := 1) (fun x => ?_) h).mono (by simp)⟩
  swap
  · rcases x with e | m
    · exact e.elim
    · dsimp only; split_ifs
      exacts [Prog.Calls.call_one _, Prog.Calls.pure _ _]
  let Γ := Fips204.Fixed.standardAt X b false
  let R : Empty ⊕ Bytes → Type := Two (fun _ : Empty => Unit) fun _ => Option Bytes
  let one : Bytes → (x : Empty ⊕ Bytes) → List (Bytes × Option Bytes) → Game (R x × List (Bytes × Option Bytes)) :=
    (only (standard X b) Formatted).oracle
  let two : Bytes → (x : Empty ⊕ Bytes) → List (Bytes × Option Bytes) → Game (R x × List (Bytes × Option Bytes)) := Γ.oracle
  let g : (x : Empty ⊕ Bytes) → Prog (Empty ⊕ Bytes) R (R x) := fun
    | .inl e => e.elim
    | .inr msg => if Formatted msg then call (R := R) (.inr msg) else pure none
  let kg : Game ((Bytes × Vector Fips204.R 6) × Bytes) := Γ.keygen
  let valid : Bytes → Bytes → Bytes → Prop := fun pk m s => Fips204.verifyInternal Fips204.ml65 X b pk m s = some true
  show Env.closed.Pr (kg >>= fun k => (B k.1).serve (one k.2) [] >>= fun r =>
      pure ((valid k.1.1 r.1.1 r.1.2 ∧ Formatted r.1.1) ∧ (r.1.1, some r.1.2) ∉ r.2)) ≤
    Env.closed.Pr (kg >>= fun k => ((B k.1).via g).serve (two k.2) [] >>= fun r =>
      pure (valid k.1.1 r.1.1 r.1.2 ∧ (r.1.1, some r.1.2) ∉ r.2))
  rw [pr_closed, pr_closed]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) ?_
  simp only [mean_lawWith_seq, lawWith_nil kg, mean_map, serve_via, mean_lawWith_serve, mean_lawWith_pure]
  refine mean_mono _ fun k _ => ?_
  refine mean_rel_le (fun s s' => ∀ x ∈ s'.1, x ∈ s.1) ?_ (fun a s s' h => ind_mono fun ⟨h1, h2⟩ => ⟨h1.1, fun hm => h2 (h _ hm)⟩)
    _ (by simp)
  rintro (e | m) ⟨l, _⟩ ⟨l', _⟩ hl ψ ψ' hψ
  · exact e.elim
  let sg : Game (Option Bytes) := Γ.sign k.2 m
  by_cases hf : Formatted m
  · have e1 : one k.2 (.inr m) l = (fun s => (s, (m, s) :: l)) <$> sg :=
      congrArg (fun p : Game (Option Bytes) => (fun s => (s, (m, s) :: l)) <$> p) (if_pos hf)
    have e2 : (g (.inr m)).serve (two k.2) l' = (fun s => (s, (m, s) :: l')) <$> sg := by
      simp only [g, if_pos hf]; exact serve_call _ _ _
    simp only [under, e1, e2, mean_map, mean_lawWith_map]
    exact mean_mono _ fun a _ => hψ _ _ _ fun x hx => (List.mem_cons.1 hx).elim (· ▸ List.mem_cons_self)
      fun hx => List.mem_cons_of_mem _ (hl x hx)
  · have e1 : one k.2 (.inr m) l = pure (none, (m, none) :: l) :=
      congrArg (fun p : Game (Option Bytes) => (fun s => (s, (m, s) :: l)) <$> p) (if_neg hf)
    have e2 : (g (.inr m)).serve (two k.2) l' = pure (none, l') := by simp only [g, if_neg hf]; rfl
    simp only [under, e1, e2, mean_map, mean_lawWith_pure]
    exact hψ _ _ _ fun x hx => List.mem_cons_of_mem _ (hl x hx)

theorem signedTests : SignedTests := by
  intro S F ω C given msg
  cases h : ω.named
  · simp only [Wrap.Signed, Wrap.Covers, h, Bool.false_eq_true, if_false]
    exact ⟨fun ⟨A, hA, hk⟩ => hA.trans (card_le_card fun i hi => by simpa using hk i hi),
      fun hT => ⟨_, hT, fun i hi => by simpa using hi⟩⟩
  · simp only [Wrap.Signed, Wrap.Covers, h, if_true]
    constructor
    · rintro ⟨A, hA, hk⟩
      by_cases hs : A ⊆ C
      · exact .inl (hA.trans (card_le_card hs))
      · obtain ⟨i, hi, hC⟩ := not_subset.1 hs
        exact .inr ⟨(i, msg, A), (hk i hi).resolve_left hC, hA, hk⟩
    · rintro (hT | ⟨x, _, hA, hk⟩)
      · exact ⟨C, hT, fun i hi => .inl hi⟩
      · exact ⟨x.2.2, hA, hk⟩

theorem failsRefused : FailsRefused := by
  intro X b F _ _ ρ E φ B' W h0 hs hd d dk sk key good sh hsh msg hm a ha e A hA hσ
  refine ⟨?_, fun pk => (standardFits X b).2 (pk, Vector.replicate 6 (Vector.replicate 256 0)) _⟩
  rw [signs _ F ρ E φ B' W hs hd d dk sk key good sh hsh msg hm a ha e A hA, hσ, h0, Option.map_some]
  refine congrArg some (List.ext_getElem (by rw [List.length_ofFn, List.length_replicate]) fun i h1 h2 => ?_)
  rw [List.getElem_ofFn, List.getElem_replicate]
  exact hs.2.2

end LowerBounds.Generic.Dispersed
