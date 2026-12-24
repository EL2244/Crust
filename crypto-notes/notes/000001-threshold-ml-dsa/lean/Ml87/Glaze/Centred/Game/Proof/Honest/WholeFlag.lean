import Ml87.Glaze.Centred.Game.Proof.Honest.Marked
import Ml87.Glaze.Game.Proof.Argument.HidesTools
import Ml87.Glaze.Centred.Game.Proof.Argument.Sides
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Centred.Game.Proof.Honest.WholeFlag` at the constants of ML-DSA-87.
/-! # The honest run over the argument: the game is a direct run with a flag -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

/-- The flag is set with a chance of at most `tiny` for each member and block. -/
def FlagRare : Prop := ∀ (Γ : Setting) (J : Job Γ) last bad pub (w : Whole (scheme₃ Γ)) T,
  (∀ i, Tidy J.B.K (w.1 i).1.1.2.1) → (∀ t q v n, T (.inr (.inr (.finish t q v n))) = none) → Mostly (fun r => ¬ r.1.1.2) (#J.S * J.B.blocks * tiny)
    (lawWith (ro laws₃) ((lead₃ J pub last).serve (directing bad ((scheme₃ Γ).step · 0) J.S) w) T)

/-- Couplings at the tables in the supports give a coupling under random oracles. -/
theorem cpl_lazy {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {Rel : α → β → Prop} {p : Prog Z V α} {q : Prog Z V β}
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → Cpl Rel (fixed g p) (fixed g q)) :
    Cpl Rel (lazy ν p fun _ => none) (lazy ν q fun _ => none) := fun F F' h1 hF => by
  let ν' (z : Z) : PMF (ν z).support := (ν z).bindOnSupport fun a ha => .pure ⟨a, ha⟩
  have law (z : Z) : ν z = (ν' (id z)).map Subtype.val := by
    simp only [ν', id, PMF.map, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport, PMF.pure_bindOnSupport, Function.comp,
      PMF.bindOnSupport_pure]
  have : ∀ z, Countable (ν z).support := fun z => (ν z).support_countable.to_subtype
  have e {γ : Type} (p : Prog Z V γ) : lazy ν p (fun _ => none) = _ :=
    (lazy_renamed ν (V' := fun z => (ν z).support) injective_id (fun _ => Subtype.val) law p fun _ => none).symm
  rw [e p, e q, one_mul, add_zero]
  refine Argument.lazy_le_of_support _ _ _ _ _ fun g _ => ?_
  simpa only [fixed_renamed, one_mul, add_zero, id] using h _ (fun z => (g z).2) F F' h1 hF

/-! ## The model allows each step -/
section Allowed
variable {M₂ : Model (scheme₂ Γ)} {M₃ : Model (scheme₃ Γ)} {S : Finset (Party Γ.ρ)}
  (hM : ∀ w i x, M₂.allows (plainLog w) i 0 (x.map id (·.1)) → M₃.allows w i 0 x)
theorem fine_map {O RO} {𝒮 : Scheme (types Γ) O RO} {M : Model 𝒮} (f : α → β) {p : Prog (Act 𝒮) Act.Ans α} {I} :
    Fine M S (f <$> p) I ↔ Fine M S p I := by
  induction p generalizing I with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih =>
    cases x with
    | round x => exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun y => ih y
    | _ => exact forall_congr' fun y => ih y
include hM in
theorem fine_opened {p : Prog (Act (scheme₂ Γ)) Act.Ans α} {I I₃} (h : Fine M₂ S p I) (hI : ∀ w, I₃ w → I (plainLog w)) (m) :
    Fine M₃ S (p.serve opened m) I₃ := by
  induction p generalizing I I₃ m with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) hI m
  | ask x k ih =>
    rcases x with (y | y) | y | x
    · exact fun v => ih v (h v) hI m
    · exact fun v => ih v (h v) hI m
    · cases y <;> first | exact fun v => ih v (h v) hI m | exact ih () (h ()) hI m
    obtain ⟨I', ⟨Inv, first, last, skip, free⟩, h⟩ := h
    have back : (x.map id (·, m)).map id (·.1) = x := by cases x <;> rfl
    refine ⟨fun w => I' (plainLog w), ⟨fun k w => Inv k (plainLog w), fun w e => first _ (hI w e), fun _ => last _, fun k _ => skip k _,
      fun i hi w e => ⟨⟨hM _ _ _ (back.symm ▸ (free i hi _ e).1.1), fun l t ⟨o, n, s⟩ => (free i hi _ e).1.2 (by cases x <;> exact l) t
        ⟨o.1, n, List.mem_map_of_mem s⟩⟩, fun o n => ?_⟩⟩, fun y => ih _ (h _) (fun _ => id) _⟩
    have := (free i hi _ e).2 o.1 n
    rwa [← back] at this
end Allowed
theorem marked_opened (p : Prog (Act (scheme₂ Γ)) Act.Ans α) (m) : (fun r => (r.1, r.2.1)) <$> p.serve marked m = p.serve opened m.1 :=
  serve_abs Prod.fst (fun _ _ => by rw [marked, Functor.map_map]; exact id_map _) p m
/-- The model allows each round of the coordinator, with or without the flag. -/
theorem fine_lead₃ {J : Job Γ} {Qa Qs Qr} (fit : J.Fits Qa Qs) (cap : #J.S ≤ Qr) (pub last) :
    let new (w : Log (scheme₃ Γ)) := ∀ i r x o n, .step i r x o n ∉ w.events
    Fine (model₃ Γ Qa Qs Qr) J.S ((J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none) new ∧
      Fine (model₃ Γ Qa Qs Qr) J.S (lead₃ J pub last) new := by
  intro new
  have one : Fine (model₃ Γ Qa Qs Qr) J.S ((J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none) new := by
    refine fine_opened (M₂ := model₂ Γ Qa Qs Qr) (fun _ _ _ => id) (fine_lead (step := step₂) (allows_model J fit cap) pub last)
      (fun w h i r x o n m => ?_) _
    obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m
    exacts [h _ _ _ _ _ m, nomatch e]
  exact ⟨one, (fine_map _).2 ((fine_map _).1 (marked_opened _ (fun _ => none, False) ▸ one))⟩

/-! ## The run as a program -/
variable (J : Job Γ) (last : Party Γ.ρ) (bad : Party Γ.ρ → Prop)
abbrev Table₄ (Γ : Setting) := (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Hashes₃ Γ y
abbrev Code₄ (Γ : Setting) := Prog (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ)
/-- Key, result and flag. -/
def flagged : Code₄ Γ ((Public × Option Sig) × Prop) := (scheme₃ Γ).setup >>= fun x =>
  (fun r => ((x.1.1, r.1.1), r.1.2)) <$> (lead₃ J x.1 last).serve (directing bad ((scheme₃ Γ).step · 0) J.S) x.2
theorem fixed_flagged (G : Table₄ Γ) : fixed G (flagged J last bad) = (fixed G (scheme₃ Γ).setup).bind fun x =>
    (lawWith (direct G bad ((scheme₃ Γ).step · 0) J.S) (lead₃ J x.1 last) x.2).map fun r => ((x.1.1, r.1.1), r.1.2) := by
  simp only [flagged, fixed_bind, fixed_map, fixed_serve, fixed_directing]
theorem play_flagged {Qa Qs Qr} (fit : J.Fits Qa Qs) (cap : #J.S ≤ Qr) (C : Finset (Party Γ.ρ)) (G : Table₄ Γ) :
    fixed G ((fun r => (r.2.log.pub.1, r.1)) <$> (model₃ Γ Qa Qs Qr).play C (J.network₃ last)) =
      fixed G (Prod.fst <$> flagged J last (· ∈ C)) := by
  refine (play_direct G C (code' := ((scheme₃ Γ).step · 0)) (fun _ => (ite_self _).symm) _ fun pub =>
    (fine_map _).2 (fine_lead₃ fit cap pub last).1).trans ?_
  rw [fixed_map, fixed_flagged, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [← marked_opened _ (fun _ => none, False)]
  simp only [lead₃, lawWith_map, PMF.map_comp]
  rfl
theorem flagged_rare (rare : FlagRare) : Mostly (¬ ·.2) (#J.S * J.B.blocks * tiny) (lazy laws₃ (flagged J last bad) fun _ => none) := by
  rw [lazy_eq_lawWith]
  refine .map ?_
  change Mostly _ _ (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => lawWith _ (_ <$> _) _)
  refine .seq fun a _ => .seq fun d _ => .seq fun K _ => ?_
  erw [lawWith_map]
  exact .map (rare Γ J last bad _ _ _ (fun _ _ _ => nofun) fun _ _ _ _ => rfl)
/-- The claim, from a coupling with the plain experiment. -/
theorem runs₃_of_cpl (rare : FlagRare) (h : ∀ (Γ : Setting) (J : Job Γ) last bad, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R.Tame → #J.S = (Γ.row J.B.row).T' →
    J.B.size < 2 ^ 16 → Γ.Δ.listed J.S J.B.row → last ∈ J.S → ¬ bad last → Cpl (fun r o => r.2 ∨ r.1 = o)
      (lazy laws₃ (flagged J last bad) fun _ => none) (lazy laws J.plain fun _ => none)) : Runs₃ := by
  intro Γ Qa Qs Qr C J last row sized tame fit cap hl good
  have e : (world Γ).env = .random laws := congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)
  have e₃ : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  have run := (Env.law_random laws₃ _).trans ((lazy_congr_fixed _ (play_flagged J last fit cap C)).trans
    (((lazy_eq_lawWith ..).trans (congrArg _ (lawWith_map ..))).trans (PMF.map_comp ..)))
  rw [e, e₃]
  refine (congrArg₂ statDist run (Env.law_random laws J.plain)).trans_le
    ((statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ h1 => ?_))
  have c := h Γ J last (· ∈ C) row sized tame fit.1 fit.2.1 fit.2.2.2.2 hl good (fun r => if r.2 then 0 else φ r.1) φ
    (fun r => by split_ifs; exacts [zero_le, h1 _]) fun r o e => by
      split_ifs with f; exacts [zero_le, (e.resolve_left f ▸ le_rfl)]
  have r := flagged_rare J last (· ∈ C) rare
  rw [one_mul, add_zero] at c
  have small : (#J.S * J.B.blocks * tiny : ℝ≥0∞) ≤ .ofReal (#J.S * J.B.blocks * 2⁻¹ ^ 369) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine mul_le_mul_right (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal Argument.tries_fail)) _
    rw [tiny, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  refine le_trans ?_ (add_le_add c (r.trans small))
  rw [lazy_eq_lawWith, mean_map, mean_map, mean_map]
  simp only [not_not]
  exact mean_le_add_bad _ (fun _ => h1 _) fun r _ f => (if_neg f).ge

end Glaze.Game.Run
