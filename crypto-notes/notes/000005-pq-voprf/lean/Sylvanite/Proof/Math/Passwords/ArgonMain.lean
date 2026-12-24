import Sylvanite.Proof.Math.Passwords.ArgonLeft
import Sylvanite.Proof.Math.Passwords.ArgonTwist
import Sylvanite.Proof.Math.Passwords.ArgonIdeal
import Sylvanite.Proof.Math.Passwords.ArgonBlind
/-! The raid's theorems with Argon2id as a random oracle. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Privacy
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {L : Loss} {lP : ℕ → ℝ≥0∞} {a c qH q : ℕ} {off : Bool} {g : ℕ} {p : ℝ≥0∞}
/-- The oracle queries of the game with the changed simulator. -/
abbrev tot (a c qH q : ℕ) : ℕ := rtotal (2 * a + 2) (2 * c) qH q

omit [AddCommGroup O] in
theorem hybrid_pr (b : Bool) (win : ∀ {K St SK}, α → Site K St SK → Prop) (π : Par) (E : α → Site Unit Unit Unit → Prop)
    (hw : ∀ x (s : Site ℕ ℕ ℕ), win x s ↔ E x s.view ∧ s.view.Within π)
    (A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α) :
    hybrid hard S X ver (raid shape rates b win).stretched A true =
      Pr ((ef.world ob blank).M.run (hybProg hard S X ver (raid shape rates b win).stretched A))
        fun o => E o.1 o.2.1.1.view ∧ o.2.1.1.view.Within π := by
  rw [hybrid, Model.run_map', ← pr_true_eq, Pr_map]
  simp [raid, Game.stretched, hw]

/-- The small terms of one direction: hiding, ties of Argon2id, clashes and nonces. -/
noncomputable def small (L : Loss) (lP : ℕ → ℝ≥0∞) (t q : ℕ) : ℝ≥0∞ :=
  hide L t q + (t : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits) + clash L lP t + (q : ℝ≥0∞) ^ 2 / 2 ^ 256

section
variable [Raid.Ver shape ver] (h : Setting ef ob blank S X L a c) (hP : CollP (ef.model blank) ob lP) (hp : Plain ef ob)
include h hP hp

theorem to_ideal {π : Par} {b} {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α} (hA : ABounded A qH q)
    (win : ∀ {K St SK}, α → Site K St SK → Prop) (E : α → Site Unit Unit Unit → Prop) :
    Pr ((ef.world ob blank).M.run (hybProg hard S X ver (raid shape rates b win).stretched A))
        (fun o => E o.1 o.2.1.1.view ∧ o.2.1.1.view.Within π) ≤
      Pr (runI ef ob blank (top ef ob blank hard S (codedSim ef ob blank X) ver shape rates π true b (lift A)))
        (fun o => ((E o.1.1 o.1.2.1.view ∧ o.1.2.1.view.Within π) ∧ ¬ o.1.2.aux.spent) ∨ ¬ o.1.2.aux.Good) +
        (tot a c qH q : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits) + hide L (tot a c qH q) q + clash L lP (tot a c qH q) := by
  have h1 := (left (hard := hard) (hard' := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) h hP hp hA win E).1
  have h2 := (twist_step (hard := hard) (S := S) (X := X) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) hp (lift A)
    fun o => E o.1 o.2.1.view ∧ o.2.1.view.Within π).1
  have h3 := (ideal₃ (hard' := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) h hp hA
    fun o => ((E o.1.1 o.1.2.1.view ∧ o.1.2.1.view.Within π) ∧ ¬ o.1.2.aux.spent) ∨ o.2).2
  exact h1.trans (add_le_add (h2.trans (h3.trans (add_le_add ((Pr_mono _ fun o _ e => by tauto).trans
    ((Pr_or _ _ _).trans (add_le_add le_rfl (clash_le (hard' := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) h hA)))) le_rfl))) le_rfl)

theorem guessing_hybrid {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) Bytes} (hA : ABounded A qH q) :
    hybrid hard S X ver (guessing shape rates off g p).stretched A true ≤
      p + twinErr L (g + 1) (tot a c qH q) + small L lP (tot a c qH q) q := by
  let π : Par := ⟨off, g, g + 1, p⟩
  rw [guessing, hybrid_pr _ _ π (fun x s => s.pw.map Prod.snd = some x) fun _ _ => by rw [Site.Within, fair_view]; rfl]
  refine (to_ideal h hP hp hA _ fun x s => s.pw.map Prod.snd = some x).trans ((add_le_add (add_le_add (add_le_add ((Pr_mono _ fun o _ e => ?_).trans
    (free_guess₃ (π := π) h hA some (.inl le_rfl))) le_rfl) le_rfl) le_rfl).trans (le_of_eq ?_))
  · exact e.imp_left fun e => ⟨e.2, _, rfl, e.1.1⟩
  · simp only [small, π]; ring

theorem forging_hybrid {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) Unit} (hA : ABounded A qH q) :
    hybrid hard S X ver (forging shape rates off g p).stretched A true ≤
      p + twinErr L g (tot a c qH q) + small L lP (tot a c qH q) q + q / 2 ^ num(digestBits) := by
  let π : Par := ⟨off, g, g, p⟩
  rw [forging, hybrid_pr _ _ π (fun _ s => s.forged) fun _ _ => by rw [Site.Within, fair_view]; rfl]
  refine (to_ideal h hP hp hA _ fun _ s => s.forged).trans ((add_le_add (add_le_add (add_le_add ((Pr_mono _ fun o _ e => ?_).trans
    ((Pr_or _ _ _).trans (add_le_add (free_guess₃ (π := π) h hA (fun _ => none) (.inr ⟨le_rfl, fun _ => rfl⟩))
      (forged₃ hA)))) le_rfl) le_rfl) le_rfl).trans (le_of_eq ?_))
  · exact e.elim (fun e => .inr ⟨e.1.1, e.2⟩) fun e => .inl (.inr e)
  · simp only [small, π]; ring

theorem sealed_le_hybrid {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) Bool} (hA : ABounded A qH q) (b b' : Bool) :
    hybrid hard S X ver (sealed shape rates off g p b).stretched A true ≤
      hybrid hard S X ver (sealed shape rates off g p b').stretched A true +
        (p + twinErr L g (tot a c qH q) + 2 * small L lP (tot a c qH q) q) := by
  let π : Par := ⟨off, g, g, p⟩
  have w : ∀ (x : Bool) (s : Site ℕ ℕ ℕ), (x ∧ s.Fair off g g p) ↔ (x = true ∧ s.view.Within π) :=
    fun _ _ => by rw [Site.Within, fair_view]
  rw [sealed, sealed, hybrid_pr _ _ π (fun x _ => x = true) w, hybrid_pr _ _ π (fun x _ => x = true) w]
  have l := (left (hard := hard) (hard' := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b') h hP hp hA
    (fun x s => x = true ∧ s.Fair off g g p) fun x _ => x = true).2
  have t := (twist_step (hard := hard) (S := S) (X := X) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b') hp (lift A)
    fun o => o.1 = true ∧ o.2.1.view.Within π).2
  have i := (ideal₃ (hard' := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b') h hp hA
    fun o => ((o.1.1 = true ∧ o.1.2.1.view.Within π) ∧ ¬ o.1.2.aux.spent) ∧ ¬ o.2).1
  have h4 := free_guess₃ (hard' := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) h hA (fun _ => none) (.inr ⟨le_rfl, fun _ => rfl⟩)
  have h5 := free_swap₃ (hard' := hard) (S := S) (X := X) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) hA b' (· = true)
  have back := (Pr_mono _ fun o _ e => (em o.2).symm.imp_left fun z => ⟨⟨⟨⟨e.1, (fair_view _).2 e.2.1⟩, e.2.2.1⟩, z⟩, e.2.2.2⟩).trans
    ((Pr_or _ _ _).trans (add_le_add (i.trans (add_le_add (((Pr_mono _ fun o _ e => e.1).trans t).trans l) le_rfl))
      (clash_le (hard' := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b') h hA))) |> h5.trans ∘ (add_le_add · le_rfl)
  refine (to_ideal h hP hp hA _ fun x _ => x = true).trans ((add_le_add (add_le_add (add_le_add ((Pr_mono _ fun o _ e => ?_).trans
    ((Pr_or _ _ _).trans (add_le_add back ((Pr_mono _ fun o _ => Or.inr).trans h4)))) le_rfl) le_rfl) le_rfl).trans
    (le_of_eq ?_))
  · exact (em o.1.2.aux.Good).imp_left fun z => (e.resolve_right (not_not.2 z)).elim fun e s => ⟨e.1, (fair_view _).1 e.2, s, z⟩
  · simp only [small, hide, clash, π]; ring

end

end Sylvanite.Pw.Raid.Argon
