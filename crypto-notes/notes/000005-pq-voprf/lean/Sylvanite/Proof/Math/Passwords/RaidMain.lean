import Sylvanite.Spec.Math.Passwords.RaidMain
import Sylvanite.Proof.Math.Passwords.RaidLogEq
import Sylvanite.Proof.Math.Passwords.RaidLogCount
import Sylvanite.Proof.Math.Passwords.RaidSync
import Sylvanite.Proof.Math.Passwords.RaidIdeal
import Sylvanite.Proof.Math.Passwords.RaidForge
import Sylvanite.Proof.Math.Passwords.RaidClash
import Sylvanite.Proof.Math.Passwords.RaidFree
import Sylvanite.Proof.Math.Passwords.Bridge
import Sylvanite.Proof.Math.Passwords.RaidLin
/-! The theorems for the raid, in the ideal world and for the scheme. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Privacy
open Harden (Par Setting CountedS Bounded)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {L : Loss} {lP : ℕ → ℝ≥0∞} {a c qH q : ℕ} {off : Bool} {g : ℕ} {p : ℝ≥0∞} {u : M.E ⊕ Bytes → ℕ}

theorem hybrid_raid (π : Par) (b : Bool) (win : ∀ {K St SK}, α → Site K St SK → Prop)
    (w : α → Site Unit Unit Unit → Bool → Prop) (hw : ∀ {St} x (s : Site ℕ St ℕ), win x s ↔ w x s.view s.failed)
    (A : Adv M Leak Op Op.Ans α) : hybrid hard S X ver (raid shape rates b win) A true =
      Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A)) fun o => win o.1 o.2.1 := by
  have := congrArg (fun m => Pr m fun o => w o.1 o.2.1 o.2.2) (logd_eq (S := S) (X := X) (hard := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (A := A) (b := b) win)
  simp only [hw]
  refine Eq.trans ?_ (this.trans (Pr_map ..))
  rw [hybrid, Model.run_map', ← pr_true_eq, Pr_map]
  refine Eq.trans ?_ (Pr_map ..).symm
  simp [raid, hw]

theorem fair_view {K St SK} (s : Site K St SK) {off g g' p} : s.view.Fair off g g' p ↔ s.Fair off g g' p := by
  have e : s.view.secrets.map Prod.fst = s.secrets.map Prod.fst := by simp [Site.view, Function.comp_def]
  simp only [Site.Fair, Site.guesses, e]; rfl

/-- The small terms: collisions, hiding the OPRF output and rw, and repeated nonces. -/
noncomputable def clash (L : Loss) (lP : ℕ → ℝ≥0∞) (T : ℕ) : ℝ≥0∞ := L.coll T + lP T + L.search T (1 / 2 ^ num(digestBits))
noncomputable def hide (L : Loss) (T q : ℕ) : ℝ≥0∞ := 2 * L.keys T (4 * q) (1 / 2 ^ num(digestBits))
noncomputable def nonces (q : ℕ) : ℝ≥0∞ := (q : ℝ≥0∞) ^ 2 / 2 ^ 256

theorem told_linear (E : α → Site Unit Unit Unit → Prop) (b) : (told shape rates off g p E b).Linear :=
  raid_linear shape rates _ _ fun _ _ _ _ s => and_congr
    (by rw [show (s.map _ _ _).view = s.view by simp [Site.view, Site.map, Function.comp_def]]) (Site.fair_map ..)

section
variable [Ver shape ver] (h : Setting ef ob blank S X L a c u) (hP : CollP (ef.model blank) ob lP)
include h hP

/-- From the game with the record to private cells. -/
theorem to_ideal {π : Par} {b} {A : Adv M Leak Op Op.Ans α} (ho : π.offline → CountedS ef ob blank X)
    (hA : Bounded A qH q u) (E : α → Site Unit Unit Unit → Prop) :
    Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A)) (fun o => E o.1 o.2.1.view ∧ o.2.1.Within π) ≤
      Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b A))
        (fun o => ((E o.1 o.2.1.view ∧ o.2.1.Within π) ∧ ¬ o.2.aux.spent) ∨ ¬ o.2.aux.Good) +
        hide L (rtotal a c qH q) q + clash L lP (rtotal a c qH q) := by
  have s := sync_up (S := S) (X := X) (hard := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (A := A) (b := b) fun x s => E x s ∧ s.Within π
  simp only [Site.Within, fair_view] at s
  refine le_trans (Pr_mono _ fun o ho' e => ?_) ((Pr_or _ _ _).trans (add_le_add
    (s.trans (ideal_close h (fun e => (ho e).1) hA _).2) (clash_le h hP hA)))
  by_cases t : o.2.aux.Clash
  · exact .inr t
  · exact .inl ⟨e, not_spent h.one ho o ho' e.2, t⟩

variable (ho : off → CountedS ef ob blank X)
include ho

theorem guessing_hybrid {A : Adv M Leak Op Op.Ans Bytes} (hA : Bounded A qH q u) :
    hybrid hard S X ver (guessing shape rates off g p) A true ≤ p + twinErr L (g + 1) (rtotal a c qH q) + nonces q +
      hide L (rtotal a c qH q) q + clash L lP (rtotal a c qH q) := by
  let π : Par := ⟨off, g, g + 1, p⟩
  rw [guessing, hybrid_raid π _ _ (fun x s _ => s.pw.map Prod.snd = some x ∧ s.Fair off g (g + 1) p)
    fun _ _ => by rw [fair_view]; rfl]
  refine (to_ideal (π := π) h hP ho hA fun x s => s.pw.map Prod.snd = some x).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  refine le_trans (Pr_mono _ fun o _ e => ?_) (free_guess (π := π) h hA some (.inl le_rfl))
  exact e.imp_left fun e => ⟨e.2, _, rfl, e.1.1⟩

theorem forging_hybrid {A : Adv M Leak Op Op.Ans Unit} (hA : Bounded A qH q u) :
    hybrid hard S X ver (forging shape rates off g p) A true ≤ p + twinErr L g (rtotal a c qH q) + nonces q +
      q / 2 ^ num(digestBits) + hide L (rtotal a c qH q) q + clash L lP (rtotal a c qH q) := by
  let π : Par := ⟨off, g, g, p⟩
  rw [forging, hybrid_raid π _ _ (fun _ s _ => s.forged ∧ s.Fair off g g p) fun _ _ => by rw [fair_view]; rfl]
  refine (to_ideal (π := π) h hP ho hA fun _ s => s.forged).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  refine le_trans (Pr_mono _ fun o _ e => ?_) ((Pr_or _ _ _).trans (add_le_add
    (free_guess (π := π) h hA (fun _ => none) (.inr ⟨le_rfl, fun _ => rfl⟩)) (forged_le hA)))
  exact e.elim (fun e => .inr ⟨e.1.1, e.2⟩) fun e => .inl (.inr e)

theorem told_hybrid {A : Adv M Leak Op Op.Ans α} (hA : Bounded A qH q u) (E) (b b' : Bool) :
    hybrid hard S X ver (told shape rates off g p E b) A true ≤
      hybrid hard S X ver (told shape rates off g p E b') A true + (p + twinErr L g (rtotal a c qH q) +
        2 * (nonces q + hide L (rtotal a c qH q) q + clash L lP (rtotal a c qH q))) := by
  let π : Par := ⟨off, g, g, p⟩
  have he : π.offline → IsEmpty ef.E := fun e => (ho e).1
  have w : ∀ {St} (x : α) (s : Site ℕ St ℕ), (E x s.view ∧ s.Fair off g g p) ↔ (E x s.view ∧ s.view.Fair off g g p) :=
    fun _ _ => by rw [fair_view]
  rw [told, told, hybrid_raid π _ _ (fun x s _ => E x s ∧ s.Fair off g g p) w,
    hybrid_raid π _ _ (fun x s _ => E x s ∧ s.Fair off g g p) w]
  have h1 := to_ideal (hard := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) h hP ho hA E
  have h3 := free_guess (hard := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) h hA (fun _ => none) (.inr ⟨le_rfl, fun _ => rfl⟩)
  have h4 := free_swap_view (S := S) (X := X) (hard := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) hA b' E
  have h5 := (ideal_close (hard := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b') h he hA fun o => E o.1 o.2.1.view ∧ o.2.1.Within π ∧ ¬ o.2.aux.spent).1
  have h6 := sync_down (S := S) (X := X) (hard := hard) (ver := ver) (shape := shape) (rates := rates) (π := π) (A := A) (b := b') fun x s => E x s ∧ s.Within π
  simp only [Site.Within, fair_view] at h6
  have h7 : Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b A))
      (fun o => ((E o.1 o.2.1.view ∧ o.2.1.Within π) ∧ ¬ o.2.aux.spent) ∨ ¬ o.2.aux.Good) ≤ _ :=
    (Pr_mono _ fun o _ e => by tauto).trans ((Pr_or _ _ _).trans (add_le_add h4 ((Pr_mono _ fun o _ => .inr).trans h3)))
  have h8 : Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b' A))
      (fun o => E o.1 o.2.1.view ∧ o.2.1.Within π ∧ ¬ o.2.aux.spent ∧ o.2.aux.Good) ≤
      Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b' A)) (fun o => E o.1 o.2.1.view ∧ o.2.1.Within π) +
        clash L lP (rtotal a c qH q) + hide L (rtotal a c qH q) q :=
    ((Pr_mono _ fun o _ e => by tauto).trans h5).trans (add_le_add
      ((Pr_mono _ fun o _ e => ⟨⟨e.1.1, e.1.2.1⟩, e.1.2.2⟩).trans (h6.trans ((Pr_or _ _ _).trans
        (add_le_add le_rfl (clash_le h hP hA))))) le_rfl)
  refine h1.trans ((add_le_add (add_le_add (h7.trans (add_le_add (add_le_add h8 le_rfl) le_rfl)) le_rfl)
    le_rfl).trans (le_of_eq ?_))
  simp only [nonces, π, Site.Within]
  generalize (q : ℝ≥0∞) ^ 2 / 2 ^ 256 = d
  ring

theorem sealed_le_hybrid {A : Adv M Leak Op Op.Ans Bool} (hA : Bounded A qH q u) (b b' : Bool) :
    hybrid hard S X ver (sealed shape rates off g p b) A true ≤
      hybrid hard S X ver (sealed shape rates off g p b') A true + (p + twinErr L g (rtotal a c qH q) +
        2 * (nonces q + hide L (rtotal a c qH q) q + clash L lP (rtotal a c qH q))) :=
  told_hybrid h hP ho hA (fun x _ => x = true) b b'

omit ho in
theorem failing_hybrid {A : Adv M Leak Op Op.Ans Unit} (hA : Bounded A qH q u) :
    hybrid hard S X ver (failing shape rates) A true ≤ clash L lP (rtotal a c qH q) := by
  let π : Par := ⟨false, 0, 0, 0⟩
  rw [failing_eq, hybrid_raid π _ _ (fun _ _ f => f) fun _ _ => Iff.rfl]
  refine le_trans (Pr_mono _ fun o _ e => ?_) ((Pr_or _ _ _).trans (add_le_add (failed_clash h.one).le
    (clash_le (π := π) h hP hA))) |>.trans (zero_add _).le
  by_cases t : o.2.aux.Clash
  exacts [.inr t, .inl ⟨e, t⟩]

end

end Sylvanite.Pw.Raid
