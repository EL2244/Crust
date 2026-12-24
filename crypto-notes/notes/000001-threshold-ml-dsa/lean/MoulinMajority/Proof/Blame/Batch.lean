import MoulinMajority.Proof.Blame.Alike
import MoulinMajority.Proof.Blame.Early
import MoulinMajority.Proof.Blame.LateRule
import MoulinMajority.Proof.Packed.NameLoad
import MoulinMajority.Proof.Packed.NameMisfit
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z z' : St (later G g)} {m : CoordRuns G} {t : Task G} {o : Party G → OutputShares} {key : KeyInfo} {u : ℕ → Vals}
theorem Idle.free {d j c b} (h : Idle o d j c b m z.2.1) (hf : Free (strict G g) m z z') : Idle o d j c b m z'.2.1 :=
  h.imp (fun h => h.keep (spares_free hf) (List.Subset.refl _) h.1) fun h => h.keep (spares_free hf) (List.Subset.refl _) h.1
theorem signing_flies (i : Party G) (p : ReadyBatch) (ts msg) : ∃ s k, (signing t i p ts msg).run g = .send s k := ⟨_, _, rfl⟩
theorem loading_flies (i : Party G) (key word told) : ∃ s k, (openMaskedKey t i key word told).run g = .send s k := ⟨_, _, rfl⟩

theorem Finding.Holds.holdsIn {y : Finding G} (h : y.Holds t m) : y.HoldsIn t t.parties m := by
  simp only [HoldsIn, Task.sortedParties, ite_self]; exact h

theorem waves_rule (hG : G.Ok) (ok : t.Ok) (ho : Lined t o) (i : Party G) {S : Finset (Party G)} (hS : t.parties ⊆ S) {c : Party G → ℕ}
    {d : Transcript G} (hd : d.task = t) (n : ℕ) : ∀ {p signed m z}, (∀ j ∈ t.parties \ G.corrupt, Idle o d j (c j) (some p) m z.2.1) →
      Gives (strict G g) (signingSessions t i S c n p signed) m z fun y m' z' => Bad g key u z' ∨ m.Le m' ∧ ∀ x ∈ y.1, x.HoldsIn t S m' := by
  induction n with
  | zero => exact fun _ => Gives.pure (.inr ⟨.refl _, nofun⟩)
  | succ n ih =>
    intro p signed m z rest
    rw [signingSessions]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    split
    · rename_i ts msg _
      refine Gives.bind ((late_rule hG ok hS (fun _ => none) _ (door_wave (key := key) (u := u) ts msg hd fun j hj =>
        (rest j hj).free hf) (fun _ => alike_sign hG ok ho i p ts msg) (.inr (signing_flies ..)) fun y hy => ?_).mono
        fun y m₂ z₂ h => ?_)
      · cases hy; exact Nat.lt_succ_self _
      rcases h with bad | ⟨le, h⟩
      · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
      rcases y with y | ⟨b, c'⟩
      · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact h⟩)
      · refine Gives.bind (Gives.hear fun a' z₃ hf' => (ih fun j hj => Idle.free (.inr (h.2.1 j hj _ rfl)) hf').mono
          fun y m' z' h => h.imp_right fun h => ⟨le.trans h.1, h.2⟩)
    · exact Gives.pure (.inr ⟨.refl _, nofun⟩)

theorem batch_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S : List (Party G)} {key : KeyInfo} {K : Size}
    (ok : (Task.batch S.toFinset key K).Ok) (hz : Reached g z) (i : Party G) (hi : K.slots ≠ 0 → i ∈ (Task.batch S.toFinset key K).signers)
    (n : ℕ) (u : ℕ → Vals) :
    Gives (strict G g) (batch S i key K n) m z fun y m' z' => Bad g key u z' ∨
      m.Le m' ∧ ∀ x ∈ y.1, x.HoldsIn (Task.batch S.toFinset key K).afterCommit S.toFinset m' := by
  by_cases hk : K.slots = 0
  swap
  ·
    have hk' : (Task.batch S.toFinset key K).slots ≠ 0 := hk
    have okA := ok.after hG
    have hS : (Task.batch S.toFinset key K).afterCommit.parties ⊆ (Task.batch S.toFinset key K).parties := by
      rw [Task.after_old]; exact Task.keepers_subset _
    rw [batch, if_neg hk']
    refine Gives.bind (((earlyAll G _ (strict G g) _ m z hG hρ ⟨ok, _, _, _, rfl⟩ (glob hG hρ hz).sane key i hi).and
      (Name.early_misfit _ key _ {} {} 0 m z)).both reached_steady hz fun y m₁ z₁ h₁ ⟨⟨le, h⟩, mis⟩ => ?_)
    rcases y with y | ⟨κ, h', c⟩
    · refine Gives.pure (.inr ⟨le, fun x hx => ?_⟩)
      cases hx
      have e := mis y rfl
      simp only [Finding.HoldsIn, e, Option.isSome_none, Bool.false_eq_true, if_false, Task.after_home]
      exact h
    obtain ⟨o, d, hd, door⟩ := Name.door_load_packed hG hρ rfl ok hk' h₁ h.1 (hi hk) h.2 u
    refine Gives.bind ((late_rule hG okA hS some _ door (fun ho => alike_load hG okA ho i key _ κ.revealed)
      (.inr (loading_flies ..)) nofun).mono fun y m₂ z₂ h₂ => ?_)
    rcases h₂ with bad | ⟨le', h₂⟩
    · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
    rcases y with y | ⟨_ | p, c'⟩
    · exact Gives.pure (.inr ⟨le.trans le', fun x hx => by cases hx; exact h₂⟩)
    · exact Gives.pure (.inr ⟨le.trans le', nofun⟩)
    · obtain ⟨d', hd', rest⟩ := h₂.2.2 p rfl
      exact (waves_rule hG okA h₂.1 i hS (hd'.trans hd) n rest).mono fun y m' z' h => h.imp_right fun h =>
        ⟨(le.trans le').trans h.1, h.2⟩
  have ha : (Task.batch S.toFinset key K).afterCommit = .batch S.toFinset key K := Task.after_plain hk
  have hk' : (Task.batch S.toFinset key K).slots = 0 := hk
  rw [batch, ha, if_pos hk']
  refine Gives.bind ((earlyAll G _ (strict G g) _ m z hG hρ ⟨ok, _, _, _, rfl⟩ (glob hG hρ hz).sane key i (absurd hk)).both reached_steady hz
    fun y m₁ z₁ h₁ ⟨le, h⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact h.holdsIn⟩)
  obtain ⟨o, d, hd, door⟩ := door_load hG hρ rfl ok hk' h₁ h.1 h.2 u
  refine Gives.bind ((late_rule hG ok (Subset.refl _) some _ door (fun ho => alike_load hG ok ho i key _ κ.revealed)
    (.inr (loading_flies ..)) nofun).mono fun y m₂ z₂ h₂ => ?_)
  rcases h₂ with bad | ⟨le', h₂⟩
  · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
  rcases y with y | ⟨_ | p, c'⟩
  · exact Gives.pure (.inr ⟨le.trans le', fun x hx => by cases hx; exact h₂⟩)
  · exact Gives.pure (.inr ⟨le.trans le', nofun⟩)
  · obtain ⟨d', hd', rest⟩ := h₂.2.2 p rfl
    exact (waves_rule hG ok h₂.1 i (Subset.refl _) (hd'.trans hd) n rest).mono fun y m' z' h => h.imp_right fun h =>
      ⟨(le.trans le').trans h.1, h.2⟩
end MoulinMajority
