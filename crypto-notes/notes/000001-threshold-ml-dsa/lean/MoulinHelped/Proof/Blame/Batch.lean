import MoulinHelped.Proof.Blame.Alike
import MoulinHelped.Proof.Blame.Early
import MoulinHelped.Proof.Fast.NameShort
import MoulinHelped.Proof.Packed.NameLoad
import MoulinHelped.Proof.Packed.NameMisfit
import MoulinHelped.Proof.Packed.UpAfter
open MoulinMajority MoulinHelped.Fast MoulinHelped.Packed
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z z' : St (later G g)} {m : CoordRuns G} {t : Task G} {o : Party G → OutputShares} {key : KeyInfo} {u : ℕ → Vals}
theorem signing_flies (i : Party G) (p : ReadyBatch) (ts msg) : ∃ s k, (signing t i p ts msg).run g = .send s k := ⟨_, _, rfl⟩
theorem loading_flies (i : Party G) (key word told) : ∃ s k, (openMaskedKey t i key word told).run g = .send s k := ⟨_, _, rfl⟩

theorem Finding.Holds.holdsIn {y : Finding G} (h : y.Holds t m) : y.HoldsIn t t.parties m := by
  simp only [HoldsIn, Task.sortedParties, ite_self]; exact h

theorem Primed.free {d j c p} (h : Primed o d j c p m z.2.1) (hf : Free (strict G g) m z z') : Primed o d j c p m z'.2.1 :=
  h.imp (fun h => h.keep (spares_free hf) (List.Subset.refl _) h.1)
    fun ⟨hk, o₀, h⟩ => ⟨hk, o₀, h.keep (spares_free hf) (List.Subset.refl _) h.1⟩
theorem stocked_signing (i : Party G) (p : ReadyBatch) (ts : List ℕ) (msg : Bytes) :
    Stocked g (fun _ => (none : Option ReadyBatch)) (signing t i p ts msg) := by
  rw [signing_eq]
  intro r l
  refine stocked_bind _ fun z => ?_
  unfold signGv
  refine stocked_bind _ fun pick => stocked_bind _ fun _ => stocked_bind _ fun v => ?_
  unfold signAcc
  refine stocked_bind _ fun acc => ?_
  unfold signEnd
  exact stocked_bind _ fun _ => fun _ _ => trivial

theorem waves_rule (covers : Name.ShortCovers) (along : Name.AlongShort) (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅)
    (hk : (t.among t.signers).parties = t.signers) (ho : Lined t fun j => Function.update (o j) .part 0) (i : Party G)
    {S : Finset (Party G)} (hS : t.parties ⊆ S) {c : Party G → ℕ} {d : Transcript G} (hd : d.task = t) (n : ℕ) :
    ∀ {p signed m z}, (∀ j ∈ t.parties \ G.corrupt, Primed o d j (c j) p m z.2.1) →
      Gives (strict G g) (signingSessions t i S c n p signed) m z fun y m' z' => Bad g key u z' ∨ m.Le m' ∧ ∀ x ∈ y.1, x.HoldsIn t S m' := by
  induction n with
  | zero => exact fun _ => Gives.pure (.inr ⟨.refl _, nofun⟩)
  | succ n ih =>
    intro p signed m z rest
    rw [signingSessions]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    split
    · rename_i ts msg hw
      have hts : ∀ τ ∈ ts, p.image τ ≠ none := by
        rw [Option.filter_eq_some_iff] at hw
        have h2 := hw.2
        simp only [decide_eq_true_eq] at h2
        exact h2.2.2
      have rest₁ (j) (hj : j ∈ t.parties \ G.corrupt) : Primed o d j (c j) p m z₁.2.1 := (rest j hj).free hf
      by_cases hs : a.fast = true
      · rw [if_pos hs]
        refine Gives.bind (Gives.map ((Name.brief_rule hk i hS (fastSigning t i p ts msg)
          (Name.door_brief covers hk ts msg a.plus hd hts rest₁) (along G t g i p ts msg) (.inr ⟨_, _, rfl⟩)).mono
          fun y m₂ z₂ h => ?_))
        rcases y with _ | f
        · exact Gives.bind (Gives.hear fun a' z₃ hf' => (ih fun j hj => Primed.free (.inl (h.2.2 rfl j hj _ rfl)) hf').mono
            fun y m' z' h' => h'.imp_right fun h' => ⟨h.1.trans h'.1, h'.2⟩)
        · exact Gives.pure (.inr ⟨h.1, fun x hx => by cases hx; exact h.2.1 f rfl⟩)
      · rw [if_neg hs]
        refine Gives.bind ((late_rule hG ok hS (fun _ => none) (signing t i p ts msg) (door_wave (key := key) (u := u) ts msg hd hts rest₁) rfl
          (stocked_signing i p ts msg) (fun _ => alike_sign hG ok hn ho i p ts msg) (.inr (signing_flies ..)) fun y hy => ?_).mono
          fun y m₂ z₂ h => ?_)
        · cases hy; exact Nat.lt_succ_self _
        rcases h with bad | ⟨le, h⟩
        · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
        rcases y with y | ⟨b, c'⟩
        · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact h⟩)
        · exact Gives.bind (Gives.hear fun a' z₃ hf' => (ih fun j hj => Primed.free (.inl (h.2.1 j hj _ rfl)) hf').mono
            fun y m' z' h' => h'.imp_right fun h' => ⟨le.trans h'.1, h'.2⟩)
    · exact Gives.pure (.inr ⟨.refl _, nofun⟩)

theorem batch_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S : List (Party G)} {key : KeyInfo} {K : Size}
    (ok : (Task.batch S.toFinset key K).Ok) (hz : Reached g z) (i : Party G) (hi : K.slots ≠ 0 → i ∈ (Task.batch S.toFinset key K).holders)
    (n : ℕ) (u : ℕ → Vals) :
    Gives (strict G g) (batch S i key K n) m z fun y m' z' => Bad g key u z' ∨
      m.Le m' ∧ ∀ x ∈ y.1, x.HoldsIn (Task.batch S.toFinset key K).afterCommit S.toFinset m' := by
  have primed {t₀ : Task G} {o : Party G → OutputShares} {d' : Transcript G} {c' : Party G → ℕ} {p : ReadyBatch} {m₂ : CoordRuns G} {z₂ : St (later G g)}
      (e : d'.task = t₀) (rest : ∀ j ∈ t₀.parties \ G.corrupt, Rests (fun j => PostCommit.points o d' j (.done (some p))) d' j (c' j) (some p) m₂ z₂.2.1 ∨
        (j ∈ t₀.signers ∧ ∃ o₀, Rests o₀ d' j (c' j) none m₂ z₂.2.1)) :
      ∀ j ∈ t₀.parties \ G.corrupt, Primed (fun j => PostCommit.points o d' j (.done (some p))) d' j (c' j) p m₂ z₂.2.1 :=
    fun j hj => (rest j hj).imp id fun ⟨k, h⟩ => ⟨by rw [e]; exact k, h⟩
  have lined {t₀ : Task G} {o : Party G → OutputShares} {d' : Transcript G} {p : ReadyBatch} (ho : Lined t₀ o) :
      Lined t₀ fun j => Function.update (PostCommit.points o d' j (.done (some p))) .part 0 := by
    simpa only [PostCommit.points, Function.update_idem] using ho.part
  by_cases hk : K.slots = 0
  swap
  ·
    have hk' : (Task.batch S.toFinset key K).slots ≠ 0 := hk
    have okA := ok.after hG
    have hS : (Task.batch S.toFinset key K).afterCommit.parties ⊆ (Task.batch S.toFinset key K).parties := by
      rw [Task.after_old]; exact Task.holders_subset _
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
    have hn : (Task.batch S.toFinset key K).afterCommit.receivers = ∅ := by rw [Task.after_new]; rfl
    have hkp : ((Task.batch S.toFinset key K).afterCommit.among (Task.batch S.toFinset key K).afterCommit.signers).parties =
        (Task.batch S.toFinset key K).afterCommit.signers := by
      obtain ⟨K', e, -⟩ := Task.after_batch (t := Task.batch S.toFinset key K) rfl; rw [e]; rfl
    refine Gives.bind ((late_rule hG okA hS some (openMaskedKey _ i key _ κ.revealed) door hd (stocked_some _)
      (fun ho => alike_load hG okA hn ho i key _ κ.revealed) (.inr (loading_flies ..)) nofun).mono fun y m₂ z₂ h₂ => ?_)
    rcases h₂ with bad | ⟨le', h₂⟩
    · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
    rcases y with y | ⟨_ | p, c'⟩
    · exact Gives.pure (.inr ⟨le.trans le', fun x hx => by cases hx; exact h₂⟩)
    · exact Gives.pure (.inr ⟨le.trans le', nofun⟩)
    · obtain ⟨d', hd', rest⟩ := h₂.2.2 p rfl
      exact (waves_rule Name.shortCovers Name.alongShort hG okA hn hkp (lined h₂.1) i hS (hd'.trans hd) n
        (primed (hd'.trans hd) rest)).mono fun y m' z' h => h.imp_right fun h => ⟨(le.trans le').trans h.1, h.2⟩
  have ha : (Task.batch S.toFinset key K).afterCommit = .batch S.toFinset key K := Task.after_plain hk
  have hk' : (Task.batch S.toFinset key K).slots = 0 := hk
  rw [batch, ha, if_pos hk']
  refine Gives.bind ((earlyAll G _ (strict G g) _ m z hG hρ ⟨ok, _, _, _, rfl⟩ (glob hG hρ hz).sane key i (absurd hk)).both reached_steady hz
    fun y m₁ z₁ h₁ ⟨le, h⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact h.holdsIn⟩)
  obtain ⟨o, d, hd, door⟩ := door_load hG hρ rfl ok hk' h₁ h.1 h.2 u
  refine Gives.bind ((late_rule hG ok (Subset.refl _) some (openMaskedKey _ i key _ κ.revealed) door hd (stocked_some _)
    (fun ho => alike_load hG ok rfl ho i key _ κ.revealed) (.inr (loading_flies ..)) nofun).mono fun y m₂ z₂ h₂ => ?_)
  rcases h₂ with bad | ⟨le', h₂⟩
  · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
  rcases y with y | ⟨_ | p, c'⟩
  · exact Gives.pure (.inr ⟨le.trans le', fun x hx => by cases hx; exact h₂⟩)
  · exact Gives.pure (.inr ⟨le.trans le', nofun⟩)
  · obtain ⟨d', hd', rest⟩ := h₂.2.2 p rfl
    exact (waves_rule Name.shortCovers Name.alongShort hG ok rfl rfl (lined h₂.1) i (Subset.refl _) (hd'.trans hd) n
      (primed (hd'.trans hd) rest)).mono fun y m' z' h => h.imp_right fun h => ⟨(le.trans le').trans h.1, h.2⟩
end MoulinHelped
