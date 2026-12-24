import KeyMoves.Statement.EngineClaim
import MoulinTables.Witness.Play

/-! # The game on messages can be won

A forger with no bound on its work finds a short key for `t`. It makes no act and no call of the signer, so this shows no gate that opens. -/
noncomputable section
namespace KeyMoves.Witness.Engine
open Common Common.KeyOnly Finset Function Classical KeyMoves.OnEngine
open MoulinTables (KeyTest)
open MoulinCores (commitment Valid)
open MoulinCores.Witness (zero_valid found steal pr_one)
open MoulinTables.Witness (pr_zero winnable)

/-- **The game can be won** under each plan and cap, with four calls of the hash and no other call. -/
def Won : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ), ∃ A : Public → π.Player (Bytes × Sig),
  (∀ pub, (A pub).Calls (fun _ => true) 4 ∧ (A pub).Calls (fun | .inl (.inl _) => false | _ => true) 0) ∧ 0.66 ≤ Pr (π.game C Q A)

variable {T : Sorts} {D : Design T} (C : Picks T) {g : ℕ} (π : Plan D g) (Q : ℕ)
def idle (k : Public) : π.Player (Bytes × Sig) :=
  steal (fun x => call (R := Two (Two (fun _ => Out) fun _ => Reply T) fun x : π.Job => (π.at' x.1).Reply x.2) (.inl (.inl x))) k
def plain (key : KeyOnly.Key) : P Prop := do
  let (msg, σ) ← steal call key.pub
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ KeyTest key.2 ∧ ∀ _ : OnEngine.Serving D g, msg ∉ ([] : List Bytes))
theorem game_idle : π.game C Q (idle π) = sample (KeyOnly.ideal Stock.key) >>= plain (D := D) (g := g) := by
  unfold Plan.game
  refine congrArg _ (funext fun key => ?_)
  iterate 4 refine congrArg (Prog.ask _) (funext fun _ => ?_)
  rfl
theorem idle_wins : 0.66 ≤ Pr (π.game C Q (idle π)) := by
  have e : Pr (π.game C Q (idle π)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [game_idle, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [KeyOnly.ideal, Bind.bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      have t (H : Bytes → Out) : ∀ a ∈ (fixed H (plain (D := D) (g := g) key)).support, a ↔ KeyTest key.2 := by
        intro a ha
        have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
          ⟨key.2, (Stock.key_short s).1, (Stock.key_short s).2, rfl⟩
        have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
        have pk : KeyOnly.Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
        simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
        rw [plain, Threshold.Witness.mem_support_fixed_bind] at ha
        obtain ⟨r, hr, ha⟩ := ha
        have hr' : r = ([], ⟨commitment H key.pub.pk [] 0, modq (scale (sampleInBall (H (commitment H key.pub.pk [] 0))) (found key.pub).1), fun _ => false⟩) :=
          (PMF.mem_support_pure_iff _ _).1 hr
        subst hr'
        obtain ⟨b, hb, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
        rw [(PMF.mem_support_pure_iff _ _).1 ha, (PMF.mem_support_pure_iff _ _).1 hb]
        exact ⟨fun h => h.2.1, fun h => ⟨of_eq_true (Prog.ret.inj v), h, fun _ => List.not_mem_nil⟩⟩
      by_cases hk : KeyTest key.2
      · rw [pr_one fun H a ha => (t H a ha).2 hk, ind_pos hk, ENNReal.ofReal_one]
      · rw [pr_zero fun H a ha x => hk ((t H a ha).1 x), ind_neg hk, ENNReal.ofReal_zero]
  exact e ▸ ((winnable (p := π.idle.p) ∅ ∅ 0 (pure ()) trivial).1 ▸ (winnable (p := π.idle.p) ∅ ∅ 0 (pure ()) trivial).2)
theorem won : Won := fun _ _ C _ π Q =>
  ⟨idle π, fun _ => ⟨⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩,
    le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, idle_wins C π Q⟩

end KeyMoves.Witness.Engine
