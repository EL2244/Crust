import Rime.Proof.Shake.Full
import Rime.Reasons.Proof.Base
import Rime.Reasons.Statement.Claims
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons.Tops
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Bound Rime.Shake.Fully
variable {ρ : Row} {W : World ρ.n} {β D : Type} (τ : Tell ρ W D) (C : Whole.Coding (signer ρ W)) (x : Tests) (k : Model.Counts) (least : Prop)
  (weak : Bool)

def plain (Φ : Face (signer ρ W)) : Game (Model.Keys ρ W) (Replies Φ D) (Output ρ W) :=
  .on Φ.ν (setup.via Φ.text) (host τ x Φ) fun f s => (final k least weak (f, 0) s).via Φ.text
theorem chance_plain (Φ : Face (signer ρ W)) (A) : chance τ x Φ k least weak A = (plain τ x k least weak Φ).chance A := by
  unfold chance game plain
  exact Rarely.chance_map ..
theorem spots_pos {y : Bytes} (h : ∃ p, Shake.spot p = y) (s) :
    (toSpots C D).host (.inl (.inl y)) s = .ask (.inl (.x h.choose)) fun r => .ret (r, s) := by
  unfold toSpots; dsimp only; rw [dif_pos h]
theorem spots_neg {y : Bytes} (h : ¬ ∃ p, Shake.spot p = y) (s) :
    (toSpots C D).host (.inl (.inl y)) s = .ask (.inr y) fun r => .ret (r, s) := by
  unfold toSpots; dsimp only; rw [dif_neg h]
abbrev widened := Wide.widen (plain τ x k least weak (bytes C true)) Shake.Plain (Wide.bytes C)
theorem spots_eq (A) :
    (plain τ x k least weak (Shake.full C)).chance A = (widened τ C x k least weak).chance ((toSpots C D).run A) := by
  unfold widened Wide.widen
  rw [comp_on]
  refine (on_via (split C.L) (split_law C.L) _ _ _ A).symm.trans ?_
  rw [chance_on, chance_on]
  congr 3
  refine (Wide.Swap.play_sim (fun s => ((), s)) (fun _ => True) ?_ (leaves_true _) (fun y s _ => ?_) (fun _ _ _ => leaves_true _)
    (fun a s _ => ?_) A).symm
  · exact congrArg (Prog.bind · _) (code_split C _).symm
  · rcases y with (y | y) | y
    · unfold Law.nest
      refine Eq.trans ?_ (congrArg _ (via_ask (split C.L) (.inl y) fun r => .ret (r, s)).symm)
      by_cases h : ∃ p, Shake.spot p = y
      · rw [split_pos _ h, spots_pos C h]; rfl
      · rw [split_neg _ h, spots_neg C h]; rfl
    · rfl
    · exact (Shake.Fully.bind_ret _ _ _).trans (congrArg _ (code_split C _).symm)
  · exact (code_split C _).symm
theorem slots (hρ : ρ ∈ allowed) (hτ : ∀ y s, Law.Calls (fun _ => true) (τ.tell y s) (half ρ W)) :
    Wide.Slots (plain τ x k least weak (bytes C true)) Sum.isLeft Shake.Plain (Wide.bytes C)
    (fun rho => .inl (.a rho)) (fun _ A => A) (Wide.Slot.sortedB C.L) (work (setting ρ W) (Share.work ρ)) := by
  obtain ⟨a, -, c⟩ := work_holds ρ hρ W
  have o := Shake.Fully.slots C x k least weak hρ
  refine ⟨Small.hash_countable _, ⟨opened fun _ => none⟩, fun z => by cases z <;> exact (bind_pure _).symm, o.4,
    fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s u h => ?_, few C a, fun c s h => ?_, fun f s => few C (c ..)⟩
  · rcases c with (y | rho) | _
    · exact ⟨.o y, Whole.shown C true y, rfl⟩
    · exact (u rho rfl).elim
    · cases h
  · rcases c with z | y
    · exact (h rfl).elim
    · exact few C (cost_told τ hτ x y s)
variable (D) in
def spotsAns (_ : Unit) (y : Shake.Hash ⊕ Move ρ W) := Prod.fst <$> (toSpots C D).host y ()
theorem spots_weigh (y : Bytes) (k : ℕ) : ∃ q, (toSpots C D).host (.inl (.inl y)) () = q ∧
    Weigh (Wide.Ask.isOra Sum.isLeft) k (Prod.fst <$> q) (max k 1) := by
  rcases Classical.em (∃ p, Shake.spot p = y) with h | h
  · exact ⟨_, spots_pos C h (), rfl, le_max_left .., fun _ => trivial⟩
  · exact ⟨_, spots_neg C h (), le_max_right .., fun _ => trivial⟩
theorem spots_reads : (toSpots C D).Reads Sum.isLeft (Wide.Ask.isOra Sum.isLeft) (fun _ => ()) (spotsAns D C) (max · 1) := by
  refine ⟨fun s y _ => ?_, fun _ y k e => ?_⟩
  · rcases y with (y | y) | y
    · rcases Classical.em (∃ p, Shake.spot p = y) with h | h
      · exact (spots_pos C h s).trans (congrArg (fun p => (·, s) <$> Prod.fst <$> p) (spots_pos C h ())).symm
      · exact (spots_neg C h s).trans (congrArg (fun p => (·, s) <$> Prod.fst <$> p) (spots_neg C h ())).symm
    · rfl
    · rfl
  · rcases y with (y | y) | y
    · have a := spots_weigh (D := D) C y k
      unfold spotsAns
      generalize (toSpots C D).host (.inl (.inl y)) () = p at a ⊢
      obtain ⟨q, rfl, b⟩ := a
      exact b
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · cases e
theorem spots_pass {A : Player (Shake.full C) D (Output ρ W)} {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    (Shake.spotted v).Bounds (Wide.Ask.isOra Sum.isLeft) ((toSpots C D).run A) ∧
      Sends (Wide.Ask.isOra Sum.isLeft) ((toSpots C D).run A) N :=
  Wide.forwards tools ⟨()⟩ (spots_reads C)
    ⟨fun _ => trivial, fun | .inl _, _, u, _ => (u rfl).elim | .inr _, _, _, _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩
    (fun _ => trivial) (fun | .inl _, _, u => (u rfl).elim | .inr _, _, _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) b n
theorem narrowed_pass {A : Player (Shake.full C) D (Output ρ W)} {v : Gains} {N} (b : v.Bounds Sum.isLeft A)
    (n : Sends Sum.isLeft A N) :
    ((Shake.spotted v).under (· + 1) 0).Bounds Sum.isLeft (narrowed A) ∧ Sends Sum.isLeft (narrowed A) N := by
  obtain ⟨b₀, n₀⟩ := spots_pass C b n
  obtain ⟨b₁, n₁⟩ := (Wide.passing tools).1 _ _ _ _ Sum.isLeft (Shake.Plain (ρ := ρ) (W := W)) (fun rho => .inl (.a rho))
    (fun _ A => A) _ _ N (fun _ => rfl) b₀ n₀
  unfold narrowed
  exact ⟨b₁, n₁⟩
theorem full_le (hρ : ρ ∈ allowed) (hτ : ∀ y s, Law.Calls (fun _ => true) (τ.tell y s) (half ρ W))
    {A : Player (Shake.full C) D (Output ρ W)} {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) {e : ℝ}
    (h : chance τ x (bytes C true) k least weak (narrowed A) ≤ e) :
    chance τ x (Shake.full C) k least weak A ≤ Wide.hidden (Shake.spotted v) (30 * calls (setting ρ W) (Share.work ρ) N) e := by
  obtain ⟨b₀, n₀⟩ := spots_pass C b n
  have s := slots τ C x k least weak hρ hτ
  rw [chance_plain, spots_eq]
  refine Wide.hidden_of (Hop.chance_nonneg _ _) (Wide.Hid.hides tools Wide.facts.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ s _ N b₀ n₀)
    ((Wide.Swap.exact tools _ _ _ _ _ _ _ _ _ _ _ _ _ s).trans_le ?_)
  rw [← chance_plain]
  exact h
end Rime.Reasons.Tops
