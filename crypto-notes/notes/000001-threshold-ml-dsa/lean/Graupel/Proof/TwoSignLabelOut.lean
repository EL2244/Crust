import Graupel.Proof.SignLabelOut
import Graupel.Proof.SignLabelStage
import Graupel.Proof.TwoSignLabelReal
open Common.Hop Common.Reprogram Graupel.Proof.Sign
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Batch Caps Given Holder Inner Label Mid MidReply Output Tries batch hosting keep)
export Graupel (GeneratorSeed)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Labels
export Graupel.Proof.Sign.Labels (Cell Fits Made On Sheet Shown Tied Whole cell_gen cell_name cell_tau fixed_call fixed_each fixed_sample fixed_second fixed_staged genCode gen_law inward lab lawOf layer_tied look making marks mixing named rewritten seen shows shows_law spot staged tauCode tau_law told_forges told_use wide wrote)
end Graupel.Proof.Two.Sign.Labels
noncomputable section
namespace Graupel.Proof.Two.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools)
open Common (Gains Game Layer)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure fixed_told fixed_serve with_map with_call with_via)
open Common.Reprogram (unif_prod)
variable {Q σ β S : Type} {P : Label → Prop} {ε : ℝ} (C : Caps) (E : Engine)

theorem played_eq (T : Tools) {ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans} {more} {s₀ : σ} (m : ℕ) (new : Bool)
    (f : (x : Batch) → On S P ε (Made x)) (W : σ → (Label → Option Cell) → Prop) (start : W s₀ fun _ => none)
    (inner : ∀ s z, ora s (.inl z) = call (Sum.inl z))
    (label : ∀ (g : (z : Mid) → Whole z) s U z, W s U →
      fixed (fun z => seen z (g z)) (ora s (.inr z)) = .pure (shows z (look (fun z => g (.inr z)) U z)))
    (batch : ∀ (g : (z : Mid) → Whole z) K x c s U, W s U → Tied (Fits E W K x c U)
      (fixed (fun z => seen z (g z)) (more K x c s)) (lawWith (lawOf m new fun z => g (.inr z)) (f x) (c, U))) (B) :
    (played C E ora more s₀).chance B = (staged m new (lab f)).chance ((outside C E).run B) := by
  have : ∀ z, Countable (Whole z) := fun | .inl z => inferInstanceAs (Countable z.Ans) | .inr _ => inferInstanceAs (Countable Cell)
  have up (g : (z : Mid) → Whole z) (z : Inner) : told (fun z => .pure (seen z (g z))) (call (Sum.inl z)) = .pure (g (.inl z)) :=
    PMF.pure_bind ..
  have keep (g : (z : Mid) → Whole z) {α : Type} (p : Prog Inner Sign.Inner.Ans α) (t) :
      lawWith (fun y t => fixed g (under Sign.Inner.Ans (fun x => (lab f x).serve (wide m new)) y t)) (p.via inward) t =
        (fixed (fun z => g (.inl z)) p).map (·, t) := by
    rw [with_via _ (r := inward) (g := fun z => g (.inl z)) fun _ => with_call .., ← fixed_told]
  unfold played staged outside
  apply layer_tied T.tables (ν := Mid.dist) (ν₀ := Inner.dist) (ν₁ := fun _ => unif Cell) id seen injective_id
    (fun | .inl _ => PMF.map_id _ | .inr z => shows_law z) fun (s : (Holder × GeneratorSeed) × Tries E.Block × σ)
      (t : (Holder × GeneratorSeed) × Tries E.Block) (u : Sheet Label Cell) => s.1 = t.1 ∧ s.2.1 = t.2 ∧ u.1 = s.2.1.blocks.length ∧ W s.2.2 u.2
  · exact fun g => (PMF.pure_bind ..).symm ▸ .same fun k => .same fun K => .pure ⟨rfl, rfl, rfl, rfl, start⟩
  · rintro g x ⟨k, t, s⟩ ⟨_, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, w⟩
    rw [hosting, fixed_map, ← PMF.map_id (lawWith ..)]
    refine Sign.Labels.Tied.map (S := fun a b => a.1 = b.1.1 ∧ k = b.1.2.1 ∧ a.2.1 = b.1.2.2 ∧ b.2.1 = a.2.1.blocks.length ∧ W a.2.2 b.2.2)
      ?_ fun _ _ h => h
    dsimp only at w ⊢
    rcases x with (z | z) | x | u
    · have e : fixed (fun z => seen z (g z)) ((·, t, s) <$> ora s (.inl z)) = .pure (g (.inl z), t, s) := by rw [inner]; rfl
      exact .eqs e (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl, rfl, w⟩)
    · refine ((fixed_map ..).trans (congrArg _ (label g s U z w))) ▸ (with_map ..) ▸ Sign.Labels.Tied.map (S := fun a b => (a, _, U) = b)
        ?_ fun _ _ e => e ▸ ⟨rfl, rfl, rfl, rfl, w⟩
      rw [with_call, under, fixed_second, fixed_staged, lab, with_map, with_call, lawOf, PMF.pure_map]; exact .pure rfl
    · refine (fixed_map ..) ▸ (with_map ..) ▸ Sign.Labels.Tied.map (S := Fits E W k.2 x t.blocks.length U) ?_ ?_
      · rw [with_call, under, fixed_second, fixed_staged]; exact batch g k.2 x _ s U w
      · rintro _ _ (⟨rfl, rfl⟩ | ⟨u, α, s', U', rfl, rfl, w'⟩)
        · exact ⟨rfl, rfl, rfl, rfl, w⟩
        · exact ⟨rfl, rfl, rfl, by simp [add_assoc], w'⟩
    · refine ((fixed_told ..).trans (told_use C E _ _ _ (up g) ..)) ▸ (with_map ..) ▸ ?_
      rw [keep, PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl, rfl, w⟩
  · rintro g o ⟨k, t, s⟩ ⟨_, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, w⟩
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (up g) ..)).trans ?_
    rw [keep, PMF.bind_map]; exact (PMF.bind_pure _).symm
theorem core_out (T : Tools) (B) : (core C E).chance B = (staged C.blocks false (lab tauCode)).chance ((outside C E).run B) := by
  refine played_eq C E T _ _ _ (fun _ U => U = fun _ => none) rfl (fun _ _ => rfl) (by rintro g s _ z rfl; rfl) ?_ B
  rintro g K x c s _ rfl
  rw [tau_law, batch]
  split_ifs with room e
  · cases e
  · simp only [fixed_bind, fixed_sample, fixed_call, fixed_map, fixed_each, PMF.pure_bind, PMF.pure_map, Lock.each_pmf_pure]
    exact .same fun u => .right fun _ => .pure (.inr ⟨u, _, s, _, rfl, rfl, rfl⟩)
  · exact .pure (.inl ⟨rfl, rfl⟩)

def hybrid (real : Bool) : Game Given MidReply Output := played C E marks (mixing C E real) fun _ => none
theorem out_hybrid (T : Tools) (B) :
    (hybrid C E true).chance B = (staged C.blocks true (lab (genCode C.blocks))).chance ((outside C E).run B) := by
  refine played_eq C E T (ora := marks) (more := mixing C E true) (s₀ := fun _ => none) C.blocks true (genCode C.blocks) Shown
    (fun _ => rfl) (fun _ _ => rfl) (fun g s U z w => ?_) (fun g K x c s U w => ?_) B
  · rw [marks, Sign.Marks.read, look, w z]; cases U z <;> rfl
  rw [gen_law, mixing, fixed_sample]
  split_ifs with room e
  rotate_left
  · exact (e rfl).elim
  · exact .pure (.inl ⟨rfl, rfl⟩)
  have one : Tied (fun r (d : Cell × Cell) => r = (d.1.2.1, d.2.2.2, E.generate K d.2.2.2))
      ((unif Seed).bind fun n => (making E true K).map (n, ·)) (unif (Cell × Cell)) := by
    rw [← PMF.bind_pure (unif (Cell × Cell)), Reprogram.unif_prod, making]
    refine (Sign.Labels.Tied.onto cell_name).bind fun _ a e => ?_
    simp only [↓reduceIte, PMF.map_bind]
    refine (Sign.Labels.Tied.onto cell_gen).bind fun _ b e' => ?_
    subst e e'
    rw [show (pure (E.generate K b.2.2) : PMF E.Block) = PMF.pure _ from rfl, PMF.pure_map, PMF.pure_map]
    exact .pure rfl
  rw [rewritten, PMF.map_bind, Reprogram.unif_prod]
  refine .same fun u => (Sign.Labels.Tied.onto cell_tau).bind fun _ y e => ?_
  rw [e, PMF.map_comp]
  refine (Sign.Labels.Tied.each fun _ => one).map fun r d h => ?_
  obtain rfl := funext h
  refine .inr ⟨u, _, _, _, rfl, rfl, ?_⟩
  have w' : Shown (update s (spot x u) (some y.1)) (update U (spot x u) (some y)) := w.put (spot x u) y
  generalize update s (spot x u) (some y.1) = s', List.finRange _ = L at w' ⊢
  clear w
  induction L generalizing s' U with
  | nil => exact w'
  | cons b L ih =>
    refine ih _ _ ?_
    have e : update (wrote true U (named x y.1 b) (d b)) (spot x u) (some y) = update (update (update U (spot x u) (some y))
        (named x y.1 b) (some (d b).1)) (.gen (d b).1.2.1) (some (d b).2) := by
      rw [wrote, if_pos rfl, update_comm (show Sign.Label.gen _ ≠ named x y.1 b from nofun),
        update_comm (show Sign.Label.gen _ ≠ spot x u from nofun), update_comm (show named x y.1 b ≠ spot x u from nofun)]
    exact e ▸ (w'.put (named x y.1 b) (d b).1).put (.gen (d b).1.2.1) (d b).2
end Graupel.Proof.Two.Sign.Labels
