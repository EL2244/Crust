import Rime.Proof.Shake.TurnRound
import Rime.Proof.Shake.TurnString
open Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common
section
variable {G : Setting} {T : Signer G} (C : Whole.Coding T) (τ : Equiv.Perm G.W.identity.VK)
theorem text_h (x : Point G) : text C (.h x) = .ask (.inr (C.code (.h x))) fun o => .ret (C.reading (Whole.stream o) (.h x)) := rfl
theorem text_s (x : T.P) : text C (.s x) = .ask (.inr (C.code (.s x))) fun o => .ret (C.reading (Whole.stream o) (.s x)) := rfl
theorem text_f (y : Bytes) : text C (.f y) = .ask (.inr y) fun o => .ret (C.reading (Whole.stream o) (.f y)) := rfl
theorem text_a (x : Key) : text C (.a x) = Wide.expandA (fun p => .ask (.inl (spot p)) .ret) x := via_call ..
theorem swap_ask {β : Type} (y : Bytes) (k : B C.L → β) : (Prog.ask (Sum.inr y) fun o => .ret (k o) : Code C.L β).via (swap C τ) =
    .ask (.inr (moveString C τ y)) fun o => .ret (k o) := rfl
def swung (z : Ora T) : Code C.L z.Ans := (guarded C z).via (swap C τ)
end
variable {ρ : Row} {W : World ρ.n} {w : Encoding.Wire (setting ρ W)} (τ : Equiv.Perm W.identity.VK)
theorem agree (hw : Wired w) : Agree (swung (code w) τ) (guarded (code w)) where
  h x e := by
    show (text _ (.h x)).via _ = text _ (.h x)
    rw [text_h, swap_ask, moveString_off (not_described_h hw.2.2 x (by rintro _ rfl; exact e) (by rintro _ rfl; exact e))]
  a x := by
    show (text _ (.a x)).via _ = text _ (.a x)
    simp only [text_a, Wide.expandA, via_each, via_map]; rfl
  s x := by
    show (text _ (.s x)).via _ = text _ (.s x)
    rw [text_s, swap_ask, moveString_off (not_described_s hw.2.2 x)]
  f y := by
    simp only [swung, guarded]
    split_ifs with c
    · rfl
    · rw [text_f, swap_ask, moveString_off c]
theorem twins (hw : Wired w) (blind : ∀ a b, W.identity.verify a = W.identity.verify b) {p : Description (setting ρ W)} (hp : p.name.length < 256) :
    Twins (swung (code w) τ) (guarded (code w)) p (turn τ p) where
  toAgree := agree τ hw
  params := by
    show (text (code w) (.h (.description p))).via (swap (code w) τ) = text (code w) (.h (.description (turn τ p)))
    rw [text_h, swap_ask, moveString_code hw.1 hp]; rfl
  verify _ := blind ..

def turned (s : Model.State ρ W) : Model.State ρ W := { s with vk := fun j => (s.vk j).map τ, description := s.description.map (turn τ) }
variable {Z : Type} {V : Z → Type} {r r' : (z : Ora (signer ρ W)) → Prog Z V z.Ans} (x : Tests)
theorem name_turn (p : Description (setting ρ W)) (s : Model.State ρ W) :
    Model.answer x (.name (turn τ p)) (turned τ s) = (fun o => (o.1, turned τ o.2)) <$> Model.answer x (.name p) s := by
  have e : ((turned τ s).description = none ∧ (turn τ p).name.length < 256 ∧ Injective (turn τ p).keys ∧
      ∀ j ∉ W.C, (turned τ s).vk j = some ((turn τ p).keys j)) ↔
      (s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, s.vk j = some (p.keys j)) := by
    refine and_congr (by simp [turned]) (and_congr Iff.rfl (and_congr (τ.injective.of_comp_iff _) (forall₂_congr fun j _ => ?_)))
    simp only [turned, turn, comp]
    cases s.vk j <;> simp
  simp only [Model.answer, map_pure, e]
  split_ifs <;> rfl
theorem answer_turn (a : Agree r r') (s : Model.State ρ W) (h : ∀ p ∈ s.description, Twins r r' p (turn τ p)) (y : Model.Move ρ W)
    (n : ∀ p, y ≠ .name p) :
    (Model.answer x y (turned τ s)).via r' = (fun o => (o.1, turned τ o.2)) <$> (Model.answer x y s).via r := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases y with
  | name p => exact (n p rfl).elim
  | start j =>
    cases params with
    | none => rfl
    | some p =>
      simp only [Model.answer, turned, Option.map_some]
      split_ifs
      · rfl
      · rw [via_bind, via_bind, ← show _ = _ from (h p rfl).round1 (seed j) j, _root_.map_bind]; rfl
  | deliver m e =>
    cases params with
    | none => rfl
    | some p =>
      simp only [Model.answer, turned, Option.map_some]
      rcases runs[m]? with _ | ⟨j, _ | a⟩
      · rfl
      · rfl
      · dsimp only
        rw [via_bind, via_bind, ← show _ = _ from (h p rfl).round x (seed j) j a e, _root_.map_bind]; rfl
  | recover j e =>
    cases params with
    | none => rfl
    | some p =>
      simp only [Model.answer, turned, Option.map_some]
      split_ifs
      · rfl
      · rw [via_bind, via_bind, ← show _ = _ from (h p rfl).recover (seed j) j e, _root_.map_bind]; rfl
  | ack j gid =>
    simp only [Model.answer, turned]
    split_ifs
    · rfl
    · simp only [via_bind, via_sample, via_map, _root_.map_bind, ← show _ = _ from a.sign (seed j) "ack" gid _, Functor.map_map]
  | request m y =>
    simp only [Model.answer, turned]
    rcases procs[m]? with _ | ⟨g, b⟩
    · rfl
    · simp only [via_map, ← a.under, Functor.map_map]
theorem final_turn (a : Agree r r') (s : Model.State ρ W) (h : ∀ p ∈ s.description, Twins r r' p (turn τ p)) (k least weak f) :
    (Model.final k least weak f (turned τ s)).via r' = (Model.final k least weak f s).via r := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases params with
  | none => rfl
  | some p =>
    simp only [Model.final, turned, Option.map_some, Option.elim, via_bind, ← show _ = _ from (h p rfl).check f.1.recoveryData]
    refine congrArg _ (funext fun | none => rfl | some g => ?_)
    simp only [via_bind, ← a.pointOf]; rfl
theorem answer_keeps (s : Model.State ρ W) (y : Model.Move ρ W) (n : ∀ p, y ≠ .name p) :
    Leaves (fun o => o.2.seed = s.seed ∧ o.2.vk = s.vk ∧ o.2.description = s.description) (Model.answer x y s) := by
  have after {α β : Type} {P : β → Prop} (u : X (signer ρ W) α) (f : α → X (signer ρ W) β) (h : ∀ a, Leaves P (f a)) : Leaves P (u >>= f) := by
    induction u with
    | ret a => exact h a
    | draw q k ih => exact ih
    | ask z k ih => exact ih
  cases y <;> first | exact (n _ rfl).elim | skip
  all_goals
    simp only [Model.answer, ← bind_pure_comp]
    repeat' first | exact ⟨rfl, rfl, rfl⟩ | apply after | intro _ | split
end Rime.Shake
