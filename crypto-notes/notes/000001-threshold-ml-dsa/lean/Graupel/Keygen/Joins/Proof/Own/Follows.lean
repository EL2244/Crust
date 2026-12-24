import Graupel.Keygen.Joins.Proof.Many.SplitMany
import Graupel.Keygen.Joins.Proof.Own.Steps
import Graupel.Keygen.Joins.Proof.Own.Passing
import Graupel.Keygen.Program.Proof.Fits
/-! # With ideal tests the game with no hand-over follows that of Joined -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs scene)
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
open MoulinUnaided.EngineWire.Apart (leaves_map leaves_mono leaves_bind leaves_all leaves_state link_same)
open Program (rest rules Sized)
open Effects (sight)
open Links.Own (Notes Cuts)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type} {F : After J.late.Hist α}
  {Q : ℕ} {L : Limits} {n : ℕ} {X υ : Type} {RX : X → Type} {H : Cuts J RX υ} {s : Crs (Program.setup T N C R)}
  {S : Moulin.Engine.Run (Program.setup T N C R) → Prop}

theorem step_all (hQ : Quiets) (hL : Laters) (hS : Sounds (rules T N C R n) S) (z : Sized T N C) (x : Ask J loads F Q X) (u u')
    (h : Follow n s S u u') : Link (Post n s S) (left L n H s x u) (right L n H s x u') := by
  obtain ⟨⟨⟨w, k⟩, p⟩, U, v⟩ := u
  obtain ⟨ν, _⟩ := u'
  obtain ⟨gone, leads, k', v', e, I⟩ := h
  dsimp only at e I; subst e
  have two : 2 ≤ N := z.1.trans z.2.1
  rcases x with (x | y) | y
  · cases x with
    | base y => exact step_base I hL y
    | start j t => exact step_start hQ hL hS two I j t
    | begin c ns => exact step_begin hQ hL hS two I c ns
    | reply c r held sum tags => exact step_reply hQ hL hS two I c r held sum tags
    | pass c x tags => exact step_pass hL hS I z.2.2.1 c x tags
    | G y => exact step_same hQ hL hS two I trivial rfl rfl rfl fun _ _ _ => id
    | key a i j y => exact step_key hQ hL hS two I a i j y
  · exact step_same hQ hL hS two I trivial rfl rfl rfl fun _ _ _ => id
  · exact step_cut I y
theorem low_late (y) (u : υ × Store J) (h : u.2.1.late) : Leaves (·.2.2.1.late) (low loads F Q H y u) := by
  rcases y with (z | y | y) | y | y
  · exact fun _ => h
  · exact leaves_map (leaves_mono (leaves_read _ _) fun _ q => q.1.late.2 h)
  · exact fun _ => h
  · exact leaves_map (leaves_state (B := Crossed.Sides.late) (fun _ _ => Or.inl) _ h)
  · exact leaves_map (leaves_mono (leaves_probe _ _) fun _ q => q.late.2 h)
attribute [local irreducible] constants in
theorem follows (hR : Sounding) (hQ : Quiets) (hL : Laters) : Follows := fun T N C R J loads α F Q L n X υ RX H U A z => by
  obtain ⟨S, hS⟩ := hR _ (rules T N C R n) fun t _ => Program.fits _ t
  have e (y) : kept (passed A) y = Prod.fst <$> (passed A y).serve noting (.init J) := by
    rw [kept]; congr 2
  rw [stored, stored, ownOpened, openedP, serve_seq, serve_seq, Join.constants_serve, bind_map_left, bind_map_left, _root_.map_bind,
    _root_.map_bind]
  refine .right _ fun s => ?_
  show Prog.Below (_ <$> Prog.serve _ (Prog.serve _ _ _ >>= _) _) (_ <$> Prog.serve _ (Prog.serve _ (kept (passed A) ((), s)) _ >>= _) _)
  rw [serve_seq, serve_seq, _root_.map_bind, _root_.map_bind, serve_serve_pair, serve_serve_pair, bind_map_left, bind_map_left, e, serve_map, passed,
    serve_map, serve_map, bind_map_left, bind_map_left, Apart.flat_three, bind_map_left]
  refine Apart.until_late (h := left L n H s) (h' := right L n H s) (I := Follow n s S) (B := fun u : State J loads F Q × υ × Store J => u.2.2.1.late)
    (fun x u h => leaves_map (leaves_state (B := fun u : υ × Store J => u.2.1.late) low_late _ h)) (step_all hQ hL hS z)
    (fun r l => leaves_map (leaves_mono (leaves_state (B := fun u : υ × Store J => u.2.1.late) low_late _ l) fun _ q y => y.2 q)) ?_ _ ?_
  · rintro a ⟨⟨⟨w, k⟩, p⟩, U, v⟩ ⟨ν, _⟩ ⟨gone, leads, k', v', e, I⟩
    dsimp only at e I; subst e
    have twice : Twice N C k.1.2 = Twice N C k'.1.2 := propext (Split.twice_iff (I.sessions.pairs.imp fun y y' e => ⟨e.1.symm, fun i => by
      have := e.2.2.2 i
      split_ifs at this
      · rw [this]; exact ⟨Iff.rfl, rfl⟩
      · obtain ⟨e, x, -, e'⟩ := this
        rw [e, e']; exact ⟨by simp [Seat.blank], rfl⟩⟩))
    have last : (Later J loads F Q).last a k = (Later J loads F Q).last a k' :=
      congrArg₂ (fun (z : Option J.late.Name × F.S) (p : Prop) => (decide ·) <$> (fun w => z.1.isSome ∧ w ∨ p) <$>
        ((F.last a z.2).via fun z => .ask (.inl (.inl (.inl z))) .ret : Base J.late Prop)) I.shared.symm twice
    dsimp only
    rw [last, serve_map, serve_map, Functor.map_map, Functor.map_map]
    exact Apart.link_below (.map ((link_later (.refl _) I.fewer).mono fun r r' q y => ⟨q.1 ▸ y.1, mt q.2.2.2.1.2.2.2 y.2⟩))
  · exact ⟨fun _ => none, [], _, _, rfl, .refl _, id, ⟨rfl, rfl, rfl, fun _ _ => rfl, nofun⟩,
      ⟨nofun, nofun, nofun, nofun, fun _ _ h => absurd rfl h, fun _ _ => rfl, nofun⟩, fun _ => by simp, fun _ => by simp, nofun, nofun, nofun,
      ⟨.nil, nofun, nofun⟩, rfl⟩
end Graupel.Keygen.Links.Joins.Own
