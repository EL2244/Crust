import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Shared.NetBook
import MoulinUnaided.Proof.Whole.Channels.LateRowNameBase
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Leaves)
open _root_.Common (Game)
open Common.Hop (leaves_bind leaves_true)
variable {G : Setup} {It Pad Share Long I Q α : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It} {nb : ℕ} {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R}
variable {view : Λ.σ → View G It} (look : ∀ z, (ofCoins B.look).serve Λ.host z = pure (view z, z))
theorem pass_ends (x off) (z : Book G It × Λ.σ) {P : Done (chained G It Pad Share Long) × Book G It → Prop} {W : View G It → Prop}
    (hv : Leaves (fun r => W r.1) ((ofCoins B.look).serve Λ.host z.2)) (h₀ : P (.nothing, z.1))
    (h : ∀ v, W v → ∀ v' o N, P (note A B S z.1 v v' o N x)) : Leaves (fun r => P (r.1.2, r.2.1)) ((game A S nb Λ B).host (.pass x off) z) := by
  have all {β γ : Type} {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} {s} (P₀ : β → Prop) {P : γ × Λ.σ → Prop}
      (a : Leaves (fun r => P₀ r.1) ((ofCoins p).serve Λ.host s)) (b : ∀ y s, P₀ y → Leaves P ((ofCoins (f y)).serve Λ.host s)) :
      Leaves P ((ofCoins (p >>= f)).serve Λ.host s) := by
    erw [ofCoins_bind, Law.serve_bind]; exact leaves_bind a fun r => b r.1 r.2
  refine leaves_bind (P := fun r : ((Call.pass x off : Call B).Reply × Book G It) × Λ.σ => P (r.1.1.2, r.1.2)) (all W hv fun v s u => ?_)
    fun _ e => e
  dsimp only
  split
  · exact all (fun _ => True) (leaves_true _) fun o _ _ => all (fun _ => True) (leaves_true _) fun v' _ _ =>
      all (p := Coin.unif Piece) (fun _ => True) (leaves_true _) fun N _ _ => h v u v' o N
  · exact h₀
include look
theorem begins : Begins (net (I := I) A S B) (Λ := game A S nb Λ B) (sight A S B) fun z c => (z.1.1.rid c).isSome := by
  refine ⟨fun x z => ?_, fun x t n π r z c h => ?_, fun x m z => ?_⟩
  · cases x with
    | pass x off =>
      exact pass_ends (P := fun r => ∀ c, (z.1.1.rid c).isSome → (r.2.1.rid c).isSome) (W := fun _ => True) x off z (leaves_true _)
        (fun _ => id) fun _ _ _ o N c h => by
          obtain ⟨ρ, h⟩ := Option.isSome_iff_exists.1 h
          exact Option.isSome_iff_exists.2 ⟨ρ, (note_le o N x).rid c ρ h⟩
    | book =>
      show Leaves _ (_ <$> (ofCoins (_ <$> B.look)).serve _ _)
      erw [ofCoins_map, Law.serve_bind, look]; exact fun _ => id
    | free y =>
      simp only [layer]
      split_ifs
      · show Leaves _ (_ <$> (Λ.host y z.2 >>= _))
        rw [_root_.map_bind]; exact leaves_bind (leaves_true _) fun _ _ _ => id
      · exact fun _ => id
  · simp only [sight]; split <;> exact h
  · have e : (ofCoins ((net (I := I) A S B).aim x m)).serve (game A S nb Λ B).host z = pure (aim A B S z.1 (view z.2) x, z) := by
      show Common.Prog.bind (_ <$> (ofCoins (_ <$> B.look)).serve _ _) _ = _
      erw [ofCoins_map, Law.serve_bind, look]; rfl
    rw [e]
    intro a ha first
    refine leaves_bind (pass_ends (P := fun r => (∃ n d x, r.1 = .echo n d x) → ¬ (z.1.1.rid a.run).isSome ∧ (r.2.1.rid a.run).isSome)
      (W := (· = view z.2)) x 0 z (by rw [look]; rfl) nofun ?_) fun _ e => e
    rintro _ rfl v' o N
    cases x <;> simp only [aim, Turn.bare, Book.aim, Option.mem_def, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at ha
    case reply c r ns held =>
      obtain ⟨y, s, rfl⟩ := ha
      by_cases d : y.2.1.2 = []
      swap
      · simp only [if_neg d] at first
        cases hx : Option.bind (Option.filter _ y.2.2) _ <;> rw [hx] at first
        · cases first
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
          obtain ⟨_, -, _, -, rfl⟩ := hx; cases first
      simp only [note, Turn.bare, Book.note, s, Option.bind_some, if_pos d]
      cases o
      · exact nofun
      cases z.1.1.sees v' c
      · exact nofun
      simp only [Option.bind_some]
      split_ifs with k
      · exact fun _ => ⟨by simp [k.2.2.1], by show Option.isSome (Function.update z.1.1.rid _ _ c); rw [Function.update_self]; rfl⟩
      · exact nofun
    case start => cases ha; cases first
    case gate => obtain ⟨_, -, _, -, rfl⟩ := ha; cases first
    case net =>
      obtain ⟨y, -, rfl⟩ := ha
      cases hx : Option.filter _ _ <;> rw [hx] at first <;> cases first
    case relay => obtain ⟨_, -, rfl⟩ := ha; cases first
    case turn => obtain ⟨_, -, _, -, rfl⟩ := ha; cases first
    case early => obtain ⟨_, -, _, -, rfl⟩ := ha; cases first
end MoulinUnaided.Whole.DigestLayer.Seeded
