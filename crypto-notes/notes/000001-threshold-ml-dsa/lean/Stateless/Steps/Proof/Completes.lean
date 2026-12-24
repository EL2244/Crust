import Stateless.Steps.Proof.Completes.Last
import Stateless.Steps.Proof.Adder.Computes
import Stateless.Proof.Sessions.Tags
/-! # Honest sessions pass step 5

On all fixed answers of the oracles and of the random functions, the coordinator's run gives the replies of the honest session. The
adder's output is the true rounding, so the reports of a session for nonces and the message of step 6 hold the true values. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common Honest
open Stateless.Sessions (Index TagKey KeyPiece Pieces label send6 trueValues itemTags itemPart claimOf expectedTag_true)

section Real
variable {P : Setup} {Z : Type} {V : Z → Type} (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party) (held : Held P)
  (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey) (s : Sess) (hs : s.Valid) (l : Dig)
  (g : Index → Vec 5 (ZMod 8)) (o : (x : Z ⊕ Own P) → Two V (Own.Reply P) x)

/-- A session under the real hook, on fixed answers. -/
def Honest.real : Scene P (Z ⊕ Own P) (Two V (Own.Reply P)) where
  h := Hook.real H A pk t J held key F κ
  o := o
  ro x := o (.inr (.inl x))
  dr x := if (x.key P).HeldBy J then held x else o (.inr (.inr (.inl x)))
  tags l p W i := itemTags (κ p W) l i (itemPart A ((F l i.1).1 W) ((F l i.1).2 i.2 W))
  six x o := send6 (ownValues H A pk key F κ x o) x.sess.S
  A := A
  s := s
  l := l
  g := g
  ro_eq _ := rfl
  dr_eq x := by
    show res o (keyed J held x) = _
    unfold keyed
    split_ifs <;> rfl
  tags_eq _ _ _ _ := rfl
  unmask_eq _ _ _ _ := rfl
  settle_eq _ _ := rfl
  six_eq _ _ _ := rfl
  valid := hs
end Real

/-- **Completes**, from `Computes`. -/
theorem completes_of (hc : Computes) : Completes := by
  intro P H expandA a sk J held key F κ s hs _ t pk mu v
  have : IsEmpty (World.plain H expandA).Q := inferInstanceAs (IsEmpty Empty)
  refine pr_aside _ _ _ fun o => ?_
  let w := Honest.real H a.2 pk t J held key F κ s hs (label mu) v.g o
  refine ⟨_, by rw [res_bind]; erw [Scene.res_carry (w := w) hc]; rfl, ?_⟩
  split
  · rename_i hk
    intro y hy
    obtain ⟨said, out, ⟨hr, hn, -⟩, e⟩ := Scene.reply_last (w := w) hc hy
    refine ⟨_, e, ?_⟩
    rw [hn hk, List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => congrArg _ (hr.g hk hx)
  · rename_i hk
    obtain ⟨said, out, ⟨hr, -, ha⟩, e⟩ := Scene.reply_last (w := w) hc (y := 2) (by decide)
    refine ⟨_, e, _, by dsimp only; rw [ha hk]; rfl, congrArg Payload.six ?_⟩
    funext i
    show (if s.S.Lists i then _ else none) = if s.S.Lists i then _ else none
    split_ifs with hi
    · have hx := Sess.mem_list.2 hi
      have e₁ : out.w1 i = v.w1 i := hr.w1 hk hx
      have ne : s.S.E₁ ≠ s.party 2 := hs.1.2.2
      have tags := w.ctx_tags hk 2 hx
      have part : (ownValues H a.2 pk key F κ (w.ctx 2) out).part s.S.E₁ i = v.part s.S.E₁ i := by
        refine (if_neg ne).trans ?_
        dsimp only
        rw [e₁]; rfl
      have tag (ps) : (ownValues H a.2 pk key F κ (w.ctx 2) out).tag s.S.E₂ s.S.E₁ i ps = v.tag s.S.E₂ s.S.E₁ i ps := by
        refine Eq.trans ?_ (expectedTag_true _ _ _ _ _ _ _ (key s.S.E₁) fun _ _ => rfl).symm
        simp only [ownValues, tags, e₁]
        rfl
      exact congrArg some (congrArg₂ (Sessions.Claim.mk _) (by erw [part]) (tag _))
    · rfl

/-- **Completes.** -/
theorem completes : Completes := completes_of computes
end Stateless.Steps
