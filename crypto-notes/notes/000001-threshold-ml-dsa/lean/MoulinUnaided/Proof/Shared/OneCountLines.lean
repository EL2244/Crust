import MoulinUnaided.Proof.Shared.GrantCountUpperLines
import MoulinUnaided.Proof.Shared.OneGrantLines
import MoulinUnaided.Whole.Digest.OnKeys
open _root_.Common Moulin.Engine MoulinUnaided.Whole.DigestLayer.OnKeys
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical
open _root_.Common (ofCoins Two)
open List (Sublist sublist_nil nil_sublist)
open _root_.Common (Nothing)
open Moulin.Proof.Taken
open Moulin.Proof.Taken.Grant (Among)
variable {G : Setup} {It Pad Share Long P σ₀ Q O E α κ : Type} {R : Q → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  {st : Party G → Moulin.Engine.Task G → List E} {nt : ℕ → Party G → It → List E} {B : Stack G It Pad Share Long σ₀ R} {note : Q → List E}

theorem sparing_layer (g : B.Sparing st nt note) (h : B.Faithful st nt note) (A Y nb c b) :
    Grant.Single (note · = []) (fun q => Sublist (note q) (Call.notes st nt c)) (layer A B Y nb c b) := by
  rcases c with ⟨y, off⟩ | _ | q
  · refine .late h.look fun v => ?_
    dsimp only
    split
    · next d e =>
      exact Grant.Single.early (deed_notes e ▸ g d :) fun _ => h.look.bind fun _ => (Grant.Coins.unif _).bind fun _ => .pure _
    · exact .pure _
  · exact h.look.map.single
  · exact .ite (fun f => Grant.Coins.single (.map (.call (h.free q f)))) fun _ => .pure _

namespace Ends.Named
theorem _root_.MoulinUnaided.Whole.DigestLayer.OnKeys.noted_others (g : B.Sparing st nt note) (h : B.Faithful st nt note) {A : P → Codes G It Pad Share Long} {Y nb route}
    {Λ : Lines.Many n R α} {p₀ ask x} (quiet : ∀ z, Grant.Asks (note · = []) (ask z)) {F : α → List E → Prop}
    (down : ∀ a m o, F a m → Sublist o m → F a o) {X} (hX : Grant.Noted (notes st nt x) F X) :
    Grant.Noted note F ((others B A Y nb route Λ p₀ ask x).run X) := by
  refine hX.thins _ id (fun _ => .pure _) (fun c s => ?_) (fun _ _ => rfl) fun _ => down _
  have line {l : List E} (x' y) (hy : x' = x → Sublist (Call.notes st nt y) l) (p b t) :
      Grant.Once (Among note []) (Among note l)
      ((ofCoins (layer (A p) B Y nb y b)).serve (fun q t => if x' = x ∨ B.free q then (·, t) <$> Common.call (Sum.inl q) else
        (Λ.host x' q t).via fun | .inl e => e.elim | .inr z => (ask z).via fun q => Common.call (Sum.inl q)) t :
        Prog (Q ⊕ Empty) (Two R Nothing) _) := by
    have away (q t) : Grant.Asks (Among note []) ((Λ.host x' q t).via fun
        | .inl e => e.elim | .inr z => (ask z).via fun q => Common.call (Sum.inl q) : Prog (Q ⊕ Empty) (Two R Nothing) _) :=
      .via (.all (S := fun _ => True) (fun _ => trivial) _) fun
        | .inl e, _ => e.elim | .inr z, _ => (quiet z).via fun q e => .call (sublist_nil.2 e)
    refine Grant.Once.serve (sparing_layer g h _ _ _ y b) (fun q t hq => .ite (fun _ => .map (.call ?_)) fun _ => ?_)
      (fun q t hq => .ite (fun c => .map (.call ?_)) fun _ => ?_) t
    · exact sublist_nil.2 hq
    · exact away q t
    swap
    · exact (away q t).once
    exact c.elim (hq.trans <| hy ·) fun f => (sublist_nil.2 (h.free q f)).trans (nil_sublist l)
  rcases c with (⟨x', y, off⟩ | x' | q | x') | p
  · refine .ite (fun _ => .map ?_) fun _ => .pure _
    refine .ite (fun _ => .map (.map (line x' _ (fun e => ?_) _ _ _))) fun _ => .pure _
    subst e
    exact Eq.mpr (congrArg (Sublist _) (if_pos rfl)) (.refl _)
  · refine .ite (fun _ => .map ?_) fun _ => .pure _
    exact .ite (fun _ => .pure _) fun _ => .map (line x' .book (fun _ => .slnil) _ _ _)
  · refine .ite (fun _ => .map ?_) fun _ => .pure _
    exact .map (line 0 (.free q) (fun _ => .slnil) _ _ _)
  · refine .ite (fun _ => .map ?_) fun _ => .pure _
    exact .pure _
  · exact .pure _
end Ends.Named
end MoulinUnaided.Whole.DigestLayer.Seeded
