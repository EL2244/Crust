import MoulinUnaided.Proof.Shared.LinkWitDig
import MoulinUnaided.Proof.Shared.LinkWitKeys
open Moulin.Engine MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I I' Q Q' α α' : Type} {R : Q → Type} {R' : Q' → Type}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] (A : Codes G It Pad Share Long)
  {Λ : Game I R α} {Λ' : Game I' R' α'} {B : Stack G It Pad Share Long Λ.σ R} (X : Twin B Λ'.σ R')
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {O' : (y : Empty ⊕ Λ'.Z) → Two Nothing Λ'.V y}
  {Rel : List (Moulin.Engine.Task G) → Λ.σ → Λ'.σ → Prop} {runs : Λ.σ → List (Party G × Digest G × Option Echo)} {T : Moulin.Engine.Task G → Prop} {nb : ℕ}

abbrev Twin.net (I I' : Type) : Pairwise.Carry.Twin (DigestLayer.net (I := I) A B) I' (Call.Reply X.stack) :=
  let N := DigestLayer.net (I := I') A X.stack; ⟨N.free, N.notes, N.aim, N.go⟩
variable {X}
theorem Carries.keys (C : Carries X O O' Rel runs T) :
    Pairwise.Carry.Carries (Λ := game A nb Λ B) (Λ' := game A nb Λ' X.stack) (X.net A I I') O O' (sight A B) (sight (I := I') A X.stack)
      (Level Rel) (Within T) where
  aim x m z r z₁ h := by
    obtain ⟨y, h1, rfl⟩ := under_cmap.1 h
    refine ⟨fun f => ?_, fun z' l => ?_⟩
    · obtain ⟨v, -, e⟩ := under_cmap.1 (walk_game.1 (under_ccall.1 h1))
      exact fun a ha => f a ((Prod.mk.inj e).2 ▸ ha)
    · obtain ⟨-, z₁', p, q⟩ := book_both C l (under_ccall.1 h1)
      exact ⟨z₁', aim_twin X y.1 y.2 x ▸ (under_ccall.2 p).cmap fun y : Book G It × View G It => y.1.aim A X.stack y.2 x, q⟩
  go x w m z r z₁ h f := by
    obtain ⟨y, h1, rfl⟩ := under_cmap.1 h
    refine ⟨pass_back (under_ccall.1 h1) f, fun z' l => ?_⟩
    obtain ⟨z₁', p, q⟩ := pass_both C l (under_ccall.1 h1) f
    exact ⟨z₁', (under_ccall.2 p).cmap _, q⟩
  reads m z z' l := by
    refine ⟨?_, ?_⟩
    · funext i n d x
      simp only [sight, chain_twin, l.1]
    · funext d i j
      simp only [sight, chain_twin, l.1, (C.sealed _ _ _ l.2).1]
  refit x t n π r z := by
    obtain ⟨b, s⟩ := z
    rcases n with _ | n
    · refine ⟨id, ?_⟩
      rintro ⟨b', s'⟩ ⟨eb, l⟩
      dsimp only at eb l
      subst b'
      have a := C.regate _ _ _ t.old (merge t π (Classical.arbitrary _)) l
      exact ⟨congrArg (fun o => (some o, r.2)) a.1, rfl, a.2⟩
    rcases e : b.step with _ | ⟨j, g, L⟩
    · refine ⟨by simp only [sight, e]; exact id, ?_⟩
      rintro ⟨b', s'⟩ ⟨eb, l⟩
      dsimp only at eb l
      subst b'
      simp only [sight, e]
      exact ⟨trivial, rfl, l⟩
    · refine ⟨by simp only [sight, e]; exact id, ?_⟩
      rintro ⟨b', s'⟩ ⟨eb, l⟩
      dsimp only at eb l
      subst b'
      have a := C.repad _ _ _ g L j (merge t π ((B.pads s g L).getD (Classical.arbitrary _))) l
      simp only [sight, e, (C.sealed _ _ _ l).2]
      exact ⟨congrArg (fun o => (some o, r.2)) a.1, rfl, a.2⟩
  free x z r z₁ hx h := by
    rcases x with _ | _ | x
    · cases hx
    · cases hx
    have h1 := walk_game.1 h
    rw [layer, if_pos hx] at h1
    obtain ⟨y, h2, e⟩ := under_cmap.1 h1
    exact Prod.ext (Prod.mk.inj e).2 (C.free x _ _ _ hx (under_ccall.1 h2))
end MoulinUnaided.Whole.DigestLayer.Carry
