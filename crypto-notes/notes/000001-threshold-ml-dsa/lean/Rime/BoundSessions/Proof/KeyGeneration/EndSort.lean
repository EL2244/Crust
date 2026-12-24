import Common.Hops.Proof.LastLayer
import Rime.BoundSessions.Proof.KeyGeneration.CountSecret
import Rime.BoundSessions.Proof.KeyGeneration.EndSortSpec
open Common.Hop Common.Hop.Last
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Last plain_call plain_corrupt two_le width)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen.«Sort»
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Γ α : Type} [AddCommGroup Γ] {enc' : (y : Dealt.Call T) → y.Reply → Γ}
  {low : (z : _) → Aside T z → Γ} {n : ℕ}
theorem map_side (e : α → Γ) (p : Low T α) :
    e <$> right (V₀ := Nothing) (side p) = right (V₀ := Nothing) (side (e <$> p)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (R := Two Dealt.Call.Reply (Aside T)) (.inr (.inr z))) (funext ih)
theorem ends_low {p : Low T Γ} (h : Hop.Ends (fun _ => true) (fun z => low (.inr z)) p n) :
    Hop.Ends (onSide fun _ => true) (codes enc' low) (right (V₀ := Nothing) (side p)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h
  | ask z k ih =>
    have := h.2
    refine ⟨rfl, ?_⟩
    split_ifs at this ⊢ with c
    · exact this.imp fun b e r => (congrArg (fun p => right (V₀ := Nothing) (side p)) (e r)).trans rfl
    · exact ⟨this.1, fun r => ih r (this.2 r)⟩
variable {code : (z : _) → Below T z → Γ}
theorem ends_one (z : Ora T ⊕ Cell G) (e : Below T z → Γ) : Hop.Ends (fun _ => true) code (e <$> (call z : Low T _)) (width G) :=
  ⟨rfl, (if_neg (by have := two_le (G := G); omega)).mpr ⟨two_le, fun _ => trivial⟩⟩
theorem ends_image (V : Dig) (j : Party G) (x : Seed) {e : (Point.image V j x).Ans → Γ}
    (h : ∀ d, ∃ b, ∀ y, e (d, y) = b + code (.inr (.pad V j d)) y) :
    Hop.Ends (fun _ => true) code (e <$> readImage (T := T) 13 V j x) (width G) := by
  refine ends_mono (n := 2) ⟨rfl, (if_neg (by omega)).mpr ⟨by omega, fun r => ?_⟩⟩ two_le
  obtain ⟨b, hb⟩ := h r.1
  exact ends_add rfl le_rfl b fun y => congrArg Prog.ret (hb y)
theorem ends_read (C' : PieceSet G) (ld : Party G) (s : Box' T) (x : Point G) (e : (x : Point G) → x.Ans → Γ)
    (rho : ∀ V c cs ds r, e (.rho V c) r = code (.inr (.toss cs ds)) r)
    (image : ∀ V j x d, ∃ b, ∀ y, e (.image V j x) (d, y) = b + code (.inr (.pad V j d)) y) :
    Hop.Ends (fun _ => true) code (e x <$> read C' ld 13 s x) (width G) := by
  cases x
  case rho V c =>
    rw [read]
    split
    · split_ifs
      · simp only [_root_.map_bind]
        refine ends_mono (ends_bind (plain_corrupt fun j => plain_call _ le_rfl) (n := 1) le_rfl fun d => ?_) (le_max_right _ _)
        split_ifs
        · trivial
        · exact ends_add rfl le_rfl 0 fun r => congrArg Prog.ret ((rho ..).trans (zero_add _).symm)
      all_goals exact ends_one ..
    · exact ends_one ..
  case image V j x =>
    rw [read]
    split
    · split_ifs
      exacts [trivial, ends_one .., ends_image V j x (image V j x)]
    · exact ends_image V j x (image V j x)
  case coin => rw [read]; split_ifs <;> exact ends_one ..
  case dealDigest => rw [read]; split <;> (try split_ifs) <;> exact ends_one ..
  case pieceKey => rw [read]; split <;> (try split_ifs) <;> exact ends_one ..
  all_goals exact ends_one ..
theorem sorts : Sorts := fun G T C' ld Γ _ enc enc' low h t x hx => by
  cases x <;> try cases hx
  rename_i z
  cases z
  case s x => exact .inl ⟨.s x, id, rfl, rfl, h.s x⟩
  case f y => exact .inl ⟨.f y, id, rfl, rfl, h.f y⟩
  case h x =>
    exact .inr ((map_side (enc (.ora (.h x))) (read C' ld 13 (t.box T) x)).symm ▸ ends_low (ends_read C' ld (t.box T) x (fun x => enc (.ora (.h x))) h.rho h.image))
  case a rho =>
    refine .inr ((map_side (enc (.ora (.a rho))) (ask C' ld 13 (t.box T) (.a rho))).symm ▸ ends_low ?_)
    rw [ask]; split_ifs
    exacts [trivial, ends_one ..]

end Rime.BoundSessions.Keygen.«Sort»
