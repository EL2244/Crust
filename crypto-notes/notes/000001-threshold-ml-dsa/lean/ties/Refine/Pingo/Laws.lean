import Refine.Pingo.Statement.Keys
import Refine.Mldsa.Main
import Refine.Mldsa.Listed
import Refine.Mldsa.Witness
import Rust.PingoIdentity.Funs
/-! # The calls into ML-DSA-87 -/
noncomputable section
namespace Refine.Pingo.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Fips204 Refine.Mldsa pingo_identity

/-- The values of FIPS 204 at the code's bounds on loops: the key of a seed or nothing, a signature under it, and Verify on a key that is filled. -/
def identity (s : Bytes) : Bytes := (keyGen ml87 real used s).elim [] (·.1)
def sign (s x m r : Bytes) : Option Bytes := (keyGen ml87 real used s).bind fun k => (Fips204.sign ml87 real used k.2 m x r).join
def verify (k x m s : Bytes) : Bool := Filled ml87 k ∧ Fips204.verify ml87 real used k m s x = some (some true)
/-- The clauses identity, sign and verify of Obeys at the translated bodies of the three calls. -/
def Identities : Prop :=
  (∀ s, ext.identity s ⦃ r => bytes r.val = identity (bytes s.val) ∧ r.length < 2 ^ 16 ⦄) ∧
  (∀ s x m r, ext.sign s x m r ⦃ y => y.map (bytes ·.val) = sign (bytes s.val) (bytes x.val) (bytes m.val) (bytes r.val) ⦄) ∧
  ∀ k x m s, ext.verify k x m s = .ok (verify (bytes k.val) (bytes x.val) (bytes m.val) (bytes s.val))

theorem made (seed : Array U8 32#usize) {p s : alloc.vec.Vec U8} (lp : p.val.length = 2592) (ls : s.val.length = 4896) :
    ∃ b p' s', mldsa.sign.keygen .MlDsa87 seed p.slice s.slice = ok (b, p', s') ∧ if b then p'.val.length = 2592 ∧ s'.val.length = 4896 ∧
      keyGen ml87 real used (bytes seed.val) = some (bytes p'.val, bytes s'.val) else keyGen ml87 real used (bytes seed.val) = none := by
  obtain ⟨⟨b, p', s'⟩, e, h1, -, h3⟩ := spec_imp_exists (refines.2.1 .MlDsa87 seed p.slice s.slice)
  refine ⟨b, p', s', e, ?_⟩
  cases b
  · exact Option.not_isSome_iff_eq_none.1 fun k => absurd (h1.2 ⟨⟨lp, ls⟩, k⟩) (by simp)
  · obtain ⟨vk, key, e1, e2, -⟩ := Witness.expands ⟨_, _, e⟩
    exact ⟨(((spec_ok _).1 (e1 ▸ (refines.2.2.2.1 .MlDsa87 p').1)).1.1 rfl).1,
      (((spec_ok _).1 (e2 ▸ (refines.2.2.2.1 .MlDsa87 s').2)).1.1 rfl).1, h3 rfl⟩

theorem identities : Identities := by
  refine ⟨fun seed => ?_, fun seed x m r => ?_, fun k x m s => ?_⟩
  · unfold ext.identity
    step as ⟨p, _, lp⟩
    step as ⟨v, _, lv⟩
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    obtain ⟨b, p', s', e, h⟩ := made seed (p := p) (s := v) (by simpa [global_simps] using lp) lv
    show (mldsa.sign.keygen .MlDsa87 seed p.slice v.slice >>= _) ⦃ _ ⦄
    rw [e, bind_tc_ok, identity]
    cases b
    · exact (spec_ok (alloc.vec.Vec.new U8)).2 ⟨by rw [show _ = none from h]; rfl, by simp⟩
    · exact (spec_ok (⟨p'⟩ : alloc.vec.Vec U8)).2 ⟨by rw [h.2.2]; rfl, (show p'.val.length = 2592 from h.1).trans_lt (by norm_num)⟩
  · unfold ext.sign
    step as ⟨p, _, lp⟩
    simp only [zeroize.Zeroizing.new, bind_tc_ok]
    step as ⟨v, _, lv⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    obtain ⟨b, p', s', e, h⟩ := made seed (p := p) (s := v) (by simpa [global_simps] using lp) lv
    show (mldsa.sign.keygen .MlDsa87 seed p.slice v.slice >>= _) ⦃ _ ⦄
    rw [e, bind_tc_ok, sign]
    show (alloc.vec.from_elem core.clone.CloneU8 0#u8 ext.SIGNATURE >>= _) ⦃ _ ⦄
    step as ⟨g, _, lg⟩
    replace lg : g.val.length = 4627 := by simpa [global_simps] using lg
    cases b
    · exact (spec_ok none).2 (by rw [show _ = none from h]; rfl)
    obtain ⟨⟨b, g'⟩, e, h1, -, h3⟩ := spec_imp_exists (refines.2.2.1 .MlDsa87 s' x m r g.slice)
    show (mldsa.sign.sign .MlDsa87 (alloc.vec.Vec.deref ⟨s'⟩) x m r g.slice >>= _) ⦃ _ ⦄
    rw [show alloc.vec.Vec.deref ⟨s'⟩ = s' by simp [alloc.vec.Vec.deref], e, bind_tc_ok, h.2.2]
    cases b
    · exact (spec_ok none).2 (Option.not_isSome_iff_eq_none.1 fun k => absurd (h1.2 ⟨⟨h.2.1, lg⟩, k⟩) (by simp)).symm
    · exact (spec_ok (some (⟨g'⟩ : alloc.vec.Vec U8))).2 (h3 rfl).symm
  · obtain ⟨b, e, h⟩ := spec_imp_exists (listedTest .MlDsa87 k)
    obtain ⟨c, e', h'⟩ := spec_imp_exists (refines.1 .MlDsa87 k x m s (.repeat _ 0#u8)).1
    rw [ext.verify, e, bind_tc_ok, e', verify, h]
    by_cases f : Filled (par .MlDsa87) (bytes k.val)
    · rw [if_pos (by simpa using f)]
      exact congrArg ok (Bool.eq_iff_iff.2 (h'.trans ⟨fun v => decide_eq_true ⟨f, v⟩, fun v => (of_decide_eq_true v).2⟩))
    · rw [if_neg (by simpa using f)]
      exact congrArg ok (decide_eq_false fun v => f v.1).symm
/-- If the calls into ML-KEM keep their clauses, the premise holds whole with the translated calls in the place of the other three. -/
theorem obeys (X : pingo.Keys) (C : Crypto) (h : @Obeys X C) :
    @Obeys { X with identity := ext.identity, sign := ext.sign, verify := ext.verify } { C with identity, sign, verify } :=
  @Obeys.mk { X with identity := _, sign := _, verify := _ } { C with identity, sign, verify } h.kemKey identities.1 h.valid h.encaps h.decaps
    identities.2.1 identities.2.2

end Refine.Pingo.Laws
