import Refine.Freshet.Statement.Game
import Refine.Freshet.Proof.Card
/-! # The judge of the game is the crate's verifier -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}
omit [Lock]

/-- Carded::verify, with no outside call. -/
theorem carded_verify {s : Spec.Setting} (hw : Wide) (hs : s.Ok) {c : card.Carded} (hc : CardedGood s c) (M fin : Slice U8)
    (hM : Short M.val) : c.verify M fin ⦃ b => b = true ↔ (cardedOf c).Takes Stock (bytes M.val) (bytes fin.val) ⦄ := by
  have w := max_eq hw
  have hn : c.terms.note.val.length ≤ 255 := by simpa [termsOf] using hc.1.2.1
  obtain ⟨-, h1, -, -, -, -, hp⟩ := hc.1.sizes hs
  unfold card.Carded.verify Carded.Takes
  step with view_of_spec hw c.terms (by unfold Short; omega) M as ⟨r, hr⟩
  have key : (match r with
      | .Ok view => table.Terms.place c.terms view
      | .Err why => ok (.Err why)) ⦃ y => Refine.RangeKeys.Gives id (·.val) (fun p => p.val < c.terms.views.val) y
        ((cardedOf c).terms.viewOf (bytes M.val) >>= (cardedOf c).terms.place) ⦄ := by
    cases r with
    | Ok v => rw [show (cardedOf c).terms.viewOf _ = _ from hr.1]; exact terms_place _ _
    | Err e => rw [show (cardedOf c).terms.viewOf _ = _ from hr]; exact (spec_ok _).2 rfl
  refine spec_bind key fun y hy => ?_
  cases y with
  | Err e => rw [show _ = Except.error e from hy]; simp
  | Ok p =>
    rw [hy.1]
    have sl := sig_len
    have : FINAL_LEN ⦃ i => i.val = 3357 ⦄ := by unfold FINAL_LEN SALT_LEN; step*
    dsimp only
    refine spec_bind this fun i hi => ?_
    split
    · have l : fin.val.length = 3357 := by scalar_tac
      have hlen : c.keys.val.length = (termsOf c.terms).count := hc.2.1
      have hq := hp p.val hy.2
      have e48 : SALT_LEN.val = 48 := by simp [SALT_LEN]
      have h1 : 1 ≤ c.terms.span.val := h1
      have hq : p.val / c.terms.span.val < c.keys.val.length := hlen ▸ hq
      step as ⟨i2, hi2⟩
      step with alloc.vec.Vec.index_usize_spec as ⟨pk, hpk⟩
      obtain ⟨k1, k2⟩ := hc.2.2 i2.val pk (by rw [hpk]; exact List.getElem?_eq_getElem _)
      step as ⟨e, he⟩
      step as ⟨s1, hs1, l1⟩
      step with salted_spec hw s1 M (by unfold Short; scalar_tac) hM as ⟨v, hv, _⟩
      step as ⟨s3, hs3, _⟩
      step with Refine.Mldsa.public_verify_spec pk e v.deref s3 k2 as ⟨b, hb⟩
      have a1 : bytes e.val = [] := by rw [he]; rfl
      have a2 : bytes v.deref.val = (bytes fin.val).take 48 ++ bytes M.val := by
        rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref], hv, hs1, e48, ← bytes_take]; simp [List.slice]
      rw [hb, k1, a1, a2, hs3, e48, bytes_drop, hi2]
      exact ⟨fun h => ⟨_, rfl, by simpa using l, h⟩, fun ⟨_, a, _, h⟩ => by cases a; exact h⟩
    · have l : fin.val.length ≠ 3357 := by scalar_tac
      simp [l]
theorem verifier_core : Verifier := by
  intro O s c M fin hw hs hO hc hM
  refine spec_mono (carded_verify hw hs hc M fin hM) fun b hb => hb.trans (iff_of_eq (congrArg ((cardedOf c).Takes · _ _) ?_))
  funext pk m σ
  refine propext (Iff.trans ?_ (hO.stock pk _ σ).symm)
  show (some <$> Fips204.verifyInternal Fips204.ml65 Fips204.real Refine.Mldsa.used pk (Nilas.formatted [] m) σ = _) ↔
    Fips204.verifyInternal Fips204.ml65 Fips204.real Refine.Mldsa.used pk (Nilas.formatted [] m) σ = _
  generalize Fips204.verifyInternal _ _ _ _ _ _ = o
  cases o <;> simp

end Refine.Freshet.Code
