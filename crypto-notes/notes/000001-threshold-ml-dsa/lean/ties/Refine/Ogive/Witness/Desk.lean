import Refine.Ogive.Witness.Party
import Refine.Ogive.Witness.Relay
import Refine.Ogive.Statement.Session
/-! # The coordinator under the toy functions -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (part)
set_option maxRecDepth 100000
variable {τ : Terms} {S : ℕ}

def desk (τ : Terms) (S next : ℕ) (taken : Bytes) (free : List Opened) : Coordinator :=
  ⟨grp τ, S, [⟨record τ S, next, 0, taken⟩], free, [ones 16]⟩
/-- The link strings that the places hold once a block has opened. -/
def taken (τ : Terms) : Bytes := if τ.form = .three then [] else zeros 128
theorem desk_pool (n t f) : (desk τ S n t f).pool (ones 16) = .ok 0 := by
  simp [desk, Coordinator.pool, record, nameOf, ones]
theorem name_ones : nameOf (ones 64) = ones 16 := by decide
theorem desk_keep : Coordinator.keep ⟨grp τ, S, [], [], []⟩ (record τ S) = .ok (desk τ S 0 [] [], ones 16) := by
  unfold Coordinator.keep
  rw [need_pos ⟨rfl, rfl, by simp, by simp⟩, ok_bind, pure_ok]; rfl
theorem desk_commit : (desk τ S 0 [] []).commit (ones 16) 1 =
    .ok (desk τ S 1 [] [], ⟨τ.form, ones 64, 0, 1, decide (τ.form ≠ .three), [], [], []⟩, head) := by
  unfold Coordinator.commit
  rw [desk_pool, ok_bind]
  dsimp only
  rw [need_pos (by simp [desk, record]), ok_bind, pure_ok]; rfl
theorem lengths_toy (h : Ready τ S) {n t f m} {r : List Bytes} (hr : r.length = τ.width) (hl : ∀ p < τ.width, r[p]!.length = m) :
    (desk τ S n t f).lengths r m = .ok () := by
  have e : (desk τ S n t f).places.length = τ.width := by rw [Coordinator.places]; exact h.serves.length
  rw [Coordinator.lengths, e, need_pos hr, ok_bind, need_pos hl]
theorem known_toy {n t f} {x : Stocking} (hx : x.pid = ones 64) : x.known (desk τ S n t f) = .ok () := by
  rw [Stocking.known, hx, name_ones, desk_pool, ok_bind]; exact need_pos rfl
theorem committed_toy (h : Ready τ S) {r : List Bytes} (hr : r.length = τ.width)
    (he : ∀ p < τ.width, ∃ e : Bytes, e.length = 960 ∧ r[p]! = ones 64 ++ e ++ tail τ) : ∃ sums : Bytes, sums.length = 1920 ∧
    Stocking.committed ⟨τ.form, ones 64, 0, 1, decide (τ.form ≠ .three), [], [], []⟩ (desk τ S 1 [] []) r =
      .ok (⟨τ.form, ones 64, 0, 1, decide (τ.form ≠ .three), ones (64 * τ.width), sums, taken τ⟩,
        List.replicate τ.width (head ++ ones (64 * τ.width) ++ sums ++ tail τ)) := by
  have d (p) (hp : p < τ.width) : ∃ v, τ.row.dec (part r[p]! (64 + 960 * 0) 960) = some v := by
    obtain ⟨e, le, re⟩ := he p hp
    simp only [Row.dec, h.sizes.1, h.sizes.2, if_true]
    rw [if_neg (by simp [Fips204.part, re, le])]; exact ⟨_, rfl⟩
  have dl (p) (hp : p < τ.width) : ((τ.row.dec (part r[p]! (64 + 960 * 0) 960)).getD []).length = 768 := by
    obtain ⟨v, hv⟩ := d p hp
    rw [hv]; exact (dec_shape h.fit.1 hv).2.1
  have w3 : 3 ≤ τ.width := by rcases τ.width_cases with e | e <;> omega
  have cms : r.flatMap (·.take 64) = ones (64 * τ.width) := by
    have : r.map (·.take 64) = List.replicate τ.width (ones 64) := List.ext_getElem (by simp [hr]) fun p h1 _ => by
      obtain ⟨e, -, re⟩ := he p (by simpa [hr] using h1)
      rw [getElem!_pos r p (by simpa using h1)] at re
      simp [re]
    rw [List.flatMap_def, this, ones, List.flatten_replicate_replicate, ones, Nat.mul_comm]
  have link (p) (hp : p < τ.width) : (if decide (τ.form ≠ .three) = true then r[p ^^^ 2]!.drop (64 + 1 * 960) else []) = tail τ := by
    rcases τ.width_cases with ⟨f, e⟩ | ⟨f, e⟩
    · simp [f, tail]
    · obtain ⟨x, lx, re⟩ := he (p ^^^ 2) (by rw [e] at hp ⊢; exact Nat.xor_lt_two_pow (n := 2) hp (by decide))
      rw [if_pos (by simp [f]), re, List.drop_left' (by simp [lx])]
  unfold Stocking.committed
  simp only [show (desk τ S 1 [] []).g.τ = τ from rfl, h.sizes.1, known_toy, ok_bind, List.range_one, List.mapM_cons, List.mapM_nil,
    cms, hr, name_ones]
  rw [need_pos trivial, ok_bind, lengths_toy h hr fun p hp => by
      obtain ⟨e, le, re⟩ := he p hp
      rw [re, tail]; split <;> simp [*], ok_bind,
    need_pos fun p hp => Option.isSome_iff_exists.2 (d p hp), ok_bind]
  simp only [pure_ok, ok_bind, List.flatten_cons, List.flatten_nil, List.append_nil]
  generalize hy : addHalves τ.form τ.row.m (fun p => (τ.row.dec (part r[p]! (64 + 960 * 0) 960)).getD []) = y
  refine ⟨τ.row.enc y.1 ++ τ.row.enc y.2, ?_, congrArg _ (Prod.ext ?_ ?_)⟩
  · subst hy
    have l3 : ((τ.row.dec (part r[if τ.form = .three then 2 else 3]! (64 + 960 * 0) 960)).getD []).length = 768 := dl _ (by
      rcases τ.width_cases with ⟨f, e⟩ | ⟨f, e⟩ <;> simp [f, e])
    rw [List.length_append, enc_length h.fit.1 (by simp only [addHalves, plus, List.length_zipWith, dl 0 (by omega), dl 2 (by omega), min_self]),
      enc_length h.fit.1 (by simp only [addHalves, plus, List.length_zipWith, dl 1 (by omega), l3, min_self]), h.sizes.1]
  · rw [upTo, List.map_congr_left fun p hp => link p (List.mem_range.1 hp)]
    rcases τ.width_cases with ⟨f, e⟩ | ⟨f, e⟩ <;> simp [f, e, tail, taken, List.range_succ] <;> rfl
  · refine List.eq_replicate_iff.2 ⟨(List.length_map _).trans List.length_range, fun b hb => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    rw [link p (List.mem_range.1 hp)]; rfl
theorem opened_desk (h : Ready τ S) {sums : Bytes} (hl : sums.length = 1920) : ∃ (sds : Bytes) (w : _), sds.length = 48 * τ.width ∧
    Stocking.opened toy ⟨τ.form, ones 64, 0, 1, decide (τ.form ≠ .three), ones (64 * τ.width), sums, taken τ⟩ (desk τ S 1 [] [])
      (List.replicate τ.width (gated τ)) = .ok (desk τ S 1 (taken τ) [⟨ones 16, 0, ones 64, w⟩], head ++ sds) := by
  obtain ⟨v, hv⟩ := sums_toy h hl
  obtain ⟨w, hw⟩ := opened_toy h v (upTo τ.width (Stocking.ungated (List.replicate τ.width (gated τ)) τ.form)).flatten
  have w3 : 3 ≤ τ.width := by rcases τ.width_cases with e | e <;> omega
  unfold Stocking.opened
  simp only [show (desk τ S 1 [] []).g = grp τ from rfl, show (grp τ).τ = τ from rfl, known_toy, ok_bind, List.length_replicate, hv,
    name_ones, desk_pool, Coordinator.places, show (desk τ S 1 [] []).set = S from rfl, h.places, hw, Except.toOption, must_some,
    content, H_toy _ "content"]
  rw [lengths_toy h (by simp) fun p hp => by
      rw [getElem!_pos _ p (by simpa), List.getElem_replicate, gated, partners]; split <;> simp, ok_bind,
    need_pos (by intro z; have := congrArg List.length z; simp at this; omega), ok_bind, pure_ok]
  refine ⟨(upTo τ.width (Stocking.ungated (List.replicate τ.width (gated τ)) τ.form)).flatten, w[0]!, ?_, congrArg _ (Prod.ext ?_ rfl)⟩
  · rcases τ.width_cases with ⟨f, e⟩ | ⟨f, e⟩
    · rw [e, f, gated, if_pos f]; decide +kernel
    · have : ∀ g : Form, g ≠ .three → (upTo 4 (Stocking.ungated (List.replicate 4 (zeros 48 ++ ones 48)) g)).flatten.length = 48 * 4 := by
        intro g; cases g <;> decide +kernel
      rw [e, gated, if_neg f]; exact this _ f
  · by_cases f : τ.form = .three <;> simp [f, desk, taken, upTo]
theorem list_desk (h : Ready τ S) (w) : ∃ t, (desk τ S 1 (taken τ) [⟨ones 16, 0, ones 64, w⟩]).list toy (ones 16) (approvers τ)
    ⟨1, 1, 1, slots τ⟩ [] [] = .ok (desk τ S 1 (taken τ) [], t, listed τ S) ∧ t.gid = ones 64 ∧ t.pool = ones 16 ∧ t.awaits = .list := by
  have l : [(⟨ones 16, 0, ones 64, w⟩ : Opened)].take (min 1 (if τ.form = .three then min ((record τ S).kits - 0) 64 else 64)) =
      [⟨ones 16, 0, ones 64, w⟩] := by rw [record]; split <;> simp [*]
  unfold Coordinator.list
  rw [desk_pool, ok_bind]
  simp only [desk, List.getElem!_cons_zero, show (grp τ).τ = τ from rfl, l]
  rw [need_pos ⟨by simp, by simp, by rw [taken]; split <;> simp [*, zeros], h.approve.1, h.approve.2, by rw [slots]; split <;> simp [*],
    by simp, by simp⟩, ok_bind, pure_ok]
  exact ⟨_, congrArg _ (Prod.ext rfl (Prod.ext rfl (by simp [listRequest, poolNames, listed]))), rfl, rfl, rfl⟩
theorem step_desk (h : Ready τ S) {t : Session} (ht : t.gid = ones 64 ∧ t.pool = ones 16 ∧ t.awaits = .list) :
    ∃ y, t.step toy (desk τ S 1 (taken τ) []) (List.replicate τ.width (ones 64)) = .ok y := by
  unfold Session.step
  rw [need_pos (show t.gid = (desk τ S 1 (taken τ) []).g.gid from ht.1), ok_bind, ht.2.1, desk_pool, ok_bind]
  simp only [ht.2.2]
  rw [lengths_toy h (by simp) fun p hp => by rw [getElem!_pos _ p (by simpa), List.getElem_replicate, ones_length], ok_bind]
  unfold Session.test
  simp only [ht.2.1, desk_pool, ok_bind]
  split_ifs <;> exact ⟨_, rfl⟩
end Refine.Ogive.Witness
