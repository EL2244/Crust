import Refine.FrazilRobust.Proof.Safe.Served.Batch
/-! # Commit and the audit at the coordinator -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
open Watching
variable [X : Ext] {aes : Cipher} {g : Group} {w₀ v : Watch}

omit X in
theorem vec_le {α : Type} (l : List α) : (vec l).val.length ≤ l.length := by rw [Script.vec]; split <;> simp
omit X in
theorem vec_mem {α : Type} {l : List α} {a} (h : a ∈ (vec l).val) : a ∈ l := by rw [Script.vec] at h; split at h <;> simp_all
omit X in
theorem one_body {U} {b : Bytes} (h : b.length ≤ 32) : Bodies U (strings [b]) := by
  rw [Bodies, strings, toVec_val (l := List.map _ [b]) (by simp)]
  have := bytesOf_le b
  exact ⟨.inl rfl, by simp [Rust.owned]; omega⟩
theorem done_followed {w : Watch} (e₀ : v.source = w₀.source ∧ v.terms = w₀.terms) (d : v.digest = w₀.digest)
    (st : w₀.stage = .Passed ∨ ∃ c, w₀.stage = .Sums c) (e : (w.digest, w.source) = (v.digest, v.source)) (n : w.sums.val.length ≤ 128)
    (h : ∀ x, some x ∈ w.sums.val → x.2.val.length ≤ 1536) : Followed g w₀ (done w) v := by
  refine ⟨e₀.1, e₀.2, ⟨d, st⟩, e, (bytesOf_le _).trans_lt ((flat_le (k := 2688) fun k m => ?_).trans_lt ?_)⟩
  · obtain ⟨i, hi, q⟩ := List.mem_mapIdx.1 (List.reduceOption_mem_iff.1 m)
    obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 q
    have := h x (ex ▸ List.getElem_mem hi)
    simp [pack]; omega
  · have := (List.reduceOption_length_le (w.sums.val.mapIdx fun y s => s.map fun x => watch.Kept.mk x.1 x.2
      (digestOf (attemptDigest (bytes w.digest.val, y) (pack 14 (nats x.2.val)))) w.shown.val[y]!)).trans (List.length_mapIdx.trans_le n)
    omega
variable (O : Outside aes) (hg : FirmGroup g) (fit : IsSource g v.source ∧ Valid v.terms ∧ Frazil.Serves v.terms g.profile)
  (e₀ : v.source = w₀.source ∧ v.terms = w₀.terms) {messages : List Bytes}
include O hg fit e₀
theorem committed_passes (d : v.digest = w₀.digest) (st : w₀.stage = .Passed) : Passes (committed g messages) v (Followed g w₀) := by
  have zero := Nat.two_pow_pos g.profile.n.val
  refine .get (.inside (Sure.each (R := fun _ _ => True) _ fun x _ => (Sure.each (R := fun _ _ => True) _ fun y _ => .map ?_).mono fun _ _ => trivial)
    fun parts _ => .ite (fun _ => .pure (ends_followed e₀ (zip_lt fit.1 ..) zero)) fun _ => .ite (fun _ => .pure ?_) fun _ =>
      .becomes (.pure ⟨e₀.1, e₀.2, ⟨by simp, by simp [Answered], fit.1.crew.1, one_body (by simp [short])⟩, trivial⟩))
  · unfold Watching.partIn
    dsimp only
    split
    · exact .pure trivial
    split
    · cases shownOf .. with
      | none => exact .pure trivial
      | some o => exact .map ((Sure.some (commit_some O.2.2.1 ..)).mono fun _ _ => trivial)
    · exact .pure trivial
  · refine done_followed e₀ d (.inl st) rfl ((vec_le _).trans ((List.length_map _).trans_le (List.length_range.trans_le fit.1.body.1.1))) fun x m => ?_
    obtain ⟨y, -, q⟩ := List.mem_map.1 (vec_mem m)
    split at q
    · cases q
    have two {n a} {f : Fin n → ℕ} (e : some (a, numbers16 (List.ofFn f)) = some x) : x.2.val.length ≤ n := by
      cases e; exact (vec_le _).trans ((List.length_map _).trans List.length_ofFn).le
    exact two q
variable (len : (all v).length ≤ messages.length) (few : (audited v).length ≤ 8) (texts : ∀ d ∈ v.described.val, d.val.length = 30752)
include len few texts
theorem misfit_sure (c : Bytes) : Sure (misfit g v c messages) (Followed g w₀ · v) := by
  have zero := Nat.two_pow_pos g.profile.n.val
  refine .map ((inquiry_ends (R := fun x => Cased v.terms x.1) fun x m => ?_).mono ?_)
  · have j := rising_32 (List.of_mem_zip m).1
    obtain ⟨hu, ht, -⟩ := fit
    have hl : (bytes v.last.val).length = 64 := by simp
    exact .ite (fun _ => by apply keys_ends (aes := aes) <;> assumption) fun _ => by apply sums_ends (aes := aes) <;> assumption
  rintro (_ | I) k
  · exact ends_followed e₀ zero zero
  obtain ⟨y, f, rfl⟩ := k I rfl
  have c32 : crew v.source < 2 ^ 32 := v.source.birth.preparers.hBounds
  refine ⟨e₀.1, e₀.2, ⟨by rw [toVec_val (l := []) (by simp)]; exact ⟨by simp, nofun⟩, e₀.1 ▸ set_val c32, fun x m => ?_⟩, inquiry_live c32 f len⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact (bytesOf_le _).trans_lt (by simp)
  · exact case_lt f
  · refine (bytesOf_le _).trans_lt ?_
    split
    · simp
    refine (flat_le (k := 30752) fun y _ => ?_).trans_lt (by omega)
    rw [List.getD_eq_getElem?_getD]
    cases q : (owned v.described.val)[y]? with
    | none => simp
    | some b => obtain ⟨d, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? q); simp [texts d m]
theorem summed_passes (d : v.digest = w₀.digest) {c} (st : w₀.stage = .Sums c) (S : Summed g v) (b) : Passes (summed g b messages) v (Followed g w₀) :=
  .get (.inside (.some (all_some fun _ _ => blend_some O.2.2.1 ..)) fun _ _ => .ite
    (fun _ => .pure (ends_followed e₀ (zip_lt fit.1 ..) (Nat.two_pow_pos _))) fun _ => .ite (fun _ => .last (misfit_sure O hg fit e₀ len few texts _))
    fun _ => .ite (fun _ => .pure (done_followed e₀ d (.inr ⟨c, st⟩) rfl (S.1.trans_le fit.1.body.1.1) fun x m => (S.2.2.2.1 x m).2.1.le))
    fun _ => .becomes (.pure ⟨e₀.1, e₀.2, ⟨by simp, by simp [Answered], fit.1.crew.1, one_body (by simp)⟩, trivial⟩))
theorem single_passes {late} (hl : late < 2 ^ g.profile.n.val) : Passes (single g messages late) v (Followed g w₀) := by
  have bad (U) := ldiff_lt (ldiff_lt fit.1.crew.1 U) late
  refine .get (.ite (fun _ => .last (misfit_sure O hg fit e₀ len few texts _)) fun _ => .ite (fun _ => .pure (ends_followed e₀ (bad _) hl))
    fun _ => .pure (ends_followed e₀ ?_ (ldiff_lt hl _)))
  refine List.foldlRecOn (motive := (· < _)) _ _ (bad _) fun a ha x _ => Nat.or_lt_two_pow ha (setOf_lt fun j m => ?_)
  obtain ⟨y, my, q⟩ := List.mem_filterMap.1 m
  split at q <;> cases q
  have := (IsSource.card fit.1).1
  have := Robust.numbers hg.row
  exact rising_lt fit.1.crew.1 (arcIn_mem (by omega) (List.mem_filter.1 (List.of_mem_zip my).1).2)

end Refine.FrazilRobust.Proof.Served
