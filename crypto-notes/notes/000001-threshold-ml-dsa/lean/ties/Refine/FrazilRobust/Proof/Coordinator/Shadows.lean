import Refine.FrazilRobust.Proof.Coordinator.Feud
import Refine.FrazilRobust.Proof.Rows
import Refine.FrazilRobust.Proof.Items
/-! # Calls for accounts, and the lengths of cases -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open seed_engine.firm.account.sheet (Sheet)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X
theorem unless_ok {α : Type} {x : Calling α} {y} (h : (unless' x).run = ok y) : ∃ z, x.run = ok z ∧ y = .ok z.toOption := thenMap_ok h
theorem new_inquiry (U : U32) (v : alloc.vec.Vec U8) : Inquiry.new U v = ok (inquiryOn U.val (bytes v.val) []) := by
  simp [Inquiry.new, inquiryOn, bytesOf_of (v := .new U8) (b := []) rfl, toVec_nil]
theorem add_inquiry (W : Words64) (U : ℕ) (ask : Bytes) (l : List (Bytes × Sheet)) (hl : l.length ≤ 32) {x y} (h : Matches IsCase x y) :
    Inquiry.add (inquiryOn U ask l) x ⦃ b I => (b = true ↔ y.toOption.isSome) ∧ I = inquiryOn U ask (l ++ y.toOption.toList) ⦄ := by
  have M := usize_max W
  unfold Inquiry.add
  rcases x with ⟨v, s⟩ | e <;> rcases y with e' | ⟨v', s'⟩ <;> try exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    have e : (inquiryOn U ask l).shadows.val = l.map (·.2) := toVec_le (by simp; omega)
    simp only [uncurry_apply_pair]
    have : (inquiryOn U ask l).shadows.val.length ≤ 32 := by simpa [e] using hl
    step as ⟨u, hu⟩
    refine ⟨by simp [Except.toOption], ?_⟩
    rw [e] at hu
    simp [inquiryOn, Except.toOption, ← hu, toVec_self]
  · simp [Except.toOption]
theorem case_le (W : Words64) {U ask} {l : List (Bytes × Sheet)} (h : ∀ x ∈ l, x.1.length < 2 ^ 24) :
    (inquiryOn U ask l).case.val.length + (inquiryOn U ask l).beside.val.length < 2 ^ 25 := by
  have M := usize_max W
  have : (l.getLast?.elim [] (·.1)).length < 2 ^ 24 := by
    rcases e : l.getLast? with _ | x
    · simp
    · exact h x (List.mem_of_getLast? e)
  rw [inquiryOn, ← bytes_length, bytes_bytesOf (by omega), toVec_nil]
  simpa using this.trans (by norm_num)
theorem source_le (W : Words64) (hg : Robust g.profile) {y : Tale} (h : y.Told g 0) : ∀ s ∈ y.sources, (SeedEngineFirm.birthBytes s.birth).length = 171 :=
  fun s m => (((sources_holds W).2.2.2 g hg).2.2 s (h.signers.2.2 s m).1).1
variable [X : frazil_robust.Ext]
omit X in
theorem lanes_case_le (W : Words64) (hg : Robust g.profile) (hr : IsCourse r c) (h : c.tale.Told g 0) {j i v s x}
    (e : (lanesShadow g t j c.tale i v s).run = ok (.ok x)) : x.1.length < 2 ^ 24 := by
  unfold lanesShadow at e
  obtain ⟨_, -, ⟨⟩⟩ | ⟨d, e1, e⟩ := bind_ok e
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, e2, e⟩ := bind_ok e
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, -, e⟩ := bind_ok e
  cases ok_inj e
  obtain ⟨k, -⟩ | ⟨-, ⟨⟩⟩ := test_ok e2
  have a : d.length = 64 := by
    rcases e' : c.tale.sentUnder i with _ | d' <;> rw [e'] at e1 <;> cases ok_inj e1
    obtain ⟨s, m, rfl⟩ := Option.map_eq_some_iff.1 e'
    have := List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some m)
    rw [← hr.reads.tale] at this
    obtain ⟨z, -, e⟩ := List.mem_map.1 this
    simp [← e]
  have b : c.tale.hashes[i]!.length ≤ 48 := by
    by_cases k : i < c.tale.hashes.length
    · exact (h.hashes.2 _ (mem_getElem! k)).le
    · rw [getElem!_neg c.tale.hashes i k]; exact Nat.zero_le _
  have d : (c.tale.sources[c.tale.seats[i]!.attempt.1]?.elim [] fun s => SeedEngineFirm.birthBytes s.birth).length ≤ 171 := by
    rcases e' : c.tale.sources[c.tale.seats[i]!.attempt.1]? with _ | s
    · simp
    · exact (source_le W hg h s (List.mem_of_getElem? e')).le
  simp only [List.length_append, le_length]
  omega
omit X in
theorem dispute_case_le (W : Words64) (hg : Robust g.profile) (hc : Ended g c) {x} (hx : FitFeud c x) {j u v y}
    (e : (disputeShadow g t j c.tale x u v).run = ok (.ok y)) : y.1.length < 2 ^ 24 := by
  unfold disputeShadow at e
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, -, e⟩ := bind_ok e
  cases ok_inj e
  have w := hc.1.sizes; have p := hc.1.tale.1
  have a := flat_within (fun s m => (source_le W hg p.toTold s m).le) p.counts.1
  have b : (c.tale.steps.flatMap fun s => le 1 s.masked ++ le 1 s.released).length ≤ 32 * 2 := flat_within (fun _ _ => by simp) (by omega)
  have d : ((c.tale.seats.zip c.tale.hashes).flatMap fun s => le 1 s.1.attempt.1 ++ le 1 s.1.attempt.2 ++ le 1 s.1.kit.1 ++ le 2 s.1.kit.2 ++ s.2).length ≤
      16 * 53 := flat_within (fun s m => by simp [p.hashes.2 _ (List.of_mem_zip m).2]) (by simp; omega)
  have := hx.2.1; have := hx.2.2
  simp only [Tale.bytes, List.length_append, le_length, pack, List.flatMap_cons, List.flatMap_nil, List.length_nil] at *
  omega

end Refine.FrazilRobust.Proof.Bureau
