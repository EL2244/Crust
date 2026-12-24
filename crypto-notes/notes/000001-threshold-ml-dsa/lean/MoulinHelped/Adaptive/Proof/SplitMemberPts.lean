import MoulinHelped.Adaptive.Proof.SplitKin
/-! # The points of a member of a family -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {i : Kin G} {C : Crowd G} {d : Transcript G} {n : Noise G} {v : Vals} {k : ℕ} {j : Party G}

/-- C is a test that can go on, and each honest tester has a run in it. -/
structure Live (i : Kin G) (C : Crowd G) : Prop where
  mem : C ∈ i.cs
  test : Tests C
  free : ¬ i.Γ.stuck C.no
  has : ∀ j ∈ C.t.testers \ G.corrupt, Has i.s C.no j
/-- The points of member n in the session of C. -/
def Kin.pts (i : Kin G) (C : Crowd G) (n : Noise G) : Party G → OutputShares := points (i.at n).2.1 C.no
/-- What member n adds to the coin. -/
def spin (i : Kin G) (C : Crowd G) (n : Noise G) : Elt := if Shut i.s C i.Γ then nth n C.no 5 else 0
/-- In a key generation the first record is that of d. -/
def Based (i : Kin G) (C : Crowd G) (d : Transcript G) : Prop := C.t.receivers = ∅ → first i.s C d = cut (2944, 1280) (C.record d C.totT)
/-- v is a true record of the key in member n. -/
structure Truly (i : Kin G) (C : Crowd G) (d : Transcript G) (n : Noise G) (v : Vals) : Prop where
  whole : whole v = first i.s C d + recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (first i.s C d)
  key : tagKey v = nth n C.keyNo 6
  keyOf : keyOf v = keyOf (first i.s C d)
/-- The gap of the test on d in member n. -/
def gapAt (i : Kin G) (C : Crowd G) (d : Transcript G) (n : Noise G) : Elt :=
  xOf (nth n C.keyNo 6) (nth n C.keyNo 7) (first i.s C d) (errs i.s C d) C.r

/-- The run b in member n. -/
def Kin.up (i : Kin G) (n : Noise G) (b : OnlineRun G) : OnlineRun G :=
  (realGap i.s i.Γ i.cs n).run ((shift i.w (mask i.s i.Γ i.cs n)).run b)
/-- What member n adds to the values of the test. -/
def rowGap (i : Kin G) (C : Crowd G) (n : Noise G) : Vals := let x := loc i.s C i.Γ n
  mask i.s i.Γ i.cs n C.no + row (testRow C i.Γ x) - notes i.s C.no - mend i.s C i.Γ x
/-- What member n adds to the secrets of the session. -/
def outGap (i : Kin G) (C : Crowd G) (n : Noise G) : OutputShares :=
  if C.t.receivers = ∅ then makeGap (nth n C.keyNo 6) (nth n C.keyNo 7) (rowGap i C n) C.totT
  else Pi.single .keyMask (keyGap i.s C.keyNo (nth n C.keyNo 6) (nth n C.keyNo 7)) + Pi.single .tagTest (rowGap i C n)

theorem at_runs : (i.at n).2.1.runs = i.s.runs.map (i.up n) := List.map_map
theorem at_tags : (i.at n).2.1.tags = i.s.tags := rfl
theorem mem_at {b' : OnlineRun G} : b' ∈ (i.at n).2.1.runs ↔ ∃ b ∈ i.s.runs, i.up n b = b' := by rw [at_runs, List.mem_map]
theorem has_member {no : ℕ} : Has (i.at n).2.1 no j ↔ Has i.s no j :=
  ⟨fun ⟨_, h, e⟩ => let ⟨b, hb, e'⟩ := mem_at.1 h; ⟨b, hb, by subst e'; exact e⟩, fun ⟨b, hb, e⟩ => ⟨_, mem_at.2 ⟨b, hb, rfl⟩, e⟩⟩
theorem shares_at {no : ℕ} (h : Has i.s no j) : ∃ b ∈ i.s.runs, b.party = j ∧ b.own.1 = no ∧ (i.at n).2.1.sharesOf no j = (i.up n b).own.2 := by
  rw [State.sharesOf, at_runs, List.find?_map]
  rcases e : i.s.runs.find? ((fun b => decide (b.party = j ∧ b.own.1 = no)) ∘ i.up n) with _ | b
  · obtain ⟨b, hb, p⟩ := h
    exact absurd (decide_eq_true p) (List.find?_eq_none.1 e b hb)
  · have p := List.find?_some e
    replace p : b.party = j ∧ b.own.1 = no := of_decide_eq_true p
    exact ⟨b, List.mem_of_find?_eq_some e, p.1, p.2, congrArg (fun o => (Option.map (i.up n) o).elim 0 fun x => x.own.2) e⟩
omit [Bad] in
theorem strip_in {o : OutputShares} {y : Output} (h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]) : strip o y = o y := if_pos h
omit [Bad] in
theorem strip_out {o : OutputShares} {y : Output} (h : y ∉ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]) : strip o y = 0 := if_neg h
theorem total_strip (s : Finset (Party G)) (f : ℕ) (E : Party G → OutputShares) : secretOf s f (fun j => strip (E j)) = strip (secretOf s f E) := by
  funext y
  by_cases h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]
  · rw [strip_in h]; exact total_congr fun j _ => strip_in h
  · rw [strip_out h, total_apply]; simp only [strip_out h, through, smul_zero, sum_const_zero]
theorem outGap_out {y : Output} (h : y ∉ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]) : outGap i C n y = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold outGap makeGap
  split_ifs <;> simp only [Pi.add_apply, Pi.single_eq_of_ne h.2.2.1, Pi.single_eq_of_ne h.2.2.2.1, Pi.single_eq_of_ne h.2.2.2.2, add_zero]
theorem outGap_test : outGap i C n .tagTest = rowGap i C n := by
  unfold outGap makeGap
  split_ifs <;> simp
variable (hG : G.Ok) (good : Good i.s i.Γ g i.w i.ds) (L : Live i C)
include good L in
theorem pts_eq (hj : j ∈ C.t.testers \ G.corrupt) : i.pts C n j = strip (C.E j) + vanishing (land C.t) j • outGap i C n := by
  obtain ⟨b, hb, rfl, no, e⟩ := shares_at (n := n) (L.has j hj)
  have ht := L.test
  have ok := good.ok L.mem
  have hC := good.at L.mem
  have H := good.hid L.mem ht
  have c : b.party ∈ C.t.testers := (mem_sdiff.1 hj).1
  let x := loc i.s C i.Γ n
  have e2 : (i.up n b).own.2 = b.own.2 + lump C.t (mask i.s i.Γ i.cs n C.no) b.party +
      (filled i.s C i.Γ x b.party - lump C.t (notes i.s C.no + mend i.s C i.Γ x) b.party) := by
    show b.own.2 + lump (taskAt i.w b.own.1) (mask _ _ _ _ b.own.1) _ + i.cs[b.own.1]?.elim 0 _ = _
    rw [no, hC, Option.elim, if_pos ht, good.task L.mem]
    show _ + (_ - lump _ (notes i.s b.own.1 + _) _) = _
    rw [no]; rfl
  funext y
  rw [Kin.pts, points, e]
  by_cases h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]
  swap
  · rw [Pi.add_apply, strip_out h, strip_out h, Pi.smul_apply, outGap_out h, smul_zero, add_zero]
  have own := (own_of good.well.tidy L.mem ht hb no).2.2 y (by rintro rfl; simp at h)
  rw [Pi.add_apply, strip_in h, strip_in h, e2, Pi.add_apply, Pi.add_apply, own, add_assoc, Pi.smul_apply]
  refine congrArg _ ?_
  by_cases t : y = .tagTest
  · subst t
    obtain ⟨τ, t1, -, t3⟩ := H.test x
    rw [outGap_test, rowGap, Pi.sub_apply, lump_at ht c, lump_at ht c, t1 _ hj, t3 L.free]
    simp only [smul_add, smul_sub]; abel
  rw [Pi.sub_apply, lump_ne _ _ _ t, lump_ne _ _ _ t, zero_add, sub_zero, outGap]
  rcases ht.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
  · have seat : b.party ∈ C.t.parties \ G.corrupt := by rw [m, testers_make] at hj; rw [m]; exact hj
    rw [if_pos (new_make m), (H.make (new_make m)).2 x _ seat y (by rintro rfl; simp at h) t, show land C.t = C.t.committee by rw [m]; rfl]
    simp only [makeGap, Pi.add_apply, Pi.single_eq_of_ne t]; rfl
  · have hn := new_hand ok m
    have new : b.party ∈ C.t.receivers := by rwa [Task.testers, if_neg hn] at c
    rw [if_neg hn, Pi.add_apply, Pi.single_eq_of_ne t, add_zero]
    by_cases q : y = .keyMask
    · subst q
      rw [Pi.single_eq_same]
      exact (H.hand hn).2 L.free x _ (mem_sdiff.2 ⟨new, (mem_sdiff.1 hj).2⟩)
    · have old : b.party ∉ S := fun o => disjoint_left.1 (disjoint_old_new ok) (by rw [m]; exact o) new
      rw [Pi.single_eq_of_ne q, smul_zero, filled, m]
      cases y <;> first | exact absurd rfl t | exact absurd rfl q | (simp only [fill, old, decide_false]; done) | simp at h
include hG good L in
theorem tot_eq : (crowd C.t (i.pts C n)).totT = strip C.totT + outGap i C n := by
  have ok := good.ok L.mem
  obtain ⟨e, e'⟩ := testers_land ok L.test
  have := total_Z hG e.le (e' ▸ honest_testers hG ok L.test) (outGap i C n)
  rw [← e'] at this
  rw [← this, Crowd.totT, Crowd.totT, ← total_strip, ← total_add]
  exact funext fun y => total_congr fun j hj => congrFun (pts_eq good L hj) y
end MoulinHelped.Adaptive.Rift
