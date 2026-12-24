import Refine.StatelessKeygen.Witness.PartBText
import Refine.StatelessKeygen.Witness.Reach
import Refine.StatelessKeygen.Proof.RoundTrip
/-! # The crate's own calls give each reply of part B -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical nunatak_stateless
open Refine.Stateless (Words64)

/-- The party answers some requests in turn, with replies of the listed kinds (Table 17 of specs/nunatak-stateless.md). -/
inductive Plays (X : Outside) : keygen.Party → List ℕ → keygen.Party → Prop
  | nil x : Plays X x [] x
  | cons {x rq b y k l z} : @keygen.Party.answer X x rq = ok (.Ok b, y) → (bytes b.val)[64]? = some (.ofNat 256 k) →
    Plays X y l z → Plays X x (k :: l) z
/-- new gives a party that replies Accept, Commit, Proof, Ends, Vector, Vector and Final, and then holds a final state. -/
def PartB : Prop := Words64 → ∃ X E u sk f x z p, @Laws X E.toCalls ∧ @keygen.Party.new X 0#usize u sk f = ok (.Ok x) ∧
  Plays X x [2, 6, 7, 10, 11, 11, 12] z ∧ Holds E z p ∧ p.final.isSome

theorem turn (h : Claim) (w : Words64) {x p p' r k} (g : Holds env x p) {s : Step} (e : env.step p s = (.ok r, p'))
    (hk : r.bytes.head? = some (.ofNat 256 k)) (hs : s.Whole) (hl : s.bytes.length < 2 ^ 32) :
    ∃ y, Holds env y p' ∧ ∀ l z, Plays outside y l z → Plays outside x (k :: l) z := by
  obtain ⟨rq, eq, sh⟩ := exSlice _ hl
  obtain ⟨⟨a, y⟩, run, c, g'⟩ := spec_imp_exists (@Steps.answer outside _ _ _ (steps h w g) rq sh)
  have rd : Request.read s.bytes = some (.one s) := roundTrips_hold.request (.one s) hs
  simp only [eq, Setting.answer, rd, Setting.request, e, Except.map] at c g'
  obtain ⟨b, rfl, eb⟩ := Gives.of_ok c
  refine ⟨y, g', fun _ _ m => .cons run ?_ m⟩
  rw [eb, List.getElem?_append_right (by simp), ← List.head?_eq_getElem?.symm.trans hk]
  simp
theorem nothing_short : Vector14 nothing := by rw [Vector14, nothing, List.length_replicate]; norm_num
theorem macs_fit : Macs (four fun _ => zeros 32) := ⟨by simp [four], by simp [four, Each]⟩
theorem opening_length (k : ℕ) {v : List Fq} (h : Vector14 v) :
    (n1 k ++ (n1 1 ++ valueBytes v ++ (four fun _ => zeros 32).flatten)).length < 2 ^ 32 := by
  unfold Vector14 at h
  simp [valueBytes_length, four, List.range_succ]; omega
theorem partB (h : Claim) : PartB := fun w => by
  obtain ⟨u, sk, f, x0, run, g0⟩ := starts h w
  obtain ⟨v, lv, ev⟩ := expands
  have o0 : others 0 0 = [1, 2, 3] := by decide
  have o1 : others 1 1 = [0, 2, 3] := by decide
  have o2 : others 2 2 = [0, 1, 3] := by decide
  have n := nothing_short
  have ln : (valueBytes nothing).length < 2 ^ 20 := by rw [valueBytes_length]; unfold Vector14 at n; omega
  obtain ⟨_, _, v1, e1, k1, r1, -⟩ := listed (bytes sk.val) (zeros 64)
  obtain ⟨x1, g1, p1⟩ := turn h w g0 e1 k1 ⟨list_whole, ⟨by simp [twoDeals], by
    simp [twoDeals, header_whole, Item.Whole, Item.Fits, item]⟩, by simp [UpTo], by simp [UpTo]⟩ (by
    simp [Step.bytes, listBytes, Listed.bytes, counted, list, twoDeals, Header.bytes, Item.bytes, header, item, apart, o0, o1, o2,
      four, str4, windowBytes, List.range_succ])
  obtain ⟨_, _, v2, e2, k2, r2, a2⟩ := committed r1
  obtain ⟨x2, g2, p2⟩ := turn h w g1 e2 k2 ⟨nofun, n, by simp [UpTo]⟩ (by
    simp [Step.bytes, flagged, windowBytes, counted]; omega)
  obtain ⟨_, _, v3, e3, k3, r3, a3⟩ := proved r2 a2
  obtain ⟨x3, g3, p3⟩ := turn h w g2 e3 k3 ⟨n, by simp [UpTo, fars, far, Window.Whole, Window.Fits, Window.Sound]⟩ (by
    simp [Step.bytes, windowBytes, counted, fars, far, Window.bytes]; omega)
  obtain ⟨_, _, v4, e4, k4, r4, a4⟩ := ended' r3 a3
  obtain ⟨x4, g4, p4⟩ := turn h w g3 e4 k4 (by simp [Step.Whole, UpTo, shown, blankProof, Proof.Whole]) (by
    simp [Step.bytes, counted, shown, blankProof, Proof.bytes, flagged, K.bytes, List.replicate])
  obtain ⟨_, _, v5, e5, k5, r5, a5⟩ := cubed r4 a4
  have l4 := a4.2.2.2.2
  obtain ⟨x5, g5, p5⟩ := turn h w g4 e5 k5 ⟨sigs_fit (by simp) (by simp), by simp [UpTo, shownEnds, Vector14, beside, line, l4]⟩ (by
    simp [Step.bytes, counted, Sigs.bytes, sigs, shownEnds, valueBytes_length, beside, line, l4])
  obtain ⟨c, ec⟩ := factors_ones (n := 5635) (by norm_num)
  have t : (List.replicate 5635 (1 : Fq) ++ v).take 5635 = .replicate 5635 1 := List.take_left' List.length_replicate
  have d : (List.replicate 5635 (1 : Fq) ++ v).drop 5635 = v := List.drop_left' List.length_replicate
  have short (a b : List Fq) (m : a.length ≤ 2 ^ 14) : Vector14 (aiming a b) := by
    rw [Vector14, aiming, List.length_zipWith]; omega
  obtain ⟨_, _, v6, e6, k6, r6, a6⟩ := keyed r5 (by rw [List.length_append, List.length_replicate, lv, a5.2.2]) (t.symm ▸ ec)
    (d.symm ▸ ev) a5
  have s5 := short v5.cubes (.replicate 5635 1 ++ v) (by rw [a5.2.2]; norm_num)
  obtain ⟨x6, g6, p6⟩ := turn h w g5 e6 k6 ⟨(by decide : 1 < 4), s5, macs_fit⟩ (opening_length 9 s5)
  obtain ⟨_, q, e7, k7, a7⟩ := signed r6 lv a6
  have s6 := short v6.t (.replicate 1536 0) (by rw [a6.2.2.2]; norm_num)
  obtain ⟨x7, g7, p7⟩ := turn h w g6 e7 k7 ⟨(by decide : 1 < 4), s6, macs_fit⟩ (opening_length 10 s6)
  exact ⟨outside, env, u, sk, f, x0, x7, q, laws, run, p1 _ _ (p2 _ _ (p3 _ _ (p4 _ _ (p5 _ _ (p6 _ _ (p7 _ _ (.nil _))))))), g7, a7⟩

end Refine.StatelessKeygen.Witness
