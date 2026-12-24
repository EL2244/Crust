-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Planes
import Refine.Flat203.Proof.Same.HeldAbs
/-! # The tests on rows and on leaves -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Classical Finset Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat (cat eqR part Digested)
variable [X : Ext] {dig : Bool} {S : Digested} {x : Points Fq Fp} {l : Linked L} {w : ℕ → Fq} {start : Fp → Fp}

/-- The count of segments over F in each form. -/
def segments : pins.Form → ℕ
  | .Whole => 12
  | .Half => 11
/-- The two tables of leaves in each form. -/
def ringLeaves (form : pins.Form) (S : Digested) (x : Points Fq Fp) (l : Linked L) (w : ℕ → Fq) : ℕ → L :=
  leafTable S.high (entries S) (ringPart form) fun m i => baseOf A l.eta 0 (w m * entryAt S x.xu x.xs i)
@[inherit_doc ringLeaves]
def digestLeaves (form : pins.Form) (S : Digested) (x : Points Fq Fp) (l : Linked L) : ℕ → L :=
  leafTable S.high (entries S) (digitPart (places form) 7) fun m i => baseOf B l.eta dq (eqR 4 x.yg m * entryAt S x.yu x.ys i)

omit X in
theorem over_fp_spec (form : pins.Form) : planes.over_fp form ⦃ v => v.val.map partN = placed (places form) 7 ⦄ :=
  planes_digits_spec form 7#usize (by simp) (by simp)
omit X in
theorem entries_le (h4 : 4 ≤ S.r) (hn : S.r ≤ S.n + 4) (hs : S.slots ≤ 2 ^ S.n) : entries S ≤ 2 ^ (S.high + 4) := by
  have e : 2 ^ S.n = 2 ^ (S.r - 4) * 2 ^ S.high := by
    rw [← pow_add]; congr 1; unfold Aggregate.Flat.Pub.high; omega
  have h0 := Nat.two_pow_pos (S.r - 4)
  have : (S.slots + 2 ^ (S.r - 4) - 1) / 2 ^ (S.r - 4) < 2 ^ S.high + 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_add]; omega)
  rw [Refine.Flat.entries, pow_add]
  omega

theorem check_leaves_spec {R : Type} (rn : run.Runner R) (r : R) (form : pins.Form) {sh : link.Shape} {c : link.LeafClaim}
    {pts : primes.Rounds} (ws : Slice fq.F) (ds : Slice fp.Fp) (hsh : ShapeIs sh S) (h4 : 4 ≤ S.r) (hn : S.r ≤ S.n + 4)
    (hb : S.n ≤ 20) (hs : S.slots ≤ 2 ^ S.n) (hc : LeafIs c (dq + if dig then dp else 0) (S.wide + 6) dig l)
    (hp : RoundsIs pts S.n 4 dig start x) (hw : Pt IsF ws.val (segments form) w) (hd : dig → Pt IsG ds.val 16 (eqR 4 x.yg)) :
    link.held.check_leaves rn r form sh c pts.ring ws pts.digest ds ⦃ out => out =
      if l.Leaves dig (S.wide + 6) (ringLeaves form S x l w) (digestLeaves form S x l) then .Ok () else .Err .Leaves ⦄ := by
  obtain ⟨e1, e2, e3⟩ := hsh
  have eh : sh.n.val + 4 - sh.r.val = S.high := by rw [e1, e2]; rfl
  have hh : S.high ≤ 20 := by unfold Aggregate.Flat.Pub.high; omega
  have hle := entries_le h4 hn hs
  have h20 : 2 ^ S.n ≤ 2 ^ 20 := pow_le hb
  unfold link.held.check_leaves
  step with over_f_spec as ⟨v, hv⟩
  step with of_planes_spec fq.F.Insts.CoreMarkerCopy fq_copy v pts.ring ws (sh := sh) (by omega) (by omega) (by omega) hw
    (e1 ▸ hp.xs) hp.xu as ⟨ring, hring⟩
  rw [hv, eh, e2] at hring
  have hdig : link.held.ShareFp.of_digest form sh pts.digest ds ⦃ d => ShareIs IsG d (if dig then placed (places form) 7 else [])
      (if dig then 16 else 0) (eqR 4 x.yg) (if dig then S.high + 4 else 0) (cat 4 x.yu fun k => x.ys (S.r - 4 + k)) ⦄ := by
    unfold link.held.ShareFp.of_digest link.held.Point.is_absent
    step as ⟨b, hb'⟩
    cases dig
    · rw [(hp.plain (by simp)).2.1] at hb'
      rw [if_pos (by simpa using hb'), WP.spec_ok]
      exact ⟨rfl, Pt.nil, Pt.nil⟩
    · have hg := hp.digest rfl
      have : pts.digest.coefficient.val ≠ [] := fun h => by have := hg.2.1.1; simp [h] at this
      rw [if_neg (by simpa [hb'] using this)]
      step with over_fp_spec as ⟨u, hu⟩
      refine WP.spec_mono (of_planes_spec fp.Fp.Insts.CoreMarkerCopy fp_copy u pts.digest ds (sh := sh) (by omega) (by omega)
        (by omega) (hd rfl) (e1 ▸ hg.1) hg.2.1) fun d h => ?_
      rwa [hu, eh, e2] at h
  step with hdig as ⟨digest, hdigest⟩
  step with of_block_spec (sh := sh) _ ring digest (by omega) (by omega) (by omega) (by omega) (Pt.deref hc.2.1)
    (by rw [eh]; exact le_rfl) as ⟨side, s1, s2, s3, s4, s5⟩
  rw [eh] at s1 s2
  have hF : ∀ p ∈ listed (ringPart form) 256, p.1 < 2 ^ 8 ∧ p.2.1 < segments form := by
    cases form
    exacts [parts_whole, parts_half]
  have hG : ∀ p ∈ if dig then placed (places form) 7 else [], p.1 < 2 ^ 8 ∧ p.2.1 < if dig then 16 else 0 := by
    cases dig
    · simp
    · cases form
      exacts [places_whole, places_half]
  step with side_sums_spec (count := entries S) rn r side hc.1 s1 s2 ⟨by omega, by omega⟩
    (by rw [s3, e2, e3, Refine.Flat.entries]; omega) hle (s4 ▸ hring) (s5 ▸ hdigest) ⟨by omega, by split <;> omega⟩
    (.inr ⟨by omega, hle⟩) (by cases dig <;> simp [hle]) hF hG as ⟨a, out, ho, ha, hb'⟩
  rw [ho]
  simp only [branch_ok, bind_tc_ok]
  step with array_get a 0#usize (by simp) as ⟨a0, h0⟩
  step with array_get a 1#usize (by simp) as ⟨a1, h1⟩
  step as ⟨u0, hu0⟩
  step as ⟨u1, hu1⟩
  step as ⟨pr, hpr⟩
  have first : toL u0 = ext (S.wide + 6) (ringLeaves form S x l w) l.point := by
    rw [hu0, h0]
    exact (congrArg (1 + ·) ha).trans (ext_leafTable S.high hle _ _ _).symm
  have second : toL u1 = if dig then ext (S.wide + 6) (digestLeaves form S x l) l.point else 1 := by
    rw [hu1, h1]
    refine (congrArg (1 + ·) hb').trans ?_
    cases dig
    · simp [sideSum_nil]
    · refine Eq.trans ?_ (ext_leafTable S.high hle _ _ _).symm
      refine congrArg (1 + ·) (sideSum_perm ?_ _ _ _ _)
      cases form
      exacts [placed_whole, placed_half]
  refine WP.spec_bind (show _ ⦃ y => toL y = l.map (toL pr) ⦄ from ?_) fun y hy => ?_
  · have := hc.2.2.2
    split <;> rename_i e <;> rw [e] at this
    · rw [WP.spec_ok, this.2]; rfl
    · exact this.2 pr
  step as ⟨b, hb''⟩
  rw [need_eq, WP.spec_ok]
  refine if_congr ?_ rfl rfl
  rw [hb'', hy, hpr, first, second, hc.2.2.1]
  rfl

omit X in
theorem require_leaves {sd : primes.held.Sides} {u : fq.F} {v : fp.Fp} {a b : Fq} {c d f : Fp} (h1 : IsF u a) (h2 : IsF sd.ring_want b)
    (h3 : IsG sd.side c) (h4 : IsG v d) (h5 : IsG sd.digest_claim f) : sd.require u v ⦃ out =>
      (out = .Ok () ∧ a = b ∧ c * d = f) ∨ ∃ k, out = .Err k ∧ ¬ (a = b ∧ c * d = f) ⦄ := by
  unfold primes.held.Sides.require
  step with fq_eq_spec h1 h2 as ⟨t, ht⟩
  rw [need_eq]
  cases t
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual_err, WP.spec_ok]
    exact .inr ⟨_, rfl, fun h => by simpa using ht.2 h.1⟩
  · simp only [if_true, bind_tc_ok, branch_ok]
    step with fp_mul_spec h3 h4 as ⟨m, hm⟩
    step with fp_eq_spec hm h5 as ⟨t, ht'⟩
    rw [need_eq, WP.spec_ok]
    cases t
    · exact .inr ⟨_, rfl, fun h => by simpa using ht'.2 h.2⟩
    · exact .inl ⟨rfl, ht.1 rfl, ht'.1 rfl⟩

/-- held.leaves accepts exactly if the three tests hold, for exponents whose tables are those of the form. -/
theorem leaves_spec {R : Type} (rn : run.Runner R) (r : R) {st : statement.held.Statement} {pts : primes.Rounds}
    {lk : link.held.Link} {sd : primes.held.Sides} {ring : Fq} {power : ℕ → ℕ → ℕ} (hpin : PinIs st.pin dig S)
    (hslots : st.slots ⦃ i => i.val = S.slots ⦄) (hp : RoundsIs pts S.n 4 dig start x) (hl : LinkIs lk dig S x l)
    (hsd : SidesIs sd dig S x (segments st.pin.form) w ring)
    (h1 : (fun i => raised l 0 A.d (power i)) = ringLeaves st.pin.form S x l w)
    (h2 : (fun i => raised l A.d B.d (power i)) = digestLeaves st.pin.form S x l) :
    held.leaves rn st pts lk sd r ⦃ out => (out = .Ok () ∧ Tests A B dig S x l ring power) ∨
      ∃ k, out = .Err k ∧ ¬ Tests A B dig S x l ring power ⦄ := by
  have hz : 4 ≤ S.r ∧ S.r ≤ S.n + 4 ∧ S.n ≤ 20 := by
    have := hpin.sizes
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  have rows : (rowsF A S x l = ring ∧ (if dig then sideG B S x else 1) * (if dig then rowsG A B S x l else 0) =
      if dig then x.claim' else 0) ↔ rowsF A S x l = ring ∧ (dig → sideG B S x * rowsG A B S x l = x.claim') := by
    cases dig <;> simp
  unfold held.leaves Tests
  rw [h1, h2]
  step with require_leaves hl.1 hsd.2.1 hsd.2.2.2.1 hl.2.1 hsd.2.2.2.2 as ⟨o, ho⟩
  rw [rows] at ho
  rcases ho with ⟨rfl, ho⟩ | ⟨k, rfl, ho⟩
  · simp only [branch_ok, bind_tc_ok]
    step with hslots as ⟨i, hi⟩
    simp only [link.Shape.new, bind_tc_ok]
    refine WP.spec_mono (check_leaves_spec rn r st.pin.form _ _ ⟨hpin.n, hpin.r, hi⟩ hz.1 hz.2.1 hz.2.2 hpin.slots.2 hl.2.2.2 hp
      (Pt.deref hsd.1) fun h => Pt.deref (hsd.2.2.1 h)) fun out h => ?_
    rw [h]
    split
    · exact .inl ⟨rfl, ho.1, ho.2, ‹_›⟩
    · exact .inr ⟨_, rfl, fun t => ‹¬ _› t.2.2⟩
  · simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact .inr ⟨_, rfl, fun t => ho ⟨t.1, t.2.1⟩⟩

/-- The whole form. -/
theorem whole_leaves_spec {R : Type} (rn : run.Runner R) (r : R) {st : statement.held.Statement} {pts : primes.Rounds}
    {lk : link.held.Link} {sd : primes.held.Sides} (hpin : PinIs st.pin dig S) (hf : st.pin.form = .Whole)
    (hslots : st.slots ⦃ i => i.val = S.slots ⦄) (hp : RoundsIs pts S.n 4 dig start x) (hl : LinkIs lk dig S x l)
    (hsd : SidesIs sd dig S x 12 (S.weight A x.rho x.xs x.xu) (wholeRing S x (S.weight A x.rho x.xs x.xu))) :
    held.leaves rn st pts lk sd r ⦃ out => (out = .Ok () ∧ WholeTests A B dig S x l) ∨
      ∃ k, out = .Err k ∧ ¬ WholeTests A B dig S x l ⦄ :=
  leaves_spec rn r hpin hslots hp hl (by rw [hf]; exact hsd) (by rw [hf]; exact raised_ring A B S _ l)
    (by rw [hf]; exact raised_digest A B S _ l)

end Refine.Flat203.Code
