-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegSteps
import Refine.FlatRegistered.Proof.Same.RegRounds
import Refine.FlatRegistered.Proof.Same.RegSides
import Refine.FlatRegistered.Proof.Same.RegRequire
import Refine.FlatRegistered.Proof.Same.RegLink
import Refine.FlatRegistered.Proof.Same.OneLink
import Refine.FlatRegistered.Proof.Same.OpeningJoined
import Refine.FlatRegistered.Proof.Same.Primes
import Refine.FlatRegistered.Proof.Same.Run
import Refine.Flat203.Proof.Settles
/-! # The check on registered keys after the known words -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite)
open Refine.Flat203 (RoundsBy TreeBy eight keyBytes)
open Aggregate.Registered (frame Sys Pub)
open Aggregate.Flat (cat)

/-- The statement holds the data P of the class y, and the words w of the message. -/
structure Stated (st : registered.statement.Statement) (y : Sys) (P : Pub) (w : ℕ → BitVec 64) : Prop where
  data : RegStIs st P y.gr
  cls : ClassIs st.pin y P.rounded
  words : ∀ i < 27, st.public.val[i]!.bv = w i
variable {st : registered.statement.Statement} {y : Sys} {P : Pub} {w : ℕ → BitVec 64}

theorem Stated.n (h : Stated st y P w) : P.n = y.n := h.data.pin.n.symm.trans h.cls.sizes.1
theorem Stated.small (h : Stated st y P w) : P.n ≤ 14 := by
  have := h.data.pin.ok.1
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  omega
theorem Stated.count (h : Stated st y P w) : st.indices.length = P.s := by simpa using congrArg List.length h.data.indices
theorem Stated.slots_le (h : Stated st y P w) : P.s ≤ P.slots ∧ 1 ≤ P.s ∧ P.slots ≤ 2 ^ P.n :=
  ⟨Nat.le_add_right _ _, h.data.pin.ok.2.1, h.data.pin.ok.2.2.1⟩
theorem Stated.in_use (h : Stated st y P w) : st.slots ⦃ r => r.val = P.slots ⦄ := by
  have h1 := h.slots_le
  have h2 : 2 ^ P.n ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) h.small
  unfold registered.statement.Statement.slots
  refine WP.spec_mono (slots_spec h.data.pin.digest _ (by simp only [Slice.len_val]; rw [h.count]; omega)) fun r hr => ?_
  rw [hr, Slice.len_val, h.count, h.data.pin.n, Bool.true_and]
  rfl
theorem Stated.tree (h : Stated st y P w) {i : Usize} (hi : i.val = P.slots) :
    TreeIs ⟨st.pin.base.n, st.pin.base.row_bits, st.pin.top, i⟩ P := ⟨h.data.pin.n, h.data.pin.r, h.data.pin.top, hi, h.data.pin.ok⟩

theorem reg_deref {α β : Type} [Inhabited α] {Q : α → β → Prop} {x : alloc.vec.Vec α} {n : ℕ} {p : ℕ → β} (h : Pt Q x.val n p) :
    Pt Q x.deref.val n p := by rwa [Rust.deref_val]
theorem absorbed_eq (n : ℕ) (l : Inner.Link L) : [suite.absorbed n l] = linksWords n (l.val, l.pl) none := rfl

variable [X : Ext] {g κ hr ht} {a k : ℕ} {tr : Reader} {s : Flat203.Reg.StOf suite} {m : Prop} {R : Type} (rn : run.Runner R) (u : R)

theorem reg_rest_spec (hX : Files X) (hs : Stated st y P w) (h : Rep (ctxOf g κ hr ht) (room P.n) k tr s m) {c1 c2 s₁ s₂ lk f l}
    (h1 : SampledIs P.n 13 c1 s₁) (h2 : SampledIs (P.n + 6) 3 c2 s₂) (hl : RegLinkIs lk P f l) :
    registered.api.rest rn tr st c1 c2 lk u ⦃ r => Settles r m (Flat203.Reg.rest suite y P g w s₁ s₂ l s) ⦄ := by
  obtain ⟨r1, x1⟩ := c1
  obtain ⟨r2, x2⟩ := c2
  obtain ⟨v, vs, hv, j1, j2, j3, j4, j5, j6, j7⟩ := class_joined hs.cls
  have hn := hs.data.pin.n
  have hy := hs.n
  have sl := hs.slots_le
  unfold registered.api.rest Flat203.Reg.rest
  rw [tape_eq (κ := κ) (hr := hr) (ht := ht), hv]
  simp only [List.headD_cons, List.tail_cons]
  refine WP.spec_bind (verify_registered_spec (a := 0) (B := Aggregate.Registered.bool8 suite.Y P.s w) (l₀ := l.planes P.r (P.e - 4))
    (p₁ := cat P.n s₁.2.1 s₁.2.2.1) (v₁ := s₁.2.2.2) hX ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, suite_Y⟩ rfl st.pin.base.n st.indices.len
    (hn ▸ hs.small) hs.count (hn ▸ sl.1.trans sl.2.2) st.public hs.words (hn ▸ hl.bits) ?_ (by rw [hn, Nat.zero_add]; exact h)) ?_
  · rw [hn]
    exact ⟨h1.2.1.congr fun i hi => (if_pos hi).symm, h1.2.2.1.congr fun i _ => by simp [drop, cat], h1.2.2.2⟩
  rintro ⟨r, tr1⟩ h3
  rw [hn] at h3
  rcases r with cl | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.stop (Agrees.err.1 h3)
  obtain ⟨z, s1, m1, e1, hz, h4⟩ := Agrees.ok.1 h3
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with reg_claims_spec (lo := y.second.n) h2 hl.entries hl.records as ⟨second, l3, hc⟩
  refine WP.spec_bind hs.in_use fun i hi => ?_
  unfold registered.opening.verify
  have e3 : (second.deref.len = 3#usize) := UScalar.eq_of_val_eq (by simpa using l3)
  simp only [e3, decide_true, need_eq, if_true, branch_ok, bind_tc_ok, core.slice.raw.from_ref]
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  obtain ⟨b, hb, hb'⟩ := hz.2.2.1
  refine WP.spec_bind (verify_joined_spec rn u (h4.mono le_rfl (by decide)) st.pin i _ _ _
    (c₁ := ⟨z.1, z.2.1, eqv 6 (drop 13 z.2.1), z.2.2⟩)
    (cs := Flat203.Reg.secondClaims suite s₂ (l.entries (P.e - 4)) (l.records (P.e - 4))) j1 j2 (hv ▸ hs.cls.schedule)
    (by rw [hs.cls.first.2.2.2.1, hs.cls.first.2.2.2.2]; exact j3) (by rw [hs.cls.second.2.1, hs.cls.second.2.2]; exact j4) j5 j6 j7
    (Nat.le_add_right_of_le Nat.one_le_two_pow) (by rw [hi, hn]; omega) hs.cls.sizes.1
    ⟨rfl, fun t ht => ?_⟩ ⟨by simpa using l3, by simp only [Rust.deref_val, ← hy]; exact hc⟩) ?_
  · obtain rfl : t = 0 := by simpa using ht
    exact ⟨hy ▸ hz.1, hz.2.1, hz.2.2.2, by show match cl.bits with | .Eq b => _ | .Word => _; rw [hb]; exact ⟨_, hb', fun _ _ => rfl⟩⟩
  rintro ⟨r, tr2⟩ h5
  rw [hi, hs.cls.first.2.2.2.1, hs.cls.first.2.2.2.2, hs.cls.second.2.1, hs.cls.second.2.2,
    show fn (Array.make 2#usize [a1, a2]).val[0]! = s₁.1 from by rw [ha1]; exact h1.1,
    show fn (Array.make 2#usize [a1, a2]).val[1]! = s₂.1 from by rw [ha2]; exact h2.1] at h5
  rcases r with _ | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.after e1 (Settles.stop (Agrees.err.1 h5))
  obtain ⟨_, s2, m2, e2, -, h6⟩ := Agrees.ok.1 h5
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_mono (finish_spec h6) fun r h7 => Settles.after e1 (Settles.after e2 ?_)
  by_cases c : s2.left = []
  · rw [show Soft.need _ s2 = some ((), s2, False) from if_pos c]
    cases r
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, _, _, rfl, by simpa using h7.1⟩
    · exact iff_of_false nofun fun ⟨_, _, _, e, h8⟩ => h7 ⟨fun h9 => h8 (.inl h9), c⟩
  · rw [show Soft.need _ s2 = none from if_neg c]
    cases r
    · exact absurd h7.2 c
    · exact iff_of_false nofun nofun

theorem reg_ends_spec (hs : Stated st y P w) {pts places sides folds lk x pl f l}
    (hx : RoundsIs pts P.n (4 + P.cut.lc) true (Flat203.Reg.shownAt B P) x) (hp : PlacesIs places pl)
    (hd : RegSidesIs sides P (Flat203.Reg.mid A B P x pl) f)
    (hf : FoldsIs folds P (Flat203.Reg.start A B P (Flat203.Reg.mid A B P x pl)) f) (hl : RegLinkIs lk P f l)
    (hT : TreeBy (F := frame suite) X.sha512 listLabel (fn folds.opened.name) g 0) :
    registered.api.ends rn st pts places sides folds lk u ⦃ r => (∃ z, r = .Ok z) ↔
      Flat203.Reg.Ends suite P g (fn folds.opened.root) (Flat203.Reg.mid A B P x pl) f l ⦄ := by
  have eqs : registered.api.equations rn places sides folds lk u ⦃ r => Decides r
      (Flat203.Opens (F := frame suite) g 0 23 136 (Flat203.distinct f.xs) f.rows f.sibs (fn folds.opened.root) ∧
        Flat203.Reg.longF A P f l.V = f.claim ∧ Flat203.Reg.longG B P f l.V = f.claim') ⦄ := by
    unfold registered.api.equations
    refine WP.spec_bind (key_root_spec hf.opened hs.data.pin.tq.2.2 hT) fun r h1 => ?_
    rcases r with _ | e
    · simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
      refine WP.spec_mono (reg_require_spec rn u _ hs.data.pin.tq.2 hp hd hf hl.rows) fun r h2 => ?_
      cases r
      · exact ⟨h1, h2⟩
      · exact fun h => h2 h.2
    · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
      exact fun h => h1 h.1
  obtain ⟨d1, d2, d3, -⟩ := hx.digest rfl
  unfold registered.api.ends registered.api.leaves
  refine WP.spec_bind eqs fun r h1 => ?_
  simp only [bind_assoc]
  step with digits_spec st.pin.base as ⟨d, hd'⟩
  refine WP.spec_bind hs.in_use fun i hi => ?_
  simp only [registered.link.Tree.new, bind_tc_ok]
  refine WP.spec_bind (reg_leaves_spec rn u (o := Flat203.Reg.mid A B P x pl) _ _ (hs.tree hi) hl
    ⟨hx.xs, hx.xu, reg_deref hd.ring, d1, d2, reg_deref hd.digits, by rw [hd'.bits, hs.data.pin.n]; rfl⟩ (reg_deref hf.ring)
    (reg_deref hf.digest) (hd.weights _)) fun r' h2 => ?_
  rw [paired_eq, WP.spec_ok]
  cases r <;> cases r'
  · exact iff_of_true ⟨_, rfl⟩ ⟨h1, h2⟩
  · exact iff_of_false nofun fun h => h2 h.2
  · exact iff_of_false nofun fun h => h1 h.1
  · exact iff_of_false nofun fun h => h1 h.1

theorem reg_check_spec (hX : Files X) (hs : Stated st y P w) {known : List Word}
    (hk : st.words ⦃ v => wds v.val = known ⦄) (hκ : κ = eight X.sha512 (keyBytes keyLabel (byte st.pin.base.byte) known))
    (hT : TreeBy (F := frame suite) X.sha512 listLabel (fn st.name) g 0) (proof : Slice U64)
    (hp : known.length ≤ 2 ^ 16 ∧ proof.length ≤ 2 ^ 17) : registered.api.check rn st proof u ⦃ r => (∃ z, r = .Ok z) ↔
      (Flat203.Reg.check suite y P g w (fn st.root)).Passes
        (started (ctxOf g κ hr ht) (byte st.pin.base.byte) known (wds proof.val)) ⦄ := by
  have hn := hs.data.pin.n
  have n14 := hs.small
  have g11 := suite_g
  have hw : nw ≤ 4 := by decide
  obtain ⟨-, -, -, -, -, c1, c2, -⟩ := class_numbers hs.cls.mem
  have top : P.top = y.top := hs.data.pin.top.symm.trans hs.cls.sizes.2.2.1
  unfold registered.api.check
  step with hk as ⟨v, hv⟩
  have lv : v.val.length = known.length := by rw [← hv, wds_length]
  refine WP.spec_bind (keyed_spec (c := ctxOf g κ hr ht) (a := room P.n) st.pin.base.byte v.deref proof
    (by rw [Rust.deref_val, hv]; exact hκ) (by
      have : room P.n ≤ 2 * (2 + 4 * 15) := by show 2 * (2 + nw * (P.n + 1)) ≤ _; nlinarith
      simp only [Slice.length, Rust.deref_val] at hp ⊢
      show _ ≤ 2 ^ 18
      omega)) fun tr h => ?_
  rw [Rust.deref_val, hv] at h
  generalize started (ctxOf g κ hr ht) (byte st.pin.base.byte) known (wds proof.val) = s at h
  refine WP.spec_mono (P₀ := fun r => Settles r False (Flat203.Reg.check suite y P g w (fn st.root) s)) ?_ fun r hr => hr.passes
  unfold Flat203.Reg.check
  rw [← bind_assoc]
  refine WP.spec_bind (reg_first_spec h _ hs.cls.form (hn ▸ n14)) ?_
  rintro ⟨r, tr1⟩ h1
  rw [hn] at h1
  rcases r with x1 | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.stop (Agrees.err.1 h1)
  obtain ⟨s₁, t1, m1, e1, q1, h1⟩ := Agrees.ok.1 h1
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_mono ?_ fun _ => Settles.after e1
  rw [tape_eq (κ := κ) (hr := hr) (ht := ht)]
  refine WP.spec_bind (primes_rounds_spec (Flat203.Reg.shownAt B P) h1 hn hs.data.pin.digest hs.cls.nonces.1 (by show _ ≤ 56; omega)
    trivial (by show 9 * _ ≤ if _ then 208 else 207; split <;> omega)
    (by show 9 * 8 + 5 ≤ (if _ then 208 else 207) - 9 * _; split <;> omega)) ?_
  rintro ⟨r, tr2⟩ h2
  rcases r with pts | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.stop (Agrees.err.1 h2)
  obtain ⟨x, t2, m2, e2, q2, h2⟩ := Agrees.ok.1 h2
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_mono ?_ fun _ => Settles.after e2
  refine WP.spec_bind (places_spec h2) ?_
  rintro ⟨r, tr3⟩ h3
  rcases r with places | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.stop (Agrees.err.1 h3)
  obtain ⟨pl, t3, m3, e3, q3, h3⟩ := Agrees.ok.1 h3
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_mono ?_ fun _ => Settles.after e3
  refine WP.spec_bind (reg_sample_spec h3 _ (hn ▸ n14)) ?_
  rintro ⟨r, tr4⟩ h4
  rw [hn] at h4
  rcases r with x2 | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.stop (Agrees.err.1 h4)
  obtain ⟨s₂, t4, m4, e4, q4, h4⟩ := Agrees.ok.1 h4
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_mono ?_ fun _ => Settles.after e4
  refine WP.spec_bind (folds_spec h4 hs.data (Flat203.Reg.start A B P (Flat203.Reg.mid A B P x pl))) ?_
  rintro ⟨r, tr5⟩ h5
  dsimp only [WP.uncurry'] at h5
  rcases r with folds | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.stop (Agrees.err.1 h5)
  obtain ⟨f, t5, m5, e5, ⟨q5, qn, qr⟩, h5⟩ := Agrees.ok.1 h5
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_mono ?_ fun _ => Settles.after e5
  refine WP.spec_bind hs.in_use fun i hi => ?_
  simp only [registered.link.Tree.new, bind_tc_ok]
  refine WP.spec_bind (reg_link_spec rn u h5 (hs.tree hi) _ (by rw [hs.cls.nonces.2.1]; omega) _ _ (reg_deref q5.ring)
    (reg_deref q5.digest)) ?_
  rintro ⟨r, tr6⟩ h6
  dsimp only [WP.uncurry'] at h6
  rw [hs.cls.nonces.2.1, ← top] at h6
  rw [Std.uncurry_apply_pair]
  refine WP.spec_bind (reg_sides_spec rn u hs.data q2 q3 q5) ?_
  rintro _ ⟨sides, rfl, q7⟩
  rcases r with lk | e
  swap
  · simp only [paired_eq, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Settles.stop (Agrees.err.1 h6)
  obtain ⟨l, t6, m6, e6, q6, h6⟩ := Agrees.ok.1 h6
  simp only [paired_eq, branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_mono ?_ fun _ => Settles.after e6
  refine WP.spec_bind (reg_rest_spec rn u hX hs h6 q1 q4 q6) fun r8 h8 => ?_
  refine WP.spec_bind (reg_ends_spec (g := g) rn u hs q2 q3 q7 q5 q6 (qn ▸ hT)) fun r9 h9 => ?_
  rw [qr] at h9
  cases r8 <;> cases r9 <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok, WP.spec_ok] <;>
    refine h8.need ?_ <;> rw [← h9] <;> simp

end Refine.FlatRegistered.Code
