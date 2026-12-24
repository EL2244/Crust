import Refine.MoulinHelped.Proof.Open.Spec
import Refine.MoulinHelped.Proof.Rounding.Round
import Refine.MoulinMajority.Proof.Rounding.Within
import MoulinHelped.Model.Coordinator
open Common Moulin MoulinMajority MoulinHelped
/-! # The coordinator's tests in the audit -/
noncomputable section
namespace Refine.Helped.Audit
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {t : MoulinHelped.Task G} {g : group.Group} {a : rounding.Audit} {r : Broadcast G} {told : Slice wire.Cut}

/-- Piece n of the message of each party j of ls holds the bytes y j. -/
def PieceAt (told : Slice wire.Cut) (t : MoulinHelped.Task G) (n : Usize) (ls : List (Party G)) (y : Party G → Bytes) : Prop :=
  ∀ j ∈ ls, ∃ h : Helped.placeOf t j < told.val.length, wire.Cut.at told.val[Helped.placeOf t j] n ⦃ s => bytes s.val = y j ⦄
theorem PieceAt.spec {n ls y} (h : PieceAt told t n ls y) {j} (hj : j ∈ ls) {p : Usize} (e : p.val = Helped.placeOf t j) {β : Type}
    {go : Slice U8 → Result β} {Q : β → Prop} (k : ∀ s : Slice U8, bytes s.val = y j → go s ⦃ Q ⦄) :
    (do let c ← Slice.index_usize told p; let s ← wire.Cut.at c n; go s) ⦃ Q ⦄ := by
  obtain ⟨hl, hs⟩ := h j hj
  step as ⟨c, ec⟩
  exact spec_bind (by simpa [ec, e] using hs) k
theorem place_tab {v : List Usize} {ls : List (Party G)} (h : nats v = placesOf t ls) (j₀ : Party G) :
    Tab (fun (x : Usize) j => x.val = Helped.placeOf t j ∧ j ∈ ls) v ls.length fun k => ls.getD k j₀ := by
  have l : v.length = ls.length := by simpa [nats, placesOf] using congrArg List.length h
  refine ⟨l, fun i hi => ?_⟩
  dsimp only
  rw [List.getD_eq_getElem _ _ (l ▸ hi)]
  exact ⟨by simpa [nats, placesOf, hi, l ▸ hi] using congrArg (·[i]?) h, List.getElem_mem _⟩
theorem add_small_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (v : Slice F) (z : Slice I64) {n f e}
    (hv : Tab (Is L) v.val n f) (hz : Tab IsZ z.val n e) :
    rounding.add_small I v z ⦃ r => Tab (Is L) r.val n fun j => f j + (e j : ZMod m) ⦄ := by
  unfold rounding.add_small rounding.add_small_loop
  have l : (Slice.len v).val = n := by simpa using hv.len
  refine index_loop _ (fun p (r : Slice F) => Tab (Is L) r.val n fun j => if j < p then f j + (e j : ZMod m) else f j) _ _ _ _
    (by simp) (hv.congr fun j _ => by simp) ?_ ?_
  · intro p it it' r hp h J
    rw [l] at hp
    simp only [rounding.add_small_loop.body, h, bind_tc_ok]
    step with tab_slice r p J hp as ⟨t, ht⟩
    obtain ⟨t1, t2⟩ := ht
    step with tab_slice z p hz hp as ⟨i, hi⟩
    step with L.small i as ⟨u, u1, u2⟩
    step with L.add t u t1 u1 as ⟨w, w1, w2⟩
    have := J.len
    step as ⟨s, hs⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs, Slice.set_val_eq]
    refine J.set ⟨w1, ?_⟩ fun j _ c => if_congr (by omega) rfl rfl
    rw [w2, t2, u2, hi, if_neg (by omega), if_pos (by omega)]
  · intro it it' r h J
    simp only [rounding.add_small_loop.body, h, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun j hj => if_pos (l ▸ hj)⟩
/-- The entries from a on are replaced by those of s. -/
theorem Tab.setSlice {α β : Type} {R : α → β → Prop} {l s : List α} {n m a : ℕ} {f g : ℕ → β} (h : Tab R l n f)
    (hs : Tab R s m fun j => g (a + j)) (e : ∀ j < n, j < a ∨ a + m ≤ j → f j = g j) :
    Tab R (l.setSlice! a s) n g := by
  have l1 := h.len
  have l2 := hs.len
  refine ⟨by simp [l1], fun j hj => ?_⟩
  have hj' : j < n := by simpa [l1] using hj
  by_cases c : j < a ∨ a + m ≤ j
  · rw [List.getElem_setSlice!_same l s a j (by omega)]
    exact e j hj' c ▸ h.get j _
  · rw [List.getElem_setSlice!_middle l s a j (by omega)]
    have := hs.get (j - a) (by omega)
    rwa [show a + (j - a) = j by omega] at this
/-- One turn of the inner loop on one field: the dithers are added to the values of audited candidate number k. -/
theorem add_at {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (v : alloc.vec.Vec F) (a b : Usize) (z : Slice I64) {n f e g k}
    (hv : Tab (Is L) v.val n f) (hz : Tab IsZ z.val 2816 e) (ha : a.val = 2816 * k) (hb : b.val = 2816 * (k + 1)) (hn : b.val ≤ n)
    (e1 : ∀ j < 2816, g (2816 * k + j) = f (2816 * k + j) + e j) (e2 : ∀ j < n, j < 2816 * k ∨ 2816 * k + 2816 ≤ j → f j = g j) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F) v ⟨a, b⟩ ⦃ s back =>
      rounding.add_small I s z ⦃ r => Tab (Is L) (back r).val n g ⦄ ⦄ := by
  have := hv.len
  step as ⟨s, back, h1, _, h3⟩
  have t : Tab (Is L) s.val 2816 fun j => f (2816 * k + j) := by
    have := hv.slice (a := a.val) hn
    rwa [← h1, show b.val - a.val = 2816 by omega, ha] at this
  refine spec_mono (add_small_spec L s z t hz) fun r hr => ?_
  rw [h3]
  rw [show (v.setSlice! a.val r.val).val = v.val.setSlice! a.val r.val by
    simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val], ha]
  exact Tab.setSlice hv (hr.congr fun j hj => (e1 j hj).symm) e2

theorem joined_spec (x : field.Fp) (y : field.Fq) (z : ℤ) (hx : IsP x z) (hy : IsQ y z) :
    rounding.joined x y ⦃ r => (r.val : ℤ) = |(z : ZMod (Moulin.P * q)).valMinAbs| ⦄ := by
  have hx1 : x.val < 16476570255361 := hx.1
  unfold rounding.joined field.Fp.value field.Fq.value
  simp only [P_eq, bind_tc_ok, Std.lift]
  have wide {ty : UScalarTy} (u : UScalar ty) (h : u.val < 2 ^ 64) : (UScalar.cast .U128 u).val = u.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (h.trans (by decide))
  have p : (UScalar.cast .U128 (16476570255361#u64)).val = 16476570255361 := wide _ (by decide)
  have p' : (UScalar.cast .U128 field.Q).val = 8380417 := by unfold field.Q; exact wide _ (by decide)
  have px := wide x (by omega)
  step as ⟨w, hw⟩
  refine spec_bind (fqLaws.reduce x) fun f hf => spec_bind (fqLaws.sub y f hy.1 hf.1) fun u hu => ?_
  have u3 : u.val < 8380417 := hu.1
  have pu := wide u (by omega)
  step as ⟨i10, h10⟩
  step as ⟨s, hs⟩
  step as ⟨i11, h11⟩
  have ea : x.val = (z : Fp).val := by rw [← hx.2]; exact (ZMod.val_cast_of_lt hx.1).symm
  have eb : u.val = ((z : Fq) - x.val).val := by
    rw [← hy.2, ← hf.2, ← hu.2]; exact (ZMod.val_cast_of_lt hu.1).symm
  have j := joined_eq z ea eb
  rw [show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl, show ((q : ℕ) : ℤ) = 8380417 from rfl] at j
  rw [p, p'] at hw
  rw [h10, p, px, pu] at hs
  rw [← j]
  split
  · step as ⟨r, e⟩
    rw [if_pos (by scalar_tac), abs_of_nonpos (by omega)]; omega
  · refine (spec_ok _).2 ?_
    rw [if_neg (by scalar_tac), abs_of_nonneg (by omega)]; omega
/-- The subset sums at 0, if the holders' points fit. -/
theorem subset_sums_spec [moulin_core.Ext] (hg : GroupIs g t) (h0 : t.receivers = ∅) {y : Party G → Bytes} (hy : PieceAt told t 4#usize (t.holders.sort (· ≤ ·)) y) {w : Party G → Vals}
    (hw : ∀ j ∈ t.holders, y j = MoulinHelped.pack [(false, 40), (true, 40)] (w j) ∧ w j = cut (40, 40) (w j)) :
    rounding.subset_sums g told ⦃ o => match fit G.point t.holders t.f w with
      | none => o = none | some c => ∃ u ∈ o, Tab IsP u.1.val 40 (fun k => (c 0 k).1) ∧ Tab IsQ u.2.val 40 fun k => (c 0 k).2 ⦄ := by
  unfold rounding.subset_sums
  have s := hg.sound; have r40 := rows_val; have mx := s.max
  set W := t.holders.sort (· ≤ ·) with eW
  obtain ⟨j₀, -⟩ := s.task.2.1
  have tw := place_tab hg.holders j₀
  have nd : W.Nodup := sort_nodup _ _
  have on : ∀ j ∈ W, j ∈ G.members t.committee := fun j h => s.task.1 (Task.holders_subset t ((mem_sort _).1 h))
  have h128 := committee_le s.setup nd on
  have hf : t.f + 1 ≤ W.length := by have := (s.holders_ge h0).1; rw [eW, length_sort]; omega
  step as ⟨v, hv⟩
  refine spec_bind (Bits.len_spec v (by rw [hv.1, hv.2.1, r40]; simp [width, mx])) fun mid hm => ?_
  replace hm : mid.val = 220 := by rw [hm, hv.1, hv.2.1, r40]; rfl
  have rows : rounding.subset_sums_loop ⟨0#usize, g.holders.len⟩ g.holders told (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) mid ⦃ u =>
      (Goods fpLaws u.1.val ∧ u.1.val.map fpLaws.val = rowsL false W 40 w) ∧ Goods fqLaws u.2.val ∧ u.2.val.map fqLaws.val = rowsL true W 40 w ⦄ := by
    unfold rounding.subset_sums_loop
    refine index_loop _ (fun p (u : alloc.vec.Vec U64 × alloc.vec.Vec U32) => (Goods fpLaws u.1.val ∧ u.1.val.map fpLaws.val = rowsL false (W.take p) 40 w) ∧
      Goods fqLaws u.2.val ∧ u.2.val.map fqLaws.val = rowsL true (W.take p) 40 w) _ _ _ _ (by simp) ⟨⟨by simp [Goods], rfl⟩, by simp [Goods], rfl⟩ ?_ ?_
    · rintro p it it' ⟨x, z⟩ hp k ⟨⟨a1, a2⟩, b1, b2⟩
      have hp : p.val < W.length := by have := tw.1; scalar_tac
      dsimp only at a1 a2 b1 b2
      have lx : x.val.length = 40 * (W.take p.val).length := (List.length_map _).symm.trans ((congrArg List.length a2).trans (rowsL_length _))
      have lz : z.val.length = 40 * (W.take p.val).length := (List.length_map _).symm.trans ((congrArg List.length b2).trans (rowsL_length _))
      rw [List.length_take] at lx lz
      simp only [rounding.subset_sums_loop.body, k, bind_tc_ok]
      refine spec_bind (tab_vec _ p tw hp) fun i ⟨ei, mi⟩ => hy.spec mi ei fun c ec => ?_
      rw [List.getD_eq_getElem _ _ hp] at ei mi ec
      obtain ⟨e1, e2⟩ := hw _ ((mem_sort _).1 mi)
      rw [e1, ← pack_both] at ec
      have lc : c.val.length = 335 := by rw [← bytes_length, ec, List.length_append, Byte.pack_length, Byte.pack_length]; rfl
      step as ⟨c1, ec1⟩
      have ec1 : bytes c1.val = MoulinHelped.pack [(false, 40)] (w W[p.val]) := by
        rw [ec1, List.slice, List.drop_zero, bytes_take, ec, hm]
        exact List.take_left' (Byte.pack_length ..)
      have lc1 : c1.val.length = 220 := by rw [← bytes_length, ec1, Byte.pack_length]; rfl
      refine spec_bind (side_p.into_spec (n := 40) c1 (by rw [← bytes_length, ec1, Byte.pack_length]) x (by omega) (by omega))
        fun x' ⟨lp, ex, hlp⟩ => spec_bind (tab_vec _ p tw hp) fun i' ⟨ei', mi'⟩ => hy.spec mi' ei' fun d ed => ?_
      rw [List.getD_eq_getElem _ _ hp, e1, ← pack_both] at ed
      have ld : d.val.length = 335 := by rw [← bytes_length, ed, List.length_append, Byte.pack_length, Byte.pack_length]; rfl
      step as ⟨d1, ed1⟩
      have ed1 : bytes d1.val = MoulinHelped.pack [(true, 40)] (w W[p.val]) := by
        rw [ed1, bytes_drop, ed, hm]
        exact List.drop_left' (Byte.pack_length ..)
      have ld1 : d1.val.length = 115 := by rw [← bytes_length, ed1, Byte.pack_length]; rfl
      refine spec_bind (side_q.into_spec (n := 40) d1 (by rw [← bytes_length, ed1, Byte.pack_length]) z (by omega) (by omega))
        fun z' ⟨lq, ez, hlq⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ec1, Byte.unpack_pack] at hlp; rw [ed1, Byte.unpack_pack] at hlq
      obtain ⟨g1, g2⟩ := (holdsIn_iff (h := false)).1 (hlp.congr (z' := w W[p.val]) fun k hk => by simp [cut, Form.span, span, hk, half]; rfl)
      obtain ⟨g3, g4⟩ := (holdsIn_iff (h := true)).1 (hlq.congr (z' := w W[p.val]) fun k hk => by simp [cut, Form.span, span, hk, half] <;> rfl)
      have more (h : Bool) : rowsL h (W.take (p.val + 1)) 40 w = rowsL h (W.take p.val) 40 w ++ (List.range 40).map fun k => half h (w W[p.val] k) := by
        rw [List.take_succ_eq_append_getElem hp, rowsL, List.flatMap_append, List.flatMap_singleton, rowsL]
      dsimp only
      rw [ex, ez, more, more, List.map_append, List.map_append]
      and_intros
      exacts [List.forall_mem_append.2 ⟨a1, g1⟩, congrArg₂ List.append a2 g2, List.forall_mem_append.2 ⟨b1, g3⟩, congrArg₂ List.append b2 g4]
    · rintro it it' ⟨x, z⟩ k J
      simp only [rounding.subset_sums_loop.body, k, bind_tc_ok]
      rw [List.take_of_length_le (by have := tw.1; scalar_tac)] at J
      exact (spec_ok _).2 ⟨_, rfl, J⟩
  refine spec_bind rows ?_
  rintro ⟨x, z⟩ ⟨⟨a1, a2⟩, b1, b2⟩
  refine spec_bind (hg.points_spec (l := W) good_keepers.2 (by rw [deref_val]; exact hg.holders)) fun pts e1 => ?_
  have l1 : pts.val.length = W.length := by simpa [nats] using congrArg List.length e1
  have both := fit_iff_halves (s := t.holders) (f := t.f) (m := (40, 40)) fun j hj => (hw j hj).2
  have opens {F : Type} {I : field.Scalar F} (h : Bool) [Fact (modulus h).Prime] (L : Laws I (modulus h)) (rows : alloc.vec.Vec F)
      (g1 : Goods L rows.val) (g2 : rows.val.map L.val = rowsL h W 40 w) {β : Type} {go : Option (alloc.vec.Vec F) → Result β} {Q : β → Prop}
      (k : ∀ o, Opened L t.holders t.f 40 w 40 (· 0) (match o with | none => .Err .Inconsistent | some v => .Ok v) → go o ⦃ Q ⦄) :
      (do let f ← shamir.Fit.at_zero I pts.deref g.f; let o ← shamir.Fit.open I f rows.deref; go o) ⦃ Q ⦄ := by
    refine spec_bind (points_Fit_at_zero_spec L pts.deref g.f (by rw [deref_val, hg.f]; omega)) fun ft hfit => ?_
    rw [deref_val, show pts.val.map (·.val) = W.map G.point from e1, hg.f] at hfit
    refine spec_bind (open_rows (w := w) (n := 40) s.wide h128 hf (by norm_num) (by simp) hfit rows.deref (by rwa [deref_val]) (by rwa [deref_val]))
      fun o ⟨e, hgo⟩ => k o ?_
    have A := atZero_open (h := h) (n := 40) (w := w) s.setup nd on hf
    have := opened_of (L := L) (out := (· 0)) A.1 A.2 e hgo
    rw [show W.toFinset = t.holders from sort_toFinset _ _] at this
    cases o <;> exact this
  refine opens false fpLaws x a1 a2 fun o ho => ?_
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
    rw [Option.not_isSome_iff_eq_none.1 fun c => ho.2 (both.1 c).1]; trivial
  | some u =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    refine opens true fqLaws z b1 b2 fun o' ho' => ?_
    cases o' with
    | none =>
      simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
      rw [Option.not_isSome_iff_eq_none.1 fun c => ho'.2 (both.1 c).2]; trivial
    | some u' =>
      simp only [bind_tc_ok, spec_ok]
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (both.2 ⟨ho.1, ho'.1⟩)
      rw [hc]
      exact ⟨_, rfl, (tab_iff (h := false)).2 (ho.2 c (onCurve_of_fit hc _ _)), (tab_iff (h := true)).2 (ho'.2 c (onCurve_of_fit hc _ _))⟩
variable {d : rounding.Dithers} {sid nu : Bytes} {seeds : Party G → Bytes}
theorem sum_getD {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup) (a : α) (f : α → ℤ) :
    ∑ j ∈ range l.length, f (l.getD j a) = ∑ i ∈ l.toFinset, f i := by
  rw [List.sum_toFinset _ h, Finset.sum_range, ← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun j h1 _ => by simp)
/-- The sums over the rounding parties of their dithers on the audited candidates. -/
theorem dithers_spec (hg : GroupIs g t) (h0 : t.receivers = ∅) (ha : AuditIs a t r) (hd : DithersAre d t sid nu) (hs : PieceAt told t 2#usize (t.rounders.sort (· ≤ ·)) seeds)
    (hl : ∀ i ∈ t.rounders, (seeds i).length = 64 * t.audits) {xi : ℕ → ℤ} (hx : ∀ n < 2816 * t.audits, xi n = ∑ i ∈ t.rounders, flat (dithersOf X t.roundingRow sid nu
      (blockAt 64 (n / 2816) (seeds i)) (t.number i) ((r.audited.sort (· ≤ ·)).getD (n / 2816) 0)) (n % 2816)) :
    rounding.Audit.dithers (X := X.ext) a g d told ⦃ u => Tab IsP u.1.val (2816 * t.audits) (fun n => (xi n : Fp)) ∧
      Tab IsQ u.2.val (2816 * t.audits) fun n => (xi n : Fq) ⦄ := by
  unfold rounding.Audit.dithers
  have s := hg.sound; have co := coordinates_val; have ke := key_val; have hK := s.audits_le; have mx := s.max
  have ta := audited_tab ha; have la := ta.1
  have ca : t.candidates ≤ 64 := by have := s.attempts_le; unfold Task.candidates; omega
  obtain ⟨j₀, -⟩ := s.task.2.1
  refine spec_bind (hg.rounders_spec h0) fun R hR => ?_
  have tr := place_tab hR j₀; have lr := tr.1
  set W := t.rounders.sort (· ≤ ·) with eW
  have w128 : W.length ≤ 256 := ((good_rounders (t := t)).1.length_le_of_subset good_rounders.2).trans s.size_le
  step as ⟨count, hc⟩
  have hc : count.val = 2816 * t.audits := by scalar_tac
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO count rfl as ⟨p, ep, _⟩
  step with alloc.vec.from_elem_spec field.Fq.Insts.CoreCloneClone field.Fq.ZERO count rfl as ⟨p', ep', _⟩
  have big : W.length * t.audits ≤ 256 * 32 := Nat.mul_le_mul w128 hK
  refine spec_bind (Usize.mul_spec (x := R.len) (y := a.audited.len) (by simp [lr, la]; omega)) fun top ht => ?_
  replace ht : top.val = W.length * t.audits := by simpa [lr, la] using ht
  unfold rounding.Audit.dithers_loop
  set K := t.audits
  let term (i n : ℕ) : ℤ := flat (dithersOf X t.roundingRow sid nu (blockAt 64 (n / 2816) (seeds (W.getD i j₀))) (t.number (W.getD i j₀))
    ((r.audited.sort (· ≤ ·)).getD (n / 2816) 0)) (n % 2816)
  let S (m n : ℕ) : ℤ := ∑ j ∈ range (m / K), term j n + if n / 2816 < m % K then term (m / K) n else 0
  refine index_loop _ (fun m (u : alloc.vec.Vec field.Fp × alloc.vec.Vec field.Fq) =>
    Tab IsP u.1.val (2816 * K) (fun n => (S m n : Fp)) ∧ Tab IsQ u.2.val (2816 * K) fun n => (S m n : Fq)) _ _ _ _ (by simp) ⟨?_, ?_⟩ ?_ ?_
  · rw [ep, hc]; exact Tab.replicate fun _ _ => by unfold field.Fp.ZERO; exact ⟨by show _ < _; decide, by simp [S, fpOf]⟩
  · rw [ep', hc]; exact Tab.replicate fun _ _ => by unfold field.Fq.ZERO; exact ⟨by show _ < _; decide, by simp [S, fqOf]⟩
  · rintro m it it' ⟨x, y⟩ hm e I
    rw [ht] at hm
    have K0 : 0 < K := Nat.pos_of_ne_zero fun c => by simp [c] at hm
    have ll : a.audited.len.val = K := by simpa using la
    have m1 : m.val / K < W.length := (Nat.div_lt_iff_lt_mul K0).2 hm
    have m2 := Nat.mod_lt m.val K0
    simp only [rounding.Audit.dithers_loop.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, e1⟩
    rw [ll] at e1
    refine spec_bind (tab_vec R i1 tr (e1 ▸ m1)) fun i ⟨ei, mi⟩ => ?_
    step as ⟨k, ek⟩
    rw [ll] at ek
    refine hs.spec mi ei fun c ec => ?_
    step as ⟨a1, f1⟩
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    rw [ke] at f1; rw [ke, f2] at f3
    refine spec_bind (block_spec c 64 k a1 a3 f1 f3 (by rw [← bytes_length, ec, hl _ ((mem_sort _).1 mi)]; omega)) fun sd ⟨hsd, _⟩ =>
      spec_bind (hg.number_spec (good_rounders.2 mi) ei) fun no hno => spec_bind (tab_vec _ k ta (by omega)) fun n en => ?_
    have := audited_lt ha (show k.val < K by omega)
    refine spec_bind (of_spec X s hd sd no hno n (by omega)) fun z ez => ?_
    rw [hsd, ec, en, e1] at ez
    have dm := Nat.div_add_mod m.val K
    have nx : (m.val + 1) / K = m.val / K + (if k.val + 1 = K then 1 else 0) ∧ (m.val + 1) % K = if k.val + 1 = K then 0 else k.val + 1 := by
      split
      · rw [show m.val + 1 = K * (m.val / K + 1) by rw [Nat.mul_succ]; omega, Nat.mul_div_cancel_left _ K0, Nat.mul_mod_right]; simp
      · rw [show m.val + 1 = K * (m.val / K) + (k.val + 1) by omega, Nat.mul_add_div K0, Nat.mul_add_mod,
          Nat.div_eq_of_lt (show k.val + 1 < K by omega), Nat.mod_eq_of_lt (show k.val + 1 < K by omega)]; simp
    have next (j) (hj : j < 2816 * K) : S (m.val + 1) j = S m.val j + if j / 2816 = k.val then term (m.val / K) j else 0 := by
      simp only [S, nx.1, nx.2, ← ek]
      have : j / 2816 < K := by omega
      split_ifs <;> first | omega | simp [sum_range_succ]
    have e1 (j) (hj : j < 2816) : S (m.val + 1) (2816 * k.val + j) = S m.val (2816 * k.val + j) + flat (dithersOf X t.roundingRow sid nu
        (blockAt 64 k.val (seeds (W.getD (m.val / K) j₀))) (t.number (W.getD (m.val / K) j₀)) ((r.audited.sort (· ≤ ·)).getD k.val 0)) j := by
      rw [next _ (by omega), if_pos (by omega)]
      simp only [term, show (2816 * k.val + j) / 2816 = k.val by omega, show (2816 * k.val + j) % 2816 = j by omega]
    have e2 (j) (hj : j < 2816 * K) (c : j < 2816 * k.val ∨ 2816 * k.val + 2816 ≤ j) : S m.val j = S (m.val + 1) j := by
      rw [next j hj, if_neg (by omega), add_zero]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [co] at h3 h5
    refine spec_bind (add_at fpLaws x i3 i5 _ (k := k.val) (g := fun n => (S (m.val + 1) n : Fp)) I.1 ez.deref h3 (by omega) (by omega)
      (fun j hj => by rw [e1 j hj, Int.cast_add]) fun j a c => by rw [e2 j a c]) ?_
    rintro ⟨u, back⟩ hu
    refine spec_bind hu fun u' hu' => ?_
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    rw [co] at h6 h8
    refine spec_bind (add_at fqLaws y i6 i8 _ (k := k.val) (g := fun n => (S (m.val + 1) n : Fq)) I.2 ez.deref h6 (by omega) (by omega)
      (fun j hj => by rw [e1 j hj, Int.cast_add]) fun j a c => by rw [e2 j a c]) ?_
    rintro ⟨w, back'⟩ hw
    exact spec_bind hw fun w' hw' => (spec_ok _).2 ⟨_, rfl, hu', hw'⟩
  · rintro it it' ⟨x, y⟩ e I
    simp only [rounding.Audit.dithers_loop.body, e, bind_tc_ok]
    have last (n) (hn : n < 2816 * K) : S top.val n = xi n := by
      have K0 : 0 < K := by omega
      simp only [S, ht, Nat.mul_div_cancel _ K0, Nat.mul_mod_left, Nat.not_lt_zero, if_false, add_zero]
      rw [hx n hn, ← sort_toFinset t.rounders (· ≤ ·), ← eW]
      exact sum_getD W (sort_nodup _ _) j₀ fun i => flat (dithersOf X t.roundingRow sid nu (blockAt 64 (n / 2816) (seeds i)) (t.number i)
        ((r.audited.sort (· ≤ ·)).getD (n / 2816) 0)) (n % 2816)
    exact (spec_ok _).2 ⟨_, rfl, I.1.congr fun n hn => by rw [last n hn], I.2.congr fun n hn => by rw [last n hn]⟩
/-- The audit passes just when the model's test does. b holds the messages as values, and h the rounds before. -/
theorem passes_spec (hg : GroupIs g t) (h0 : t.receivers = ∅) (ha : AuditIs a t r) (hd : DithersAre d t sid nu) (h : RoundLog G) (b : Party G → Message G)
    {opened : Slice field.Fq} {n : ℕ} (ho : Tab IsQ opened.val n (h.roundingSum t)) (hn : 2816 * t.candidates ≤ n)
    (hs : PieceAt told t 2#usize (t.rounders.sort (· ≤ ·)) seeds) (hl : ∀ i ∈ t.rounders, (seeds i).length = 64 * t.audits)
    (hb : ∀ i ∈ t.rounders, ∀ k < t.audits, let c := (r.audited.sort (· ≤ ·)).getD k 0
      (b i).seeds c = some (dithersOf X t.roundingRow sid nu (blockAt 64 k (seeds i)) (t.number i) c))
    {y : Party G → Bytes} (hy : PieceAt told t 4#usize (t.holders.sort (· ≤ ·)) y)
    (hw : ∀ j ∈ t.holders, y j = MoulinHelped.pack [(false, 40), (true, 40)] (b j).toCoordinator ∧ (b j).toCoordinator = cut (40, 40) (b j).toCoordinator) :
    rounding.Audit.passes (X := X.ext) a g d opened told ⦃ v => v = true ↔ (h.audit t r b).2 ⦄ := by
  unfold rounding.Audit.passes
  have s := hg.sound; have co := coordinates_val; have r40 := rows_val; have hK := s.audits_le; have mx := s.max
  have ta := audited_tab ha; have la := ta.1
  refine spec_bind (hg.rounders_spec h0) fun R hR => ?_
  have lr : R.val.length = #t.rounders := by simpa [nats, placesOf] using congrArg List.length hR
  have r128 : #t.rounders ≤ 128 := (card_le_card (rounders_old t)).trans (by have := s.olds_le; rwa [Task.partyList, length_sort] at this)
  step as ⟨count, hc⟩
  have hc : count.val = 2816 * t.audits := by scalar_tac
  let _ := X.core
  refine spec_bind (subset_sums_spec hg h0 hy (w := fun j => (b j).toCoordinator) hw) fun o ho' => ?_
  unfold RoundLog.audit
  dsimp only
  split at ho'
  · subst ho'; simp [*]
  rename_i c hfit
  obtain ⟨⟨u, v⟩, rfl, hu, hv⟩ := ho'
  simp only [hfit, Option.mem_def, Option.some.injEq, exists_eq_left']
  set xi : ℕ → ℤ := fun n => ∑ i ∈ t.rounders, flat (((b i).seeds (n / 2816)).getD 0) (n % 2816)
  set pl : ℕ → ℕ := fun n => 2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816
  refine spec_bind (dithers_spec X hg h0 ha hd hs hl (xi := fun n => xi (pl n)) fun n hn => sum_congr rfl fun i hi => ?_) ?_
  · simp only [pl, show ∀ c, (2816 * c + n % 2816) / 2816 = c from fun c => by omega, Nat.mul_add_mod, Nat.mod_mod]
    rw [hb i hi _ (by omega)]; rfl
  rintro ⟨x, x'⟩ ⟨hx, hx'⟩
  step as ⟨places, hp⟩
  have tp : Tab (fun (x : Usize) v => x.val = v) places.val t.audits id := by
    have l : places.val.length = t.audits := by simpa [nats, la] using congrArg List.length hp
    exact ⟨l, fun i hi => by simpa [nats, la, hi, l ▸ hi] using congrArg (·[i]?) hp⟩
  refine spec_bind (sums_spec fpLaws (by decide) ha hK hx.deref tp.deref fun k hk => by simp; omega) fun sp hsp =>
    spec_bind (sums_spec fqLaws (by decide) ha hK hx'.deref tp.deref fun k hk => by simp; omega) fun sq hsq =>
    spec_bind (sums_spec fqLaws (by decide) ha hK ho ta.deref fun k hk => by have := audited_lt ha hk; omega) fun so hso => ?_
  simp only [id, Nat.div_add_mod] at hsp hsq
  set Z : ℕ → ℤ := fun g => (Moulin.P : ℤ) * ((∑ n ∈ range (2816 * t.audits) with r.rows g n, ((h.roundingSum t (pl n)).val : ℤ)) + (c 0 g).2.val) -
    q * (c 0 g).1.val - ∑ n ∈ range (2816 * t.audits) with r.rows g n, xi (pl n)
  have top : 2816 * t.audits * #t.rounders ≤ 2816 * 32 * 128 := by gcongr
  unfold rounding.Audit.passes_loop
  refine index_loop _ (fun p (small : Bool) => small = true ↔ ∀ g < p,
    500 * (Z g : ZMod (Moulin.P * q)).valMinAbs ^ 2 ≤ 8027 * (2816 * t.audits * #t.rounders) * Moulin.P ^ 2) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' small hp' e J
    rw [r40] at hp'
    simp only [rounding.Audit.passes_loop.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift]
    have hi : (UScalar.hcast .I64 field.Q).val = 8380417 := by unfold field.Q; rfl
    refine spec_bind (fpLaws.small _) fun f ⟨f1, f2⟩ => spec_bind (tab_vec u p hu hp') fun a1 h1 => spec_bind (fpLaws.mul f a1 f1 h1.1) fun f2' ⟨g1, g2⟩ =>
      spec_bind (fpLaws.neg f2' g1) fun f3 ⟨g3, g4⟩ => spec_bind (tab_vec sp p hsp hp') fun f4 h4 => spec_bind (fpLaws.sub f3 f4 g3 h4.1) fun f5 ⟨g5, g6⟩ =>
      spec_bind (tab_vec so p hso hp') fun f6 h6 => spec_bind (tab_vec v p hv hp') fun f7 h7 => spec_bind (fqLaws.add f6 f7 h6.1 h7.1) fun f8 ⟨g7, g8⟩ =>
      spec_bind (tab_vec sq p hsq hp') fun f9 h9 => spec_bind (fqLaws.sub f8 f9 g7 h9.1) fun f10 ⟨g9, g10⟩ => ?_
    have zp : IsP f5 (Z p.val) := ⟨g5, by rw [g6, g4, g2, f2, h1.2, h4.2, hi]; simp [Z, onRow, q]⟩
    have zq : IsQ f10 (Z p.val) := ⟨g9, by rw [g10, g8, h6.2, h7.2, h9.2]; simp [Z, onRow, pl]⟩
    refine spec_bind (joined_spec f5 f10 _ zp zq) fun left hleft => ?_
    have lt : left.val < 16476570255361 * 2 ^ 23 := by
      have := ZMod.natAbs_valMinAbs_le (Z p.val : ZMod (Moulin.P * q))
      rw [← Int.natCast_natAbs, Nat.cast_inj] at hleft
      exact (hleft ▸ this).trans_lt (by decide)
    rw [Nat.forall_lt_succ_right, ← J, ← sq_abs, ← hleft]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
    refine spec_bind (Usize.mul_spec (x := count) (y := R.len) (by simp [lr, hc]; omega)) fun i5 e5 => ?_
    replace e5 : i5.val = 2816 * t.audits * #t.rounders := by
      rw [e5, hc]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lr]
    refine spec_bind (_root_.Refine.Moulin.Audit.within_spec P_eq left i5 lt) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv, e5, and_iff_right ‹small = true›, show ((Moulin.P : ℕ) : ℤ) = (16476570255361 : ℕ) from rfl]
    norm_cast
  · intro it it' small e J
    simp only [rounding.Audit.passes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r40 ▸ J⟩
/-- The rounding parties with an audited seed that misses its commitment. -/
theorem false_seeds_spec (hg : GroupIs g t) (h0 : t.receivers = ∅) (ha : AuditIs a t r) {nonces commitments : Slice (alloc.vec.Vec U8)} {nonce com : Party G → Bytes}
    (hn : ∀ i ∈ t.rounders, ∃ h : Helped.placeOf t i < nonces.val.length, bytes nonces.val[Helped.placeOf t i].val = nonce i)
    (hc : ∀ i ∈ t.rounders, ∃ h : Helped.placeOf t i < commitments.val.length, bytes commitments.val[Helped.placeOf t i].val = com i ∧
      (com i).length = 192 * t.candidates) (hs : PieceAt told t 2#usize (t.rounders.sort (· ≤ ·)) seeds)
    (hl : ∀ i ∈ t.rounders, (seeds i).length = 64 * t.audits) :
    rounding.Audit.false_seeds (X := X.ext) a g nonces commitments told ⦃ v => nats v.val = placesOf t ((t.rounders.sort (· ≤ ·)).filter fun i =>
      ∃ k < t.audits, let c := (r.audited.sort (· ≤ ·)).getD k 0
        (X.gOf "seed" [blockAt 64 k (seeds i), nonce i, le 2 (t.number i), le 2 c]).read 0 192 ≠ blockAt 192 c (com i)) ⦄ := by
  unfold rounding.Audit.false_seeds
  have s := hg.sound; have ke := key_val; have hK := s.audits_le; have mx := s.max
  have cm : channel.COMMITMENT.val = 192 := by unfold channel.COMMITMENT; rfl
  have ta := audited_tab ha; have la := ta.1
  have ca : t.candidates ≤ 64 := by have := s.attempts_le; unfold Task.candidates; omega
  obtain ⟨j₀, -⟩ := s.task.2.1
  refine spec_bind (hg.rounders_spec h0) fun R hR => ?_
  have tr := place_tab hR j₀; have lr := tr.1
  set W := t.rounders.sort (· ≤ ·) with eW
  have w128 : W.length ≤ 256 := ((good_rounders (t := t)).1.length_le_of_subset good_rounders.2).trans s.size_le
  let Holds (i : Party G) (k : ℕ) : Prop := let c := (r.audited.sort (· ≤ ·)).getD k 0
    (X.gOf "seed" [blockAt 64 k (seeds i), nonce i, le 2 (t.number i), le 2 c]).read 0 192 = blockAt 192 c (com i)
  unfold rounding.Audit.false_seeds_loop0
  refine index_loop _ (fun p (v : alloc.vec.Vec Usize) => nats v.val = placesOf t ((W.take p).filter fun i => ∃ k < t.audits, ¬ Holds i k) ∧
    v.val.length ≤ p) _ _ _ _ (by simp) (by simp [nats, placesOf]) ?_ ?_
  · rintro p it it' v hp e ⟨J, lv⟩
    have hp : p.val < W.length := by scalar_tac
    simp only [rounding.Audit.false_seeds_loop0.body, e, bind_tc_ok]
    refine spec_bind (tab_vec R p tr hp) fun i ⟨ei, mi⟩ => ?_
    rw [List.getD_eq_getElem _ _ hp] at ei mi
    have mr := (mem_sort _).1 mi
    obtain ⟨n1, n2⟩ := hn _ mr
    obtain ⟨c1, c2, c3⟩ := hc _ mr
    have inner : rounding.Audit.false_seeds_loop0_loop0 (X := X.ext) ⟨0#usize, a.audited.len⟩ a.audited g nonces commitments told i true ⦃ b =>
        b = true ↔ ∀ k < t.audits, Holds W[p.val] k ⦄ := by
      unfold rounding.Audit.false_seeds_loop0_loop0
      refine index_loop _ (fun m (b : Bool) => b = true ↔ ∀ k < m, Holds W[p.val] k) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro k it it' b hk e I
        have hk : k.val < t.audits := by scalar_tac
        have lt := audited_lt ha hk
        simp only [rounding.Audit.false_seeds_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (tab_vec _ k ta hk) fun c ec => hs.spec mi ei fun y ey => ?_
        step as ⟨a1, f1⟩
        step as ⟨a2, f2⟩
        step as ⟨a3, f3⟩
        rw [ke] at f1; rw [ke, f2] at f3
        refine spec_bind (block_spec y 64 k a1 a3 f1 f3 (by rw [← bytes_length, ey, hl _ mr]; omega)) fun sd ⟨hsd, _⟩ => ?_
        step as ⟨v1, ev1⟩
        have ev1 : bytes v1.val = com W[p.val] := by rw [ev1, ← c2]; simp [ei]
        step as ⟨b1, g1⟩
        step as ⟨b2, g2⟩
        step as ⟨b3, g3⟩
        rw [cm] at g1; rw [cm, g2] at g3
        refine spec_bind (vec_range v1 b1 b3 (by omega) (by rw [← bytes_length, ev1, c3]; omega)) fun due hdue => ?_
        replace hdue : bytes due.val = blockAt 192 c.val (com W[p.val]) := by
          rw [hdue, List.slice, bytes_take, bytes_drop, ev1, blockAt, g1, show b3.val - 192 * c.val = 192 by omega]
        rw [Nat.forall_lt_succ_right, ← I]
        split
        swap
        · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
        step as ⟨v2, ev2⟩
        have ev2 : bytes v2.deref.val = nonce W[p.val] := by rw [deref_val, ev2, ← n2]; simp [ei]
        refine spec_bind (hg.number_spec (good_rounders.2 mi) ei) fun no hno =>
          spec_bind (seed_commitment_spec X sd v2.deref no c (by omega)) fun cc hcc => ?_
        rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) cc () = ok cc.to_slice from rfl,
          bind_tc_ok, Code.slice_eq, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [decide_eq_true_iff, and_iff_right ‹b = true›, hdue]
        simp only [Holds, ← ec, ← hno, ← ev2, ← ey, ← hsd, ← hcc, Array.val_to_slice]
      · intro it it' b e I
        simp only [rounding.Audit.false_seeds_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using I⟩
    refine spec_bind inner fun b hb => ?_
    rw [List.take_succ_eq_append_getElem hp, List.filter_append, placesOf, List.map_append, ← placesOf, ← J]
    split
    · refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [List.filter_eq_nil_iff.2 (by simpa using hb.1 ‹_›)]; simp
    · step as ⟨w, ew⟩
      refine ⟨_, rfl, ?_, by simp [ew, lv]⟩
      rw [ew, List.filter_eq_self.2 (by simpa using mt hb.2 ‹_›)]; simp [nats, ei]
  · rintro it it' v e ⟨J, -⟩
    simp only [rounding.Audit.false_seeds_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [J, List.take_of_length_le (by scalar_tac)]⟩
end Refine.Helped.Audit
