import Refine.MoulinBlock.Proof.Program.BatchValues
import Refine.MoulinUnaided.Proof.OpenV
/-! # src/program.rs: carry_extension, carry_copies, products and masked_u -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Bat
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
variable {V : View} {R : Run} {p p' : program.Program} {ls ms : List Lab} {h c d n : ℕ}

theorem bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
def copyLabs (k : Kind) : List Lab := (copies k).map fun x => .tie (.copy x.1 x.2.1 x.2.2)
def copyName (k : Kind) (i : ℕ) : Name := .mask (.copy (copies k)[i]!.1 (copies k)[i]!.2.1 (copies k)[i]!.2.2)
theorem copies_le (k : Kind) : (copies k).length ≤ 196608 := by
  rw [copies]; exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])
theorem copy_uses {k : Kind} {i : ℕ} (hi : i < (copies k).length) : (copyName k i).Uses k := by
  have mem : (copies k)[i]! ∈ copies k := by rw [bang hi]; exact List.getElem_mem hi
  unfold copyName
  generalize (copies k)[i]! = y at mem
  rw [copies, List.mem_filterMap] at mem
  obtain ⟨a, -, e⟩ := mem
  unfold copyAt at e
  split_ifs at e with x
  cases e
  exact x.choose_spec.1
/-- What a block's program fixes at its start. -/
structure Fixed (V : View) (p : program.Program) (s : program.BlockProgram) : Prop where
  params : RowIs s.params V.r
  loading : LoadingIs V p s.loading
  copies : Names V p s.copies (copies V.k).length (copyName V.k)
  met : nats s.met.val = (Prog.copies V.k).map (·.2.2.val)
  firsts : All (3 * 238) s.first_copies.val fun i f => ∀ t, i % 3 + 3 * t < 2816 →
    (Prog.copies V.k)[f.val + t]? = some (Tn.triple (tn (i / 3)), Tn.slot (tn (i / 3)), .ofNat _ (i % 3 + 3 * t))
theorem Fixed.set {x} (f : Fixed V p x) {a b c d e g} :
    Fixed V p { x with round := a, sets := b, nonces := c, noise := d, chosen := e, copied := g } := ⟨f.1, f.2, f.3, f.4, f.5⟩
theorem scales_hold {p k} (h : ParamsAre p k) : (p.scales.val[0]!).val = k.row.g₁ ∧ (p.scales.val[1]!).val = k.row.g₂ := by
  cases k
  · unfold ParamsAre suite.SMALL moulin_core.params.FIPS_SMALL at h
    simp only [bind_assoc_eq, bind_tc_ok] at h
    obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h
    obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
  · unfold ParamsAre suite.LARGE moulin_core.params.FIPS_LARGE at h
    simp only [bind_assoc_eq, bind_tc_ok] at h
    obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h
    obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
theorem named_wire (T : Told V R) (s : St V R p ls h c) {x : Name} (hx : x.Uses V.k) {w : U32} (e : w.val = V.k.address x) :
    IsL V R p w (atom (.cell x)) ∧ Rdy p w.val := by
  have := T.name_lt hx
  obtain ⟨h1, h2, h3⟩ := s.good.toFormed.den_base (w := w.val) (by rw [s.oneAt, oneOf]; omega)
  exact ⟨⟨h3, by rw [h1, ev_name hx, e]⟩, h2⟩

variable [moulin_unaided.Ext]
theorem Fixed.mono {s} (f : Fixed V p s) (l : Later R p p') : Fixed V p' s :=
  { f with loading := f.loading.mono l, copies := f.copies.mono l }
theorem scale_word {q r} (h : RowIs q r) {b : Usize} : moulin_core.params.Params.scale q b ⦃ x =>
    (x.val : Fp) = if b.val < 5 then (r.sc1 : Fp) else r.sc2 ⦄ := by
  obtain ⟨k, hk, h1, h2⟩ := h
  obtain ⟨e1, e2⟩ := scales_hold hk
  unfold moulin_core.params.Params.scale moulin_core.params.PART_1
  split_ifs with x y y
  · exact absurd x (by scalar_tac)
  · step as ⟨v, hv⟩
    rw [h2, hv, ← getElem!_pos]; exact (congrArg Int.cast e2).trans (Int.cast_natCast _)
  · step as ⟨v, hv⟩
    rw [h1, hv, ← getElem!_pos]; exact (congrArg Int.cast e1).trans (Int.cast_natCast _)
  · exact absurd x (by scalar_tac)
variable (T : Told V R) (s : St V R p ls h c)
include T s
theorem extension_carried {t : Tn} {S} (a : Carried V S 429 1 (fun r => .cover t (.ofNat _ r)) ls)
    (hp : ls ++ ties 426 (fun i => maskAt (.cover t (.ofNat _ (3 + i))) 0) <+: plan V) (hc : c + 2 ^ 13 < 2 ^ 31) :
    program.carry_extension p S ⦃ y => let ms := ties 426 fun i => maskAt (.cover t (.ofNat _ (3 + i))) 0
      Go V R p y.1 ls ms h c (2 ^ 13) ∧ Carried V y.2 429 1 (fun r => .cover t (.ofNat _ r)) (ls ++ ms) ⦄ := by
  unfold program.carry_extension placement.COVER_ROWS
  have m {r : Usize} (hr : r.val < 429) := spec_mono (mask_spec T.valid a.toSited (r := r) (i := 0#usize) hr (by decide))
    fun w e => named_wire T s (x := .mask (maskAt (.cover t (.ofNat _ r.val)) 0)) (a.uses r hr).1 e
  refine spec_bind (m (by decide)) fun w0 h0 => spec_bind (m (by decide)) fun w1 h1 => spec_bind (m (by decide)) fun w2 h2 => ?_
  step as ⟨i, _⟩
  step as ⟨i1, e1⟩
  let X (i : ℕ) := V.masked (.cover t (.ofNat _ (3 + i))) 0
  refine spec_bind (Pₘ := fun y => Go V R p y.1 ls [] h c (426 * 5) ∧ Wired V R y.1 y.2.val 426 X True) ?_ ?_
  · refine index_loop _ (fun j y => 4 ≤ j ∧ Go V R p y.1 ls [] h c ((j - 4) * 5) ∧ Wired V R y.1 y.2.val (j - 4) X True) _ _ i1 _
      (by simp [e1]) ⟨le_rfl, Go.refl s, Wired.nil⟩ ?_ ?_
    · rintro j it it' ⟨q, v⟩ hj e ⟨le, g, w⟩
      have lt : j.val < 430 := by simpa [e1] using hj
      simp only [program.carry_extension_loop.body, e, bind_tc_ok, program.Wire.times]
      refine spec_bind (extension_spec j (by omega) (by omega)) fun ws hw => ?_
      step as ⟨a0, b0⟩
      step as ⟨f0, c0⟩
      step as ⟨a1, b1⟩
      step as ⟨f1, c1⟩
      step as ⟨a2, b2⟩
      step as ⟨f2, c2⟩
      step as ⟨terms, et⟩
      have et : terms.val = [⟨w0, ws.val[0]!⟩, ⟨w1, ws.val[1]!⟩, ⟨w2, ws.val[2]!⟩] := by
        simp [et, b0, b1, b2, c0, c1, c2]
      refine spec_bind (m_sum g.st0 (n := 3) (x := fun b => ((extW j.val (.ofNat 3 b) : ℤ) : Fp))
        (X := fun b => atom (.cell (.mask (maskAt (.cover t (.ofNat _ b)) 0)))) (by rw [et]; rfl) (fun b hb => ?_) (by omega)) ?_
      · rw [et]
        interval_cases b
        exacts [⟨hw 0, h0.1.mono g.later⟩, ⟨hw 1, h1.1.mono g.later⟩, ⟨hw 2, h2.1.mono g.later⟩]
      rintro ⟨u, q'⟩ ⟨g', is, rdy⟩
      dsimp only at g' is rdy
      have len := w.1
      step as ⟨v', ev⟩
      refine ⟨_, rfl, by omega, (g.ahead g').weaken (by omega), ?_⟩
      rw [ev, show j.val + 1 - 4 = j.val - 4 + 1 by omega]
      refine (w.mono g'.later).push ⟨?_, fun _ => rdy fun b hb => ?_⟩
      · rw [show X (j.val - 4) = _ from cover_masked t (by omega), show 4 + (j.val - 4) = j.val by omega]; exact is
      · rw [et]
        interval_cases b
        exacts [g.later.rdy _ h0.1.1 h0.2, g.later.rdy _ h1.1.1 h1.2, g.later.rdy _ h2.1.1 h2.2]
    · rintro it it' ⟨q, v⟩ e ⟨-, w⟩
      simp only [program.carry_extension_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by simpa [e1] using w⟩
  rintro ⟨q, v⟩ ⟨g, w⟩
  dsimp only at g w
  refine spec_bind (m_list g.st0 (l := v.deref) (by simpa using w) (by omega)) ?_
  rintro ⟨u, q'⟩ ⟨g', hu, rdy⟩
  dsimp only at g' hu rdy
  refine spec_bind (carry_from_spec T g'.st0 a one_pos (first := 3#usize) (m := 426) rfl hu (rdy trivial) (fun _ _ => rfl) hp
    (by omega)) ?_
  rintro ⟨S', q''⟩ ⟨g'', b⟩
  dsimp only at g'' b
  exact spec.ret ⟨(g.ahead (g'.ahead g'')).weaken (by norm_num), b⟩

theorem copies_carried {x : program.BlockProgram} (f : Fixed V p x) {m : program.Wires}
    (hm : Means V R p m 2816 fun i => atom (.cell (mName i))) (rdy : Rdys p m) (hp : ls ++ copyLabs V.k <+: plan V)
    (hc : c + 2 ^ 21 < 2 ^ 31) : x.carry_copies p m ⦃ y => Go V R p y.2 ls (copyLabs V.k) h c (2 ^ 21) ∧
      ∃ o : program.Opened, o.first.val = next V ls ∧ y.1 = { x with copied := o } ⦄ := by
  unfold program.BlockProgram.carry_copies
  have le := copies_le V.k
  have len : x.met.val.length = (copies V.k).length := by simpa [nats] using congrArg List.length f.met
  refine spec_bind (m_map s hm (m := .Ntt) ⟨11, rfl⟩ (by omega)) ?_
  rintro ⟨slots, q⟩ ⟨g, hs, r⟩
  dsimp only at g hs r
  let X (i : ℕ) := V.tiedTo (.copy (copies V.k)[i]!.1 (copies V.k)[i]!.2.1 (copies V.k)[i]!.2.2)
  refine spec_bind (wire_loop (V := V) (R := R) (p := q) (X := X) (rdy := True) _ (n := (copies V.k).length) (by simpa using len)
    rfl id ?_ ?_) ?_
  · intro i it it' v hi e hv
    simp only [program.BlockProgram.carry_copies_loop.body, e, bind_tc_ok]
    have hi' : i.val < x.met.val.length := by omega
    have em : x.met.val[i.val]!.val = (copies V.k)[i.val]!.2.2.val := by
      have := congrArg (·[i.val]?) f.met
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
        Option.some.injEq] at this
      rw [bang hi, bang hi', this]
    have lt := (copies V.k)[i.val]!.2.2.isLt
    unfold moulin_core.ntt.N
    refine spec_bind (vec_read x.met hi') fun i1 e1 => ?_
    have e1 : i1.val = (copies V.k)[i.val]!.2.2.val := by rw [e1, em]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    refine spec_bind (vec_read x.met hi') fun i6 e6 => ?_
    have e6 : i6.val = (copies V.k)[i.val]!.2.2.val := by rw [e6, em]
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    have e8 : i8.val = 256 * ((copies V.k)[i.val]!.2.2.val / 256) + 256 - 1 - (copies V.k)[i.val]!.2.2.val % 256 := by scalar_tac
    refine spec_bind (m_at g.st0.good.toFormed hs (i := i8) (by omega)) fun w hw => ?_
    step as ⟨v', ev⟩
    exact ⟨_, w, rfl, ev, by rw [show X i.val = _ from copy_tied _ _ _, ← e8]; exact hw.1, hw.2 (r rdy)⟩
  · intro it it' v e
    simp only [program.BlockProgram.carry_copies_loop.body, e, bind_tc_ok, id]
    rfl
  rintro v ⟨_, rfl, w⟩
  refine spec_bind (m_list g.st0 (l := alloc.vec.Vec.deref v) (by simpa using w) (by omega)) ?_
  rintro ⟨u, q'⟩ ⟨g', hu, ru⟩
  dsimp only at g' hu ru
  refine spec_bind (masked_spec T g'.st0 hu (ru trivial) (f.copies.mono (g.later.trans g'.later)) (ms := copyLabs V.k)
    (by simp [copyLabs]) hp (fun i l e => ?_) (by omega)) ?_
  · rw [copyLabs, List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨y, e, rfl⟩ := e
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simp only [X, copyName, bang lt]
    exact ⟨rfl, rfl⟩
  rintro ⟨o, q''⟩ ⟨g'', e, -⟩
  dsimp only at g'' e
  exact spec.ret ⟨(g.ahead (g'.ahead g'')).weaken (by omega), o, e, rfl⟩

variable {x : program.BlockProgram} (f : Fixed V p x) (sets : AllCarried V x.sets.val ls)
  {a : Usize} (ha : a.val < 238) {back pre pre' : List Lab} (hb : back <+: ls) (hh : back.length = h) (hp : ls <+: plan V)
  (hx : pre ++ ties 2816 (maskAt (.gate (tn a))) <+: back) (hy : pre' ++ copyLabs V.k <+: back)
  (hz : x.copied.first.val = next V pre')
include f sets ha hb hh hp hx hy hz
theorem cross_spec {j : Usize} (hj : j.val < 3) (hc : c + 2 ^ 12 < 2 ^ 31) : x.products p a j ⦃ y =>
    Go V R p y.2 ls [] h c (2 ^ 12) ∧ Rdys y.2 y.1 ∧
      Means V R y.2 y.1 ((2818 - j.val) / 3) fun t => crossAt V (tn a) (j.val + 3 * t) ⦄ := by
  unfold program.BlockProgram.products moulin_core.dist.COORDINATES mac.MASKS
  step as ⟨i, e0⟩
  step as ⟨row, e1⟩
  step as ⟨i1, e2⟩
  step as ⟨i2, e3⟩
  step as ⟨count, e4⟩
  step as ⟨i3, e5⟩
  step as ⟨i4, e6⟩
  have e1 : row.val = 1 + 3 * a.val := by scalar_tac
  have e4 : count.val = (2818 - j.val) / 3 := by scalar_tac
  have e6 : i4.val = 3 * a.val + j.val := by scalar_tac
  have lt4 : i4.val < 3 * 238 := by omega
  refine spec_bind (vec_read x.first_copies (f.firsts.1 ▸ lt4)) fun first ef => ?_
  have cp (t) (ht : t < count.val) : (copies V.k)[first.val + t]? = some (Tn.triple (tn a), Tn.slot (tn a), .ofNat _ (j.val + 3 * t)) := by
    have := f.firsts.2 i4 lt4 t
    rw [← ef, show i4.val % 3 = j.val by omega, show i4.val / 3 = a.val by omega] at this
    exact this (by omega)
  have fit : first.val + count.val ≤ (copies V.k).length := by
    have := (List.getElem?_eq_some_iff.1 (cp (count.val - 1) (by omega))).1; omega
  have le := copies_le V.k
  obtain ⟨lt, gate⟩ := sets.get (set_gate ha e1)
  let A (t : ℕ) : Name := .mask (maskAt (.gate (tn a)) (j.val + 3 * t))
  let B (t : ℕ) : Name := .mask (.copy (Tn.triple (tn a)) (Tn.slot (tn a)) (.ofNat _ (j.val + 3 * t)))
  have uA (t) : (A t).Uses V.k := (gate.uses 0 one_pos).1
  have eB (t) (ht : t < count.val) : copyName V.k (first.val + t) = B t := by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (cp t ht)
    rw [copyName, bang lt, e]
  have uB (t) (ht : t < count.val) : (B t).Uses V.k := eB t ht ▸ copy_uses (by omega)
  refine spec_bind (Pₘ := fun v => All count.val v.val fun t w => w.val = V.k.address (A t)) ?_ fun v all => ?_
  · refine index_loop _ (fun i v => All i v.val fun t w => w.val = V.k.address (A t)) _ _ count _ (by simp)
      ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · intro t it it' v ht e w
      simp only [program.BlockProgram.products_loop.body, e, bind_tc_ok]
      unfold mac.MASKS
      refine spec_bind (vec_read x.sets lt) ?_
      rintro _ rfl
      step as ⟨k, ek⟩
      step as ⟨k1, ek1⟩
      have ek1 : k1.val = j.val + 3 * t.val := by scalar_tac
      refine spec_bind (mask_spec T.valid gate.toSited (r := 0#usize) (i := k1) (by decide) (by omega)) fun u eu => ?_
      have len := w.1
      step as ⟨v', ev⟩
      exact ⟨_, rfl, ev ▸ w.push (by rw [eu, ek1])⟩
    · intro it it' v e w
      simp only [program.BlockProgram.products_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, w⟩
  have len : v.deref.val.length = count.val := by simpa using all.1
  refine spec_bind (list_spec s.good (l := v.deref) (fun w hw => ?_) (s.room (by omega))) ?_
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (show w ∈ v.val by simpa using hw)
    rw [← bang ht]
    exact (named_wire T s (uA t) (all.2 t (all.1 ▸ ht))).1.1
  rintro ⟨masks, q⟩ ⟨qt, hm⟩
  dsimp only at qt hm
  rw [len] at qt hm
  have g := s.quiet qt
  refine spec_bind (vec_read x.sets lt) ?_
  rintro _ rfl
  have atA (i) (hi : i < 2816) : back[pre.length + i]? = some (.tie (maskAt (.gate (tn a)) i)) := get_inside hx (ties_at hi)
  have atB (t) (ht : t < count.val) : back[pre'.length + (first.val + t)]? =
      some (.tie (.copy (Tn.triple (tn a)) (Tn.slot (tn a)) (.ofNat _ (j.val + 3 * t)))) :=
    get_inside hy (by rw [copyLabs, List.getElem?_map, cp t ht]; rfl)
  have up {i l} (e : back[i]? = some l) : i < h ∧ ls[i]? = some l ∧ R.vals ((shownOf V.k).length + i) = V.sh l := by
    have lt : i < h := hh ▸ (List.getElem?_eq_some_iff.1 e).1
    have e' : ls[i]? = some l := by simpa using get_inside (pre := []) hb e
    exact ⟨lt, e', (s.value T hp e' lt).2⟩
  refine spec_bind (carried_at_spec gate (r := 0#usize) (i := j) (by decide) (by omega)
    (List.mem_of_getElem? (up (atA j (by omega))).2.1)) fun i5 e5 => ?_
  have e5 : i5.val = (shownOf V.k).length + (pre.length + j.val) := e5.trans (spot_eq T.valid hp (up (atA j (by omega))).2.1)
  have cnt : (shownOf V.k).length + h ≤ q.count.val := by rw [g.st0.count, next, ← hh]; have := hb.length_le; omega
  have small : q.count.val < 2 ^ 31 := by have := g.st0.good.small.2.2; unfold Prog.size at this; omega
  have lastA := (up (atA (j.val + 3 * (count.val - 1)) (by omega))).1
  have lastB := (up (atB (count.val - 1) (by omega))).1
  rw [next] at hz
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  have e6 : i6.val = (shownOf V.k).length + pre'.length + first.val := by scalar_tac
  have names := f.copies.mono g.later
  refine spec_bind (slice_spec g.st0.good.toFormed names.wires.valid (s := first) (e := i7) (by omega)
    (by rw [names.wires.len]; omega)) fun w ⟨hw, _⟩ => ?_
  rw [show i7.val - first.val = count.val by omega] at hw
  have use (t) (ht : t < count.val) : (Pr.cross (tn a) (.ofNat 2816 (j.val + 3 * t))).sides V.k = (A t, B t) :=
    congrArg (fun i => (Name.mask (.mask (.gate (tn a)) i), B t)) (Fin.ext (by
      show (j.val + 3 * t) % 2816 = (j.val + 3 * t) % 3201
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]))
  have usP (t) (ht : t < count.val) : (Pr.cross (tn a) (.ofNat 2816 (j.val + 3 * t))).Uses V.k := by
    rw [Pr.Uses, use t ht]; exact ⟨uA t, uB t ht⟩
  refine spec_mono (carried_product_call g.st0.good g.st0.layout (a := fun t => V.k.address (A t)) (b := fun t => V.k.address (B t))
    (hm.congr fun t ht => by simpa using all.2 t ht) (hw.congr fun t ht => by rw [names.wires.wire _ (by omega), eB t ht])
    (joined T usP fun t ht => .inl (use t ht)) (top := (shownOf V.k).length + h) cnt
    ⟨by dsimp only; omega, by simp, fun _ => by simp; omega⟩ ⟨by dsimp only; omega, by simp, fun _ => by simp; omega⟩
    (g.st0.room (by omega))) fun y ⟨qt', r, has⟩ =>
      ⟨(g.ahead (g.st0.quiet qt')).weaken (by omega), r g.st0.heard.ge, e4 ▸ has.congr fun t ht => ?_⟩
  have vA : R.vals (i5.val + 3 * t) = V.tie (.mask (.gate (tn a)) (.ofNat 3201 (j.val + 3 * t))) := by
    rw [show i5.val + 3 * t = (shownOf V.k).length + (pre.length + (j.val + 3 * t)) by omega]
    exact (up (atA _ (by omega))).2.2
  have vB : R.vals (i6.val + 1 * t) = V.tie (.copy (Tn.triple (tn a)) (Tn.slot (tn a)) (.ofNat 2816 (j.val + 3 * t))) := by
    rw [show i6.val + 1 * t = (shownOf V.k).length + (pre'.length + (first.val + t)) by omega]
    exact (up (atB t ht)).2.2
  have cA : ev V.k (Block.Joined.Layout.cell (.mask (.gate (tn a)) (.ofNat 3201 (j.val + 3 * t)))) = cell (V.k.address (A t)) := ev_cell (uA t)
  simp only [View.twins, map_add, map_smul, cA, ev_cell (uB t ht), ev_prod (usP t ht), ← g.st0.unit, ← vA, ← vB]
  rfl
theorem masked_u_spec (hc : c + 2 ^ 14 < 2 ^ 31) : x.masked_u p a ⦃ y => Go V R p y.2 ls [] h c (2 ^ 14) ∧ Rdys y.2 y.1 ∧
    Means V R y.2 y.1 256 fun i => V.masked (.gate (tn a)) (2816 + i) ⦄ := by
  unfold program.BlockProgram.masked_u moulin_core.dist.COORDINATES moulin_core.params.POLYNOMIALS
  refine spec_bind (cross_spec T s f sets ha hb hh hp hx hy hz (j := 0#usize) (by decide) (by omega)) ?_
  rintro ⟨w0, q0⟩ ⟨g0, r0, m0⟩
  dsimp only at g0 r0 m0
  refine spec_bind (cross_spec T g0.st0 (f.mono g0.later) sets ha hb hh hp hx hy hz (j := 1#usize) (by decide) (by omega)) ?_
  rintro ⟨w1, q1⟩ ⟨g1, r1, m1⟩
  dsimp only at g1 r1 m1
  have g1' := g0.ahead g1
  refine spec_bind (cross_spec T g1.st0 (f.mono g1'.later) sets ha hb hh hp hx hy hz (j := 2#usize) (by decide) (by omega)) ?_
  rintro ⟨w2, q⟩ ⟨g2, r2, m2⟩
  dsimp only at g2 r2 m2
  have g := g0.ahead (g1.ahead g2)
  have all (j) (hj : j < 3) : Rdys q [w0, w1, w2][j]! ∧ Means V R q [w0, w1, w2][j]! ((2818 - j) / 3) fun t => crossAt V (tn a) (j + 3 * t) := by
    interval_cases j
    exacts [⟨r0.mono m0.valid (g1.later.trans g2.later), m0.mono (g1.later.trans g2.later)⟩,
      ⟨r1.mono m1.valid g2.later, m1.mono g2.later⟩, ⟨r2, m2⟩]
  refine spec_bind (wire_loop (V := V) (R := R) (p := q) (X := crossAt V (tn a)) (rdy := True) _ (n := 2816) rfl rfl id ?_ ?_) ?_
  · intro i it it' v hi e hv
    simp only [program.BlockProgram.masked_u_loop0.body, e, bind_tc_ok]
    unfold mac.MASKS
    step as ⟨k, ek⟩
    have ek : k.val = i.val % 3 := by scalar_tac
    step as ⟨w, ew⟩
    step as ⟨k1, ek1⟩
    have ek1 : k1.val = i.val / 3 := by scalar_tac
    have ew : w = [w0, w1, w2][k.val]! := by rw [ew, getElem!_pos _ _ (by simp; omega)]; rfl
    obtain ⟨r, m⟩ := all k.val (by omega)
    rw [← ew] at r m
    refine spec_bind (m_at g.st0.good.toFormed m (i := k1) (by omega)) fun u hu => ?_
    step as ⟨v', ev⟩
    exact ⟨_, u, rfl, ev, by simpa only [show k.val + 3 * k1.val = i.val by omega] using hu.1, hu.2 r⟩
  · intro it it' v e
    simp only [program.BlockProgram.masked_u_loop0.body, e, bind_tc_ok, id]
    rfl
  rintro v ⟨_, rfl, w⟩
  refine spec_bind (m_list g.st0 (l := alloc.vec.Vec.deref v) (by simpa using w) (by omega)) ?_
  rintro ⟨o, q'⟩ ⟨g', ho, ro⟩
  dsimp only at g' ho ro
  let P (b : ℕ) (y : program.Input) : Prop := (Means V R q' y.wires 256 (fun i => crossAt V (tn a) (256 * b + i)) ∧
    Scales R q' y.factor 0 256 fun _ => if b < 5 then (V.r.sc1 : Fp) else V.r.sc2) ∧ Rdys q' y.wires
  refine spec_bind (Pₘ := fun v => All 11 v.val P) ?_ fun v all => ?_
  · refine index_loop _ (fun i v => All i v.val P) _ _ 11#usize _ (by simp) ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · intro b it it' v hb e w
      have hb : b.val < 11 := hb
      simp only [program.BlockProgram.masked_u_loop1.body, e, bind_tc_ok]
      unfold moulin_core.ntt.N
      step as ⟨i, e0⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have e0 : i.val = 256 * b.val := by scalar_tac
      have e2 : i2.val = 256 * b.val + 256 := by scalar_tac
      refine spec_bind (m_slice g'.st0.good.toFormed ho (s := i) (e := i2) (by omega) (by omega)) fun u hu => ?_
      rw [show i2.val - i.val = 256 by omega, e0] at hu
      refine spec_bind (scale_word f.params) fun k hk => spec_bind (fp_from_i64 k) fun k' hk' => ?_
      refine spec_bind (factor_number R q' 0 256 (hk ▸ hk')) fun fa hf => ?_
      have len := w.1
      step as ⟨v', ev⟩
      exact ⟨_, rfl, ev ▸ w.push ⟨⟨hu.1, hf⟩, hu.2 (ro trivial)⟩⟩
    · intro it it' v e w
      simp only [program.BlockProgram.masked_u_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, w⟩
  refine spec_mono (m_lanes g'.st0 (inputs := v.deref) (m := 11) (top := 0) (by simpa using all.1) (by norm_num) (Nat.zero_le _)
    (fun b hb => by simpa using (all.2 b hb).1) (by omega)) fun y ⟨g'', m, r⟩ =>
    ⟨(g.ahead (g'.ahead g'')).weaken (by norm_num), r (Nat.zero_le _) fun b hb => by simpa using (all.2 b hb).2,
      m.ext fun i hi => (cross_masked _ hi).symm⟩
end Refine.MoulinBlock.Prog.Bat
