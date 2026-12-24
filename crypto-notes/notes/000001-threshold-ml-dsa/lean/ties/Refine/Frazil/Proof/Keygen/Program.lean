import Refine.Frazil.Proof.Keygen.Pure
import Refine.Frazil.Proof.Profile.Options
/-! # The program of key generation is the script -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical Script
open frazil.profile (Profile)
open seed_engine.program (Wire Public Program)
open Refine.SeedEngine (Words64)
open Refine.Frazil.Proof

theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {v : β} (e : (m >>= f) = ok v) : ∃ a, m = ok a ∧ f a = ok v := by
  induction m using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using e⟩
  | vis i k => have := congrArg Result.match e; simp at this
  | div => have := congrArg Result.match e; simp at this
theorem calls_inv {α β : Type} {m : Calls α} {f : α → Calls β} {c v} (e : (m >>= f) c = ok v) : ∃ a c', m c = ok (a, c') ∧ f a c' = ok v := by
  obtain ⟨⟨a, c'⟩, h, h'⟩ := bind_inv (m := m c) (f := fun x => f x.1 x.2) e
  exact ⟨a, c', h, h'⟩
theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  (spec_ok a).1 (show (ok a : Result α) ⦃ r => r = b ⦄ from h.symm ▸ (spec_ok b).2 rfl)
theorem pure_inv {α : Type} {a : α} {c v} (e : (pure a : Calls α) c = ok v) : v = (a, c) := (ok_inj e).symm
theorem is {α : Type} {m : Result α} {a : α} (e : m = ok a) : m ⦃ r => r = a ⦄ := e ▸ (spec_ok _).2 rfl
theorem product_spec (a b : Wire) (c) : seed_engine.program.Form.product a b c ⦃ f => f = product a b c ⦄ := by
  unfold seed_engine.program.Form.product
  simp only [lift, bind_tc_ok, spec_ok, product]
  congr 1
  exact vec_eq rfl
theorem linear_spec (a : Wire) : seed_engine.program.Form.impl.linear a ⦃ f => f = linear a ⦄ := by
  unfold seed_engine.program.Form.impl.linear
  simp only [spec_ok, linear]
  congr 1
theorem source_is {c ring n x} (count : Usize) (hn : count.val = n) (e : source ring n c = ok x) :
    Program.source c .All ring count ⦃ r => r = x ⦄ := word_of hn ▸ is e
theorem given_is {c ring n m x} (count ready : Usize) (hn : count.val = n) (hm : ready.val = m) (e : given ring n m c = ok x) :
    Program.given c ring count ready 0#u32 ⦃ r => r = x ⦄ := word_of hn ▸ word_of hm ▸ is e
theorem keep_is {c f n x} (panel : U32) (hn : panel.val = n) (e : keep f n c = ok x) : Program.keep c f panel 0#usize ⦃ r => r = x ⦄ :=
  set_of hn ▸ is e
theorem opens_is {c f n m x} (panel : U32) (after : Usize) (hn : panel.val = n) (hm : after.val = m) (e : opens f n m c = ok x) :
    Program.open c f panel after ⦃ r => r = x ⦄ := set_of hn ▸ word_of hm ▸ is e

theorem factors_spec {c a b d m x} (counts : Std.Array Usize 3#usize) (ready : Usize) (h : nats counts.val = [a, b, d]) (hm : ready.val = m)
    (e : factors a b d m c = ok x) : keygen.given c counts ready ⦃ r => r = x ⦄ := by
  obtain ⟨w1, c1, e1, e⟩ := calls_inv e
  obtain ⟨w2, c2, e2, e⟩ := calls_inv e
  obtain ⟨w3, c3, e3, e⟩ := calls_inv e
  have get (i : ℕ) (hi : i < 3) : (counts.val[i]'(by simpa using hi)).val = [a, b, d][i] := by
    have := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i < counts.val.length by simpa using hi),
      List.getElem?_eq_getElem (show i < [a, b, d].length from hi), Option.map_some] at this
    exact Option.some.inj this
  unfold keygen.given
  step as ⟨i, hi⟩
  step with given_is i ready (hi ▸ get 0 (by decide)) hm e1 as ⟨y1, d1, h1⟩
  cases h1
  step as ⟨j, hj⟩
  step with given_is j ready (hj ▸ get 1 (by decide)) hm e2 as ⟨y2, d2, h2⟩
  cases h2
  step as ⟨k, hk⟩
  step with given_is k ready (hk ▸ get 2 (by decide)) hm e3 as ⟨y3, d3, h3⟩
  cases h3
  exact (pure_inv e).symm

/-- A loop that runs one item of a script at each turn. -/
theorem script_loop {α : Type} (f : ℕ → Calls α) (n : Usize) {c l c'} (e : (List.range n.val).mapM f c = ok (l, c'))
    (body : Span × Program × alloc.vec.Vec α → Result (ControlFlow (Span × Program × alloc.vec.Vec α) (alloc.vec.Vec α × Program)))
    (out : alloc.vec.Vec α) (ho : out.val = [])
    (hs : ∀ (i : Usize) it it' d (v : alloc.vec.Vec α) x d', i.val < n.val → nextOf it = ok (some i, it') → v.val.length = i.val →
      f i.val d = ok (x, d') → body (it, d, v) ⦃ r => ∃ v' : alloc.vec.Vec α, r = .cont (it', d', v') ∧ v'.val = v.val ++ [x] ⦄)
    (hd : ∀ it it' d v, nextOf it = ok (none, it') → body (it, d, v) ⦃ r => r = .done (v, d) ⦄) :
    loop body (⟨0#usize, n⟩, c, out) ⦃ r => r = (vec l, c') ∧ l.length = n.val ⦄ := by
  refine index_loop body (fun k (s : Program × alloc.vec.Vec α) => s.2.val.length = k ∧
    ∃ rest, (List.range' k (n.val - k)).mapM f s.1 = ok (rest, c') ∧ l = s.2.val ++ rest) _ _ _ _ (by simp)
    ⟨by simp [ho], l, by simpa [List.range_eq_range'] using e, by simp [ho]⟩ ?_ ?_
  · rintro i it it' ⟨d, v⟩ hi en ⟨hl, rest, er, el⟩
    rw [show n.val - i.val = n.val - (i.val + 1) + 1 by omega, List.range'_succ, List.mapM_cons] at er
    obtain ⟨x, d', e1, er⟩ := calls_inv er
    obtain ⟨more, d'', e2, er⟩ := calls_inv er
    cases pure_inv er
    refine spec_mono (hs i it it' d v x d' hi en hl e1) ?_
    rintro _ ⟨v', rfl, hv⟩
    exact ⟨_, rfl, by simpa [hv] using hl, more, e2, by simp [el, hv]⟩
  · rintro it it' ⟨d, v⟩ en ⟨hl, rest, er, el⟩
    rw [Nat.sub_self, List.range'_zero, List.mapM_nil] at er
    cases pure_inv er
    refine spec_mono (hd it it' d v en) ?_
    rintro _ rfl
    rw [List.append_nil] at el
    exact ⟨_, rfl, by rw [← vec_eq el.symm], by rw [el]; exact hl⟩

variable {p : Profile}
theorem size_spec (h : Tabled p) (count k : Usize) (hc : count.val ≤ 5632) (hk : k.val < p.n.val) {β : Type} (f : Usize → Result β) (Q : β → Prop)
    (hf : ∀ n : Usize, n.val = size p count.val k.val → f n ⦃ Q ⦄) :
    (do let i7 ← k + 1#usize; let i8 ← count * i7; let i9 ← i8 / p.n; let i10 ← count * k; let i11 ← i10 / p.n; let i12 ← i9 - i11; f i12) ⦃ Q ⦄ := by
  have := h.sizes
  step as ⟨a, ha⟩
  have : count.val * a.val ≤ 5632 * 25 := Nat.mul_le_mul hc (by omega)
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  have : count.val * k.val ≤ count.val * a.val := Nat.mul_le_mul_left _ (by omega)
  step as ⟨g, hg⟩
  step as ⟨u, hu⟩
  have : u.val ≤ d.val := by rw [hu, hd, hg, hb]; exact Nat.div_le_div_right this
  step as ⟨v, hv⟩
  exact hf v (by rw [hv, hd, hu, hb, hg, ha]; rfl)

theorem pieces_spec (h : Tabled p) {c ring n m l c'} (count ready : Usize) (hn : count.val = n) (hm : ready.val = m) (hc : n ≤ 5632)
    (e : pieces p ring n m c = ok (l, c')) : keygen.pieces c p ring count ready ⦃ r => r = (vec l, c') ∧ l.length = p.n.val ⦄ := by
  have := h.sizes
  unfold keygen.pieces keygen.pieces_loop
  refine script_loop _ p.n e _ _ rfl ?_ ?_
  · intro i it it' d v x d' hi en hl ex
    obtain ⟨w, d1, e1, ex⟩ := calls_inv ex
    obtain ⟨u, d2, e2, ex⟩ := calls_inv ex
    cases pure_inv ex
    unfold keygen.pieces_loop.body
    simp only [en, bind_tc_ok]
    refine size_spec h count i (by omega) hi _ _ fun s hs => ?_
    step with given_is s ready (hn ▸ hs) hm e1 as ⟨y, d3, hy⟩
    cases hy
    step with linear_spec w as ⟨f, hf⟩
    step as ⟨a, ha⟩
    step with arc_on i a h (by scalar_tac) as ⟨b, hb⟩
    step with opens_is b 0#usize (by rw [hb, ha]; rfl) rfl (hf ▸ e2) as ⟨y, d3, hy⟩
    cases hy
    step as ⟨v', hv'⟩
    exact ⟨v', rfl, hv'⟩
  · intro it it' d v en
    unfold keygen.pieces_loop.body
    simp [en]

theorem cubes_spec (h : Tabled p) {c l c'} (e : (List.range p.n.val).mapM (fun k => do
      let a ← source .Large (size p 5632 k)
      let squares ← keep (product a a) (wide p k)
      pure (a, squares, ← opens (product a squares) (wide p k)) : ℕ → Calls (Wire × Wire × Public)) c = ok (l, c')) :
    keygen.cubes c p ⦃ r => r = (vec l, c') ∧ l.length = p.n.val ⦄ := by
  have gamma_is := GAMMA_val; have both_is := BOTH_val
  have := h.sizes
  unfold keygen.cubes keygen.cubes_loop
  refine script_loop _ p.n e _ _ rfl ?_ ?_
  · intro i it it' d v x d' hi en hl ex
    obtain ⟨w, d1, e1, ex⟩ := calls_inv ex
    obtain ⟨s, d2, e2, ex⟩ := calls_inv ex
    obtain ⟨u, d3, e3, ex⟩ := calls_inv ex
    cases pure_inv ex
    unfold keygen.cubes_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    rw [BOTH_val] at h7
    have : i7.val * i8.val ≤ 5632 * 25 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    rw [BOTH_val] at h11
    have : i11.val * i.val ≤ i7.val * i8.val := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    have : i13.val ≤ i10.val := by rw [h13, h10, h12, h9]; exact Nat.div_le_div_right this
    step as ⟨n, hn⟩
    step as ⟨i14, h14⟩
    step as ⟨i15, h15⟩
    step with arc_on i i15 h (by scalar_tac) as ⟨b, hb⟩
    have eb : b.val = wide p i.val := by rw [hb, h15, h14]; rfl
    step with source_is n (by rw [hn, h10, h13, h9, h12, h7, h11, h8]; rfl) e1 as ⟨y, d4, hy⟩
    cases hy
    step with product_spec w w none as ⟨f, hf⟩
    step with keep_is b eb (hf ▸ e2) as ⟨y, d4, hy⟩
    cases hy
    step with product_spec w s none as ⟨f', hf'⟩
    step with opens_is b 0#usize eb rfl (hf' ▸ e3) as ⟨y, d4, hy⟩
    cases hy
    step as ⟨v', hv'⟩
    exact ⟨v', rfl, hv'⟩
  · intro it it' d v en
    unfold keygen.cubes_loop.body
    simp [en]

theorem form_spec (a : Factors) {β : Type} (f : seed_engine.program.Form → Result β) (Q : β → Prop) (hf : f (formOf a) ⦃ Q ⦄) :
    (do let w ← Array.index_usize a 0#usize; let w1 ← Array.index_usize a 1#usize; let w2 ← Array.index_usize a 2#usize
        let g ← seed_engine.program.Form.product w w1 (some w2); f g) ⦃ Q ⦄ := by
  step as ⟨w, hw⟩
  step as ⟨w1, hw1⟩
  step as ⟨w2, hw2⟩
  step with product_spec w w1 (some w2) as ⟨g, hg⟩
  rw [hg, hw, hw1, hw2]
  exact hf
/-- The widths from w down to the last one above last. -/
def Halves (last : ℕ) : ℕ → List ℕ → Prop
  | w, [] => w ≤ last
  | w, x :: l => x = w ∧ last < w ∧ Halves last ((w + 1) / 2) l
theorem level_panel_spec (h : Tabled p) (r : Usize) (hr : r.val ≤ 64) : keygen.level_panel p r ⦃ b => b.val = widened p (wide p (5 * r.val)) ⦄ := by
  have := h.sizes
  unfold keygen.level_panel
  step as ⟨i2, g2⟩
  step as ⟨i3, g3⟩
  step as ⟨i4, g4⟩
  step with arc_on i2 i4 h (by scalar_tac) as ⟨b, hb⟩
  exact spec_mono (widened_on h b _) fun _ e => by rw [e, hb, g2, g4, g3, Nat.mul_comm r.val]; rfl
theorem levels_spec (h : Tabled p) {c widths n m l c'} (first last count ready : Usize) (hw : Halves last.val first.val widths)
    (h1 : 1 ≤ last.val) (hf : first.val ≤ 64) (hn : count.val = n) (hn' : n ≤ 64) (hm : ready.val = m) (hm' : m + widths.length ≤ 64)
    (e : levels p widths n m c = ok (l, c')) : keygen.levels c p (first, last) count ready ⦃ r => r = (vec l, c') ∧ l.length = widths.length ⦄ := by
  have := h.sizes
  unfold keygen.levels keygen.levels_loop
  refine loop.spec_decr_nat (fun s : Program × alloc.vec.Vec (Factors × Wire) × Usize × Usize => s.2.2.1.val)
    (fun s => ∃ k rest more, s.2.1.val.length = k ∧ s.2.2.2.val = m + k ∧ s.2.2.1.val ≤ 64 ∧ k + rest.length = widths.length ∧
      Halves last.val s.2.2.1.val rest ∧ (rest.zipIdx k).mapM (fun x => do
        let n' := n * products x.1
        let a ← factors n' n' n' (m + x.2)
        pure (a, ← keep (formOf a) (widened p (wide p (5 * (m + x.2))))) : ℕ × ℕ → Calls (Factors × Wire)) s.1 = ok (more, c') ∧ l = s.2.1.val ++ more ∧
        more.length = rest.length) _ _ _ ?_ ⟨0, widths, l, rfl, hm, hf, by simp, hw, e, rfl, ?_⟩
  · rintro ⟨d, v, w, r⟩ ⟨k, rest, more, h1, h2, h3, h4, h5, h6, h7, h8⟩
    dsimp only at h1 h2 h3 h5 h6 h7
    show keygen.levels_loop.body p last count d v w r ⦃ _ ⦄
    unfold keygen.levels_loop.body
    match rest, h5 with
    | [], h5 =>
      rw [if_neg (show ¬ w > last by have : w.val ≤ last.val := h5; scalar_tac)]
      cases pure_inv h6
      rw [List.reverse_nil, List.append_nil] at h7
      exact (spec_ok _).2 ⟨by rw [← vec_eq h7.symm], by rw [h7]; simpa using h1.trans h4⟩
    | x :: rest, ⟨hx, lt, h5⟩ =>
      subst hx
      rw [if_pos (show w > last by scalar_tac)]
      rw [List.zipIdx_cons, List.mapM_cons] at h6
      obtain ⟨y, d1, e1, h6⟩ := calls_inv h6
      obtain ⟨more', d2, e2, h6⟩ := calls_inv h6
      cases pure_inv h6
      obtain ⟨a, d3, e3, e1⟩ := calls_inv e1
      obtain ⟨u, d4, e4, e1⟩ := calls_inv e1
      cases pure_inv e1
      simp only [List.length_cons] at h4 h8
      step as ⟨q, hq⟩
      have : count.val * q.val ≤ 4096 := small_mul (by omega) (by rw [hq, products]; omega)
      step as ⟨s, hs⟩
      step with factors_spec (Array.repeat 3#usize s) r (by simp [nats, hs, hq, hn, List.replicate]) h2 e3 as ⟨y, d5, hy⟩
      cases hy
      refine form_spec a _ _ ?_
      step with level_panel_spec h r (by omega) as ⟨b, hb⟩
      step with keep_is b (by rw [hb, h2]) e4 as ⟨y, d5, hy⟩
      cases hy
      step as ⟨v', hv'⟩
      step as ⟨w', hw'⟩
      step as ⟨r', hr'⟩
      have ew : w'.val = (w.val + 1) / 2 := by rw [hw']; rfl
      exact ⟨⟨k + 1, rest, more', by simp [hv', h1], by omega, by omega, by omega, ew ▸ h5, e2, by simp [h7, hv'], by omega⟩, by omega⟩
  · have : ∀ {α β : Type} (f : α → Calls β) (x : List α) c y c', x.mapM f c = ok (y, c') → y.length = x.length := by
      intro α β f x
      induction x with
      | nil => intro c y c' e; cases pure_inv e; rfl
      | cons a x ih =>
        intro c y c' e
        rw [List.mapM_cons] at e
        obtain ⟨_, _, _, e⟩ := calls_inv e
        obtain ⟨z, _, e2, e⟩ := calls_inv e
        cases pure_inv e
        simp [ih _ _ _ e2]
    simpa using this _ _ _ _ _ e

theorem star_spec {c x s w n y} (panel : U32) (hn : panel.val = n) (e : keep (star x s w) n c = ok y) :
    keygen.star c (x, s, w) panel ⦃ r => r = y ⦄ := by
  unfold keygen.star
  have : alloc.vec.Vec.new (Wire × Wire) = Refine.Frazil.Script.vec [] := vec_eq rfl
  simp only [this]
  exact keep_is panel hn e
theorem at0 {α : Type} (a b : α) : Array.index_usize (Array.make 2#usize [a, b]) 0#usize = ok a ∧
    Array.index_usize (Array.make 2#usize [a, b]) 1#usize = ok b := ⟨rfl, rfl⟩

theorem calls_spec (h : Tabled p) {c x} (a b : U32) (ha : a.val = wide₀ p) (hb : b.val = narrow₀ p) (e : calls p c = ok x) :
    keygen.calls c p a b ⦃ r => r = x ∧ Sized p x.1 ⦄ := by
  have := h.sizes
  obtain ⟨trits, c1, e1, e⟩ := calls_inv e
  obtain ⟨under, c2, e2, e⟩ := calls_inv e
  obtain ⟨squares, c3, e3, e⟩ := calls_inv e
  obtain ⟨moved, c4, e4, e⟩ := calls_inv e
  obtain ⟨g, c5, e5, e⟩ := calls_inv e
  obtain ⟨gamma, c6, e6, e⟩ := calls_inv e
  obtain ⟨rest, c7, e7, e⟩ := calls_inv e
  obtain ⟨zero, c8, e8, e⟩ := calls_inv e
  obtain ⟨spread, c9, e9, e⟩ := calls_inv e
  obtain ⟨picks, c10, e10, e⟩ := calls_inv e
  obtain ⟨last, c11, e11, e⟩ := calls_inv e
  obtain ⟨picked, c12, e12, e⟩ := calls_inv e
  obtain ⟨sums, c13, e13, e⟩ := calls_inv e
  obtain ⟨masked, c14, e14, e⟩ := calls_inv e
  obtain ⟨tests, c15, e15, e⟩ := calls_inv e
  obtain ⟨b1, c16, e16, e⟩ := calls_inv e
  obtain ⟨b2, c17, e17, e⟩ := calls_inv e
  obtain ⟨verdict, c18, e18, e⟩ := calls_inv e
  obtain ⟨drawn, c19, e19, e⟩ := calls_inv e
  obtain ⟨rho, c20, e20, e⟩ := calls_inv e
  obtain ⟨t, c21, e21, e⟩ := calls_inv e
  cases pure_inv e
  unfold keygen.calls
  step with cubes_spec h e1 as ⟨y, d, hy, l1⟩
  cases hy
  step as ⟨n, hn⟩
  step with source_is n hn e2 as ⟨y, d, hy⟩
  cases hy
  step with product_spec under under none as ⟨f, hf⟩
  step with opens_is a 0#usize ha rfl (hf ▸ e3) as ⟨y, d, hy⟩
  cases hy
  step with pieces_spec h profile.BOTH 2#usize BOTH_val rfl (by decide) e4 as ⟨y, d, hy, l2⟩
  cases hy
  step with factors_spec (Array.make 3#usize [profile.BOTH, profile.BOTH, profile.GAMMA]) 2#usize (by simp [nats, Array.make]) rfl e5 as ⟨y, d, hy⟩
  cases hy
  step as ⟨w0, hw0⟩
  step as ⟨w1, hw1⟩
  step as ⟨w2, hw2⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step with arc_on i2 i4 h (by scalar_tac) as ⟨i5, h5⟩
  step with star_spec i5 (show i5.val = wide p (2 * p.f.val + 1) by rw [h5, h2, h1, h4, h3]; rfl) (show keep (star w0 w1 w2) _ c5 = ok (gamma, c6) by rw [hw0, hw1, hw2]; exact e6) as ⟨y, d, hy⟩
  cases hy
  step with given_is 256#usize 3#usize rfl rfl e7 as ⟨y, d, hy⟩
  cases hy
  step with given_is 1#usize 3#usize rfl rfl e8 as ⟨y, d, hy⟩
  cases hy
  simp only [at0, bind_tc_ok]
  step with star_spec a ha e9 as ⟨y, d, hy⟩
  cases hy
  step with levels_spec h 9#usize 2#usize keygen.CANDIDATES 1#usize (by simp [Halves]) (by decide) (by decide) cands (by decide) rfl
    (by decide) e10 as ⟨y, d, hy, l3⟩
  cases hy
  step with factors_spec (Array.repeat 3#usize keygen.CANDIDATES) 4#usize (by simp [nats, cands, List.replicate]) rfl e11 as ⟨y, d, hy⟩
  cases hy
  refine form_spec last _ _ ?_
  step with opens_is a 0#usize ha rfl e12 as ⟨y, d, hy⟩
  cases hy
  step with given_is 2#usize 5#usize rfl rfl e13 as ⟨y, d, hy⟩
  cases hy
  step with linear_spec sums as ⟨f2, hf2⟩
  step with opens_is b 0#usize hb rfl (hf2 ▸ e14) as ⟨y, d, hy⟩
  cases hy
  step with levels_spec h 49#usize 1#usize 4#usize 6#usize (by simp [Halves]) (by decide) (by decide) rfl (by decide) rfl
    (by decide) e15 as ⟨y, d, hy, l4⟩
  cases hy
  step with given_is 1#usize 12#usize rfl rfl e16 as ⟨y, d, hy⟩
  cases hy
  step with given_is 1#usize 12#usize rfl rfl e17 as ⟨y, d, hy⟩
  cases hy
  step with product_spec b1 b2 none as ⟨f3, hf3⟩
  step with opens_is a 0#usize ha rfl (hf3 ▸ e18) as ⟨y, d, hy⟩
  cases hy
  step with source_is 256#usize rfl e19 as ⟨y, d, hy⟩
  cases hy
  step with linear_spec drawn as ⟨f4, hf4⟩
  step with opens_is b 13#usize hb rfl (hf4 ▸ e20) as ⟨y, d, hy⟩
  cases hy
  step with places_spec 1#usize (by decide) as ⟨i6, h6⟩
  step with pieces_spec h i6 14#usize h6 rfl (by decide) e21 as ⟨y, d, hy, l5⟩
  cases hy
  simp only [List.length_cons, List.length_nil] at l3 l4
  exact ⟨rfl, rfl, (congrArg _ (vec_val (by scalar_tac))).trans l1, (congrArg _ (vec_val (by scalar_tac))).trans l2,
    (congrArg _ (vec_val (by scalar_tac))).trans l5, (congrArg _ (vec_val (by scalar_tac))).trans l3, (congrArg _ (vec_val (by scalar_tac))).trans l4⟩

/-- On all sets the program is the empty one of the engine. -/
theorem program_all {p : Profile} (h : p.seeds = .All) (t a) : Profile.program p t a = Program.new t a := by
  unfold Profile.program
  rw [h]
  conv_rhs => rw [← bind_pure (Program.new t a)]
  exact bind_congr (m := Result) fun c => by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Refine.Frazil.Proof.seeds_eq, pure]
theorem program_on_spec (p : Profile) (t x) (e : plannedOn p t = ok x) : keygen.program p t ⦃ r => r = x ∧
    ∀ y, x = .Ok y → Tabled p ∧ Frazil.Serves t p ∧ Sized p y.2 ⦄ := by
  unfold keygen.program
  unfold plannedOn at e
  step as ⟨b, hb⟩
  split
  · rename_i c1
    have h := hb.1 c1
    have := h.sizes
    step as ⟨b1, hb1⟩
    split
    · rename_i c2
      rw [if_pos ⟨h, hb1.1 c2⟩] at e
      obtain ⟨c₀, e0, e⟩ := bind_inv e
      obtain ⟨c, e1, e⟩ := bind_inv e
      obtain ⟨c₂, eg', e⟩ := bind_inv e
      obtain ⟨y, e2, e⟩ := bind_inv e
      obtain ⟨z, e3, e⟩ := bind_inv e
      step as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step with arc_on 0#usize i1 h (by scalar_tac) as ⟨a₀, ha₀⟩
      step as ⟨i2, h2⟩
      step with arc_on 0#usize i2 h (by scalar_tac) as ⟨n₀, hn₀⟩
      step with widened_on h a₀ as ⟨a, ha⟩
      step with widened_on h n₀ as ⟨n, hn⟩
      step with all_on h as ⟨u, hu⟩
      step with folds_on h as ⟨g, hg⟩
      have ea : a.val = wide₀ p := by rw [ha, ha₀, h1, hi]; rfl
      have en : n.val = narrow₀ p := by rw [hn, hn₀, h2]; rfl
      have eg : g = decide (Folds p) := by simp [← hg]
      rw [← set_of hu, ← set_of ea, ← set_of en, ← eg] at e0
      have e1 : Profile.program p t ⟨u, 0#u32, a, n, g⟩ = ok c := by
        unfold Profile.program
        rw [e0, ← e1]
        by_cases s : p.seeds = .All <;>
          simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Refine.Frazil.Proof.seeds_eq, pure, s]
      step with is e1 as ⟨c', hc'⟩
      subst hc'
      rw [guarded_eq, bind_tc_ok]
      refine spec_bind (Pₘ := fun z => z = c₂) ?_ ?_
      · by_cases s : Guarded p <;> simp only [s, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at eg' ⊢
        · step with all_on h as ⟨v, hv⟩
          exact is (set_of hv ▸ eg')
        · exact is eg'
      rintro _ rfl
      step with calls_spec h a n ea en e2 as ⟨l, d, hl, hs⟩
      subst hl
      step with is e3 as ⟨z', hz'⟩
      subst hz'
      cases ok_inj e
      cases z' with
      | Ok plan => simpa [core.result.Result.Insts.CoreOpsTry.branch] using ⟨h, hb1.1 c2, hs⟩
      | Err a => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · rename_i c2
      rw [if_neg fun h => c2 (hb1.2 h.2)] at e
      cases ok_inj e
      simp
  · rename_i c1
    rw [if_neg fun h => c1 (hb.2 h.1)] at e
    cases ok_inj e
    simp

theorem plannedOn_old {p : Profile} (old : Older p) (t) : plannedOn p t = planned p t := by
  unfold plannedOn planned
  by_cases c : Tabled p ∧ Frazil.Serves t p
  · have h := old c.1
    simp only [if_pos c, if_pos (And.intro h c.2), h.all, h.bare.guarded, wide₀, narrow₀, widened_plain h.bare.guarded, if_true, if_false, pure_bind]
  · rw [if_neg c, if_neg fun x => c ⟨x.1.toLoose.toTabled, x.2⟩]
theorem program_spec (p : Profile) (t x) (old : Older p) (e : planned p t = ok x) : keygen.program p t ⦃ r => r = x ∧
    ∀ y, x = .Ok y → Listed p ∧ Frazil.Serves t p ∧ Sized p y.2 ⦄ :=
  spec_mono (program_on_spec p t x (plannedOn_old old t ▸ e)) fun _ h => ⟨h.1, fun y e => ⟨old (h.2 y e).1, (h.2 y e).2⟩⟩

end Refine.Frazil.Keygen.Proof
