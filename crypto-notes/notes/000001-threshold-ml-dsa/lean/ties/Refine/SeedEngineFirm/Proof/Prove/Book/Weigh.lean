import Refine.SeedEngineFirm.Proof.Prove.Book.Sizes
/-! # The test and the weights of a book -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
theorem held_words {d y} (h : C.Holds d y) {get : store.Data → Result (Slice T)} (hg : ∀ v, get (C.data v) = ok v.deref) :
    get d ⦃ s => C.Are s.val y ⦄ := by
  obtain ⟨v, rfl, hv⟩ := h
  rw [hg, spec_ok, deref_val]; exact hv
theorem zero_rows (y : Rows R) : (∀ v ∈ (List.range y.lin.length).map y.value, v = 0) ↔ y.Zero := by simp [Rows.Zero]
theorem values_short {y : Rows R} (ok : y.Ok) : ((List.range y.lin.length).map y.value).length < 2 ^ 32 := by
  have := ok.2.2.1
  unfold cap at this
  simp; omega
/-- A loop that joins the bits of the parts. -/
theorem any_parts {α β : Type} {Rel : α → β → Prop} {v : alloc.vec.Vec α} {y : List β} (h : List.Forall₂ Rel v.val y)
    (body : Span × U64 → Result (ControlFlow (Span × U64) U64)) (p : β → Prop) (s : U64)
    (hs : ∀ (i : Usize) it it' x a b, nextOf it = ok (some i, it') → cellOf v i = ok a → Rel a b → b ∈ y →
      body (it, x) ⦃ r => ∃ c, r = cont (it', x ||| c) ∧ (c.val = 0 ↔ p b) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, v.len⟩, s) ⦃ r => (r.val = 0 ↔ s.val = 0 ∧ ∀ b ∈ y, p b) ⦄ := by
  refine parts_loop h body (fun _ w x => x.val = 0 ↔ s.val = 0 ∧ ∀ b ∈ w, p b) _ s (by simp) ?_ fun it it' x e g =>
    spec_mono (hd it it' x e) fun r k => ⟨x, k, g⟩
  intro i it it' x a b u w r e c ha ey _ g
  refine spec_mono (hs i it it' x a b e c ha (by simp [ey])) ?_
  rintro _ ⟨c, rfl, hc⟩
  exact ⟨_, rfl, by rw [or_zero, g, hc, List.forall_mem_append, List.forall_mem_singleton, and_assoc]⟩
theorem more_step {β : Type} {C : Checks R} {t n} {step : β → List R → Parts R → Parts R} {w r b c m f}
    (e : Book.more C t n step (w ++ b :: r) c = some f) (em : Book.more C t n step w c = some m) :
    ∃ z j, C.draw t (n b) m.2 = some (z, j) ∧ Book.more C t n step (w ++ [b]) c = some (step b z m.1, j) := by
  unfold Book.more at *
  rw [List.foldlM_append, em] at e ⊢
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil] at e ⊢
  cases k : C.draw t (n b) m.2 with
  | none => simp [k] at e
  | some a => exact ⟨a.1, a.2, rfl, rfl⟩
theorem more_place {β : Type} {t n} {step : β → List (Lam 17) → Parts (Lam 17) → Parts (Lam 17)} (w : List β) :
    ∀ {c m}, Book.more (overTwo 17).toChecks t n step w c = some m → m.2 = c.2 + 704 * (w.map n).sum := by
  induction w with
  | nil => intro c m e; cases e; rfl
  | cons b w ih =>
    intro c m e
    have := ih (c := (step b (SeedEngineFirm.drawn 17 t (n b) c.2) c.1, c.2 + 704 * n b)) e
    simp at this ⊢; omega
/-- A loop over parts that draw weights and add to a claim. -/
theorem more_loop {α β : Type} {Rel : α → β → Prop} {v : alloc.vec.Vec α} {y : List β} (h : List.Forall₂ Rel v.val y) {t n}
    {step : β → List R → Parts R → Parts R} (len : β → ℕ) (hlen : ∀ b w c, (step b w c).yw.length = c.yw.length + len b)
    (body : Span × mldsa.keccak.Stream × check.prove.Pile T → Result (ControlFlow (Span × mldsa.keccak.Stream × check.prove.Pile T)
      (mldsa.keccak.Stream × check.prove.Pile T))) {st u c₀ f} (e : Book.more C.toChecks t n step y c₀ = some f) (hu : IsPile C u c₀.1)
    (g : Gives st t c₀.2)
    (hs : ∀ (i : Usize) it it' st u a b w r c j z j', nextOf it = ok (some i, it') → cellOf v i = ok a → Rel a b → y = w ++ b :: r →
      Book.more C.toChecks t n step w c₀ = some (c, j) → IsPile C u c → c.xw.length + len b ≤ c₀.1.xw.length + (y.map len).sum → Gives st t j →
      C.draw t (n b) j = some (z, j') → body (it, st, u) ⦃ q => ∃ st' u', q = cont (it', st', u') ∧ IsPile C u' (step b z c) ∧ Gives st' t j' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, v.len⟩, st, u) ⦃ r => IsPile C r.2 f.1 ∧ Gives r.1 t f.2 ∧ f.1.xw.length = c₀.1.xw.length + (y.map len).sum ⦄ := by
  refine parts_loop h body (fun _ w x => ∃ m, Book.more C.toChecks t n step w c₀ = some m ∧ IsPile C x.2 m.1 ∧ Gives x.1 t m.2 ∧
    m.1.xw.length = c₀.1.xw.length + (w.map len).sum) _ _ ⟨c₀, rfl, hu, g, rfl⟩ ?_ ?_
  · rintro i it it' ⟨st, u⟩ a b _ w r k c ha ey - ⟨m, em, hu, g, l⟩
    obtain ⟨z, j, ez, en⟩ := more_step (ey ▸ e) em
    refine spec_mono (hs i it it' st u a b w r m.1 m.2 z j k c ha ey em hu (by rw [l, ey]; simp; omega) g ez) ?_
    rintro _ ⟨st', u', rfl, hu', g'⟩
    exact ⟨_, rfl, _, en, hu', g', by rw [hu'.2.2.2.2.2.1, hlen, ← hu.2.2.2.2.2.1, l]; simp [Nat.add_assoc]⟩
  · rintro it it' x k ⟨m, em, hm⟩
    obtain rfl : m = f := Option.some.inj (em.symm.trans e)
    exact spec_mono (hd it it' x k) fun r k => ⟨x, k, hm⟩

variable (W : Words64) {b : check.prove.Book} {y : Book} (h : IsBook b y) (ok : y.Ok)
include W h ok
theorem book_holds : check.prove.Book.holds b ⦃ r => (r = true ↔ y.Zero) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok.rows
  unfold check.prove.Book.holds check.prove.Book.holds_loop0 check.prove.Book.holds_loop1
  simp only [lift, bind_tc_ok]
  refine spec_bind (values_spec W (levelsK W) h1 o1) fun _ d => spec_bind (held_words d fun _ => rfl) fun _ s => spec_bind (any_k_spec s) fun a1 e1 => ?_
  refine spec_bind (values_spec W (levelsF W) h2 o2) fun _ d => spec_bind (held_words d fun _ => rfl) fun _ s => ?_
  refine spec_bind (any_f_spec W s (values_short o2)) fun a2 e2 => spec_bind (values_spec W (levelsP W) h3 o3) fun _ d => ?_
  refine spec_bind (held_words d fun _ => rfl) fun _ s => spec_bind (any_p_spec W s (values_short o3)) fun a3 e3 => ?_
  refine spec_bind (values_spec W (levelsA W) h4 o4) fun _ d => spec_bind (held_words d fun _ => rfl) fun _ s => ?_
  refine spec_bind (any_l_spec W (n := 17#usize) (by simp) (by simp) s (values_short o4)) fun a4 e4 => ?_
  refine spec_bind (values_spec W (levelsB W) h5 o5) fun _ d => spec_bind (held_words d fun _ => rfl) fun _ s => ?_
  refine spec_bind (any_l_spec W (n := 22#usize) (by simp) (by simp) s (values_short o5)) fun a5 e5 => ?_
  refine spec_bind (values_spec W (Slots.levelsG W) h6 o6) fun _ d => spec_bind (held_words d fun _ => rfl) fun _ s => ?_
  refine spec_bind (any_large_spec W s (values_short o6)) fun a6 e6 => ?_
  replace e4 := e4.trans (zero_rows y.a)
  replace e5 := e5.trans (zero_rows y.b)
  rw [zero_rows] at e1 e2 e3 e6
  refine spec_bind (any_parts h.parts.1 _ (fun s => ∀ p < s.lin.length, s.value p = 0) _ ?_
    fun it it' x e => by simp [check.prove.Book.holds_loop0.body, e]) fun a7 e7 => ?_
  · intro i it it' x a c e k ha m
    simp only [check.prove.Book.holds_loop0.body, e, bind_tc_ok, uncurry_apply_pair, k, lift]
    exact spec_bind (star_any W ha (ok.star m).1 (ok.star m).2) fun c hc => (spec_ok _).2 ⟨c, rfl, hc⟩
  refine spec_bind (any_parts h.parts.2 _ (fun g => ∀ v ∈ g.values, v = 0) _ ?_
    fun it it' x e => by simp [check.prove.Book.holds_loop1.body, e]) fun a8 e8 => ?_
  · intro i it it' x a c e k ha m
    simp only [check.prove.Book.holds_loop1.body, e, bind_tc_ok, uncurry_apply_pair, k, lift]
    exact spec_bind (grid_any W ha (ok.grid m).1 (ok.grid m).2) fun c hc => (spec_ok _).2 ⟨c, rfl, hc⟩
  refine spec_bind (core.num.U64.wrapping_neg_spec a8) fun n en => ?_
  step as ⟨s, es⟩
  refine spec_bind (ct.open_spec _ _) fun o eo => (spec_ok _).2 ?_
  have e : y.Zero ↔ a8.val = 0 := by simp only [e8, e7, or_zero, e1, e2, e3, e4, e5, e6, Book.Zero, and_assoc]
  have b0 : a8.val < 2 ^ 64 := a8.hBounds
  have b1 : (a8 ||| n).val < 2 ^ 64 := (a8 ||| n).hBounds
  have b2 := or_zero a8 n
  have b3 : a8.val ≤ (a8 ||| n).val ∧ n.val ≤ (a8 ||| n).val := by rw [UScalar.val_or]; exact ⟨Nat.left_le_or, Nat.right_le_or⟩
  rw [Nat.shiftRight_eq_div_pow] at es
  rw [e, decide_eq_true_eq, eo, UScalar.eq_equiv, UScalar.cast_val_eq, es]
  simp only [UScalarTy.numBits, show (0#u32).val = 0 from rfl]
  omega
theorem book_weigh {st t i} (last : Array store.Data 6#usize) {x₀} (without : U64) {c j ζ} (cl : y.Closed) (g : Gives st t i) (he : Each Given last.val x₀)
    (hx : ∀ n ∈ ([x₀.k.length, x₀.f.length, x₀.p.length, x₀.a.length, x₀.b.length, x₀.g.length].zip y.sizes), n.2[1]! ≠ 0 → n.1 ≠ 0)
    (e : y.weigh t i x₀ = some (c, j, ζ)) :
    check.prove.Book.weigh b st last without ⦃ r st' => ArePiles r c ∧ Gives st' t j ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok.rows
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cl
  obtain ⟨d1, d2, d3, d4, d5, d6, el, g1, g2, g3, g4, g5, g6⟩ := he
  have sum := ok.sum
  simp only [Book.weigh, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨p1, j1⟩, e1, ⟨p2, j2⟩, e2, ⟨p3, j3⟩, ⟨⟨q3, i3⟩, e3, f3⟩, ⟨q4, i4⟩, e4, ⟨p4, j4⟩, f4, ⟨p5, j5⟩, e5, ⟨p6, j6⟩, e6, rfl, rfl, rfl⟩ := e
  simp only [Book.sizes, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons, List.getElem!_cons_succ, List.getElem!_cons_zero,
    Nat.add_zero] at hx
  obtain ⟨x1, x2, x3, x4, x5, x6, -⟩ := hx
  have get (i : Usize) (a) (k : [d1, d2, d3, d4, d5, d6][i.val]? = some a) : last.index_usize i ⦃ r => r = a ⦄ := array_get i (el ▸ k)
  have ne {α β : Type} {l : List α} {l' : List β} {n} (e : l.length = n) (k : n ≠ 0 → l'.length ≠ 0) (a : l ≠ []) : l' ≠ [] :=
    List.ne_nil_of_length_pos (Nat.pos_of_ne_zero (k (by rw [← e]; simpa using a)))
  unfold check.prove.Book.weigh check.prove.Book.weigh_loop0 check.prove.Book.weigh_loop1
  refine spec_bind (sizes_spec W h ok) fun r er => ?_
  have s := products_at ok er
  refine spec_bind (s _ (by simp)) fun _ s0 => spec_bind s0 fun n hn => spec_bind (pile_of W (levelsK W) h1 o1 c1 n (by omega) g e1 _) ?_
  rintro ⟨u1, st1⟩ ⟨a1, l1, g⟩
  refine spec_bind (s _ (by simp)) fun _ s0 => spec_bind s0 fun n hn => spec_bind (pile_of W (levelsF W) h2 o2 c2 n (by omega) g e2 _) ?_
  rintro ⟨u2, st2⟩ ⟨a2, l2, g⟩
  refine spec_bind (s _ (by simp)) fun _ s0 => spec_bind s0 fun n hn => spec_bind (pile_of W (levelsP W) h3 o3 c3 n (by omega) g e3 _) ?_
  rintro ⟨v3, st3⟩ ⟨b3, m3, g⟩
  refine spec_bind (more_loop (C := fieldP) h.parts.2 (fun g => g.outer * g.inner) (fun _ _ _ => by simp [Grid.weigh, Nat.mul_comm]) _ f3 b3 g ?_
    fun it it' x e => by simp [check.prove.Book.weigh_loop0.body, e]) ?_
  · intro i it it' st u a z w r c j v j' e k ha ey _ hu l g ev
    obtain ⟨o, hs⟩ := ok.grid (g := z) (by simp [ey])
    simp only [check.prove.Book.weigh_loop0.body, e, bind_tc_ok, uncurry_apply_pair, k]
    refine spec_bind (grid_weigh W ha o hs hu (by rw [Nat.mul_comm]; dsimp only at l; omega) g ev) ?_
    exact fun ⟨st', u'⟩ k => (spec_ok _).2 ⟨st', u', rfl, k⟩
  rintro ⟨st3', u3⟩ ⟨a3, g, l3⟩
  refine spec_bind (s _ (by simp)) fun _ s0 => spec_bind s0 fun n hn => spec_bind (pile_of W (levelsA W) h4 o4 c4 n (by omega) g e4 _) ?_
  rintro ⟨v4, st4⟩ ⟨b4, m4, g⟩
  refine spec_bind (more_loop (C := overTwo 17) h.parts.1 (·.rights.flatten.length) (fun _ _ _ => by simp [Star.weigh]) _ f4 b4 g ?_
    fun it it' x e => by simp [check.prove.Book.weigh_loop1.body, e]) ?_
  · intro i it it' st u a z w r c j v j' e k ha ey em hu l g ev
    obtain ⟨o, hs⟩ := ok.star (s := z) (by simp [ey])
    simp only [check.prove.Book.weigh_loop1.body, e, bind_tc_ok, uncurry_apply_pair, k]
    exact spec_bind (star_weigh W ha o hs hu (by dsimp only at l; omega) g ev _) fun ⟨st', u'⟩ k => (spec_ok _).2 ⟨st', u', rfl, k⟩
  rintro ⟨st4', u4⟩ ⟨a4, g, l4⟩
  refine spec_bind (s _ (by simp)) fun _ s0 => spec_bind s0 fun n hn => spec_bind (pile_of W (levelsB W) h5 o5 c5 n (by omega) g e5 _) ?_
  rintro ⟨u5, st5⟩ ⟨a5, l5, g⟩
  refine spec_bind (s _ (by simp)) fun _ s0 => spec_bind s0 fun n hn => spec_bind (pile_of W (Slots.levelsG W) h6 o6 c6 n (by omega) g e6 _) ?_
  rintro ⟨u6, st6⟩ ⟨a6, l6, g⟩
  dsimp only at l3 l4
  rw [m3] at l3; rw [m4] at l4
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (pile_end W (levelsK W) a1 (by omega) g1 (ne l1 x1)) fun _ r1 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (pile_end W (levelsF W) a2 (by omega) g2 (ne l2 x2)) fun _ r2 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (pile_end W (levelsP W) a3 (by dsimp only; omega) g3 (ne l3 x3)) fun _ r3 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (pile_end W (levelsA W) a4 (by dsimp only; omega) g4 (ne l4 x4)) fun _ r4 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (pile_end W (levelsB W) a5 (by omega) g5 (ne l5 x5)) fun _ r5 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (pile_end W (Slots.levelsG W) a6 (by omega) g6 (ne l6 x6)) fun _ r6 => ?_
  exact (spec_ok _).2 ⟨⟨r1, r2, r3, r4, r5, r6⟩, g⟩

end Refine.SeedEngineFirm.Prove
