import Refine.SeedEngineFirm.Proof.Account.Parts
/-! # The digest of a statement -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend)
open Refine.Mldsa (Gives)

theorem points_bytes {m : ℕ} (hm : Degree m) {l : List U64} {y} (h : Prove.Points m l y) :
    (nats l).map (· % 2 ^ 17) = (List.range m).flatMap fun c => y.map fun a => (coordsZ m 17 a)[c]! := by
  rw [Words.Rings.by_planes (L := nats l) (by simpa using h.1), List.map_flatMap]
  refine List.flatMap_congr fun c hc => ?_
  rw [← h.2, pointsZ, List.map_map, List.map_map, List.length_map, List.length_range]
  exact List.map_congr_left fun i _ => (coordsZ_along hm (n := 17) (by norm_num) (fun c => (nats l)[c * y.length + i]!) (List.mem_range.1 hc)).symm
theorem flat_points {α β : Type} {m : ℕ} (hm : Degree m) {S : α → β → Prop} {f : α → List U64} {g : β → List (Lam 17)}
    (e : ∀ a b, S a b → Prove.Points m (f a) (g b)) {a b} (h : List.Forall₂ S a b) : (nats (a.flatMap f)).map (· % 2 ^ 17) =
      ((b.map g).flatMap fun l => (List.range m).flatMap fun c => l.map fun a => (coordsZ m 17 a)[c]!) ∧
      (a.flatMap f).length = m * (b.map fun x => (g x).length).sum := by
  induction h with
  | nil => simp [nats]
  | cons h _ ih => simp only [List.flatMap_cons, nats_append, List.map_append, List.map_cons, points_bytes hm (e _ _ h), ih.1, List.length_append, ih.2,
      (e _ _ h).1, List.sum_cons, Nat.mul_add, and_self]
/-- One put appends the bytes x, if the vector has the form that c names. -/
def Puts (c : Ring × (store.Data → Prop)) (x : Bytes) : Prop := ∀ d, c.2 d → ∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 59 →
  firm.account.forms.put out c.1 d ⦃ r => bytes r.val = bytes out.val ++ x ⦄
theorem puts_rows {R T : Type} [CommRing R] {C : Field R T} (h : Carries C) {r y} (hr : Prove.IsRows C r y) (o : y.Ok) {ring} (e : C.whole = ring) :
    Puts (ring, fun d => ∃ v, d = C.data v ∧ v.val = r.lin.val ++ r.left.val ++ r.right.val) (encode 2 C.whole (C.wrap (y.lin ++ y.left ++ y.right))) ∧
      (encode 2 C.whole (C.wrap (y.lin ++ y.left ++ y.right))).length ≤ 2624 * (y.lin.length + y.left.length) := by
  subst e
  have := o.2.1
  have := o.2.2.1
  refine ⟨?_, by rw [h.length]; exact (ringBytes_le h.ring.1.ok _).trans (by simp; omega)⟩
  rintro _ ⟨v, rfl, e⟩ out ho
  exact h.put out _ _ (.inl ⟨v, rfl, e ▸ Check.Proof.Are.append (Check.Proof.Are.append hr.1 hr.2.1) hr.2.2.1⟩) ho (by simp [cap_eq] at *; omega)
theorem put_all_spec (all : Slice (Ring × store.Data)) {cs xs} (h1 : List.Forall₂ (fun a c => a.1 = c.1 ∧ c.2 a.2) all.val cs)
    (h2 : List.Forall₂ Puts cs xs) (small : xs.flatten.length < 2 ^ 59) : firm.account.shape.put_all all ⦃ r => bytes r.val = xs.flatten ⦄ := by
  have l := h1.length_eq
  have l' := h2.length_eq
  unfold firm.account.shape.put_all firm.account.shape.put_all_loop
  refine spec_mono (join_loop (fun o : alloc.vec.Vec U8 => bytes o.val) xs id (fun _ => True) _ _ _ (by simp; omega) trivial ?_ ?_)
    fun r h => by simpa using h.1
  · intro i it it' o hi e _ hl
    simp only [firm.account.shape.put_all_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec all i (by simp; omega)) fun ⟨a, _⟩ e1 => spec_bind (Slice.index_usize_spec all i (by simp; omega)) fun ⟨_, d⟩ e2 => ?_
    obtain ⟨c1, c2⟩ := (List.forall₂_iff_get.1 h1).2 i.val (by omega) (by omega)
    simp only [List.get_eq_getElem] at c1 c2
    obtain rfl : a = cs[i.val].1 := (congrArg Prod.fst e1).trans c1
    refine spec_bind ((List.forall₂_iff_get.1 h2).2 i.val (by omega) hi d ((congrArg Prod.snd e2 : d = _) ▸ c2) o (by simp at hl small; omega)) fun r hr => ?_
    exact (spec_ok _).2 ⟨r, rfl, hr, trivial⟩
  · intro it it' o e
    simp [firm.account.shape.put_all_loop.body, e]
theorem map_rel {α β γ δ : Type} {S : α → β → Prop} {Q : γ → δ → Prop} {f : α → γ} {g : β → δ} {a b} (h : List.Forall₂ S a b)
    (e : ∀ x, ∀ y ∈ b, S x y → Q (f x) (g y)) : List.Forall₂ Q (a.map f) (b.map g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (e _ _ (by simp) h) (ih fun x y hy => e x y (by simp [hy]))
theorem statement_spec (W : Words64) (B : Prove.Books) (kid : Array U8 64#usize) (case : Slice U8) {a p} (h : IsSheet a p) (small : entries p.book < 2 ^ 30) :
    firm.account.shape.statement kid case a ⦃ r => bytes r.val = statementOf (bytes kid.val) (bytes case.val) p ⦄ := by
  obtain ⟨hb, o, -⟩ := h.book
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hb.rows
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := o.rows
  have k := puts_rows (carriesK W) r1 o1 rfl
  have f := puts_rows (carriesF W) r2 o2 rfl
  have q := puts_rows (carriesP W) r3 o3 rfl
  have u := puts_rows (carriesTwo W 2).1 r4 o4 (wholeL 2 17#usize)
  have w := puts_rows (carriesTwo W 2).2 r5 o5 (wholeL 2 22#usize)
  have g := puts_rows (carriesG W) r6 o6 rfl
  have e (s : Prove.Star) : (s.lin :: s.lefts.map (·.2.2) ++ s.rights).flatten.length =
    s.lin.length + (s.lefts.map (·.2.2.length)).sum + s.rights.flatten.length := by simp [Function.comp_def, Nat.add_assoc]
  simp only [entries, Book.sizes, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil] at small
  have one {α : Type} {l : List α} {x} (hx : x ∈ l) (f : α → ℕ) : f x ≤ (l.map f).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hx)
  unfold firm.account.shape.statement
  refine spec_bind ((B W).2 _ _ hb o).2.2.2.1 fun v hv => spec_bind (put_all_spec v.deref (by rwa [deref_val]) (xs := [_, _, _] ++
    p.book.grids.map (fun g => encode 2 .Short (.ten (g.lin ++ g.left ++ g.right))) ++ [_, _, _] ++ p.book.stars.map fun s => pack 17
      ((s.lin :: s.lefts.map (·.2.2) ++ s.rights).flatMap fun l => (List.range s.m).flatMap fun c => l.map fun a => (coordsZ s.m 17 a)[c]!))
    (List.rel_append (List.rel_append (List.rel_append (.cons k.1 (.cons f.1 (.cons q.1 .nil))) (map_rel hb.parts.2 ?_))
      (.cons u.1 (.cons w.1 (.cons g.1 .nil)))) (map_rel hb.parts.1 ?_)) ?_) fun b e => ?_
  · rintro x y hy ⟨-, c1, c2, c3, -⟩ _ ⟨l, rfl, el⟩ out ho
    have := one hy (·.lin.length)
    have := one hy fun g => g.left.length + g.right.length
    refine spec_mono (put_short W out _ l ho (fun z hz => ?_) (by rw [el, ← c1.2, ← c2.2, ← c3.2] at *; simp at *; omega)) fun r hr => ?_
    · simp only [el, List.mem_append] at hz
      exact hz.elim (·.elim (c3.1 z) (c1.1 z)) (c2.1 z)
    · rw [hr, el, List.map_append, List.map_append, c1.2, c2.2, c3.2]
  · rintro x y hy ⟨c0, c1, c2, c3⟩ _ ⟨l, rfl, el⟩ out ho
    have a2 := flat_points c0.1 (f := fun a : Usize × Usize × alloc.vec.Vec U64 => a.2.2.val) (g := (·.2.2)) (fun _ _ c => c.2.2) c2
    have a3 := flat_points c0.1 (f := fun a : alloc.vec.Vec U64 => a.val) (g := id) (fun _ _ c => c) c3
    have := one hy (·.lin.length)
    have := one hy fun s => (s.lefts.map (·.2.2.length)).sum
    have := one hy (·.rights.flatten.length)
    have m8 := c0.1.bounds.2.1
    have : l.val.length ≤ 8 * 2 ^ 30 := by
      rw [el, List.length_append, List.length_append, c1.1, a2.2, a3.2, ← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul m8 (by simp only [id, ← List.length_flatten]; omega)
    simp only [firm.account.forms.put, firm.account.forms.width, bind_tc_ok]
    refine spec_mono (put_wide W out ho l.deref _ (by rw [deref_val]; omega) (by simp)) fun r hr => hr.trans ?_
    rw [deref_val, el, nats_append, nats_append, List.map_append, List.map_append]
    exact congrArg (fun z => _ ++ pack 17 z) (by rw [List.flatMap_append, List.flatMap_cons, ← points_bytes c0.1 c1, ← a2.1, ← List.map_id y.rights, ← a3.1]; rfl)
  · have a1 : ((p.book.grids.map fun g => encode 2 .Short (.ten (g.lin ++ g.left ++ g.right))).map List.length).sum ≤
        (p.book.grids.map fun g => 2 * (g.lin.length + (g.left.length + g.right.length))).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun g _ => by simp [encode, Vec.ss]; omega
    have a2 : ((p.book.stars.map fun s => pack 17 ((s.lin :: s.lefts.map (·.2.2) ++ s.rights).flatMap fun l => (List.range s.m).flatMap fun c =>
        l.map fun a => (coordsZ s.m 17 a)[c]!)).map List.length).sum ≤
        (p.book.stars.map fun s => 24 * (s.lin.length + ((s.lefts.map (·.2.2.length)).sum + s.rights.flatten.length))).sum := by
      rw [List.map_map]
      refine List.sum_le_sum fun s hs => ?_
      have m8 := (o.parts.1 s hs).1.bounds.2.1
      have : ((s.lin :: s.lefts.map (·.2.2) ++ s.rights).flatMap fun l => (List.range s.m).flatMap fun c => l.map fun a => (coordsZ s.m 17 a)[c]!).length ≤
          8 * (s.lin :: s.lefts.map (·.2.2) ++ s.rights).flatten.length := by
        rw [List.length_flatMap, List.length_flatten, ← List.sum_map_mul_left]
        exact List.sum_le_sum fun l _ => by rw [length_flatMap (n := l.length) (by simp), List.length_range, Nat.mul_comm]; exact Nat.mul_le_mul_right _ m8
      rw [Function.comp, Codes.pack_length, e] at *; omega
    simp only [List.sum_map_mul_left, List.sum_map_add] at a1 a2 small
    have := k.2; have := f.2; have := q.2; have := u.2; have := w.2; have := g.2
    simp only [List.length_flatten, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    omega
  · simp only [lift, bind_tc_ok]
    refine spec_bind (form_spec h) fun n hn => spec_mono (digest_spec _ _ labels.2.2.2.1) fun r hr => hr.trans ?_
    simp only [SeedEngine.joined, Rust.parts, Array.make, to_slice_val, Array.from_val, List.map_cons, List.map_nil,
      u32_to_le, Naming.le_four_cast, deref_val, e, hn, bytes_cons, bytes_nil, byte_cast, h.fixed.2.1]
    simp only [statementOf, constantBytes, List.flatMap_def, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
      Slice.len_val, Slice.length, bytes_length]
    rfl

end Refine.SeedEngineFirm.Proof.Account
