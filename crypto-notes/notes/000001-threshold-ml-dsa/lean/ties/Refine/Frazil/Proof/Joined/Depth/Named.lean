import Refine.Frazil.Proof.Joined.Depth.Adders
import Refine.Frazil.Proof.Tables.Laws
import Refine.Frazil.Statement.Layout
import Refine.Frazil.Proof.Tables.Levers.Shaped
/-! # The forms of a magnitude name a wire -/
noncomputable section
namespace Refine.Frazil.Joined.Depth
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.Frazil.Tables Refine.Frazil.Tables.Proof
open frazil.tables (Value)
open frazil.tables.levers (Deeper)

theorem named_of {B : Type} {R : B → ℕ → Prop} {t s} (h : FormRel R t s) (n : Form.Named s) : Form.Named t :=
  n.imp (fun a e => a (List.length_eq_zero_iff.1 (by rw [← h.1.length_eq, e]; rfl))) fun a e => a (List.length_eq_zero_iff.1 (by rw [← h.2.length_eq, e]; rfl))
theorem fold_named {ι : Type} (x : ι → Value ℕ) (v : ι → Id (Value ℕ)) : ∀ (l : List ι) (t : Form ℕ),
    (Form.Named t ∨ ∃ a ∈ l, x a ≠ .Fixed false ∧ IsBits (v a)) → Form.Named (l.foldlM (m := Id) (fun t a => (fun s => t.add (x a, s)) <$> v a) t)
  | [], _, h => h.elim id (by simp)
  | a :: l, t, h => by
    rw [List.foldlM_cons]
    refine fold_named x v l _ ?_
    rcases h with h | ⟨b, hb, p, y, q⟩
    · exact .inl (named_add h _)
    rcases List.mem_cons.1 hb with rfl | hb
    · refine .inl (show Form.Named (t.add (x b, v b)) from ?_)
      rw [q]
      rcases e : x b with (_ | _) | z
      exacts [absurd e p, .inr (by simp [Form.add]), .inl (by simp [Form.add])]
    · exact .inr ⟨b, hb, p, y, q⟩
/-- Bit i differs between two rows that follow each other, in some term of its normal form. -/
def Varies (table : List ℕ) (w t i : ℕ) : Prop := ∃ g < t, ∃ a < 2 ^ w,
  coeff (fun j => table[2 ^ w * g + j]!.testBit i) a ≠ coeff (fun j => table[2 ^ w * (g + 1) + j]!.testBit i) a
instance (table w t i) : Decidable (Varies table w t i) := by unfold Varies; infer_instance
theorem bitForm_named {all zeros : List ℕ} {f : ℕ → ℕ → Bool} (h : ∃ g < zeros.length, ∃ a < all.length, f g a ≠ f (g + 1) a) :
    Form.Named (Id.run (bitForm depth all zeros f)) := by
  obtain ⟨g, hg, a, ha, e⟩ := h
  refine fold_named (fun a => if a = 0 then .Fixed true else .Bits all[a]!) _ _ _ (.inr ⟨a, List.mem_range.2 ha, by split <;> simp, ?_⟩)
  have m : g ∈ (List.range zeros.length).filter fun g => f g a != f (g + 1) a := List.mem_filter.2 ⟨List.mem_range.2 hg, by simpa using e⟩
  unfold total
  rw [if_neg (by simpa using List.ne_nil_of_mem m)]
  exact ⟨_, rfl⟩
theorem products_length (l : List ℕ) : (Id.run (products depth l)).length = 2 ^ l.length := by
  have step : ∀ (r : List ℕ) (f : List ℕ → ℕ → Id ℕ) (s : List ℕ), List.length (r.foldlM (m := Id) (fun b a => (b ++ [·]) <$> f b a) s) = s.length + r.length := by
    intro r f
    induction r with
    | nil => exact fun _ => rfl
    | cons a r ih => intro s; rw [List.foldlM_cons]; exact (ih _).trans (by show (s ++ [_]).length + _ = _; simp; omega)
  have := Nat.two_pow_pos l.length
  exact (step _ _ _).trans (by rw [List.length_singleton, List.length_range']; omega)
theorem prefixes_length {l : List ℕ} (h : 1 ≤ l.length) : (Id.run (prefixes depth l)).length = l.length := by
  have step : ∀ (r : List ℕ) (f : List ℕ → ℕ → ℕ) (s : List ℕ), List.length (r.foldlM (m := Id) (fun b a => b ++ [f b a]) s) = s.length + r.length := by
    intro r f
    induction r with
    | nil => exact fun _ => rfl
    | cons a r ih => intro s; rw [List.foldlM_cons]; exact (ih _).trans (by simp; omega)
  exact (step _ (fun b i => depth.keep [(b[i - 1]!, depth.sum [l[i]!] true)] none) _).trans (by simp; omega)
theorem mapM_get {α β : Type} (f : α → Id β) : ∀ (l : List α) (i : ℕ), (Id.run (l.mapM f))[i]? = l[i]?.map f
  | [], _ => rfl
  | a :: l, 0 => by rw [List.mapM_cons]; rfl
  | a :: l, i + 1 => by rw [List.mapM_cons]; exact mapM_get f l i
theorem of_range {β : Type} {P : β → Prop} (f : ℕ → Id β) {n : ℕ} (h : ∀ i < n, P (f i)) : ∀ s ∈ Id.run ((List.range n).mapM f), P s := fun s hs => by
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 hs
  rw [mapM_get] at e
  obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h j (List.mem_range.1 (List.mem_of_getElem? a))
theorem row_named {table i f : List ℕ} {j : ℕ} (h : Varies table i.length f.length j) :
    Form.Named (Id.run (bitForm depth (Id.run (products depth i)) (Id.run (prefixes depth f)) fun g => coeff fun x => table[2 ^ i.length * g + x]!.testBit j)) := by
  obtain ⟨g, hg, a, ha, e⟩ := h
  exact bitForm_named ⟨g, by rwa [prefixes_length (by omega)], a, by rwa [products_length], e⟩
theorem rows_named {table i f : List ℕ} (h : ∀ j < i.length + 1, Varies table i.length f.length j) : ∀ s ∈ Id.run (rows depth table i f), Form.Named s :=
  of_range _ fun j hj => row_named (h j hj)
theorem settle_bits {s : Form ℕ} (h : Form.Named s) : IsBits (Id.run (settle depth s)) := by
  unfold settle total
  split
  · rw [if_neg (by simpa using h.resolve_left (by simpa using ‹s.products.isEmpty = true›))]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem shared_named {T : Deeper} {w : ℕ} {i f : List ℕ} (hw : 2 ≤ w) (li : w + 15 ≤ i.length) (lf : w - 1 ≤ f.length)
    (h : ∀ j < w, Varies (nats T.own.val) (w - 2) 17 j ∨ Varies (nats T.deep.val) (w - 1) (f.length - (w - 1)) j) :
    ∀ s ∈ Id.run (shared wdepth 0 T w i f), Form.Named s := by
  have l1 : (i.take (w - 2)).length = w - 2 := by rw [List.length_take]; omega
  have l2 : ((i.drop (w - 2)).take 17).length = 17 := by rw [List.length_take, List.length_drop]; omega
  have l3 : (f.take (w - 1)).length = w - 1 := by rw [List.length_take]; omega
  refine of_range _ fun j hj => fold_named _ _ _ _ ((h j hj).imp (fun ⟨g, hg, a, ha, e⟩ => named_add (bitForm_named
    ⟨g, hg.trans_eq ((prefixes_length (by omega)).trans l2).symm, a, ha.trans_eq ((products_length _).trans (congrArg _ l1)).symm, e⟩) _) fun v => ⟨0, by simp, by simp, ?_⟩)
  have n := row_named (i := f.take (w - 1)) (f := f.drop (w - 1)) (by rwa [l3, List.length_drop])
  obtain ⟨y, e⟩ := settle_bits n
  have : (Id.run ((Id.run (rows depth (nats T.deep.val) (f.take (w - 1)) (f.drop (w - 1)))).mapM (settle depth))).getD j (.Fixed false) = .Bits y := by
    rw [List.getD_eq_getElem?_getD, mapM_get, show Id.run (rows depth _ _ _) = Id.run ((List.range _).mapM _) from rfl, mapM_get,
      List.getElem?_range (by omega)]
    exact e
  exact ⟨_, congrArg (lent wdepth 0 0) this⟩

/-! ## The written tables -/
theorem rows_vary (row : profile.Row) : tables.constants row ⦃ k => ∀ a < 2, ∀ j < 4 + a,
    Varies (nats (k.rows.val[a]!).val) (3 + a) ((k.cells.val[a]!).bits.val + 1) j ⦄ := by
  have read {k : tables.Constants} {x y b d u v} (e : k.rows.val.map (·.val) = [x, y]) (e' : k.cells.val.map read = [(b, u), (d, v)])
      (h : (∀ j < 4, Varies (nats x) 3 (b + 1) j) ∧ ∀ j < 5, Varies (nats y) 4 (d + 1) j) :
      ∀ a < 2, ∀ j < 4 + a, Varies (nats (k.rows.val[a]!).val) (3 + a) ((k.cells.val[a]!).bits.val + 1) j := by
    obtain ⟨r1, r2, q⟩ := List.length_eq_two.1 (show k.rows.val.length = 2 by simp)
    obtain ⟨c1, c2, q'⟩ := List.length_eq_two.1 (show k.cells.val.length = 2 by simp)
    simp only [q, q', List.map, List.cons.injEq, Tables.Proof.read, Prod.mk.injEq, and_true] at e e'
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨⟨rfl, -⟩, rfl, -⟩ := e'
    intro a ha
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    exacts [q ▸ q' ▸ h.1, q ▸ q' ▸ h.2]
  cases row
  · exact spec_mono three_spec fun _ h => read h.1 h.2.1 (by decide +kernel)
  · exact spec_mono two_spec fun _ h => read h.1 h.2.1 (by decide +kernel)
  · exact spec_mono small_spec fun _ h => read h.1 h.2.1 (by decide +kernel)
theorem deeper_vary (row : profile.Row) (half : Bool) : tables.levers.tables row half ⦃ D => ∀ a, ∀ T ∈ D.val[a]?,
    ∀ j < 4 + a, Varies (nats T.own.val) (4 + a - 2) 17 j ∨ Varies (nats T.deep.val) (4 + a - 1) (35 + 12 * a) j ⦄ :=
  deeper_all (P := fun a x => ∀ j < 4 + a, Varies (nats x.1) (4 + a - 2) 17 j ∨ Varies (nats x.2.2.1) (4 + a - 1) (35 + 12 * a) j) (by decide +kernel) row half

end Refine.Frazil.Joined.Depth
