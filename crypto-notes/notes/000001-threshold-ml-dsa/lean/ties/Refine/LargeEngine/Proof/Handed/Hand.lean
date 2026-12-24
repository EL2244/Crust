import Refine.LargeEngine.Proof.Handed.Slices
/-! The fits that the coordinator keeps, and all slices of a vector. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Slices
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (sget vget)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {t : Terms} {κ : Kind}

/-- The slices and shifts of one piece. -/
def piece (t : Terms) (ρ : Ring) (κ : Kind) (x values : Option Grid) (y : ℕ × ℕ × ℕ) : (ℕ → Bits) × Grid :=
  Frame.slices ⟨t, κ, y.2.2⟩ ρ (x.map (·.part y.1 y.2.1)) (values.map (·.part y.1 y.2.1)) y.2.1
theorem hand_eq (count shift : ℕ) (x values : Option Grid) : hand t ρ κ count shift x values =
    (fun j => (pieces t ρ κ count shift).flatMap fun y => (piece t ρ κ x values y).1 j, (pieces t ρ κ count shift).foldl
      (fun g y => g.addAt y.1 (piece t ρ κ x values y).2) (.zero (unknowns t ρ κ []).length count)) := by
  simp only [hand, List.flatMap_map, List.foldl_map]; rfl
theorem pieces_text (v : Valid t) (x values : Option Grid) (j : ℕ) (all : List (ℕ × ℕ × ℕ)) :
    (all.flatMap fun y => (piece t ρ κ x values y).1 j).length ≤ 832 * (all.map (·.2.1)).sum := by
  induction all with
  | nil => simp
  | cons y all ih =>
    have : ((piece t ρ κ x values y).1 j).length ≤ 832 * y.2.1 := cols_text (F := ⟨t, κ, y.2.2⟩) v j le_rfl _ _
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega
theorem shifts_shape (f : ℕ × ℕ × ℕ → Grid) (all : List (ℕ × ℕ × ℕ)) (g : Grid) :
    (all.foldl (fun g y => g.addAt y.1 (f y)) g).planes = g.planes ∧ (all.foldl (fun g y => g.addAt y.1 (f y)) g).count = g.count := by
  induction all generalizing g with
  | nil => exact ⟨rfl, rfl⟩
  | cons y all ih => exact ih _
theorem extra_length {start : ℕ} (inf : Frame.Informed ⟨t, κ, start⟩ ρ) (gate : κ ≠ .Gate) :
    (Frame.extra ⟨t, κ, start⟩ ρ).length = (unknowns t ρ κ []).length := by rw [inf.length, Frame.unknown, Frame.last, if_neg gate]

variable (B : base.Base Self (UScalar ty)) [L : Laws B ρ]
theorem fits_of (v : Valid t) (fr : Framing t) (use : InUse t ρ κ) (start : Usize) (hs : start.val < t.n.val) {x : supply.Fits}
    (hx : FitsOk t x) (hl : x.val.length < 2 ^ 63) : supply.Fits.of B x t κ start ⦃ i x' => FitsOk t x' ∧ x'.val.length ≤ x.val.length + 1 ∧
      ∃ h : i.val < x'.val.length, IsFit ρ x'.val[i.val].2 ⟨t, κ, start.val⟩ ⦄ := by
  have := Calls.wide
  unfold supply.Fits.of supply.Fits.of_loop
  refine spec_bind (search x (fun y => y.1 = ρ ∧ y.2.frame.kind = κ ∧ y.2.frame.start = start) _
    (fun i => supply.Fits.holds x i ρ κ start) (fun i h => ?_) fun _ => ?_) ?_
  · simp only [supply.Fits.holds, vat x i h, bind_tc_ok, Frames.unc, Frames.kind_eq, Ring.eq_eq]
    split
    · split <;> simp_all
    · simp
  · simp only [supply.Fits.of_loop.body, L.ring, bind_tc_ok]
  rintro ⟨w, i⟩ ⟨e, h⟩
  cases (e : w = x)
  simp only [Std.uncurry_apply_pair, L.ring, bind_tc_ok]
  split
  · rename_i c
    have ok : Frame.Ok ⟨t, κ, start.val⟩ ρ := ⟨v, use, hs⟩
    refine spec_bind ((fitted_holds B ρ _ ok (fr _ _ _ ok)).1 start rfl) fun f hf => ?_
    step as ⟨u, hu⟩
    have e : i.val = x.val.length := by simpa [Roots.eq_val] using c
    refine ⟨fun y hy => ?_, by simp [hu], by simp [hu, e], by simpa [hu, e] using hf⟩
    rcases List.mem_append.1 (hu ▸ hy) with c | c
    · exact hx y c
    · rw [List.mem_singleton.1 c, hf.frame.head.1, hf.frame.head.2.1]; exact hf
  · rename_i c
    obtain ⟨h, a, b, c⟩ := h.resolve_left c
    have := hx _ (List.getElem_mem h)
    rw [a, b, c] at this
    exact (spec_ok _).2 ⟨hx, by omega, h, this⟩
theorem lanes_spec {x : Option (Planes Self (UScalar ty))} {g : Option Grid} (hx : MayHold ρ x g) (a len : Usize)
    (h : ∀ y ∈ g, a.val + len.val ≤ y.count) : supply.lanes B x a len ⦃ r => MayHold ρ r (g.map (·.part a.val len.val)) ⦄ := by
  rcases x with _ | x <;> rcases g with _ | g <;> try exact hx.elim
  · exact (spec_ok _).2 trivial
  · exact spec_bind (Planes.part_spec B x g hx a len (h g rfl)) fun p hp => (spec_ok _).2 hp
theorem hand_spec (v : Valid t) (fr : Framing t) (use : InUse t ρ κ) (gate : κ ≠ .Gate) (shift count : Usize) (hs : shift.val < 2 ^ 62)
    {fits : supply.Fits} (hf : FitsOk t fits) (hl : fits.val.length < 2 ^ 62) {x y : Option (Planes Self (UScalar ty))} {g h : Option Grid}
    (hx : MayHold ρ x g) (hy : MayHold ρ y h) (feeds : Frame.Feeds ⟨t, κ, 0⟩ ρ g h count.val) {out : Slice text.Text} {b : List Bits}
    (ho : AreWritten out.val b) (hb : b.length = t.n.val) (cap : ∀ l ∈ b, l.length < 2 ^ 59) :
    supply.hand B t fits (κ, count, shift) (x, y) out ⦃ r fits' out' => let z := hand t ρ κ count.val shift.val g h
      Holds ρ r z.2 ∧ AreWritten out'.val (b.zipIdx.map fun u => u.1 ++ z.1 u.2) ∧ FitsOk t fits' ∧ fits'.val.length ≤ fits.val.length + 17 ⦄ := by
  have := Supply.sizes v
  have hc := feeds.1
  have le := unknowns_le t ρ κ [] v use
  unfold supply.hand supply.hand_loop
  refine spec_bind (pieces_spec B v use gate count shift hc hs) fun all e => ?_
  have len := pieces_length t ρ κ count.val shift.val
  have sum := pieces_sum t ρ κ count.val shift.val
  have mem (k : ℕ) (hk : k < all.val.length) := pieces_mem (by omega) (e ▸ List.mem_map_of_mem (f := triple) (List.getElem_mem hk))
  rw [hand_eq]
  rw [← e] at len sum ⊢
  rw [List.length_map] at len
  simp only [vat all 0#usize len.1, bind_tc_ok, Frames.unc]
  refine spec_bind (fits_of B v fr use _ (mem 0 len.1).2 hf (by omega)) fun ⟨i, u⟩ ⟨a₀, b₀, c, h₀⟩ => ?_
  simp only [vat u i c, bind_tc_ok, Frames.unc]
  have rows := h₀.solve.rows.trans (extra_length (fr _ _ _ ⟨v, use, (mem 0 len.1).2⟩) gate)
  refine spec_bind (Planes.new_spec B _ count (by omega) hc) fun z hz => ?_
  rw [rows] at hz
  let I (k : ℕ) (s : supply.Fits × Slice text.Text × Planes Self (UScalar ty)) : Prop := FitsOk t s.1 ∧ s.1.val.length ≤ fits.val.length + 1 + k ∧
    Written s.2.1.val t.n.val (fun j => b.getD j [] ++ ((all.val.map triple).take k).flatMap fun p => (piece t ρ κ g h p).1 j) ∧
    Holds ρ s.2.2 (((all.val.map triple).take k).foldl (fun z p => z.addAt p.1 (piece t ρ κ g h p).2) (.zero (unknowns t ρ κ []).length count.val))
  refine spec_bind (Pₘ := I all.val.length) (index_loop _ I _ _ _ _ (by simp) ⟨a₀, b₀, by simpa [hb] using written_iff.1 ho, hz⟩ ?_ ?_) ?_
  · rintro k it it' ⟨f, o, s⟩ hk nx ⟨a₁, a₂, a₃, a₄⟩
    have hk : k.val < all.val.length := by simpa using hk
    have mem := mem _ hk
    simp only [supply.hand_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vat all k hk, I, core.option.Option.as_ref]
    simp only [List.take_succ_eq_append_getElem (show k.val < (all.val.map triple).length by simpa using hk), List.foldl_append, List.getElem_map,
      List.foldl_cons, List.foldl_nil, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    generalize all.val[k.val] = p at mem
    obtain ⟨p1, p2, p3⟩ := p
    dsimp only [triple] at a₂ mem
    have ok : Frame.Ok ⟨t, κ, p3.val⟩ ρ := ⟨v, use, mem.2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (fits_of B v fr use p3 mem.2 a₁ (by omega)) fun ⟨i, u⟩ ⟨b₁, b₂, c, hf⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (lanes_spec B hx p1 p2 fun y hy => (feeds.2.1 y hy).2 ▸ mem.1) fun x' hx' =>
      spec_bind (lanes_spec B hy p1 p2 fun y hy => (feeds.2.2 y hy).2 ▸ mem.1) fun y' hy' => ?_
    simp only [vat u i c, bind_tc_ok, Frames.unc]
    refine spec_bind (slices_spec B hf ok (fr _ _ _ ok) p2 hx' hy' ⟨by omega, ?_, ?_⟩ a₃ fun j hj => ?_) fun ⟨q, o'⟩ ⟨c₁, c₂⟩ => ?_
    · rcases g with _ | g <;> simp only [Option.map, Option.mem_def, Option.some.injEq, reduceCtorEq, false_implies, implies_true, forall_eq']
      exact ⟨(feeds.2.1 g rfl).1, rfl⟩
    · rcases h with _ | h <;> simp only [Option.map, Option.mem_def, Option.some.injEq, reduceCtorEq, false_implies, implies_true, forall_eq']
      exact ⟨(feeds.2.2 h rfl).1, rfl⟩
    · have := pieces_text (ρ := ρ) (κ := κ) v g h j ((all.val.map triple).take k.val)
      have := (((all.val.map triple).take_sublist k.val).map (·.2.1)).sum_le_sum fun _ _ => Nat.zero_le _
      have := cap _ (List.getElem_mem (show j < b.length from hb ▸ hj))
      rw [List.length_append, List.getD_eq_getElem _ _ (hb ▸ hj)]
      omega
    · obtain ⟨s₁, s₂⟩ := shifts_shape (fun p => (piece t ρ κ g h p).2) ((all.val.map triple).take k.val) (.zero (unknowns t ρ κ []).length count.val)
      obtain ⟨-, -, s₃, s₄⟩ := complete_shape ⟨t, κ, p3.val⟩ ρ (g.map (·.part p1.val p2.val)) (h.map (·.part p1.val p2.val)) p2.val
      exact spec_bind (Planes.add_at_spec B s _ a₄ q _ c₁ p1 (s₁.trans_le (s₃.trans (extra_length (fr _ _ _ ok) gate)).ge)
        (by rw [s₂]; exact s₄ ▸ mem.1)) fun s' hs' => (spec_ok _).2 ⟨(_, _, _), rfl, b₁, by dsimp only at b₂ ⊢; omega, c₂, hs'⟩
  · rintro it it' ⟨f, o, s⟩ nx h
    simp only [supply.hand_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro ⟨f, o, s⟩ ⟨a₁, a₂, a₃, a₄⟩
    rw [List.take_of_length_le (by simp)] at a₃ a₄
    have w : AreWritten o.val (b.zipIdx.map fun u => u.1 ++ (all.val.map triple).flatMap fun p => (piece t ρ κ g h p).1 u.2) := by
      rw [written_iff, List.length_map, List.length_zipIdx, hb]
      exact a₃.congr fun j hj => by simp [List.getD_eq_getElem?_getD, show j < b.length by omega]
    dsimp only at a₂
    cases κ <;> simp only [alloc.vec.Vec.clear, bind_tc_ok]
    · exact (spec_ok _).2 ⟨a₄, w, fun _ h => by simp at h, by simp⟩
    all_goals exact (spec_ok _).2 ⟨a₄, w, a₁, by omega⟩

end Refine.LargeEngine.Proof.Slices
