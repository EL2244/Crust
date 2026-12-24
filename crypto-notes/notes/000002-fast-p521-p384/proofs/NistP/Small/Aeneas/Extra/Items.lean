import NistP.Small.Aeneas.Extra.Call
/-! # A run of the contract, by its items -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump

theorem further_items {run : Mach} {i} (o : Performs C K.D K.X run K.free i) {bef aft cmb n0 n1 no sec pr ks}
    (e : K.D.run i = { K.D.make i bef aft cmb n0 n1 no sec with prog := pr, keeps := ks }) {prog m} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ)
    (hp : pr <+: nl prog.val) (hc : Constant K.D m K.free) (hb : ∀ x ∈ bef, In K m ι x) (tl : (K.D.run i).tables ≤ tb.length)
    (ht : ∀ k ∈ cmb, ∀ (pre rest : List W) pos, pre.length = pos → ∀ x ∈ K.D.tablesGiven pos (K.D.comb k), x.Holds K.X ι (pre ++ (wl tb.val).take (Seam.words K.D k) ++ rest))
    (h0 : n0 = 0 ∨ a.length = n0 ∧ ι 0 = values (bl a.val)) (h1 : n1 = 0 ∨ b.length = n1 ∧ ι 1 = values (bl b.val)) (ho : out.length = no) (hm : Meets C K.D.consts ι i) :
    run prog m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Same ks m y.2.1 ∧ (sec = false → Constant K.D y.2.1 K.free) ∧
      ∃ v, Out K (cool y.2.1) aft v ∧ Says C K.D.consts ι i (st y.1 :: shown (bl y.2.2.val) ++ v) ⦄ := by
  refine spec_mono (o prog m tb a b out ι ⟨by rw [e]; exact hp, hc, tl, by rw [e]; show n0 ≤ _; omega, by rw [e]; show n1 ≤ _; omega, by rw [e]; exact ho⟩ ?_ hm) ?_
  · rw [e] at tl ⊢
    simp only [make, argsOf, List.forall_mem_append, Run.in1At, Run.in0At, Run.tableAt] at tl ⊢
    refine ⟨⟨⟨List.forall_mem_flatMap.2 fun x hx => ?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨h, w⟩ := placed (wl m.val) bef [] _ rfl x hx
      have h := hb _ h
      rw [List.nil_append] at w
      obtain ⟨x, l⟩ := x
      cases x <;> simp only [List.forall_mem_singleton, Given.Holds, List.append_assoc, List.not_mem_nil, false_imp_iff, implies_true] <;> rw [w] <;> exact h
    · cases cmb with
      | none => simp
      | some k => rw [List.append_assoc]; exact ht k rfl _ _ _ (words_length ..)
    · exact bytes_given (by simp only [List.length_append, words_length, List.length_take, wl, List.length_map, Nat.min_eq_left tl]) h0
    · rw [← List.append_nil (_ ++ packed b.val n1)]; exact bytes_given (by simp only [List.length_append, words_length, List.length_take, wl, List.length_map, packed_length, Nat.min_eq_left tl]) h1
  · rintro y ⟨l, k, x, v, sh, sy⟩
    refine ⟨l, fun c hc => k c (by rwa [e]), fun h => x (by rw [e]; simp [make, h]), ?_⟩
    rw [e] at sh
    obtain ⟨_, v, rfl, h1, h2⟩ := Sh.split (by simpa only [make, resultsOf] using Shows.sh sh)
    rw [← words_same (cool_same (K := K) y.2.1 aft)] at h2
    refine ⟨v, out_of _ aft _ (by simp [packed_length]; omega) h2, ?_⟩
    obtain _ | ⟨⟨_, h0⟩, h1⟩ := h1
    obtain rfl : _ = [number _] := h0
    obtain rfl : y.2.2.val.length = no := l.trans ho
    rw [Sh.map h1 (g := fun j => [(y.2.2.val[j]!).val]) fun j hj _ d x => ?_] at sy
    · convert sy using 3
      · cases y.1 <;> rfl
      · exact List.ext_getElem (by simp [shown, bl]) fun j h _ => by simp only [shown, bl, List.length_map] at h; simp [shown, bl, h]
    · have lt := List.mem_range.1 hj
      rw [show d = _ from x, getElem!_pos y.2.2.val j lt, ← packed_byte _ lt]
      exact congrArg (fun w : W => [w.toNat / _ % _]) (getD_mid [_] (packed _ _) _ (by rw [packed_length, cellsOf]; omega))

/-- As call_items, for program j of a plan. -/
theorem plan_items (g : K.Good) (f : Fine K) {p words} (h : Planned K p words) {i} (o : Performs C K.D K.X (system.Field.run K.f) K.free i) {j : Usize} (hj : j.val < 34)
    (ne : K.D.extras.getD j.val [] ≠ []) {bef aft cmb n0 n1 no sec} {kp : List Item}
    (e : K.D.run i = { K.D.make i bef aft cmb n0 n1 no sec with prog := K.D.extras.getD j.val [], keeps := kp.flatMap K.D.cells }) (z : cmb = none → i ∉ [0, 2, 15])
    {m} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free) (hb : ∀ x ∈ bef, In K m ι x)
    (ht : ∀ k ∈ cmb, k ∈ [1, 2, 3] ∧ ∃ Z P t, Begun Z (K.D.comb k).shape P t ∧ Tabled C K.D K.X K.split k tb.val t ∧ Describes ((K.D.comb k).at'.length - 1) ι t)
    (h0 : n0 = 0 ∨ a.length = n0 ∧ ι 0 = values (bl a.val)) (h1 : n1 = 0 ∨ b.length = n1 ∧ ι 1 = values (bl b.val)) (ho : out.length = no) (hm : Meets C K.D.consts ι i) :
    curve.public.Plan.run p words j m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Same (kp.flatMap K.D.cells) m y.2.1 ∧ (sec = false → Constant K.D y.2.1 K.free) ∧
      ∃ v, Out K y.2.1 aft v ∧ Says C K.D.consts ι i (st y.1 :: shown (bl y.2.2.val) ++ v) ⦄ := by
  obtain ⟨prog, hp, q⟩ := plan_eq h hj ne
  refine q _ _ _ _ _ (spec_mono (further_items o e ι hp hc hb ?_ (fun k hk pre rest _ l => ?_) h0 h1 ho hm)
    fun y ⟨l, k, x, s⟩ => ⟨l, fun c hc => (cool_same _ _ c hc).trans (k c hc), fun h => (x h).cool f.free.2, s⟩)
  · rw [e]; cases cmb with
    | none => simp only [make, Option.map_none, Option.getD_none, if_neg (z rfl)]; exact Nat.zero_le _
    | some k => obtain ⟨-, _, _, _, -, h, -⟩ := ht k rfl; exact h.1
  · obtain ⟨hk, _, _, _, s, h, d⟩ := ht k hk; exact tables_given g f hk s h d _ _ l

end NistP.Small.Aeneas
