import Refine.GlazeSamples.Proof.Setup.Request
import Refine.GlazeSamples.Proof.Share.Shape
import Refine.GlazeLasting.Proof.Setup.Desk
/-! # The small calls of the coordinator of a set-up -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup.Board
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open _root_.Refine.MoulinUnaided _root_.Refine.MoulinUnaided.Wire
open GlazeLasting (ZQ AreZ Arith.Laws need packZ unpackZ isZ_zero unpackZ_length packZ_length)
open GlazeLasting.Setup (Ask Desk addAt partner big32 size_spec offset_le dealtBy_length dealtBy_lt partner_lt places_eq others_length parties_fine need_pos need_neg
  from_engine' pair_set pair_get each each_succ each_keeps residues addAt_nil addAt_length word_at holding_of_get mem_ite pair_replicate wide_of)
open Shape.Own (handed_spec sums_spec near_spec dealt_by_spec places_spec common_spec linked_le fields_spec four_wide)
open glaze_lasting (error.Abort zq.Zq)

theorem deal_val : setup.shape.DEAL.val = 11 := by simp [setup.shape.DEAL]
theorem handed_le {a : Ask} (h : a.Fits) (j) : a.handed j ≤ 32 * 1296 := (offset_le j a.N).trans (Nat.mul_le_mul_right _ h.2.2.2)
theorem part_le {d : Desk} (h : d.ask.Fits) (i j) : d.part i j ≤ 2 ^ 22 := by
  have := dealtBy_length (a := d.ask) i; have := handed_le h j
  unfold Desk.part Ask.summed Ask.sums; split_ifs <;> omega
theorem span_le {r x y b i p} (h : Shape.span r x y b i = some p) : i ≤ p.2 ∧ p.2 < i + 2 ^ 20 := by
  have := linked_le r x y
  have two : number ((b.drop i).take 2) < 2 ^ 16 := (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..) |>.trans (by norm_num))
  unfold Shape.span at h
  dsimp only at h
  split_ifs at h <;> cases h <;> dsimp only <;> omega

/-! ## Where the parts of a message lie -/
theorem cuts_succ (d : Desk) (i c y k) : cuts d i c y (k + 1) = (cuts d i c y k).bind fun z =>
    (if k < d.ask.N - 1 then some (z.2 + d.part i (partner i k)) else (Shape.span d.round i (partner i (k - (d.ask.N - 1))) y z.2).map (·.2)).map (z.1 ++ [z.2], ·) := by
  simp only [cuts, List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]; rfl
theorem cuts_none {d : Desk} {i c y k} (h : cuts d i c y k = none) : ∀ m, cuts d i c y (k + m) = none
  | 0 => h
  | m + 1 => by rw [← Nat.add_assoc, cuts_succ, cuts_none h m]; rfl
/-- The places rise: by the length of a part, or on a link by less than 2^20. -/
def Rising (d : Desk) (i c k : ℕ) (t : List ℕ) : Prop := t.length = k + 1 ∧ t[0]! = c ∧ t[k]! ≤ c + k * 2 ^ 22 ∧
  ∀ m < k, t[m]! ≤ t[m + 1]! ∧ if m < d.ask.N - 1 then t[m + 1]! = t[m]! + d.part i (partner i m) else t[m + 1]! < t[m]! + 2 ^ 20
theorem cuts_rising {d : Desk} (fit : d.ask.Fits) {i c y} : ∀ k s x, cuts d i c y k = some (s, x) → Rising d i c k (s ++ [x])
  | 0, s, x, h => by cases h; exact ⟨rfl, rfl, by simp, nofun⟩
  | k + 1, s, x, h => by
    rw [cuts_succ] at h
    obtain ⟨⟨s₀, x₀⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, z, top, r⟩ := cuts_rising fit k s₀ x₀ e
    obtain ⟨x', e', h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have old m (hm : m ≤ k) : (s₀ ++ [x₀] ++ [x])[m]! = (s₀ ++ [x₀])[m]! := by
      rw [getElem!_pos _ m (by simp at l ⊢; omega), getElem!_pos _ m (by omega), List.getElem_append_left]
    have ls : s₀.length = k := by simpa using l
    have now : (s₀ ++ [x₀])[k]! = x₀ := by simp [← ls]
    have new : (s₀ ++ [x₀] ++ [x])[k + 1]! = x := by rw [← l]; simp
    have step : x₀ ≤ x ∧ x ≤ x₀ + 2 ^ 22 ∧ if k < d.ask.N - 1 then x = x₀ + d.part i (partner i k) else x < x₀ + 2 ^ 20 := by
      dsimp only at e'
      split at e'
      · next c => cases e'; have := part_le fit i (partner i k); rw [if_pos c]; omega
      · next c => obtain ⟨p, e1, rfl⟩ := Option.map_eq_some_iff.1 e'; have := span_le e1; rw [if_neg c]; omega
    refine ⟨by simp [ls], by rw [old 0 (by omega), z], by rw [new]; rw [now] at top; omega, fun m hm => ?_⟩
    by_cases c : m = k
    · subst c; rw [new, old m le_rfl, now]; exact ⟨step.1, step.2.2⟩
    · rw [old m (by omega), old (m + 1) (by omega)]; exact r m (by omega)
theorem Rising.le {d i c k t} (h : Rising d i c k t) {m} (hm : m ≤ k) : c ≤ t[m]! ∧ t[m]! ≤ t[k]! := by
  have up : ∀ n m, m + n ≤ k → t[m]! ≤ t[m + n]! := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun m hm => (ih m (by omega)).trans (h.2.2.2 (m + n) (by omega)).1
  exact ⟨by simpa [h.2.1] using up m 0 (by omega), by simpa [show m + (k - m) = k by omega] using up (k - m) m (by omega)⟩

variable [X : Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {L} {c : setup.coordinator.Coordinator E} {d : Desk} (w : Wide)
include w in
theorem add_values_spec {v} (s : Slice U64) (y : Slice U8) (hs : Holding s.val v) (hy : y.val.length = (44 * v.length + 7) / 8) (few : v.length ≤ 2 ^ 24) :
    setup.coordinator.add_values s y ⦃ r => Holding r.val (List.zipWith (· + ·) v (readMod P (bytes y.val))) ⦄ := by
  unfold Wide at w
  unfold setup.coordinator.add_values setup.coordinator.add_values_loop
  refine spec_bind (read_into_p y (v := []) rfl (by omega) (by simp)) fun u hu => ?_
  rw [List.nil_append] at hu
  generalize hx : readMod P (bytes y.val) = x at *
  have lx : v.length ≤ x.length := by rw [← hx, readMod, show bitsOf P = 44 from clog_p]; simp [unpack]; omega
  have ls := hs.size_eq; have lu := hu.size_eq
  refine index_loop _ (fun i (z : Slice U64) => z.val.length = v.length ∧ ∀ j (hj : j < z.val.length), Word z.val[j] (if j < i then v[j]! + x[j]! else v[j]!))
    _ _ _ _ (by simp) ⟨ls, fun j hj => by simpa using word_at hs hj⟩ ?_ ?_
  · intro i it it' z hi e ⟨lz, hz⟩
    have hi : i.val < v.length := by simpa [ls] using hi
    simp only [setup.coordinator.add_values_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    refine spec_bind (fp_add (hf ▸ hz i (by omega)) (hg ▸ word_at hu (by omega))) fun t ht => ?_
    step as ⟨z', hz'⟩
    refine ⟨z', rfl, by simp [hz', lz], fun j hj => ?_⟩
    have hj' : j < z.val.length := by simpa [hz'] using hj
    by_cases e : j = i.val
    · subst e; simpa [hz'] using ht
    · have := hz j hj'
      simp only [hz', Slice.set_val_eq, List.getElem_set_ne (Ne.symm e), show j < i.val + 1 ↔ j < i.val by omega]; exact this
  · intro it it' z e ⟨lz, hz⟩
    simp only [setup.coordinator.add_values_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨z, rfl, holding_of_get (by simp; omega) fun j hj => ?_⟩
    have := hz j hj
    rw [if_pos (by simp; omega), getElem!_pos v j (by omega), getElem!_pos x j (by omega)] at this
    rwa [getElem!_pos _ j (by simp; omega), List.getElem_zipWith]
variable (hs : ShapeIs c.shape d.ask) (hr : c.round.val = d.round) {i n : Usize} (hn : d.round = 11 → n.val = (d.ask.dealtBy i.val).length)
include hs hr hn in
theorem part_spec (h : Usize) (hh : h.val < 2 ^ 16) : c.part I i h n ⦃ r => r.val = d.part i.val h.val ⦄ := by
  unfold setup.coordinator.Coordinator.part Desk.part
  have := deal_val; have := dealtBy_length (a := d.ask) i
  split
  · rw [if_pos (by scalar_tac)]
    have := hn (by scalar_tac)
    refine spec_bind (near_spec hs i h hh) fun b hb => ?_
    cases b
    · rw [if_neg (by simp), if_neg (by simpa using hb), ← this]; exact size_spec n (by omega)
    · rw [if_pos rfl, if_pos (hb.1 rfl)]; simp
  · rw [if_neg (by scalar_tac), ← hr]; exact summed_spec hs _ _
include w hs hr hn in
theorem starts_spec (y : Slice U8) (cut : Usize) (hc : cut.val ≤ 2 ^ 62) : c.starts I i y cut n ⦃ r =>
    match cuts d i.val cut.val (bytes y.val) (2 * (d.ask.N - 1)) with
    | some z => ∃ v, r = .Ok v ∧ nats v.val = z.1 ++ [z.2]
    | none => r = .Err .Form ⦄ := by
  unfold Wide at w
  have ⟨_, _, hN, fits⟩ := hs
  have ⟨_, _, h4, h32⟩ := fits
  unfold setup.coordinator.Coordinator.starts setup.coordinator.Coordinator.starts_loop
  step as ⟨i0, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  rw [show 2 * (d.ask.N - 1) = i2.val by omega]
  refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec Usize × Usize) => cuts d i.val cut.val (bytes y.val) k = some (nats x.1.val, x.2.val)) _ _ _ _ rfl ?_ ?_
  · rintro k it it' ⟨v, t⟩ - hk e hv
    dsimp only at hv
    obtain ⟨lv, -, top, -⟩ := cuts_rising fits _ _ _ hv
    have lv : v.val.length = k.val := by simpa [nats] using lv
    have top : t.val ≤ cut.val + k.val * 2 ^ 22 := by simpa [← lv, nats] using top
    simp only [setup.coordinator.Coordinator.starts_loop.body, e, bind_tc_ok]
    step as ⟨j2, e2⟩; step as ⟨j3, e3⟩
    have : j3.val < d.ask.N - 1 := by rw [e3, e2, hN]; exact Nat.mod_lt _ (by omega)
    refine spec_bind (partner_spec i j3 (by omega)) fun h eh => ?_
    step as ⟨v', ev⟩; step as ⟨j4, e4⟩
    have := partner_lt (i := i.val) this
    have nv : nats v'.val = nats v.val ++ [t.val] := by simp [ev, nats]
    split
    · have lt : k.val < d.ask.N - 1 := by scalar_tac
      have eq : h.val = partner i.val k.val := by rw [eh, e3, Nat.mod_eq_of_lt (by omega)]
      refine spec_bind (part_spec (c := c) hs hr hn h (by omega)) fun z hz => ?_
      have := part_le fits i.val h.val
      step as ⟨t', ht'⟩
      exact .inl ⟨(v', t'), rfl, by rw [cuts_succ, hv, Option.bind_some, if_pos lt, nv, ht', hz, eq]; rfl⟩
    · have ge : ¬ k.val < d.ask.N - 1 := by scalar_tac
      have eq : h.val = partner i.val (k.val - (d.ask.N - 1)) := by rw [eh, e3, e2, hN, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      refine spec_bind (span_wide (s := c.shape) hs c.round i h y t (by omega)) fun o ho => ?_
      rw [hr, eq] at ho
      cases o with
      | none =>
        simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err, spec_ok]
        refine .inr ⟨_, rfl, ?_⟩
        rw [show i2.val = k.val + 1 + (i2.val - (k.val + 1)) by omega, cuts_none (by rw [cuts_succ, hv, Option.bind_some, if_neg ge, ← ho]; rfl)]
      | some p =>
        simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok]
        exact (spec_ok _).2 (.inl ⟨(v', p.2), rfl, by rw [cuts_succ, hv, Option.bind_some, if_neg ge, ← ho, nv]; rfl⟩)
  · rintro it it' ⟨v, t⟩ e hv
    dsimp only at hv
    rw [max_eq_right (by simp)] at hv
    have lv : v.val.length = i2.val := by simpa [nats] using (cuts_rising fits _ _ _ hv).1
    simp only [setup.coordinator.Coordinator.starts_loop.body, e, bind_tc_ok]
    step as ⟨v', ev⟩
    exact ⟨_, rfl, by rw [hv]; exact ⟨v', rfl, by simp [ev, nats]⟩⟩
end Refine.GlazeSamples.Setup.Board
