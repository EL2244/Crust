import Refine.FrazilLarge.Proof.Joined.Plans.Gates
import Refine.FrazilLarge.Proof.Profile.Seats
/-! # The parts of programs, from each program on -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
open Refine.Frazil.Joined (Lively digitsOf)
open Refine.Frazil.Joined.Depth (left_of right_of)
open Refine.Frazil.Tables (Form Fit)
open frazil.tables (Table Value Constants)
variable {c d : Program} {j u sets : ℕ} {ρ : Ring} {s : Shape} {k : Constants}

theorem Fine.lanes {P f n} {equal : Prop} (h : Fine P f ρ n False) (e : ¬ equal := by simp) : Fine P f ρ n equal := by rwa [eq_false e]
theorem ite_bind {α β : Type} {b : Prop} [Decidable b] (x y : Script.Calls α) (f : α → Script.Calls β) :
    (if b then x >>= f else y >>= f) = (if b then x else y) >>= f := by split <;> rfl
/-- The shapes of the written tables. -/
theorem tabled (hk : frazil.tables.constants .Three = ok k) :
    (∀ x ∈ (k.cells.val.zip k.rows.val).zipIdx, x.2 < 2 ∧ Fit x.1.1 (4 + x.2) ∧ x.1.1.bits.val ≤ 58) ∧
    (k.cells.val.zip k.rows.val).zipIdx.map (·.2) = [0, 1] ∧
    List.Forall₂ (fun T w => Fit T w ∧ Lively T w (digitsOf w)) k.digits.val [4, 5, 5] ∧ Fit k.top 7 ∧ k.top.bits.val = 44 := by
  have a := Frazil.Tables.Proof.laws_holds .Three
  have b := Frazil.Joined.digits_lively .Three
  rw [hk, spec_ok] at a b
  obtain ⟨-, ⟨x, y, e, fx, bx, fy, by'⟩, dg, top, -⟩ := a.1
  obtain ⟨r1, r2, q⟩ := List.length_eq_two.1 (show k.rows.val.length = 2 by simp)
  have bx : x.bits.val = 47 := bx
  refine ⟨by simp [e, q, fx, fy, bx, by'], by simp [e, q], ?_, top⟩
  generalize k.digits.val = l at dg b
  rcases dg with _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩
  exact .cons ⟨d1.1, b (_, 4) (.head _)⟩ (.cons ⟨d2.1, b (_, 5) (.tail _ (.head _))⟩ (.cons ⟨d3.1, b (_, 5) (.tail _ (.tail _ (.head _)))⟩ .nil))

variable [W : Fact Words64] (h : St c j)
include h
theorem nonce (hk : frazil.tables.constants .Three = ok k) {fold : ℕ} (short : Bool) (s0 : 0 < sets) (hs : sets ≤ 36)
    (hf : fold = 1 ∨ fold = 2 ∨ fold = 4 ∨ fold = 8 ∨ fold = 16) (hj : j + 4300 < 262144) :
    Does (Script.nonce k sets fold short) c (j + 4300) fun d w => Lane .Small (sets * 2816 / fold) d w := by
  obtain ⟨t1, t2, -⟩ := tabled hk
  have len : (k.cells.val.zip k.rows.val).zipIdx.length = 2 := by simpa using congrArg List.length t2
  have size (a : ℕ) : 0 < places a / fold ∧ places a / fold ≤ 1536 ∧ places a * sets / fold = sets * (places a / fold) := by
    unfold places; rcases hf with rfl | rfl | rfl | rfl | rfl <;> split <;> omega
  unfold Script.nonce
  refine next (each _ (fun d (x : (Table × _) × ℕ) (y : Wire × ℕ) => y.2 = places x.2 / fold ∧ Lane .Small (sets * y.2) d y.1) 2100 _ h (by omega) (fun g p => ⟨p.1, g.has p.2⟩) ?_)
    fun d r s' _ p => ?_
  · rintro ⟨⟨T, R⟩, a⟩ hx d m - s' hm
    obtain ⟨ha, fit, hb⟩ := t1 _ hx
    obtain ⟨z1, z2, z3⟩ := size a
    dsimp only at ha fit hb ⊢
    rw [width_eq fit, z3]
    have k0 : 0 < sets * (places a / fold) := Nat.mul_pos s0 z1
    have kl : sets * (places a / fold) ≤ 65000 := (Nat.mul_le_mul hs z2).trans (by norm_num)
    generalize hn : sets * (places a / fold) = n at *
    refine next (bits k0 kl s' (by omega) (by omega) (by omega)) fun d1 fair s1 _ p1 => ?_
    have forms : Does (if short then Script.digitForms T fair else Frazil.Tables.rows Script.gates (nats R.val) (fair.take (4 + a - 1))
        (fair.drop (4 + a - 1))) d1 (m + 240 + 1700) fun e y => y.length = 4 + a ∧ ∀ t ∈ y, Short n e t := by
      split
      · exact weak (digitForms k0 kl s1 fit p1.1 p1.2 (by omega)) le_rfl fun _ _ _ q => ⟨q.1, q.2.1⟩
      · exact weak (rows k0 kl s1 (fun w hw => p1.2 w (List.mem_of_mem_take hw)) (fun w hw => p1.2 w (List.mem_of_mem_drop hw))
          (by simp; omega) (by simp; omega) (by omega)) (by omega) fun _ _ _ q => ⟨by rw [q.1]; simp; omega, q.2⟩
    rw [ite_bind]
    refine next forms fun d2 y s2 _ p2 => ?_
    refine next (lift s2 (u := 9) (by omega) (.inl rfl) (by simp [bitsOf]; omega) (by simp) k0 (by simp [noForm]; omega)) fun d3 sign s3 g3 p3 => ?_
    refine next (weighed kl s3 _ (by simp) ⟨p3.2.1, p3.2.2.1⟩ (by
      rw [p3.2.2.2]; obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      all_goals simp [bitsOf]) (by omega)) fun d4 first s4 g4 p4 => ?_
    refine next (raised k0 kl s4 (.inl rfl) (by simp [bitsOf]; omega) (fun t ht => ⟨(g3.trans g4).short (p2.2 t ht), .inr rfl⟩)
      (by simpa using g4.has p3.1) (by omega)) fun d5 rest s5 g5 p5 => ?_
    exact map (keep s5 (u := 10) (by omega) (.inl (by simp)) (List.forall_mem_cons.2 ⟨(g5.pair p4).able, fun a ha => (p5.2 a ha).able⟩) (by simp) k0
      (by rw [List.length_cons, p5.1, p2.1]; nlinarith)) (by omega) fun _ _ _ q => ⟨rfl, hn ▸ q.1⟩
  · have e : r.map (·.2) = [places 0 / fold, places 1 / fold] := by
      rw [show [places 0 / fold, places 1 / fold] = [0, 1].map (places · / fold) from rfl, ← t2, List.map_map]
      generalize (k.cells.val.zip k.rows.val).zipIdx = l at p
      clear * - p
      induction p with
      | nil => rfl
      | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a.1]; rfl
    have l : r.length = 2 := p.length_eq ▸ len
    refine weak (bySet s' (u := 2) (by rw [l]; omega) (List.ne_nil_of_length_pos (by omega)) s0 (right_of p fun x y q => ⟨_, q.2, ?_⟩) ?_ ?_)
      (by rw [l]; omega) fun _ _ _ q => q
    · have := size x.2; omega
    · rw [e]; simp only [places]; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · have := Nat.div_le_self (sets * 2816) fold
      rw [l]; omega
theorem filled {x : Wire} {fold n : ℕ} (hx : Lane .Small n c x) (hf : fold = 1 ∨ (fold = 2 ∨ fold = 4 ∨ fold = 8 ∨ fold = 16) ∧ n = 2816 / fold)
    (hj : j + 4 < 262144) : Does (Script.filled x fold) c (j + 4) (Lane .Small (if fold = 1 then n else 2816)) := by
  unfold Script.filled
  split
  · exact ret h (by omega) hx
  obtain ⟨hf', rfl⟩ := hf.resolve_left ‹_›
  have := Nat.div_le_self 2816 fold
  refine next (part h (u := 1) (by omega) hx one_pos (h.count hx).1 (by omega)) fun d1 y s1 g1 p1 => ?_
  refine next (sum s1 (u := 1) (by omega) 0 (by simp) (by simpa using p1) (.inl rfl) (by simp) (by simp)) fun d2 zero s2 g2 p2 => ?_
  refine next (join s2 (u := 1) (by omega) (by simp) (.cons ((g1.trans g2).has hx) (.cons p2 .nil)) rfl (by simp; omega)) fun d3 z s3 _ p3 => ?_
  refine pick s3 (u := 1) (by omega) p3 (.inl rfl) (fun a ha => ?_) (by simp) (by omega) (by omega)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  have := List.mem_range.1 hi
  rcases hf' with rfl | rfl | rfl | rfl <;> simp <;> split <;> omega
theorem turns {p} (hp : Seated p) {picks key : Wire} {n : ℕ} (h1 : Lane .Q (turnsOf p) c picks) (h2 : Has c.plan key .Q n .Equal) (hn : 1280 ≤ n)
    (hj : j + 33 < 262144) : Does (Script.turns p picks key) c (j + 33) fun d w => Lane .Q 1280 d w ∧ d.plan.steps.val ≠ [] := by
  have t := hp.turns_le
  unfold Script.turns
  refine next (every _ (fun d (a : Wire × Wire) => Lane .Q 1280 d a.1 ∧ Has d.plan a.2 .Q 1280 .Equal) 2 _ h (by simp; omega)
    (fun g p => ⟨g.has p.1, g.has p.2⟩) fun i hi d m g s' hm => ?_) fun d r s' _ q => ?_
  · have hi := List.mem_range.1 hi
    refine next (pick s' (u := 1) (by omega) (g.has h1) (.inl rfl) (fun a ha => List.eq_of_mem_replicate ha ▸ hi) (List.length_replicate ..) (by omega)
      (by omega)) fun d1 x s1 g1 p1 => ?_
    refine next (pick s1 (u := 1) (k := 1280) (by omega) ((g.trans g1).has h2) (.inr rfl) (fun a ha => ?_) (by simp) (by omega) (by omega))
      fun d2 y s2 g2 p2 => ret s2 le_rfl ⟨g2.has p1, p2⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    have : turnsOf p * (a % bundles p) + i < 1280 := by rcases hp.bundles_cases with e | e | e | e | e <;> rw [e.1] at hi ⊢ <;> rw [e.2] <;> omega
    dsimp only
    generalize turnsOf p * (a % bundles p) + i = z, a / bundles p = τ at *
    split <;> omega
  · have l : r.length = turnsOf p := by simpa using q.1
    rw [List.length_range] at s'
    exact weak (keep s' (u := 1) (by omega) (.inl (List.ne_nil_of_length_pos (by omega))) (fun a ha => ⟨able_lanes (q.2 a ha).1, able_equal (q.2 a ha).2⟩)
      (by simp) (by omega) (by omega)) (by omega) fun _ _ _ q => q
theorem number (hk : frazil.tables.constants .Three = ok k) (s0 : 0 < sets) (hs : sets ≤ 65000) (hj : j + 7500 < 262144) :
    Does (Script.number k sets) c (j + 7500) fun d x => Fine d.plan x.1 .Wide sets False ∧ x.1.star = none ∧ x.1.products.val.length = 99 ∧
      x.2.length = 7 ∧ ∀ w ∈ x.2, Lane .Bit sets d w := by
  have key {l : List Table} {ws : List ℕ} (a : List.Forall₂ (fun T w => Fit T w ∧ Lively T w (digitsOf w)) l ws) :
      ∀ (d : Program) (m : ℕ) (x : List (Wire × Wire) × ℕ), St d m → m + l.length * 2200 < 262144 → (∀ a ∈ x.1, Pair .Wide sets d a) → x.2 + ws.sum ≤ 64 →
      Does (l.foldlM (init := x) fun x T => do
        let forms ← Script.digitForms T (← Script.bits (Script.width T + T.bits.val) sets)
        (fun y => (x.1 ++ y, x.2 + Script.width T)) <$> Script.raised .Wide x.2 sets forms none) d (m + l.length * 2200)
        fun e r => (∀ a ∈ r.1, Pair .Wide sets e a) ∧ r.1.length = x.1.length + ws.sum := by
    induction a with
    | nil => exact fun d m x s _ p _ => ret s (by omega) ⟨p, rfl⟩
    | @cons T w l ws a _ ih =>
      intro d m x s hm p hw
      obtain ⟨-, w1, w7⟩ := a.1.cells
      have := a.1.bits
      rw [List.length_cons] at hm ⊢
      rw [List.sum_cons] at hw ⊢
      rw [List.foldlM_cons, width_eq a.1]
      refine next (j := m + 2200) (R := fun e r => (∀ a ∈ r.1, Pair .Wide sets e a) ∧ r.1.length = x.1.length + w ∧ r.2 = x.2 + w) ?_
        fun e r s' _ q => weak (ih e _ r s' (by omega) q.1 (by omega)) (by omega) fun _ _ _ z => ⟨z.1, by omega⟩
      refine next (bits s0 hs s (by omega) (by omega) (by omega)) fun d1 fair s1 g1 p1 => ?_
      refine next (digitForms s0 hs s1 a.1 p1.1 p1.2 (by omega)) fun d2 y s2 g2 p2 => ?_
      exact map (raised s0 hs s2 (.inr rfl) (by simp [bitsOf]; omega) (fun t ht => ⟨p2.2.1 t ht, .inl (p2.2.2 a.2 t ht)⟩) (by simp) (by omega)) (by omega)
        fun _ _ g3 q => ⟨List.forall_mem_append.2 ⟨fun z hz => ((g1.trans g2).trans g3).pair (p z hz), q.2⟩, by simp [q.1, p2.1], rfl⟩
  obtain ⟨-, -, t3, -⟩ := tabled hk
  have l3 : k.digits.val.length = 3 := t3.length_eq
  unfold Script.number
  refine next (every _ (fun d (x : Wire × Wire × Wire) => Lane .Bit sets d x.1 ∧ Pair .Wide sets d x.2) 10 _ h (by simp; omega) (fun g p => ⟨g.has p.1, g.pair p.2⟩)
    fun i hi d m _ s hm => drawnBit s0 hs s (List.mem_range.1 hi) hm) fun d1 circle s1 _ p1 => ?_
  refine next (every _ (fun d (x : Wire × Wire × Wire) => Lane .Bit sets d x.1 ∧ Pair .Wide sets d x.2) 10 _ s1 (by simp; omega) (fun g p => ⟨g.has p.1, g.pair p.2⟩)
    fun i hi d m _ s hm => drawnBit s0 hs s (by have := List.mem_range'_1.1 hi; omega) hm) fun d2 low s2 g2 p2 => ?_
  simp only [List.length_range, List.length_range'] at s2 p1 p2
  refine next (key t3 d2 _ _ s2 (by omega) (by simp) (by simp)) fun d3 high s3 g3 p3 => ?_
  have len : (low.map (·.2) ++ high.1).length = 35 := by simp [p2.1, p3.2]
  refine next (every _ (Pair .Wide sets) 1 _ s3 (by omega) Go.pair fun x hx d m g s hm => ?_) fun d4 less s4 g4 p4 => ret s4 (by omega) ?_
  · have a : Pair .Wide sets d x := g.pair ((List.mem_append.1 hx).elim (fun hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact g3.pair (p2.2 y hy).2) (p3.1 x))
    exact map (sum s hm (l := [(x.2, _)]) 0 (by simp) (by simpa using a.2) (.inl rfl) (by simp) (by simp; omega)) le_rfl fun _ _ g q => ⟨g.has a.1, q⟩
  · have g := (g2.trans g3).trans g4
    have l : (circle.map (·.2) ++ less).length = 99 := by simp [p1.1, p4.1, p2.1, p3.2]
    refine ⟨fine_products (List.ne_nil_of_length_pos (by omega)) (by omega) (List.forall_mem_append.2 ⟨fun a ha => ?_, fun a ha => (p4.2 a ha).able⟩),
      rfl, by rw [Script.products, vec_val (by omega), l], by simp [p1.1], fun w hw => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact (g.pair (p1.2 y hy).2).able
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw; exact g.has (p1.2 y (List.mem_of_mem_drop hy)).1
theorem verdicts (hk : frazil.tables.constants .Three = ok k) {cell : List Wire} (s0 : 0 < sets) (hs : sets ≤ 144) (hc : cell.length = 7)
    (hx : ∀ w ∈ cell, Lane .Bit sets c w) (hj : j + 41000 < 262144) : Does (Script.verdicts k cell sets) c (j + 41000) fun d f =>
      ∃ x y, f = Script.star x y 128 1 ∧ Lane .Bit (128 * sets) d x ∧ Lane .Bit (128 * sets) d y := by
  obtain ⟨-, -, -, fit, tb⟩ := tabled hk
  have c0 : Lane .Bit sets c cell[0]! := by rw [getElem!_pos cell 0 (by omega)]; exact hx _ (List.getElem_mem _)
  unfold Script.verdicts
  refine next (bits s0 (by omega) h (by omega) (by omega) (by omega)) fun d1 x s1 g1 p1 => ?_
  refine next (halves s0 (by omega) s1 (fun w hw => g1.has (hx w hw)) (fun w hw => p1.2 w (List.mem_of_mem_take hw))
    (fun w hw => p1.2 w (List.mem_of_mem_drop hw)) fit hc (by simp; omega) (by simp; omega) (by omega)) fun d2 ⟨hot, above⟩ s2 g2 p2 => ?_
  dsimp only at p2 ⊢
  refine next (sum s2 (u := 1) (by omega) 0 (by simp) (by simpa using (g1.trans g2).has c0) (.inl rfl) (by simp) (by simp; omega)) fun d3 zero s3 g3 p3 => ?_
  refine next (sum s3 (u := 1) (by omega) 1 (by simp) (by simpa using ((g1.trans g2).trans g3).has c0) (.inl rfl) (by simp) (by simp; omega))
    fun d4 one s4 g4 p4 => ?_
  have set {d m} {l : List (Value Wire)} (s : St d m) (g : Go d4 d) (hm : m + 18433 < 262144) (len : l.length = 128) (hl : ∀ v ∈ l, Val sets d2 v) :
      Does (Script.bySet (l.map fun | .Fixed b => (if b then one else zero, 1) | .Bits w => (w, 1)) sets) d (m + 18433) (Lane .Bit (128 * sets)) := by
    refine weak (bySet s (u := 1) (by simp [len]; omega) (by simpa using List.ne_nil_of_length_pos (by omega)) s0 (fun a ha => ⟨sets, ?_⟩) ?_
      (by simp [len]; omega)) (by simp [len]; omega) fun _ _ _ q => q
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
      cases v with
      | Fixed b => exact ⟨by cases b; exacts [(g4.trans g).has p3, g.has p4], by simp⟩
      | Bits w => exact ⟨((g3.trans g4).trans g).has (hl _ hv w rfl), by simp⟩
    · rw [List.map_map, List.map_congr_left (g := fun _ => 1) fun v _ => by cases v <;> rfl]
      simp [len, mul_comm]
  refine next (set s4 (.refl _) (by omega) p2.1 p2.2.1) fun d5 left s5 g5 p5 => ?_
  have := set (l := (List.range 128).map fun i => if i ≤ 4 then .Fixed true else above.getD (127 - i) (.Fixed false)) s5 g5 (by omega) (by simp) fun v hv => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    split
    · nofun
    · rw [List.getD_eq_getElem?_getD]
      cases e : above[127 - i]? with
      | none => nofun
      | some v => exact p2.2.2 v (List.mem_of_getElem? e)
  rw [List.map_map] at this
  exact map this (by omega) fun _ _ g q => ⟨_, _, rfl, g.has p5, q⟩

end Refine.FrazilLarge.Plans
