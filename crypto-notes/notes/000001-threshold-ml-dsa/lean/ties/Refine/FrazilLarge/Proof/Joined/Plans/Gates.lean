import Refine.FrazilLarge.Proof.Joined.Plans.Places
import Refine.Frazil.Proof.Joined.Lively
/-! # Bits, tables and lifted forms -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
open Refine.Frazil.Joined (FormRel FormUpto ValueRel ValueUpto Upto Lively digitsOf depth)
open Refine.Frazil.Joined.Depth (Law left_of right_of)
open Refine.Frazil.Tables (Form Fit)
open frazil.tables (Table Value)
variable {c d : Program} {j u k : ℕ} {ρ : Ring} {s : Shape} {w : Wire}

/-- k lanes over ρ, for one wire and for a pair. -/
abbrev Lane (ρ : Ring) (k : ℕ) (c : Program) (w : Wire) : Prop := Has c.plan w ρ k .Lanes
abbrev Pair (ρ : Ring) (k : ℕ) (c : Program) (a : Wire × Wire) : Prop := Lane ρ k c a.1 ∧ Lane ρ k c a.2
abbrev Bits (k : ℕ) (c : Program) (w : Wire) (_ : ℕ) : Prop := Lane .Bit k c w
/-- A short form on bits, and a value on bits. -/
def Short (k : ℕ) (c : Program) (t : Form Wire) : Prop :=
  (∃ s r, FormRel (Bits k c) t s ∧ FormUpto r s) ∧ Frazil.Joined.Form.Small 16 t
def Val (k : ℕ) (c : Program) (v : Value Wire) : Prop := ∀ w, v = .Bits w → Lane .Bit k c w
theorem Go.pair {a} (g : Go c d) (h : Pair ρ k c a) : Pair ρ k d a := ⟨g.has h.1, g.has h.2⟩
theorem Go.short {t} (g : Go c d) (h : Short k c t) : Short k d t :=
  let ⟨⟨s, r, a, b⟩, e⟩ := h; ⟨⟨s, r, ⟨a.1.imp fun _ _ p => ⟨g.has p.1, g.has p.2⟩, a.2.imp fun _ _ => g.has, a.3⟩, b⟩, e⟩
theorem Go.val {v} (g : Go c d) (h : Val k c v) : Val k d v := fun w e => g.has (h w e)
theorem Pair.able {a} {equal : Prop} (h : Pair ρ k c a) (e : ¬ equal := by simp) : Able c.plan equal ρ k a.1 ∧ Able c.plan equal ρ k a.2 :=
  ⟨able_lanes h.1 e, able_lanes h.2 e⟩
theorem val_of {v r} (h : ValueRel (Bits k c) v r) : Val k c v := by
  cases h
  · nofun
  · rintro _ ⟨⟩; assumption
theorem flat {l : List Wire} (h : ∀ w ∈ l, Lane .Bit k c w) : List.Forall₂ (Bits k c) l (l.map fun _ => 0) := by
  rw [List.forall₂_map_right_iff, List.forall₂_same]; exact h
theorem flat_upto (l : List Wire) : Upto 0 (l.map fun _ => 0) := fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
theorem shorts {y : List (Form Wire)} {z r} (a : List.Forall₂ (FormRel (Bits k c)) y z) (b : ∀ s ∈ z, FormUpto r s)
    (e : ∀ t ∈ y, Frazil.Joined.Form.Small 16 t) : ∀ t ∈ y, Short k c t := fun t ht => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  exact ⟨⟨_, r, (List.forall₂_iff_get.1 a).2 i hi (a.length_eq ▸ hi), b _ (List.get_mem ..)⟩, e _ ht⟩
theorem width_eq {T : Table} {n} (fit : Fit T n) : Script.width T = n := by rw [Script.width, fit.cells.1, Nat.log_pow (by norm_num)]

variable [W : Fact Words64]
theorem bySet {parts : List (Wire × ℕ)} {sets : ℕ} (h : St c j) (hj : j + sets * parts.length + u < 262144) (h0 : parts ≠ []) (s0 : 0 < sets)
    (hp : ∀ x ∈ parts, ∃ n, Has c.plan x.1 ρ n s ∧ 0 < x.2 ∧ x.2 ≤ 65000 ∧ sets * x.2 ≤ n) (hk : sets * (parts.map (·.2)).sum = k)
    (hc : k + sets * parts.length + 1 ≤ 65536 * u) : Does (Script.bySet parts sets) c (j + sets * parts.length + u) fun d w => Has d.plan w ρ k s := by
  have key : ∀ (l : List ℕ) (d : Program) (m : ℕ), (∀ i ∈ l, i < sets) → Go c d → St d m → m + l.length * parts.length < 262144 →
      Does (l.flatMapM fun i => parts.mapM fun x => Script.part x.1 (i * x.2) x.2) d (m + l.length * parts.length) fun e r =>
        List.Forall₂ (Has e.plan · ρ · s) r (l.flatMap fun _ => parts.map (·.2)) := by
    intro l
    induction l with
    | nil => exact fun d m _ _ h _ => ret h (by omega) .nil
    | cons i l ih =>
      intro d m hl g h hm
      rw [List.length_cons, show m + (l.length + 1) * parts.length = m + parts.length * 1 + l.length * parts.length by ring] at *
      rw [List.flatMapM_cons]
      refine next (each _ (fun e x w => Has e.plan w ρ x.2 s) 1 parts h (by omega) Go.has fun x hx e m' g' s' hm' => ?_) fun e r s' g' p => ?_
      · obtain ⟨n, a, b, b', z⟩ := hp x hx
        have := Nat.mul_le_mul_right x.2 (hl i (by simp))
        exact part s' hm' ((g.trans g').has a) b (by rw [Nat.succ_mul] at this; omega) (by omega)
      · refine next (ih e _ (fun i hi => hl i (by simp [hi])) (g.trans g') s' hm) fun e' r' s'' g'' p' => ret s'' le_rfl ?_
        exact List.rel_append (List.forall₂_map_right_iff.2 (p.flip.imp fun _ _ => g''.has)) p'
  unfold Script.bySet
  refine next (key (List.range sets) c j (by simp) (.refl c) h (by simp; omega)) fun d r s' _ p => ?_
  have len : r.length = sets * parts.length := by rw [p.length_eq]; simp
  rw [List.length_range] at s'
  exact join s' hj (List.ne_nil_of_length_pos (len ▸ Nat.mul_pos s0 (List.length_pos_iff.2 h0))) p (by simp [← hk, List.flatMap_def, List.sum_flatten]) (len ▸ hc)

variable (k0 : 0 < k) (hk : k ≤ 65000)
include k0 hk
theorem law : Law Script.gates St Go (Bits k) (fun _ _ => True) 262143 1000 := by
  refine ⟨Go.refl, Go.trans, St.mono, Go.has, fun _ => id, fun {c n l s} one h hn h0 hl r => ?_, fun {c n p q x y} h hn h0 hp hx _ => ?_⟩
  · refine spec_mono (sum h (u := 1) (by omega) (l := l.map (·, 1)) one.toNat (by simpa) (fun x hx => ?_) (.inl rfl) (by simp)
      (by rw [List.length_map]; omega)) fun ⟨_, _⟩ p => p
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact left_of r (fun _ _ => id) y hy
  · exact spec_mono (keep h (by omega) h0 (left_of hp fun _ _ p => Pair.able p) (by cases hx <;> simp; exact able_lanes ‹_›) k0 (by nlinarith))
      fun ⟨_, _⟩ p => ⟨p.1, p.2.1, p.2.2.1, trivial⟩
variable (h : St c j)
include h
theorem bits {count : ℕ} (c0 : 0 < count) (hc : count ≤ 80) (hj : j + 240 < 262144) :
    Does (Script.bits count k) c (j + 240) fun d l => l.length = count ∧ ∀ w ∈ l, Lane .Bit k d w := by
  unfold Script.bits
  refine next (source h (u := 160) (by omega) (by simp [LargeEngine.Admits]) (Nat.mul_pos c0 k0) (by nlinarith)) fun d all s _ a => ?_
  refine weak (every _ (Lane .Bit k) 1 _ s (by simp; omega) Go.has fun i hi e m g s' hm => part s' hm (g.has a) k0 ?_ (by omega)) (by simp; omega)
    fun _ _ _ p => ⟨by simpa using p.1, p.2⟩
  have := Nat.mul_le_mul_right k (List.mem_range.1 hi)
  rwa [Nat.succ_mul] at this
omit k0 in
theorem weighed {l : Lifted} (a : ℕ) (hρ : ρ ≠ .Q) (hl : Pair ρ k c l.factors) (ha : l.loose.val < 64 ∧ a < 2 ^ 64 ∧ 2 ^ l.loose.val ∣ a)
    (hj : j + 1 < 262144) : Does (Script.weighed l a) c (j + 1) (Pair ρ k) := by
  have v : (Script.long a).val = a := Nat.mod_eq_of_lt ha.2.1
  obtain ⟨r, e⟩ := sum_run (c := c) (l := [(l.factors.2, Script.long a)]) (a := 0#u64) (by simp) (by simpa using hl.2) (.inl rfl) hρ (h.count hl.2).1
  have run : Build.weighed l (Script.long a) c = (fun y => ((l.factors.1, y.1), y.2))
      (Build.sum [(l.factors.2, Script.long a)] 0#u64 (ruled c (2 ^ l.loose.val ∣ (Script.long a).val))) := rfl
  rw [Build.ruled_true c (v.symm ▸ ha.2.2), e] at run
  have n := h.facts.2.1
  refine h.call (a := (Build.weighed l (Script.long a) c).1) (.weighed l (Script.long a)) (by simp only [Call.cost, hl.2.2.2.1]; omega) hj
    (((Build.calls_holds W.out).2 c).2.2.2.2.2.2.2.2.2.2.2.2 l _ ha.1) (d := (Build.weighed l (Script.long a) c).2) rfl ?_ ?_ <;> rw [run]
  exacts [h.1, ⟨has_old (by omega) h.tests nofun hl.1, has_new (by omega) h.tests (by omega)⟩]
theorem drawnBit {i : ℕ} (hi : i < 64) (hj : j + 10 < 262144) :
    Does (Script.drawnBit i k) c (j + 10) fun d x => Lane .Bit k d x.1 ∧ Pair .Wide k d x.2 :=
  next (lift h (u := 9) (by omega) (.inr rfl) (by simp [bitsOf]; omega) (by simp) k0 (by simp [noForm]; omega)) fun _ _ s _ p =>
    map (weighed hk s _ (by simp) ⟨p.2.1, p.2.2.1⟩
      (by rw [p.2.2.2, show bitsOf .Wide - (64 - i) = i by simp [bitsOf]; omega]; exact ⟨hi, Nat.pow_lt_pow_right (by omega) hi, dvd_rfl⟩) (by omega)) le_rfl fun _ _ g q => ⟨g.has p.1, q⟩
theorem raised {low : ℕ} {forms : List (Form Wire)} {further : Option Wire} (hρ : ρ = .Small ∨ ρ = .Wide) (hl : low + forms.length ≤ bitsOf ρ)
    (hf : ∀ t ∈ forms, Short k c t ∧ (Frazil.Joined.Form.Named t ∨ further.isSome)) (hx : ∀ a ∈ further, Lane .Bit k c a)
    (hj : j + forms.length * 27 < 262144) : Does (Script.raised ρ low k forms further) c (j + forms.length * 27) fun d r =>
      r.length = forms.length ∧ ∀ a ∈ r, Pair ρ k d a := by
  unfold Script.raised
  refine weak (every _ (Pair ρ k) 27 _ h (by simpa) Go.pair fun x hx' d m g s hm => ?_) (by simp) fun _ _ _ p => ⟨by simpa using p.1, p.2⟩
  obtain ⟨sh, nm⟩ := hf x.1 (List.fst_mem_of_mem_zipIdx hx')
  obtain ⟨⟨z, r, rel, ub⟩, sm⟩ := g.short sh
  have lt := List.snd_lt_of_mem_zipIdx hx'
  refine next (Frazil.Joined.Depth.close_tr (law k0 hk) s (by omega) rel (b := further.map fun _ => 0)
    (by cases further; exacts [.none, .some (g.has (hx _ rfl))]) sm.2 nm ub (by simp +contextual)) fun e y s' g' ⟨e1, e2, _, e4, _⟩ => ?_
  have := sm.1
  have v : (vec y.1).val = x.1.products := by rw [vec_val (by rw [e1]; omega), e1]
  refine next (lift s' (u := 25) (by omega) hρ (by omega) (fun f hf => ?_) k0 (by simp only [Option.getD_some, v]; nlinarith)) fun e' l s'' _ p =>
    weighed hk s'' _ (by rcases hρ with rfl | rfl <;> simp) ⟨p.2.1, p.2.2.1⟩ (by
      have : bitsOf ρ ≤ 64 := by rcases hρ with rfl | rfl <;> simp [bitsOf]
      rw [p.2.2.2, show bitsOf ρ - (bitsOf ρ - (low + x.2)) = low + x.2 by omega]
      exact ⟨by omega, Nat.pow_lt_pow_right (by omega) (by omega), dvd_rfl⟩) (by omega)
  cases hf
  refine ⟨fine_form (by rw [v, ← e1]; exact e2) (v ▸ left_of rel.1 fun _ _ p => Pair.able (g'.pair p)) fun a ha => ?_, rfl⟩
  rw [show y.2 = some a from ha] at e4
  generalize (Frazil.Tables.close depth z (further.map fun _ => 0)).2 = b at e4
  cases e4; exact able_lanes ‹_›
theorem digitForms {T : Table} {n : ℕ} {x : List Wire} (fit : Fit T n) (len : x.length = n + T.bits.val) (hx : ∀ w ∈ x, Lane .Bit k c w)
    (hj : j + 1700 < 262144) : Does (Script.digitForms T x) c (j + 1700) fun d y => y.length = n ∧ (∀ t ∈ y, Short k d t) ∧
      (Lively T n (digitsOf n) → ∀ t ∈ y, Frazil.Joined.Form.Named t) := by
  have l1 : (x.take n).length = n := by simp; omega
  have big : 2 ^ n ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) fit.cells.2.2
  have := fit.cells.2.2
  unfold Script.digitForms
  rw [width_eq fit]
  exact weak (Frazil.Joined.Depth.alias_tr (law k0 hk) h T _ (by simp only [l1, List.length_map, List.length_range]; omega)
    (flat fun w hw => hx w (List.mem_of_mem_take hw)) (flat fun w hw => hx w (List.mem_of_mem_drop hw)) (l1.symm ▸ fit) (by simp; omega)
    (flat_upto _) (flat_upto _) (by omega)) (by simp only [l1, List.length_map, List.length_range]; omega) fun _ _ _ p =>
    ⟨by simpa using p.2.1, shorts p.1 p.2.2.2.2 fun t ht => ⟨(p.2.2.1 t ht).1.trans (by omega), (p.2.2.1 t ht).2⟩, fun v => p.2.2.2.1 (l1.symm ▸ v)⟩
theorem rows {table : List ℕ} {index fair : List Wire} (hi : ∀ w ∈ index, Lane .Bit k c w) (hf : ∀ w ∈ fair, Lane .Bit k c w)
    (li : 1 ≤ index.length ∧ index.length ≤ 4) (lf : 1 ≤ fair.length ∧ fair.length ≤ 64) (hj : j + 700 < 262144) :
    Does (Frazil.Tables.rows Script.gates table index fair) c (j + 700) fun d y => y.length = index.length + 1 ∧ ∀ t ∈ y, Short k d t :=
  weak (Frazil.Joined.Depth.rows_tr (law k0 hk) h table (by omega) (flat hi) (flat hf) li lf (flat_upto _) (flat_upto _) (by omega)) le_rfl
    fun _ _ _ p => ⟨p.2.1, shorts p.1 p.2.2.2 p.2.2.1⟩
theorem halves {T : Table} {cell index fair : List Wire} (hx : ∀ w ∈ cell, Lane .Bit k c w) (hi : ∀ w ∈ index, Lane .Bit k c w)
    (hf : ∀ w ∈ fair, Lane .Bit k c w) (fit : Fit T 7) (lx : cell.length = 7) (li : index.length = 7) (lf : fair.length = T.bits.val)
    (hj : j + 3500 < 262144) : Does (Frazil.Tables.halves Script.gates T 4 cell index fair) c (j + 3500) fun d y =>
      y.1.length = 128 ∧ (∀ v ∈ y.1, Val k d v) ∧ ∀ v ∈ y.2, Val k d v := by
  have L := law k0 hk
  unfold Frazil.Tables.halves
  dsimp only
  refine next (weak (Frazil.Joined.Depth.alias_tr L h T _ (by simp [lx, li]; omega) (flat hi) (flat hf) (li.symm ▸ fit) lf
    (flat_upto _) (flat_upto _) (by omega)) (m := j + 1900) (by simp [lx, li]) fun _ _ _ p => p) fun c1 ts u1 e1 p1 => ?_
  have lt : ts.length = 123 := by rw [p1.2.1]; simp [lx]
  refine next (every _ (Val k) 6 ts u1 (by omega) Go.val fun t ht d m g s hm => ?_) fun c2 above u2 e2 p2 => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact weak (Frazil.Joined.Depth.settle_tr L s (k := 1) (by omega) (L.form g ((List.forall₂_iff_get.1 p1.1).2 i hi (p1.1.length_eq ▸ hi)))
      (p1.2.2.1 _ ht).1 (p1.2.2.1 _ ht).2 (p1.2.2.2.2 _ (List.get_mem ..)) (by omega)) le_rfl fun _ _ _ q => val_of q.1.1
  refine next (Frazil.Joined.Depth.products_tr L u2 (by rw [lx]; omega) (by omega) (by omega) (flat fun w hw => (e1.trans e2).has (hx w hw))
    (flat_upto _) (by omega)) fun c3 all u3 e3 p3 => ?_
  rw [lx] at u3 p3 ⊢
  refine map (every _ (Val k) 1 _ u3 (by simp; omega) Go.val fun y _ d m g s hm => weak (Frazil.Joined.Depth.function_tr L s _ (by omega)
    (by omega) (L.all g p3.1) p3.2.2) le_rfl fun _ _ _ q => val_of q.1.1) (by simp; omega) fun _ _ g p =>
    ⟨by simpa using p.1, p.2, fun v hv => (e3.trans g).val (p2.2 v hv)⟩

end Refine.FrazilLarge.Plans
