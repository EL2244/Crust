-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawRead`.
import MoulinHelped.Adaptive.Static.Proof.Check.Affine
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
open Moulin MoulinMajority.Check MoulinMajority.Check.Aff
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Redraw
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums Affine)
open MoulinMajority.Check.Aff
variable {G : Setup} {t : Task G} {y : Course} {v v' V V' : Dealt} {b : Bool}

theorem lt_per {a n c : ℕ} (hc : 0 < c) (h : a < n) : a / c < ceilDiv n c := by
  rw [ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc]
  have := Nat.div_mul_le_self a c
  rw [add_mul]; omega
theorem width_pos (hS : Sized t) : 0 < width t := by have := hS.sizes; unfold width deg at *; omega
theorem c_pos (hS : Sized t) : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun e => by have := hS.units.1; rw [e] at this; omega
theorem mixAt_lt (hS : Sized t) {p : ℕ} (h : p < polysPerVector t) : mixAt t p < rest t false := by
  have hc := c_pos hS; have hw := width_pos hS
  have u : p / polysPerUnit t < 11 * t.attempts := (Nat.div_lt_iff_lt_mul hc).2 (by rw [polysPerVector] at h; nlinarith)
  have g : p / polysPerUnit t / width t + 1 ≤ ceilDiv (11 * t.attempts) (width t) := lt_per hw u
  have i := Nat.mod_lt p hc; have r := Nat.mod_lt (p / polysPerUnit t) hw
  have e : polysPerUnit t * (p / polysPerUnit t / width t) + p % polysPerUnit t + 1 ≤ mixing t := by rw [mixing]; nlinarith
  simp only [mixAt, rest, Bool.false_eq_true, if_false]
  nlinarith
theorem top_false : top t false = rest t false + start t 11 ∧ (count t false).1 = top t false + 24 := by
  simp [top, count]
theorem top_true : (count t true).1 = top t true + 40 + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1 ∧
    mid t = top t true + 32 + 16 * (plan t).k1 + 16 * (plan t).k2 := by simp [top, count, mid]; omega
theorem count_le_place (b : Bool) {n : ℕ} (h : 3 ≤ n) : (count t b).1 ≤ place t b n := by
  have e : gives t b 2 = (count t b).1 := if_pos rfl
  rw [← e]; exact single_le_sum (f := gives t b) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))

theorem unit_lt (hS : Sized t) {p : ℕ} (h : p < polysPerVector t) (e : ℕ) : p - p % polysPerUnit t + e % polysPerUnit t < polysPerVector t := by
  have hc := c_pos hS
  have e' : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by rw [polysPerVector]; ring
  have u : p / polysPerUnit t + 1 ≤ 11 * t.attempts := (Nat.div_lt_iff_lt_mul hc).2 (by rw [mul_comm]; omega)
  have := Nat.mul_le_mul_left (polysPerUnit t) u; have := Nat.mod_lt e hc; have := Nat.div_add_mod p (polysPerUnit t)
  rw [mul_add] at *; omega
theorem unmix_congr {x x' : ℕ → Fp} {m p : ℕ} (hm : 256 ≤ m) (hp : p < m) (h : ∀ e < m, x' e = x e) : unmix x' p = unmix x p := by
  simp only [unmix, mix]
  split_ifs
  · rw [sum_congr rfl fun e he => by rw [h e (by have := mem_range.1 he; omega)]]
  · exact h p hp

def stop (t : Task G) : Bool → ℕ | true => mid t | false => (count t false).1 - 8
theorem stop_eq : stop t true = mid t ∧ stop t false = (count t false).1 - 8 := ⟨rfl, rfl⟩
def Ahead (t : Task G) (b : Bool) (v v' : Dealt) : Prop :=
  ∀ e, e < top t b ∨ stop t b ≤ e ∧ e < (count t b).1 - 8 ∨ (count t b).1 ≤ e → v' b e = v b e
def Mid (t : Task G) (b : Bool) (v v' : Dealt) : Prop := ∀ e, top t b ≤ e → e < stop t b → v' b e = v b e
theorem Ahead.plain (h : Ahead t false v v') {n : ℕ} {x : Affine} (hx : Plain t n x) : read v' x = read v x :=
  hx v v' fun e _ he => h e (he.imp_right .inr)
theorem Ahead.kept (h : Ahead t true v v') {n : ℕ} {x : Affine} (hx : KeptOnly t n x) : read v' x = read v x := hx v v' fun e _ => h e
theorem weighed_congr {a a' : Affine → Fp} (r : Kp) {l : List OpenedRelation} (h : ∀ x ∈ l, a' x.1.2 = a x.1.2 ∧ ∀ p ∈ x.1.1, a' p.1 = a p.1 ∧ a' p.2 = a p.2) :
    combined a' r l = combined a r l := by
  have hp {n : ℕ} {z : ℕ × Affine × Affine} (e : (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? = some z) :
      a' z.2.1 = a z.2.1 ∧ a' z.2.2 = a z.2.2 := by
    obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    exact (h _ (List.fst_mem_of_mem_zipIdx hx)).2 p hp
  simp only [combined, InnerProduct.mk.injEq]
  refine ⟨funext fun n => ?_, funext fun n => ?_, congrArg List.sum (List.map_congr_left fun x hx => ?_)⟩
  · cases e : (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).1]
  · cases e : (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).2]
  · rw [(h _ (List.fst_mem_of_mem_zipIdx hx)).1]
theorem mixed_read (p : ℕ) (v : Dealt) : mixed t p v = v false (mixAt t p) + v false (place t false 5 + p) := rfl
theorem Ahead.mixed (hS : Sized t) (h : Ahead t false v v') {p : ℕ} (hp : p < polysPerVector t) : Packed.mixed t p v' = Packed.mixed t p v := by
  have := mixAt_lt hS hp; have := top_false (t := t); have := count_le_place (t := t) false (n := 5) (by omega)
  rw [mixed_read, mixed_read, h _ (.inl (by omega)), h _ (.inr (by omega))]
variable (hS : Sized t) (hL : Lists t y)
include hS hL
theorem c₁_congr (h : Ahead t false v v') (x : ℕ) : c₁ t y v' x = c₁ t y v x := by
  have w := weighed_congr (a := read v) (a' := read v') y.r₀.1 (l := y.l.map fun z => ((z.pairs, z.l), 0)) fun _ hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact ⟨h.plain (hL.reads.1 z hz).1, fun p hp => ⟨h.plain ((hL.reads.1 z hz).2.2 p hp).1, h.plain ((hL.reads.1 z hz).2.2 p hp).2⟩⟩
  simp only [c₁, packedPart, w]
  congr 1
  funext e
  split_ifs with h1 h2 h3
  any_goals rfl
  refine congrArg _ (sum_congr rfl fun u hu => ?_)
  have : polysPerUnit t * (u + 1) ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (mem_range.1 hu)
  have e' : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by rw [polysPerVector]; ring
  rw [mul_add, mul_one] at this
  rw [read, read, h.mixed hS (by omega)]
omit hS in
theorem c₁'_congr (h : Ahead t true v v') : c₁' t y v' = c₁' t y v := by
  have w := weighed_congr (a := read v) (a' := read v') y.r₀.1 (l := y.l') fun z hz =>
    ⟨h.kept (hL.reads.2 z hz).1, fun p hp => ⟨h.kept ((hL.reads.2 z hz).2 p hp).1, h.kept ((hL.reads.2 z hz).2 p hp).2⟩⟩
  simp only [c₁', plainPart, w]
  congr 3
  exact List.map_congr_left fun z hz => sum_congr rfl fun s hs => by
    rw [h.kept ((hL.reads.1 _ (List.fst_mem_of_mem_zipIdx hz)).2.1 s (mem_range.1 hs))]
omit hS hL in
theorem Mid.ch (h : Mid t b v v') {n : ℕ} (hn : top t b + n + 8 ≤ stop t b) : Packed.ch t v' b n = Packed.ch t v b n :=
  congrArg ofCoords (funext fun c => h _ (by omega) (by omega))
theorem c₃_congr (h : Ahead t false v v') (m : Mid t false v v') (x : ℕ) : c₃ t y v' x = c₃ t y v x := by
  have := top_false (t := t); have := stop_eq (t := t)
  rw [c₃, c₃, c₁_congr hS hL h, m.ch (n := 0) (by omega), m.ch (n := 8) (by omega)]
theorem c₅_congr (h : Ahead t false v v') (m : Mid t false v v') (x : ℕ) : c₅ t y v' x = c₅ t y v x := by
  rw [c₅, c₅, c₃_congr hS hL h m]
omit hS hL in
theorem Mid.mask2 (m : Mid t true v v') {e : ℕ} (he : e < 2 * (plan t).k1 - 2) : Packed.mask2 t v' e = Packed.mask2 t v e :=
  m.ch (by have := top_true (t := t); have := stop_eq (t := t); omega)
omit hS hL in
theorem Mid.mask4 (m : Mid t true v v') {e : ℕ} (he : e < 2 * (plan t).k2) : Packed.mask4 t v' e = Packed.mask4 t v e :=
  m.ch (by have := top_true (t := t); have := stop_eq (t := t); omega)
theorem c₃'_congr (h : Ahead t true v v') (m : Mid t true v v') : c₃' t y v' = c₃' t y v := by
  have := top_true (t := t); have := stop_eq (t := t)
  rw [c₃', c₃', c₁'_congr hL h, m.ch (n := 16 * (plan t).k1 + 16) (by omega), m.ch (n := 16 * (plan t).k1 + 24) (by omega),
    folded_masks _ hS.check.2.1.1 _ fun e he => m.mask2 he]
theorem c₅'_congr (h : Ahead t true v v') (m : Mid t true v v') : c₅' t y v' = c₅' t y v := by
  rw [c₅', c₅', c₃'_congr hS hL h m,
    folded_masks _ hS.check.2.2.1.1 _ fun e he => m.mask4 (by change e < 2 * ((plan t).k2 + 1) - 2 at he; omega)]

omit hS hL
variable (t V V') in
def AheadV : Prop := Ahead t true V V' ∧ ∀ n, n / t.slots < top t false ∨ (count t false).1 ≤ n / t.slots → V' false n = V false n
variable (t V V') in
def Unblind : Prop := AheadV t V V' ∧ Mid t true V V' ∧ ∀ n, top t false ≤ n / t.slots → n / t.slots < (count t false).1 - 8 → V' false n = V false n
theorem slot_div {s : ℕ} (hs : s < t.slots) (e : ℕ) : (t.slots * e + s) / t.slots = e ∧ (t.slots * e + s) % t.slots = s :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
theorem AheadV.slot (h : AheadV t V V') {s : ℕ} (hs : s < t.slots) : Ahead t false (atSlot t V s) (atSlot t V' s) ∧
    Ahead t true (atSlot t V s) (atSlot t V' s) :=
  ⟨fun e he => h.2 _ (by rw [(slot_div hs e).1]; have := stop_eq (t := t); omega), h.1⟩
theorem Unblind.slot (h : Unblind t V V') {s : ℕ} (hs : s < t.slots) : Mid t false (atSlot t V s) (atSlot t V' s) :=
  fun e h1 h2 => h.2.2 _ (by rwa [(slot_div hs e).1]) (by rwa [(slot_div hs e).1])
theorem AheadV.symm (h : AheadV t V V') : AheadV t V' V := ⟨fun e he => (h.1 e he).symm, fun n hn => (h.2 n hn).symm⟩
include hS hL
theorem AheadV.met (h : AheadV t V V') (m : Met t V y.l y.l') : Met t V' y.l y.l' := by
  refine ⟨fun x hx s hs => ?_, fun x hx => ?_⟩
  · have r := hL.reads.1 _ (List.fst_mem_of_mem_zipIdx hx); have a := h.slot hs
    have e : rightOf t V' x.2 s = rightOf t V x.2 s := by
      simp only [rightOf]
      split_ifs with lt
      · refine unmix_congr (m := polysPerUnit t * t.slots) hS.units.1 ?_ fun e he => ?_
        · have : polysPerUnit t * (s + 1) ≤ polysPerUnit t * t.slots := Nat.mul_le_mul_left _ hs
          have := Nat.mod_lt (x.2 - (2 * roots t + zeroed t 4)) (c_pos hS)
          rw [mul_add] at *; omega
        · exact (h.slot ((Nat.div_lt_iff_lt_mul (c_pos hS)).2 (by rwa [mul_comm]))).1.mixed hS (unit_lt hS lt.2 e)
      · rfl
    rw [e, show x.1.z s (atSlot t V' s) = x.1.z s (atSlot t V s) from a.2.kept (r.2.1 s hs), ← m.1 x hx s hs, onPoints, onPoints,
      a.1.plain r.1, List.map_congr_left fun p hp => by rw [a.1.plain (r.2.2 p hp).1, a.1.plain (r.2.2 p hp).2]]
  · have r := hL.reads.2 x hx
    rw [← m.2 x hx, onPoints, onPoints, h.1.kept r.1, List.map_congr_left fun p hp => by rw [h.1.kept (r.2 p hp).1, h.1.kept (r.2 p hp).2]]
theorem Unblind.shows (h : Unblind t V V') : Shows t y V V' := by
  have a := h.1
  refine ⟨fun e he => ?_, fun e he => ?_, fun s hs => ?_, ?_⟩
  · simp only [sum2, Fold.masked, c₁'_congr hL a.1, h.2.1.mask2 he]
    exact congrArg (· + _) (sum_congr rfl fun s hs => by rw [c₁_congr hS hL (a.slot (mem_range.1 hs)).1])
  · simp only [sum4, Fold.masked, c₃'_congr hS hL a.1 h.2.1, h.2.1.mask4 he]
    exact congrArg (· + _) (sum_congr rfl fun s hs => by rw [c₃_congr hS hL (a.slot (mem_range.1 hs)).1 (h.slot (mem_range.1 hs))])
  · rw [c₅_congr hS hL (a.slot hs).1 (h.slot hs)]; exact ⟨rfl, rfl⟩
  · rw [c₅'_congr hS hL a.1 h.2.1]; exact ⟨rfl, rfl, rfl⟩
omit hS hL
theorem shows_trans {V'' : Dealt} (h : Shows t y V V') (h' : Shows t y V' V'') : Shows t y V V'' :=
  ⟨fun e he => (h'.1 e he).trans (h.1 e he), fun e he => (h'.2.1 e he).trans (h.2.1 e he),
    fun s hs => ⟨(h'.2.2.1 s hs).1.trans (h.2.2.1 s hs).1, (h'.2.2.1 s hs).2.trans (h.2.2.1 s hs).2⟩,
    h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩
theorem shows_symm (h : Shows t y V V') : Shows t y V' V :=
  ⟨fun e he => (h.1 e he).symm, fun e he => (h.2.1 e he).symm, fun s hs => ⟨(h.2.2.1 s hs).1.symm, (h.2.2.1 s hs).2.symm⟩,
    h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

variable (t y)
theorem ch_affine (b : Bool) (n : ℕ) : MoulinMajority.Check.Affine fun v : Dealt => ch t v b n :=
  Aff.map (f := fun v : Dealt => fun c : Fin 8 => v b (top t b + n + c)) (Aff.pi fun c => read_affine (cell b (top t b + n + c))) ofCoords.toLinearMap
theorem c₁_affine (x : ℕ) : ClaimAffine fun v => c₁ t y v x := by
  have w := claim1_affine (y.l.map fun z => ((z.pairs, z.l), 0)) y.r₀.1
  refine ⟨fun e => Aff.ite _ (w.1 e) (Aff.ite _ ?_ (Aff.ite _ ?_ (const 0))), fun e => Aff.ite _ (w.2.1 e) (const _), const 0⟩
  · simpa [claim1] using sub (const 0) w.2.2
  · simpa using sub (const 0) (sum _ fun u _ => Aff.map (read_affine _) (LinearMap.toSpanSingleton Fp Kp _))
theorem c₁'_affine : ClaimAffine fun v => c₁' t y v := by
  have w := claim1_affine y.l' y.r₀.1
  exact ⟨fun e => mul _ (w.1 e), w.2.1, add (mul _ w.2.2)
    (list_sum _ fun _ => sum _ fun s _ => Aff.map (read_affine _) (LinearMap.toSpanSingleton Fp Kp _))⟩
theorem c₅_affine (x : ℕ) : ClaimAffine fun v => c₅ t y v x :=
  folded_affine _ (cons_affine (folded_affine _ (c₁_affine t y x) (fun _ => const 0) _ _) (ch_affine t _ _) (ch_affine t _ _))
    (fun _ => const 0) _ _
theorem c₅'_affine : ClaimAffine fun v => c₅' t y v :=
  folded_affine _ (cons_affine (folded_affine _ (c₁'_affine t y) (fun _ => ch_affine t _ _) _ _) (ch_affine t _ _) (ch_affine t _ _))
    (fun _ => ch_affine t _ _) _ _
theorem c₅_point (v v' : Dealt) (x x' : ℕ) : (c₅ t y v x).x 0 = (c₅ t y v x').x 0 ∧
    (c₅ t y v' x).y 0 - (c₅ t y v x).y 0 = (c₅ t y v' x').y 0 - (c₅ t y v x').y 0 := by
  have onex : (c₁ t y v x).x = (c₁ t y v x').x := by simp only [c₁, packedPart]
  have threex : (c₃ t y v x).x = (c₃ t y v x').x := by
    funext e; cases e <;> simp only [c₃, InnerProduct.cons, Fold.folded, onex]
  refine ⟨by simp only [c₅, Fold.folded, threex], ?_⟩
  have one (e : ℕ) : (c₁ t y v' x).y e - (c₁ t y v x).y e = (c₁ t y v' x').y e - (c₁ t y v x').y e := by
    simp only [c₁, packedPart]; split_ifs <;> simp
  have fold (R : Fold) {a a' b b' : ℕ → Kp} (h : ∀ e, a' e - a e = b' e - b e) (r : Kp) (n : ℕ) :
      R.ext a' r n - R.ext a r n = R.ext b' r n - R.ext b r n := by
    simp only [Fold.ext, through, ← sum_sub_distrib, ← smul_sub, h]
  have three (e : ℕ) : (c₃ t y v' x).y e - (c₃ t y v x).y e = (c₃ t y v' x').y e - (c₃ t y v x').y e := by
    cases e with
    | zero => simp only [c₃, InnerProduct.cons]
    | succ e =>
      simp only [c₃, InnerProduct.cons, Fold.folded]
      split_ifs
      exacts [fold _ one _ _, rfl]
  simp only [c₅, Fold.folded]
  split_ifs
  exacts [fold _ three _ _, rfl]
end MoulinHelped.Adaptive.Packed.Redraw
