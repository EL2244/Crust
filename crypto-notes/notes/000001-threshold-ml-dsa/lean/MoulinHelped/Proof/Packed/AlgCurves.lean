import MoulinHelped.Model.Coordinator
import MoulinHelped.Proof.Packed.AlgZs
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed
open Classical Finset Moulin.Proof
variable {G : Setup} {t : Task G}

def along (t : Task G) (x : Bool → Party G → Vals) : ℕ → Dealt := fun e b n => (through G.point (core t b) (x b) e n).1
def onlyP : Vals →ₗ[Twin] Vals where
  toFun v n := ((v n).1, 0)
  map_add' v w := by funext n; ext <;> simp
  map_smul' a v := by funext n; ext <;> simp
theorem core_injOn (ht : Ok t) (b : Bool) : Set.InjOn G.point (core t b : Set (Party G)) :=
  (point_injOn_old ht).mono (coe_subset.2 ((core_facts ht b).1.trans (sdiff_subset.trans (seats_sub b))))
theorem curves_values (ht : Ok t) (x : Bool → Party G → Vals) : Curves t (along t x) (values t x) := by
  refine ⟨fun b => ?_, fun n => rfl, fun s hs n => ?_⟩
  · have h := (deg_through (x := G.point) (s := core t b) (x b)).map onlyP
    rw [(core_facts ht b).2, Nat.add_sub_cancel] at h
    exact h.of_eq fun e => rfl
  · show _ = (through G.point (core t false) (x false) (slotAt ((t.slots * n + s) % t.slots)) ((t.slots * n + s) / t.slots)).1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]; rfl
theorem along_point (hG : G.Ok) (ht : Ok t) {x : Bool → Party G → Vals}
    (hx : ∀ b, ∃ c, ∀ j ∈ dealtTo t b, j ∉ G.corrupt → cut (place t b 11, (count t b).2 - 16) (x b j) = curve (degree t b) c (G.point j))
    {b : Bool} {j : Party G} (hj : j ∈ dealtTo t b) (hjC : j ∉ G.corrupt) {n : ℕ} (hn : n < place t b 11) :
    along t x (G.point j) b n = (x b j n).1 := by
  obtain ⟨c, hc⟩ := hx b
  obtain ⟨hsub, hcard⟩ := core_facts ht b
  have hcut (v : Vals) : (cut (place t b 11, (count t b).2 - 16) v n).1 = (v n).1 := by simp [cut, hn]
  have e1 : (through G.point (core t b) (x b) (G.point j) n).1 =
      (through G.point (core t b) (fun i => cut (place t b 11, (count t b).2 - 16) (x b i)) (G.point j) n).1 := by
    simp only [through, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, smul_eq_mul, Prod.fst_mul, hcut]
  have e2 : through G.point (core t b) (fun i => cut (place t b 11, (count t b).2 - 16) (x b i)) (G.point j) =
      curve (degree t b) c (G.point j) := by
    have : through G.point (core t b) (fun i => cut (place t b 11, (count t b).2 - 16) (x b i)) (G.point j) =
        through G.point (core t b) (fun i => curve (degree t b) c (G.point i)) (G.point j) :=
      sum_congr rfl fun i hi => by
        dsimp only
        rw [hc i (List.mem_toFinset.1 (mem_sdiff.1 (hsub hi)).1) (mem_sdiff.1 (hsub hi)).2]
    rw [this]; exact through_curve (core_injOn ht b) (fun a _ => (point_le hG a).2) (by rw [hcard]) c _
  unfold along
  rw [e1, e2, ← hc j hj hjC, hcut]

theorem held_lin (h : Affine) (v : Dealt) : h v = h.linear v + h 0 := by
  have := h.linearMap_vsub v 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at this
  rw [this]; ring
theorem plain_along {X : ℕ → Dealt} {V : Dealt} (hX : Curves t X V) {n : ℕ} {h : Affine} (hh : Plain t n h) :
    Deg (deg t) (fun e => ((h (X e), 0) : Twin)) ∧ ∀ s < t.slots, h (X (slotAt s)) = h (atSlot t V s) := by
  refine ⟨?_, fun s hs => hh _ _ fun e _ _ => hX.2.2 s hs e⟩
  obtain ⟨c, hc⟩ : Deg (deg t) fun e => ofP (X e false) := hX.1 false
  let U (k : ℕ) : Dealt := fun b p => if b then 0 else (c k p).1
  have hY (e : ℕ) : h (X e) = h (∑ k ∈ range (deg t + 1), ((e : Fp) ^ k) • U k) := hh _ _ fun p _ _ => by
    have := congrArg Prod.fst (congrFun (hc e) p)
    simp only [ofP, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, Prod.pow_fst,
      Prod.fst_natCast] at this
    simpa [U, Finset.sum_apply] using this
  refine ((Deg.const (deg t) ((h 0, 0) : Twin)).add (Deg.of_curve (deg t) fun k => ((h.linear (U k), 0) : Twin))).of_eq
    fun e => ?_
  rw [hY e, held_lin h (∑ k ∈ range (deg t + 1), ((e : Fp) ^ k) • U k), map_sum]
  ext
  · simp only [Pi.add_apply, curve, Prod.fst_add, Prod.fst_sum, smul_eq_mul, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast,
      map_smul]
    ring
  · simp [curve, Prod.snd_sum]
theorem kept_along {X : ℕ → Dealt} {V : Dealt} (hX : Curves t X V) {n : ℕ} {h : Affine} (hh : KeptOnly t n h) :
    Deg t.f (fun e => ((h (X e), 0) : Twin)) ∧ h (X 0) = h V := by
  refine ⟨?_, hh _ _ fun e _ _ => hX.2.1 e⟩
  obtain ⟨c, hc⟩ : Deg t.f fun e => ofP (X e true) := hX.1 true
  let U (k : ℕ) : Dealt := fun b p => if b then (c k p).1 else 0
  have hY (e : ℕ) : h (X e) = h (∑ k ∈ range (t.f + 1), ((e : Fp) ^ k) • U k) := hh _ _ fun p _ _ => by
    have := congrArg Prod.fst (congrFun (hc e) p)
    simp only [ofP, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, Prod.pow_fst,
      Prod.fst_natCast] at this
    simpa [U, Finset.sum_apply] using this
  refine ((Deg.const t.f ((h 0, 0) : Twin)).add (Deg.of_curve t.f fun k => ((h.linear (U k), 0) : Twin))).of_eq
    fun e => ?_
  rw [hY e, held_lin h (∑ k ∈ range (t.f + 1), ((e : Fp) ^ k) • U k), map_sum]
  ext
  · simp only [Pi.add_apply, curve, Prod.fst_add, Prod.fst_sum, smul_eq_mul, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast,
      map_smul]
    ring
  · simp [curve, Prod.snd_sum]
theorem pair_list_sum (l : List (Affine × Affine)) (v : Dealt) :
    (((l.map fun p => p.1 v * p.2 v).sum, 0) : Twin) = (l.map fun p => ((p.1 v, 0) : Twin) * (p.2 v, 0)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ext <;> simp
theorem claim_along (hG : G.Ok) (ht : Ok t) {X : ℕ → Dealt} {V : Dealt} (hX : Curves t X V) {n : ℕ}
    {c : List (Affine × Affine) × Affine} (hc : (∀ p ∈ c.1, Plain t n p.1 ∧ Plain t n p.2) ∧ Plain t n c.2) :
    Deg (2 * deg t) (fun e => ((onPoints (read (X e)) c, 0) : Twin)) ∧ ∀ s < t.slots,
      through G.point t.parties (fun i => ((onPoints (read (X (G.point i))) c, 0) : Twin)) (slotAt s) =
        (onPoints (read (atSlot t V s)) c, 0) := by
  have hd : Deg (2 * deg t) (fun e => ((onPoints (read (X e)) c, 0) : Twin)) := by
    have hl := Deg.list (F := 2 * deg t) (c.1.map fun p => (fun e => ((p.1 (X e), 0) : Twin), fun e => ((p.2 (X e), 0) : Twin)))
      fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        rw [two_mul]; exact (plain_along hX (hc.1 p hp).1).1.mul (plain_along hX (hc.1 p hp).2).1
    refine (hl.add ((plain_along hX hc.2).1.mono (by omega))).of_eq fun e => ?_
    simp only [Pi.add_apply, List.map_map, Function.comp_def, onPoints, read]
    rw [← pair_list_sum]; ext <;> simp
  refine ⟨hd, fun s hs => ?_⟩
  have h2 := (seat_counts ht).2.2.2.1
  rw [through_deg (point_injOn_old ht) (fun a _ => (point_le hG a).2) (by omega) hd]
  have hp : ∀ x : Affine, Plain t n x → x (X (slotAt s)) = x (atSlot t V s) := fun x hx => (plain_along hX hx).2 s hs
  have hm : List.map (fun p : Affine × Affine => p.1 (X (slotAt s)) * p.2 (X (slotAt s))) c.1 =
      List.map (fun p : Affine × Affine => p.1 (atSlot t V s) * p.2 (atSlot t V s)) c.1 :=
    List.map_congr_left fun p hp' => by rw [hp _ (hc.1 p hp').1, hp _ (hc.1 p hp').2]
  unfold onPoints read
  rw [hm, hp _ hc.2]

def givenAt (t : Task G) (b : Bool) (n : ℕ) (y : ℕ → Fp) (g e : ℕ) : Twin :=
  through (Sum.elim slotAt G.point) ((range n).disjSum (((dealtTo t b).rotate g).take t.f).toFinset)
    (Sum.elim (fun s => ((y s, 0) : Twin)) 0) e
theorem give_eq (b : Bool) (n : ℕ) (y : ℕ → Fp) (g : ℕ) (j : Party G) : givenPoint t b n y g j = (givenAt t b n y g (G.point j)).1 := rfl
theorem zeroed_card (ht : Ok t) (b : Bool) (g : ℕ) : #(((dealtTo t b).rotate g).take t.f).toFinset = t.f := by
  rw [List.toFinset_card_of_nodup ((List.nodup_rotate.2 (seats_nodup b)).sublist (List.take_sublist _ _)), List.length_take,
    List.length_rotate, seats_length]
  have h := seat_counts ht; simp only [deg] at h
  cases b <;> simp <;> omega
theorem given_points (hG : G.Ok) (ht : Ok t) (b : Bool) {n : ℕ} (hn : n ≤ t.slots) (g : ℕ) :
    Set.InjOn (Sum.elim slotAt G.point) ((range n).disjSum (((dealtTo t b).rotate g).take t.f).toFinset : Set _) ∧
    ∀ a ∈ (range n).disjSum (((dealtTo t b).rotate g).take t.f).toFinset, Sum.elim slotAt G.point a ≤ 255 := by
  have hk := (seat_counts ht).2.2.1
  have hZ : ∀ j ∈ (((dealtTo t b).rotate g).take t.f).toFinset, j ∈ t.parties := fun j hj =>
    seats_sub b (List.mem_toFinset.2 (List.mem_rotate.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))))
  refine ⟨?_, fun a ha => ?_⟩
  · rintro (a | a) ha (a' | a') ha' e
    · exact congrArg Sum.inl (slotAt_injective e)
    · exact absurd e (slot_ne_point hG a a')
    · exact absurd e.symm (slot_ne_point hG a' a)
    · exact congrArg Sum.inr (point_injOn_old ht (hZ a (by simpa using ha)) (hZ a' (by simpa using ha')) e)
  · rcases a with a | a
    · exact slotAt_le (by simp at ha; omega)
    · have := point_le hG a; simp only [Sum.elim_inr]; omega
theorem givenAt_deg (ht : Ok t) (b : Bool) (y : ℕ → Fp) (g : ℕ) :
    Deg (degree t b) (givenAt t b (if b then 1 else t.slots) y g) := by
  have h := deg_through (x := Sum.elim slotAt G.point)
    (s := (range (if b then 1 else t.slots)).disjSum (((dealtTo t b).rotate g).take t.f).toFinset)
    (Sum.elim (fun s => ((y s, 0) : Twin)) 0)
  rw [card_disjSum, card_range, zeroed_card ht] at h
  refine h.mono ?_
  have h2 := (seat_counts ht).2.1
  cases b
  · simp only [degree, deg, Bool.false_eq_true, ↓reduceIte]; omega
  · simp [degree]
theorem givenAt_slot (hG : G.Ok) (ht : Ok t) (b : Bool) {n : ℕ} (hn : n ≤ t.slots) (y : ℕ → Fp) (g : ℕ) {s : ℕ} (hs : s < n) :
    givenAt t b n y g (slotAt s) = (y s, 0) :=
  through_at255 (given_points hG ht b hn g).1 (given_points hG ht b hn g).2 _ (a := Sum.inl s) (by simpa using hs)
theorem givenAt_zero (hG : G.Ok) (ht : Ok t) (b : Bool) {n : ℕ} (hn : n ≤ t.slots) (y : ℕ → Fp) (g : ℕ) {j : Party G}
    (hj : j ∈ ((dealtTo t b).rotate g).take t.f) : givenAt t b n y g (G.point j) = 0 :=
  through_at255 (given_points hG ht b hn g).1 (given_points hG ht b hn g).2 _ (a := Sum.inr j) (by simpa using hj)
end MoulinHelped.Packed
