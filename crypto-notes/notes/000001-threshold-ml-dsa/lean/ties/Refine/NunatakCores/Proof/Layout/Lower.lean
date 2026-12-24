import Refine.NunatakCores.Proof.Layout.Tools
/-! # The carried wires, masks and dithers of a slot -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable (W : Words64) {p : Profile} {r : Roles} {M n : ℕ} {c : circuit.Builder}

/-- The wires of a piece. -/
def pieceWires (x : Piece) : List Wire := x.random.val ++ x.inputs.val
/-- Later calls may name the wires of a slot. -/
structure Alive (c : circuit.Builder) (l : Slot) : Prop where
  kept : ∀ x ∈ l.nonces.toList ++ l.blocks.toList, ∀ w ∈ x.kept.val, Live c w
  carried : ∀ a ∈ l.carried.val, ∀ w ∈ a.val, Live c w
  dithers : ∀ w ∈ l.dithers.val, Live c w
  pieces : ∀ m ∈ l.masks, ∀ x ∈ m.pieces.val, ∀ w ∈ pieceWires x.1 ++ pieceWires x.2, Live c w
theorem ExtJ.alive {J c c' l} (e : ExtJ J c c') (h : Alive c l) : Alive c' l :=
  ⟨fun x a w b => e.live (h.kept x a w b), fun x a w b => e.live (h.carried x a w b), fun w b => e.live (h.dithers w b),
    fun m a x b w d => e.live (h.pieces m a x b w d)⟩
/-- The dithers of cores, and the masks. -/
def Dithered (c : circuit.Builder) (p : Profile) (r : Roles) (b : ℕ) (u : List Wire) : Prop :=
  u.length = 4 * T p ∧ ∀ i (h : i < u.length), Live c u[i] ∧ Source c.P u[i] .Bit b (own (signer r (i / 4)))
def Jointed (c : circuit.Builder) (p : Profile) (a b : ℕ) (x : Option (Wire × Public)) : Prop :=
  (x.isSome ↔ 0 < jointBits p 1 1) ∧ ∀ y ∈ x, Source c.P y.1 .Residue (jointBits p a b + 8) .All ∧
    Disclosed c.P y.2 .Residue (jointBits p a b + 8) ∧ (shown c.P y.2.val).ready.val = 1
def Masked (c : circuit.Builder) (p : Profile) (r : Roles) (a b : ℕ) (m : Masks) : Prop :=
  m.pieces.val.length = T p ∧ (∀ j (h : j < m.pieces.val.length), Pieced c.P (signer r j) (width p 0) a m.pieces.val[j].1 ∧
    Pieced c.P (signer r j) (width p 2) b m.pieces.val[j].2) ∧ (∀ y ∈ m.pieces.val, ∀ w ∈ pieceWires y.1 ++ pieceWires y.2, Live c w) ∧
    Jointed c p a b m.joint
theorem ite_spec {C α β : Type} {q : Prop} [Decidable q] {x y : Script C α} {f : α → Script C β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (hx : q → x c ⦃ a d => P a d ⦄) (hy : ¬ q → y c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → f a d ⦃ r => Q r ⦄) :
    (if q then x >>= f else y >>= f) c ⦃ r => Q r ⦄ := by
  split; exacts [then_spec (hx ‹_›) k, then_spec (hy ‹_›) k]
theorem widths : ∀ w ∈ [288, 180, 126, 72, 144, 18, 27, 9], twos w ≤ 5 ∧ Nat.clog 2 (w / 2 ^ twos w) ≤ 6 ∧ w / 2 ^ twos w < 64 := by decide +kernel

include W
theorem sources_ok {j k t : ℕ} (h : St M c n) (hj : j < 32) (hn : n + t * (2 * k + 3) < 2 ^ 31) :
    times t (source (own j) .Bit k) c ⦃ out c' => St M c' (n + t * (2 * k + 3)) ∧ Ext c c' ∧ out.length = t ∧
      ∀ w ∈ out, Live c' w ∧ Source c'.P w .Bit k (own j) ⦄ :=
  times_each t _ _ (fun w c => Live c w ∧ Source c.P w .Bit k (own j)) h hn (fun _ _ _ e a => ⟨e.live a.1, e.grows.source a.2⟩)
    fun _ _ _ a b => source_ok W a b (.inl rfl) (plain_own hj)
theorem piece_ok {j w k : ℕ} (h : St M c n) (hM : 10000 ≤ M) (hj : j < 32) (hw : w ∈ [288, 180, 126, 72, 144, 18, 27, 9]) (hk : k ≤ M)
    (hn : n + 23 * M < 2 ^ 31) :
    piece j w k c ⦃ x c' => St M c' (n + 23 * M) ∧ Ext c c' ∧ Pieced c'.P j w k x ∧ ∀ y ∈ pieceWires x, Live c' y ⦄ := by
  obtain ⟨w1, w2, w3⟩ := widths w hw
  have a : twos w * (2 * k + 3) ≤ 5 * (2 * M + 3) := by gcongr
  have b : Nat.clog 2 (w / 2 ^ twos w) * (2 * M + 7) ≤ 6 * (2 * M + 7) := by gcongr
  unfold piece
  refine then_spec (sources_ok W h hj (by omega)) fun random c1 ⟨h1, e1, l1, r1⟩ => ?_
  refine then_spec (times_each _ (2 * M + 7) _ (fun y c => Live c y ∧ Input c.P y j k) h1 (by omega)
    (fun _ _ _ e a => ⟨e.live a.1, e.grows.input a.2⟩) fun _ _ _ a b => spec_mono (input_ok W a hk b hj) fun ⟨_, _⟩ x => ⟨x.1, x.2.1, x.2.2.1.1, x.2.2.2⟩)
    fun inputs c2 ⟨h2, e2, l2, r2⟩ => ?_
  have v1 := vec_val (l := random) (by omega)
  have v2 := vec_val (l := inputs) (by omega)
  have v3 : (word32 (w / 2 ^ twos w)).val = _ := set_val (by omega)
  refine .ret ⟨h2.mono (by omega), e1.trans e2, ⟨v3, ?_, ?_⟩, ?_⟩
  · simp only [v1]; exact ⟨l1, fun y hy => e2.grows.source (r1 y hy).2⟩
  · simp only [v2, v3]; exact ⟨l2, fun y hy => (r2 y hy).2⟩
  · simp only [pieceWires, v1, v2, List.mem_append]; rintro y (hy | hy); exacts [e2.live (r1 y hy).1, (r2 y hy).1]

omit W in
theorem joint_pos (hp : Row p) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (0 < jointBits p a b ↔ 0 < jointBits p 1 1) ∧ jointBits p a b ≤ 2 * a + b := by
  unfold jointBits
  split
  · simp
  · have e : p.form = .Exact := by cases h : p.form <;> simp_all
    obtain ⟨-, -, x, -, y⟩ := hp.exact e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at x y
    rcases x with x | x | x <;> rcases y with y | y <;> rw [x, y] <;> norm_num <;> omega

theorem masks_ok {a b : ℕ} (hp : Row p) (e : p.form = .Exact) (hr : IsRoles p r) (h : St M c n) (hM : 10000 ≤ M) (ha : 0 < a ∧ a ≤ M) (hb : 0 < b ∧ b ≤ M)
    (hn : n + 520 * M < 2 ^ 31) : masks p r a b c ⦃ x c' => St M c' (n + 520 * M) ∧ Ext c c' ∧
      Dithered c' p r b x.2 ∧ Masked c' p r a b x.1 ⦄ := by
  obtain ⟨-, w0, -, w2, -⟩ := hp.exact e
  obtain ⟨j1, j2⟩ := joint_pos hp ha.1 hb.1
  have hT := hp.T_le
  have len := hr.signers
  have z : (listed r.signers.val).length * (55 * M) ≤ 9 * (55 * M) := by gcongr; omega
  unfold masks
  refine then_spec (list_ok _ (55 * M) _ (fun j (x : (Piece × Piece) × List Wire) c => (Pieced c.P j (width p 0) a x.1.1 ∧ Pieced c.P j (width p 2) b x.1.2 ∧
      ∀ w ∈ pieceWires x.1.1 ++ pieceWires x.1.2, Live c w) ∧ x.2.length = 4 ∧ ∀ w ∈ x.2, Live c w ∧ Source c.P w .Bit b (own j)) h (by omega)
    (fun _ _ _ _ e x => ⟨⟨e.grows.pieced x.1.1, e.grows.pieced x.1.2.1, fun w hw => e.live (x.1.2.2 w hw)⟩, x.2.1,
      fun w hw => ⟨e.live (x.2.2 w hw).1, e.grows.source (x.2.2 w hw).2⟩⟩) fun j hj d m _ h1 hm => ?_) fun all c1 ⟨h1, e1, l1, r1⟩ => ?_
  · have hj := listed_small hj
    refine then_spec (piece_ok W h1 hM hj (by simp at w0 ⊢; omega) ha.2 (by omega)) fun x d1 ⟨a1, b1, p1, q1⟩ => ?_
    refine then_spec (piece_ok W a1 hM hj (by simp at w2 ⊢; omega) hb.2 (by omega)) fun y d2 ⟨a2, b2, p2, q2⟩ => ?_
    refine then_spec (sources_ok W a2 hj (by omega)) fun u d3 ⟨a3, b3, p3, q3⟩ => ?_
    refine .ret ⟨a3.mono (by omega), b1.trans (b2.trans b3), ⟨(b2.trans b3).grows.pieced p1, b3.grows.pieced p2, fun w hw => ?_⟩, p3, q3⟩
    rcases List.mem_append.1 hw with hw | hw
    exacts [(b2.trans b3).live (q1 w hw), b3.live (q2 w hw)]
  have v := vec_val (l := all.map (·.1)) (by simp; omega)
  have four : ∀ x ∈ all.map (·.2), x.length = 4 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact (r1 i (l1 ▸ hi) hi).2.1
  suffices fin : ∀ joint c2, St M c2 (n + 520 * M) → Ext c1 c2 → Jointed c2 p a b joint → St M c2 (n + 520 * M) ∧ Ext c c2 ∧
      Dithered c2 p r b (all.flatMap (·.2)) ∧ Masked c2 p r a b ⟨vec (all.map (·.1)), joint⟩ by
    dsimp only
    split
    · rw [pure_bind]; exact .ret (fin none _ (h1.mono (by omega)) (.refl _) ⟨by simp; omega, by simp⟩)
    refine ite_spec (P := fun (x : Wire × Wire) d => St M d (n + 502 * M) ∧ Ext c1 d ∧ Source d.P x.1 .Residue (jointBits p a b + 8) .All ∧ Live d x.2 ∧
      Source d.P x.2 .Residue (jointBits p a b + 8) .All) (fun _ => ?_) (fun _ => ?_) fun ⟨x, y⟩ d ⟨a1, b1, p1, q1, s1⟩ => ?_
    · exact map_spec (source_ok W h1 (by omega) (.inr rfl) trivial) fun x d u => ⟨u.1.mono (by omega), u.2.1, u.2.2.2, u.2.2.1, u.2.2.2⟩
    · exact spec_mono (paired_ok W h1 (by omega)) fun ⟨x, d⟩ u => ⟨u.1.mono (by omega), u.2.1, u.2.2.2.1, u.2.2.2.2⟩
    · refine then_spec (P := fun g e => g = d ∧ e = d) (.ret ⟨rfl, rfl⟩) fun _ _ ⟨u, v⟩ => ?_
      subst u v
      refine then_spec (square_ok W a1 (by omega) q1 s1) fun u d2 ⟨a2, b2, p2, q2⟩ => ?_
      rw [pure_bind]
      refine .ret (fin (some (x, u)) _ (a2.mono (by omega)) (b1.trans b2) ⟨by simp; omega, ?_⟩)
      rintro _ ⟨⟩; exact ⟨b2.grows.source p1, p2, q2⟩
  refine fun joint c2 h2 e2 u => ⟨h2, e1.trans e2, ⟨?_, fun i hi => ?_⟩, by simp [v, l1, len], fun j hj => ?_, fun y hy w hw => ?_, u⟩
  · show (all.flatMap _).length = _
    rw [List.flatMap_def, List.length_flatten, List.sum_eq_card_nsmul _ 4 (List.forall_mem_map.2 four)]; simp [l1, len, Nat.mul_comm]
  · obtain ⟨hi', e'⟩ := flat_get (all.map (·.2)) 4 four i (by simpa [List.flatMap_def] using hi)
    have hi'' : i / 4 < all.length := by simpa using hi'
    have := (r1 (i / 4) (l1 ▸ hi'') hi'').2.2 (all.flatMap (·.2))[i] (by simpa [List.flatMap_def] using e')
    rw [signer_eq] at this
    exact ⟨e2.live this.1, e2.grows.source this.2⟩
  · have hj' : j < all.length := by simpa [v] using hj
    have := (r1 j (l1 ▸ hj') hj').1
    rw [signer_eq] at this
    simp only [v, List.getElem_map]
    exact ⟨e2.grows.pieced this.1, e2.grows.pieced this.2.1⟩
  · simp only [v] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact e2.live ((r1 i (l1 ▸ hi) hi).1.2.2 w hw)

theorem lower_ok {o terms preparers s} {x y : Option Fresh} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r)
    (hs : s < p.slots.val) (h : St (room p) c n) (hn : n + 580 * room p < 2 ^ 31)
    (hx : (x.isSome ↔ 0 < tally o 0 false) ∧ ∀ z ∈ x, Makes c.P p r 0 s (tally o 0 false) z ∧ ∀ w ∈ z.kept.val, Live c w)
    (hy : (y.isSome ↔ 0 < tally o 1 false) ∧ ∀ z ∈ y, Makes c.P p r 1 s (tally o 1 false) z ∧ ∀ w ∈ z.kept.val, Live c w) :
    lower p o r s x y c ⦃ l c' => St (room p) c' (n + 580 * room p) ∧ Ext c c' ∧ Lower c'.P p o r s l ∧ Alive c' l ⦄ := by
  have hp := ha.1
  obtain ⟨hM, -, m0, m1⟩ := hp.room hs
  obtain ⟨n0, n1⟩ := lanes_le hp ho hs
  obtain ⟨t0, t1⟩ := tally_most ha true
  have hT := hp.T_le
  have hd := hp.digits
  have k0 : tally o 0 true * placesIn p 0 s ≤ room p := le_trans (by gcongr; omega) m0
  have k1 : tally o 1 true * placesIn p 1 s ≤ room p := le_trans (by gcongr; exact t1.trans (by gcongr)) m1
  have g0 := hp.groups_le 0 hs
  have g1 := hp.groups_le 1 hs
  have st := hp.block_eq
  have p0 : 0 < lanes p o 0 s := by have := ha.2.2.1; simp only [lanes]; simp; omega
  have p1 : 0 < lanes p o 1 s := by have := ha.2.2.1; simp only [lanes]; simp; omega
  set M := room p
  unfold lower
  generalize ea : (if 0 < tally o 0 true ∧ p.form = .Exact then 3 * T p else 0) = na
  generalize eb : (if 0 < tally o 1 true then keeps p else 0) = nb
  have : na ≤ 27 := by rw [← ea]; split <;> omega
  have : nb ≤ 28 := by rw [← eb]; unfold keeps; split <;> omega
  have : na * (M + 1) ≤ 27 * (M + 1) := Nat.mul_le_mul_right _ ‹_›
  have : nb * (M + 1) ≤ 28 * (M + 1) := Nat.mul_le_mul_right _ ‹_›
  refine then_spec (range_ok na (M + 1) _ (fun i w c => Live c w ∧ Given c.P w .Bit (tally o 0 true * placesIn p 0 s) 0 (2 ^ signer r (i / 3))) h
    (by omega) (fun _ _ _ _ e a => ⟨e.live a.1, e.grows.given a.2⟩) fun i hi d m _ a b => ?_) fun first c1 ⟨h1, e1, l1, r1⟩ => ?_
  · have : signer r (i / 3) < 32 := hr.signer_lt (by rw [← ea] at hi; split at hi <;> omega)
    exact spec_mono (given_ok W a (by omega) (.inl rfl) (Nat.pow_lt_pow_right (by norm_num) this)) fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), u.2⟩
  refine then_spec (times_each nb (M + 1) _ (fun w c => Live c w ∧ Given c.P w .Bit (tally o 1 true * placesIn p 1 s) 0 0) h1 (by omega)
    (fun _ _ _ e a => ⟨e.live a.1, e.grows.given a.2⟩) fun d m _ a b =>
      spec_mono (given_ok W a (by omega) (.inl rfl) (by norm_num)) fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), u.2⟩) fun second c2 ⟨h2, e2, l2, r2⟩ => ?_
  refine ite_spec (P := fun (z : Option Masks × List Wire) d => St M d (n + 580 * M) ∧ Ext c2 d ∧ Dithered d p r (lanes p o 1 s) z.2 ∧
      (z.1.isSome ↔ p.form = .Exact) ∧ ∀ m ∈ z.1, Masked d p r (lanes p o 0 s) (lanes p o 1 s) m) (fun ex => ?_) (fun ex => ?_)
    fun ⟨ms, u⟩ c3 ⟨h3, e3, ⟨l3, r3⟩, i3, j3⟩ => ?_
  · exact map_spec (masks_ok W hp ex hr h2 hM ⟨p0, n0⟩ ⟨p1, n1⟩ (by omega)) fun z d v =>
      ⟨v.1.mono (by omega), v.2.1, v.2.2.1, by simpa, by rintro _ ⟨⟩; exact v.2.2.2⟩
  · have : 4 * T p * (2 * lanes p o 1 s + 3) ≤ 36 * (2 * M + 3) := Nat.mul_le_mul (by omega) (by omega)
    exact map_spec (range_ok (4 * T p) _ _ (fun i w c => Live c w ∧ Source c.P w .Bit (lanes p o 1 s) (own (signer r (i / 4)))) h2 (by omega)
      (fun _ _ _ _ e a => ⟨e.live a.1, e.grows.source a.2⟩) fun i hi d m _ a b => source_ok W a b (.inl rfl) (plain_own (hr.signer_lt (by omega))))
      fun z d v => ⟨v.1.mono (by omega), v.2.1, v.2.2, by simpa, by simp⟩
  have e := e1.trans (e2.trans e3)
  have v1 := vec_val (l := first) (by omega)
  have v2 := vec_val (l := second) (by omega)
  have v3 := vec_val (l := u) (by dsimp only at l3; omega)
  refine .ret ⟨h3, e, ⟨⟨?_, ?_⟩, ⟨hx.1, fun z hz => e.grows.makes (hx.2 z hz).1⟩, ⟨hy.1, fun z hz => e.grows.makes (hy.2 z hz).1⟩,
    ⟨first, second, by simp [lists, Array.make, v1, v2], ea ▸ l1, fun i hi => (e2.trans e3).grows.given (r1 i hi).2, eb ▸ l2,
      fun w hw => e3.grows.given (r2 w hw).2⟩, ?_, i3, fun m hm => let z := j3 m hm; ⟨z.1, z.2.1, z.2.2.2⟩⟩, fun z hz w hw => ?_, fun a ha w hw => ?_, ?_,
    fun m hm => (j3 m hm).2.2.1⟩
  · simp only [Array.make, Array.from_val, List.map_cons, List.map_nil, runs_pairs hp hs]; simp [size]
  · have := inSlot_length p (size p 0) s
    have := inSlot_length p (size p 1) s
    simp only [Array.make, Array.from_val, nats, List.map_cons, List.map_nil]
    rw [word_val, word_val] <;> simp only [placesIn, size] at * <;> simp at * <;> omega
  · simp only [v3]; exact ⟨l3, fun i hi => (r3 i hi).2⟩
  · simp only [List.mem_append, Option.mem_toList] at hz
    rcases hz with hz | hz; exacts [e.live ((hx.2 z hz).2 w hw), e.live ((hy.2 z hz).2 w hw)]
  · simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [v1] at hw; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (e2.trans e3).live (r1 i hi).1
    · rw [v2] at hw; exact e3.live (r2 w hw).1
  · simp only [v3]; intro w hw; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (r3 i hi).1

end Refine.NunatakCores.Proof
