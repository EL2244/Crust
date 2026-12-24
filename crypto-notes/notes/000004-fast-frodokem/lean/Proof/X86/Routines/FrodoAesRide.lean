import Proof.X86.Routines.FrodoAesRideLists
import Proof.X86.Routines.FrodoAesStart

/-!
# The interleaved Keccak, the sponge that rides in the routines `frodo_aes_*`

`aes_ride_run` is five steps of a variant with a round of Keccak between them, from the lists of
`FrodoAesRideLists.lean`, and the lemmas `aes_rider_*` are what keeps and what ends the sponge.
-/

namespace FrodoAsm.X86

open Frodo Keccak Arm

/-- What the sponge writes: the records, the blocks and the frame. -/
def aes_call.ridden (c : aes_call) : List (BitVec 64 × Nat) :=
  [(c.scratch, 5248), (c.xout, c.blocks * c.rate), (c.sp - 144#64, 144)]

/-- Five of the six pairs of written regions are apart: all but the output and the frame. -/
theorem ride_apart {c : aes_call} (hc : c.ok) :
    no_overlap (c.xout, c.blocks * c.rate) (c.out, 16 * c.n) ∧
    no_overlap (c.scratch, 30976 + 16 * c.n) (c.out, 16 * c.n) ∧
    no_overlap (c.xout, c.blocks * c.rate) (c.scratch, 30976 + 16 * c.n) ∧
    no_overlap (c.xout, c.blocks * c.rate) (c.sp - 144#64, 144) ∧
    no_overlap (c.scratch, 30976 + 16 * c.n) (c.sp - 144#64, 144) := by
  have h := hc.written
  simp only [aes_call.ws, List.pairwise_cons, List.forall_mem_cons] at h
  exact ⟨no_overlap_symm h.1.1, no_overlap_symm h.1.2.1, h.2.1.1, h.2.1.2.1, h.2.2.1.1⟩

/-- Two parts of one region. -/
theorem ride_parts (a : BitVec 64) {j l i k : Nat} (h : (j + l ≤ i ∨ i + k ≤ j) ∧
    j + l ≤ 2 ^ 64 ∧ i + k ≤ 2 ^ 64) :
    no_overlap (a + BitVec.ofNat 64 j, l) (a + BitVec.ofNat 64 i, k) :=
  io_part_outside a h.1 h.2.1 h.2.2 _ List.mem_cons_self

/-- A region outside two regions. -/
theorem ride_two {r a b : BitVec 64 × Nat} (ha : no_overlap r a) (hb : no_overlap r b) :
    ∀ q ∈ [a, b], no_overlap r q :=
  List.forall_mem_cons.2 ⟨ha, List.forall_mem_singleton.2 hb⟩

/-- Two offsets are one. -/
theorem ride_add (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Stores outside the words of the sponge keep its state. -/
theorem aes_rider_kept {c : aes_call} (hc : c.ok) {A : List (BitVec 64)} {g : Nat} {p : BitVec 64}
    {m m' : Memory} {rs : List (BitVec 64 × Nat)} (h : aes_rider c A g p m)
    (hm : agrees_outside rs m m')
    (h1 : ∀ o, 208 * (g % 24) ≤ o ∧ o + 8 ≤ 208 * (g % 24) + 200 ∨ o % 208 = 200 ∧ o < 4992 →
      ∀ q ∈ rs, no_overlap (c.scratch + BitVec.ofNat 64 o, 8) q)
    (h2 : ∀ q ∈ rs, no_overlap (c.xout, g / 24 * c.rate) q)
    (h3 : c.site.slot m' 11 = c.site.slot m 11) (h4 : c.site.slot m' 12 = c.site.slot m 12) :
    aes_rider c A g p m' := by
  refine ⟨h.pointer, fun l hl => ?_, fun r hr => ?_, fun b l hb hl => ?_, h3.trans h.next,
    h4.trans h.rate⟩
  · rw [load64_of_agrees_outside hm _ (h1 _ (by omega)), h.state l hl]
  · rw [load64_of_agrees_outside hm _ (h1 _ (by omega)), h.constants r hr]
  · rw [load64_of_agrees_outside_offset hm h2, h.blocks b l hb hl]
    rcases hc.rate with e | e <;> rw [e] at hl ⊢ <;> omega

/-- Stores to the regions of a variant keep the state of the sponge. -/
theorem aes_rider_own {c : aes_call} (hc : c.ok) {A : List (BitVec 64)} {g : Nat}
    (hg : g ≤ 24 * c.blocks) {p : BitVec 64} {m m' : Memory} (h : aes_rider c A g p m)
    (hm : agrees_outside c.own m m') : aes_rider c A g p m' := by
  obtain ⟨a1, a2, a3, -, -⟩ := ride_apart hc
  have hb : g / 24 * c.rate ≤ c.blocks * c.rate := Nat.mul_le_mul_right _ (by omega)
  have hs := slot_of_agrees c.site hm (aes_own_apart hc)
  refine aes_rider_kept hc h hm (fun o ho => ?_) ?_ (hs 11 (show 11 < 18 by decide))
    (hs 12 (show 12 < 18 by decide))
  all_goals refine ride_two ?_ ?_
  · exact no_overlap_offset a2 _ _ (by omega)
  · exact ride_parts _ (by omega)
  · exact no_overlap_prefix a1 _ hb
  · exact no_overlap_part_right (no_overlap_prefix a3 _ hb) 5248 _ (by omega)

/-- A store to a word of the frame. -/
theorem ride_store (s : site) (m : Memory) (k : Nat) (x : BitVec 64) :
    agrees_outside [(s.base + BitVec.ofNat 64 (8 * k), 8)] m (s.store m k x) :=
  agrees_outside_frame_write64_zero (agrees_outside_refl _ _) x (Nat.le_refl 8)

/-- A store to another word of the frame keeps the state of the sponge. -/
theorem aes_rider_store {c : aes_call} (hc : c.ok) {A : List (BitVec 64)} {g : Nat}
    (hg : g ≤ 24 * c.blocks) {p : BitVec 64} {m : Memory} (h : aes_rider c A g p m) {k : Nat}
    (hk : k < 18 ∧ k ≠ 11 ∧ k ≠ 12) (x : BitVec 64) : aes_rider c A g p (c.site.store m k x) := by
  obtain ⟨-, -, -, a4, a5⟩ := ride_apart hc
  have hb : g / 24 * c.rate ≤ c.blocks * c.rate := Nat.mul_le_mul_right _ (by omega)
  refine aes_rider_kept hc h (ride_store c.site m k x) (fun o ho => ?_) ?_ ?_ ?_
  · exact List.forall_mem_singleton.2
      (no_overlap_part_right (no_overlap_offset a5 _ _ (by omega)) _ _ (by omega))
  · exact List.forall_mem_singleton.2
      (no_overlap_part_right (no_overlap_prefix a4 _ hb) _ _ (by omega))
  all_goals rw [slot_store _ _ _ (by omega) (by decide), ite_eq_right (by omega)]

/-- After the last round the blocks are the output of the sponge. -/
theorem aes_rider_done {c : aes_call} (hc : c.ok) {A : List (BitVec 64)} {p : BitVec 64}
    {m : Memory} (h : aes_rider c A (24 * c.blocks) p m) :
    load_list c.xout (c.blocks * c.rate) m = squeezed A c.rate (c.blocks * c.rate) := by
  obtain ⟨rw, e⟩ : ∃ rw, c.rate = 8 * rw := ⟨c.rate / 8, by have := hc.rate; omega⟩
  have hb := h.blocks
  rw [e] at hb ⊢
  rw [Nat.mul_comm c.blocks]
  refine squeezed_of_memory fun k l hk hl => ?_
  rw [← hb k l (by omega) (by omega), Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k]

/-- A list whose events are inside parts of the regions. -/
theorem ride_sub {s : site} {rr ws rr0 ws0 : List (BitVec 64 × Nat)} {is : List instruction}
    {v : wide_state} {R : wide_state → Prop} (hev : ride_grown rr0 ws0 v.ev (wide_run is v).ev)
    (hr : regions_within rr0 rr) (hw : regions_within ws0 ws)
    (hno : ∀ r ∈ ws0, no_overlap (s.base, 8 * s.size) r)
    (hR : agrees_outside ws0 v.mem (wide_run is v).mem → R (wide_run is v)) :
    reaches s rr ws (.run is) v R := by
  obtain ⟨evs, h1, h2⟩ := hev
  exact reaches_imp (reaches_within (fun _ h => trace_within_within h hr hw)
    (reaches_run ws0 h1 h2 (fun r h => ⟨h, hno r h⟩) hR)) fun _ _ h => h.1

/-- The words of a block: the last record goes to the first and to the block at `q`. -/
theorem ride_words_run {c : aes_call} (hc : c.ok) {b o1 o2 : Nat} (hb : b < c.blocks)
    {T : List (BitVec 64)} {q : BitVec 64} (hq : q = c.xout + BitVec.ofNat 64 (b * c.rate))
    {p : prog} {R : wide_state → Prop} (v : wide_state) (h14 : v.regs 14#4 = c.scratch)
    (h13 : v.regs 13#4 = q) (h9 : v.regs 9#4 = BitVec.ofNat 64 c.rate)
    (hT : ride_holds (c.scratch + 4992#64) T v.mem)
    (hp : ∀ w : wide_state, (∀ r ∈ [4#4, 9#4, 13#4, 14#4], w.regs r = v.regs r) →
      agrees_outside [(c.scratch, 200), (q, c.rate)] v.mem w.mem → ride_holds c.scratch T w.mem →
      (∀ l, 8 * l < c.rate → load64 (q + BitVec.ofNat 64 (8 * l)) w.mem = nth l T) →
      reaches c.site c.rr c.ridden p w R) :
    reaches c.site c.rr c.ridden
      (.seq (.run frodo_ride_copy) <| .seq (.skip true o1 o2 <| .run frodo_ride_more) p) v R := by
  obtain ⟨-, -, a3, a4, a5⟩ := ride_apart hc
  have hle : b * c.rate + c.rate ≤ c.blocks * c.rate := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hb
  have hrate := hc.rate
  have n1 : no_overlap (c.scratch, 5248) (q, c.rate) := hq ▸ no_overlap_part_right
    (no_overlap_prefix (no_overlap_symm a3) _ (by omega)) _ _ hle
  have n2 : no_overlap (c.sp - 144#64, 144) (q, c.rate) :=
    hq ▸ no_overlap_part_right (no_overlap_symm a4) _ _ hle
  have hr : regions_within [(c.scratch, 5248)] c.rr :=
    regions_within_cons 0 (.tail _ (.tail _ (.tail _ (.head _)))) (BitVec.add_zero _).symm
      (by omega) (regions_within_nil _)
  obtain ⟨e1, z1⟩ := ride_copy_events v h14 h13 (no_overlap_prefix_right n1 _ (by omega))
  obtain ⟨s1, w1⟩ := ride_copy_run v h14 h13 (no_overlap_prefix_right n1 _ (by omega)) hT
  have kp : ∀ r ∈ [4#4, 9#4, 13#4, 14#4],
      frodo_ride_copy.all (fun i => (wide_op i).keeps_gpr r) = true ∧
      frodo_ride_more.all (fun i => (wide_op i).keeps_gpr r) = true := by decide +kernel
  refine reaches_seq (M := fun w => (∀ r ∈ [4#4, 9#4, 13#4, 14#4], w.regs r = v.regs r) ∧
    agrees_outside [(c.scratch, 200), (q, c.rate)] v.mem w.mem ∧
    w.zf = some (decide (v.regs 9#4 = 168#64)) ∧ ride_holds c.scratch T w.mem ∧
    ∀ l, l < 17 → load64 (q + BitVec.ofNat 64 (8 * l)) w.mem = nth l T)
    (ride_sub e1 hr ?_ ?_ fun h => ⟨fun r hr => wide_run_keeps_gpr (kp r hr).1 v,
      agrees_outside_append_prefix_le (pre := [_]) (post := []) h (by omega), z1, s1, w1⟩) ?_
  · exact regions_within_cons 0 (.head _) (BitVec.add_zero _).symm (by omega) <|
      regions_within_cons _ (.tail _ (.head _)) hq (by omega) (regions_within_nil _)
  · exact ride_two (no_overlap_prefix_right (no_overlap_symm a5) _ (by omega))
      (no_overlap_prefix_right n2 _ (by omega))
  clear e1 z1 s1 w1
  rintro w - ⟨k1, m1, z1, s1, w1⟩
  rw [h9] at z1
  rcases hrate with e | e <;> rw [e] at z1
  · exact reaches_seq (M := (· = w.jump _ _)) (reaches_over z1 rfl) <| by
      rintro _ - rfl
      exact hp _ k1 m1 s1 fun l hl => w1 l (by omega)
  rw [e] at n1 n2 hle
  obtain ⟨e2, w2⟩ := ride_more_run (w.jump (c.site.at o1) (c.site.at o1))
    ((k1 _ (by decide)).trans h14) ((k1 _ (by decide)).trans h13) n1 s1
  refine reaches_seq (M := fun y => (∀ r ∈ [4#4, 9#4, 13#4, 14#4], y.regs r = w.regs r) ∧
    agrees_outside [(q + 136#64, 32)] w.mem y.mem ∧
    ∀ l, l < 4 → load64 (q + BitVec.ofNat 64 (8 * (17 + l))) y.mem = nth (17 + l) T)
    (reaches_into z1 (ride_sub e2 hr ?_ ?_
      fun h => ⟨fun r hr => wide_run_keeps_gpr (kp r hr).2 _, h, w2⟩)) ?_
  · exact regions_within_cons (b * c.rate + 136) (.tail _ (.head _)) (by rw [hq, ride_add])
      (by rw [e]; omega) (regions_within_nil _)
  · exact List.forall_mem_singleton.2 (no_overlap_part_right n2 136 _ (by omega))
  clear e2 w2
  rintro y - ⟨k2, m2, w2⟩
  refine hp _ (fun r hr => (k2 r hr).trans (k1 r hr))
    (agrees_outside_trans m1 (agrees_outside_mono (rs := [(q, c.rate)])
      (agrees_outside_append_part_le (pre := []) (post := []) m2 (by omega))
      fun _ h => .tail _ h)) (fun l hl => ?_) fun l hl => ?_
  · rw [load64_of_agrees_outside m2 _ (List.forall_mem_singleton.2
      (no_overlap_of_regions n1 rfl rfl (by omega) (by omega))), s1 l hl]
  · by_cases h : l < 17
    · rw [load64_of_agrees_outside_part m2 _ (by omega) (by omega) (by omega), w1 l h]
    · have := w2 (l - 17) (by omega)
      rwa [show 17 + (l - 17) = l by omega] at this

/-- The end of a permutation. -/
theorem ride_block_run {c : aes_call} (hc : c.ok) {A : List (BitVec 64)} {g o1 o2 : Nat}
    {s : BitVec 5} (hg : g < 24 * c.blocks) (hlast : g % 24 = 23) {p : BitVec 64} (v : wide_state)
    (h14 : v.regs 14#4 = c.scratch) (h4 : v.regs 4#4 = c.sp - 144#64)
    (hr : aes_rider c A g p v.mem)
    (hT : ride_holds (c.scratch + 4992#64) (iter_p A (g / 24 + 1)) v.mem) :
    reaches c.site c.rr c.ridden (aes_block s o1 o2) v fun w =>
      aes_rider c A (g + 1) (w.regs 6#4) w.mem := by
  obtain ⟨-, -, a3, a4, a5⟩ := ride_apart hc
  have hb : g / 24 < c.blocks := by omega
  have hle : g / 24 * c.rate + c.rate ≤ c.blocks * c.rate :=
    Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hb
  have hsz : c.blocks * c.rate ≤ 159 * 168 :=
    Nat.mul_le_mul (by have := hc.size; omega) (by have := hc.rate; omega)
  have hfr : (c.site.base, 8 * c.site.size) ∈ c.rr :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  refine reaches_get h4 (show 11 < 18 by decide) hfr (reaches_get h4 (show 12 < 18 by decide) hfr
    (ride_words_run hc hb rfl _ h14 hr.next hr.rate hT fun w k1 m1 s1 w1 => ?_))
  have k4 : w.regs 4#4 = c.sp - 144#64 := (k1 _ (by decide)).trans h4
  have k9 : w.regs 9#4 = _ := (k1 _ (by decide)).trans hr.rate
  have k13 : w.regs 13#4 = _ := (k1 _ (by decide)).trans hr.next
  have k14 : w.regs 14#4 = c.scratch := (k1 _ (by decide)).trans h14
  replace m1 : agrees_outside _ v.mem w.mem := m1
  refine reaches_seq (M := (· = wide_run frodo_ride_next w))
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => rfl) ?_
  rintro _ - rfl
  refine reaches_put_last k4 (show 11 < 18 by decide) (.tail _ (.tail _ (.head _))) ?_
  show aes_rider c A (g + 1) (w.regs 14#4) (c.site.store w.mem 11 (w.regs 13#4 + w.regs 9#4))
  have e0 : (g + 1) % 24 = 0 := by omega
  have e1 : (g + 1) / 24 = g / 24 + 1 := by omega
  have m2 := ride_store c.site w.mem 11 (w.regs 13#4 + w.regs 9#4)
  have f1 : ∀ o, o < 4992 → load64 (c.scratch + BitVec.ofNat 64 o)
      (c.site.store w.mem 11 _) = load64 (c.scratch + BitVec.ofNat 64 o) w.mem :=
    fun o ho => load64_of_agrees_outside m2 _ (List.forall_mem_singleton.2
      (no_overlap_of_regions a5 rfl rfl (by omega) (by omega)))
  refine ⟨?_, fun l hl => ?_, fun r hr' => ?_, fun b l hb hl => ?_, ?_, ?_⟩
  · rw [e0, k14, Nat.mul_zero, BitVec.add_zero]
  · rw [e0, e1, Nat.mul_zero, Nat.zero_add, f1 _ (by omega), s1 l hl, keccak]
  · rw [f1 _ (by omega), load64_of_agrees_outside m1, hr.constants r hr']
    exact ride_two (no_overlap_symm (no_overlap_prefix_of_le (by omega) (by omega)))
      (no_overlap_of_regions (no_overlap_symm a3) rfl rfl (by omega) hle)
  · have hl8 : 8 * l + 8 ≤ c.rate := by have := hc.rate; omega
    have hbl : b * c.rate + c.rate ≤ g / 24 * c.rate + c.rate :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    rw [load64_of_agrees_outside m2 _ (List.forall_mem_singleton.2
      (no_overlap_of_regions a4 rfl rfl (by omega) (by omega)))]
    by_cases h : b = g / 24
    · rw [h, ← ride_add, w1 l hl]
    · have hlt : b * c.rate + c.rate ≤ g / 24 * c.rate :=
        Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ (by omega)
      rw [load64_of_agrees_outside m1, hr.blocks b l (by omega) hl]
      exact ride_two
        (no_overlap_of_regions a3 rfl (BitVec.add_zero _).symm (by omega) (by omega))
        (ride_parts _ (by omega))
  · rw [slot_store _ _ _ (by decide) (by decide), ite_eq_left rfl, k13, k9, e1, ride_add, Nat.succ_mul]
  · rw [slot_store _ _ _ (by decide) (by decide), ite_eq_right (by decide),
      slot_of_agrees c.site m1 _ 12 (show 12 < 18 by decide), hr.rate]
    exact ride_two (no_overlap_prefix_right (no_overlap_symm a5) _ (by omega))
      (no_overlap_part_right (no_overlap_symm a4) _ _ hle)

/-- What holds inside a round, before step `i` and row `k`: `e` is `r15`, `f` the frame, and `E`
holds of the registers. -/
structure ride_at (c : aes_call) (A : List (BitVec 64)) (g : Nat)
    (J : Nat → (BitVec 5 → BitVec 512) → Memory → Prop) (x : Nat → BitVec 64) (e : BitVec 64)
    (f : Nat → BitVec 64) (i k : Nat) (E : (BitVec 4 → BitVec 64) → Prop) (v : wide_state) :
    Prop where
  form : J i v.zmm v.mem
  regs : v.regs 7#4 = x i ∧ v.regs 14#4 = c.scratch ∧ v.regs 4#4 = c.sp - 144#64 ∧ v.regs 15#4 = e
  /-- The sponge before the round. -/
  rider : aes_rider c A g (v.regs 6#4) v.mem
  /-- The rows that are written. -/
  rows : ∀ l, l < 5 * k →
    load64 (c.scratch + BitVec.ofNat 64 (208 * (g % 24) + 208 + 8 * l)) v.mem =
      nth l (keccak (g % 24 + 1) (iter_p A (g / 24)))
  slots : ∀ k, k < 18 → c.site.slot v.mem k = f k
  /-- The lanes in registers. -/
  extra : E v.regs

section round
variable {c : aes_call} (hc : c.ok) {A : List (BitVec 64)} {g : Nat} (hg : g < 24 * c.blocks)
  {J : Nat → (BitVec 5 → BitVec 512) → Memory → Prop} {x : Nat → BitVec 64} {e : BitVec 64}
  {f : Nat → BitVec 64} {i k : Nat} {E : (BitVec 4 → BitVec 64) → Prop} {v : wide_state}
  {q : prog} {R : wide_state → Prop}
include hc hg

/-- A step of the variant. -/
theorem ride_step {step : prog}
    (hstep : ∀ (i : Nat) (v : wide_state), i < 5 → J i v.zmm v.mem → v.regs 7#4 = x i →
      v.regs 14#4 = c.scratch → reaches c.site c.rr c.own step v fun w =>
        J (i + 1) w.zmm w.mem ∧ w.regs = upd v.regs 7#4 (x (i + 1)))
    (h : ride_at c A g J x e f i k E v) (hi : i < 5 ∧ k ≤ 5)
    (hE : ∀ r y, E r → E (upd r 7#4 y))
    (hq : ∀ w, ride_at c A g J x e f (i + 1) k E w → reaches c.site c.rr c.ws q w R) :
    reaches c.site c.rr c.ws (.seq step q) v R := by
  obtain ⟨-, a2, -, -, -⟩ := ride_apart hc
  refine reaches_seq (reaches_within (aes_own_within hc)
    (hstep i v hi.1 h.form h.regs.1 h.regs.2.1)) fun w _ ⟨⟨hJ, hr⟩, hm⟩ => hq w ?_
  refine ⟨hJ, hr ▸ ⟨rfl, h.regs.2⟩, hr ▸ aes_rider_own hc (Nat.le_of_lt hg) h.rider hm,
    fun l hl => ?_, fun j hj => (slot_of_agrees c.site hm (aes_own_apart hc) j hj).trans
      (h.slots j hj), hr ▸ hE _ _ h.extra⟩
  rw [load64_of_agrees_outside hm, h.rows l hl]
  exact ride_two (no_overlap_offset a2 _ _ (by omega)) (ride_parts _ (by omega))

variable (hJ : ∀ i z m m', agrees_outside c.ridden m m' → J i z m → J i z m')
include hJ

/-- A list of the round, which writes row `k` of the next record at most. -/
theorem ride_list {is : List instruction} (h : ride_at c A g J x e f i k E v) (hk : k < 5)
    (hev : ride_grown [(v.regs 6#4, 208)] [(v.regs 6#4 + BitVec.ofNat 64 (208 + 40 * k), 40)] v.ev
      (wide_run is v).ev)
    (hgpr : ∀ r ∈ [4#4, 6#4, 7#4, 14#4, 15#4], is.all (fun i => (wide_op i).keeps_gpr r) = true)
    (hvec : ∀ r, is.all (fun i => (wide_op i).keeps_vec r) = true)
    (hq : ride_at c A g J x e f i k (fun _ => True) (wide_run is v) →
      reaches c.site c.rr c.ws q (wide_run is v) R) :
    reaches c.site c.rr c.ws (.seq (.run is) q) v R := by
  obtain ⟨-, -, a3, -, a5⟩ := ride_apart hc
  have hb : g / 24 * c.rate ≤ c.blocks * c.rate := Nat.mul_le_mul_right _ (by omega)
  have kp := fun r hr => wide_run_keeps_gpr (hgpr r hr) v
  rw [h.rider.pointer, ride_add] at hev
  have hno := List.forall_mem_singleton.2 (no_overlap_part_right (no_overlap_symm a5)
    (208 * (g % 24) + (208 + 40 * k)) 40 (by omega))
  refine reaches_seq (M := fun w => w = wide_run is v ∧ agrees_outside _ v.mem w.mem)
    (ride_sub hev (regions_within_cons _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl (by omega)
      (regions_within_nil _)) (regions_within_cons _ (.tail _ (.tail _ (.head _))) rfl (by omega)
      (regions_within_nil _)) hno fun hm => ⟨rfl, hm⟩) ?_
  rintro _ - ⟨rfl, hm⟩
  have hs := slot_of_agrees c.site hm hno
  refine hq ⟨?_, ?_, ?_, fun l hl => ?_, fun j hj => (hs j hj).trans (h.slots j hj), trivial⟩
  · rw [show (wide_run is v).zmm = v.zmm from funext fun r => wide_run_keeps_vec (hvec r) v]
    exact hJ _ _ _ _ (agrees_outside_mono (agrees_outside_append_part_le (pre := []) (post := [])
      (n := 5248) hm (by omega)) fun _ h => List.mem_singleton.1 h ▸ .head _) h.form
  · rw [kp _ (by decide), kp _ (by decide), kp _ (by decide), kp _ (by decide)]
    exact h.regs
  · rw [kp _ (by decide)]
    exact aes_rider_kept hc h.rider hm
      (fun o ho => List.forall_mem_singleton.2 (ride_parts _ (by omega)))
      (List.forall_mem_singleton.2 (no_overlap_part_right (no_overlap_prefix a3 _ hb) _ _
        (by omega))) (hs 11 (show 11 < 18 by decide)) (hs 12 (show 12 < 18 by decide))
  · rw [load64_of_agrees_outside_part hm _ (by omega) (by omega) (by omega), h.rows l hl]

omit hc hg hJ in
/-- The record that the round reads. -/
theorem ride_at.holds (h : ride_at c A g J x e f i k E v) :
    ride_holds (v.regs 6#4) (keccak (g % 24) (iter_p A (g / 24))) v.mem := fun l hl => by
  rw [h.rider.pointer, ride_add, h.rider.state l hl]

theorem ride_theta (h : ride_at c A g J x e f i 0 E v)
    (hq : ∀ w, ride_at c A g J x e f i 0 (ride_d (keccak (g % 24) (iter_p A (g / 24)))) w →
      reaches c.site c.rr c.ws q w R) :
    reaches c.site c.rr c.ws (.seq (.run frodo_ride_theta) q) v R :=
  have t := ride_theta_run v rfl h.holds
  ride_list hc hg hJ h (by decide) t.1 (by decide +kernel) (by decide +kernel) fun h' =>
    hq _ { h' with extra := t.2 }

omit hc hg hJ in
/-- The lists of the rows keep the pointers, the vector registers and `D`. -/
theorem ride_rows_keep : ∀ y, y < 5 → ∀ is ∈ [ride_rho y, ride_chi y],
    (∀ r ∈ [4#4, 6#4, 7#4, 14#4, 15#4], is.all (fun i => (wide_op i).keeps_gpr r) = true) ∧
    (∀ r, is.all (fun i => (wide_op i).keeps_vec r) = true) ∧
    ∀ r ∈ [8#4, 9#4, 10#4, 11#4, 12#4], is.all (fun i => (wide_op i).keeps_gpr r) = true := by
  intro y hy is his
  refine ⟨?_, ?_, ?_⟩ <;> revert y is <;> decide +kernel

omit hc hg hJ in
/-- A list that keeps the five registers keeps `D`. -/
theorem ride_d_kept {S : List (BitVec 64)} {is : List instruction} (h : ride_d S v.regs)
    (hk : ∀ r ∈ [8#4, 9#4, 10#4, 11#4, 12#4], is.all (fun i => (wide_op i).keeps_gpr r) = true) :
    ride_d S (wide_run is v).regs := by
  have kp := fun r hr => wide_run_keeps_gpr (hk r hr) v
  rwa [ride_d, kp _ (by decide), kp _ (by decide), kp _ (by decide), kp _ (by decide),
    kp _ (by decide)]

/-- `ρ` and `π` of row `k`. -/
theorem ride_rho_step {S : List (BitVec 64)} (hS : S = keccak (g % 24) (iter_p A (g / 24)))
    (h : ride_at c A g J x e f i k (ride_d S) v) (hk : k < 5)
    (hq : ∀ w, ride_at c A g J x e f i k (fun r => ride_d S r ∧ ride_b S k r) w →
      reaches c.site c.rr c.ws q w R) :
    reaches c.site c.rr c.ws (.seq (.run (ride_rho k)) q) v R :=
  have t := ride_rho_run hk v rfl (hS ▸ h.holds) h.extra
  have u := ride_rows_keep k hk _ (.head _)
  ride_list hc hg hJ h hk t.1 u.1 u.2.1 fun h' =>
    hq _ { h' with extra := ⟨ride_d_kept h.extra u.2.2, t.2⟩ }

/-- `χ` and `ι` of row `k`. -/
theorem ride_chi_step {S : List (BitVec 64)} (hS : S = keccak (g % 24) (iter_p A (g / 24)))
    (h : ride_at c A g J x e f i k (fun r => ride_d S r ∧ ride_b S k r) v) (hk : k < 5)
    (hq : ∀ w, ride_at c A g J x e f i (k + 1) (ride_d S) w → reaches c.site c.rr c.ws q w R) :
    reaches c.site c.rr c.ws (.seq (.run (ride_chi k)) q) v R := by
  have t := ride_chi_run (t := g % 24) hk v rfl (by
    rw [h.rider.pointer, ride_add, h.rider.constants _ (by omega)]) h.extra.2
  have u := ride_rows_keep k hk _ (.tail _ (.head _))
  refine ride_list hc hg hJ h hk t.1 u.1 u.2.1 fun h' =>
    hq _ { h' with extra := ride_d_kept h.extra.1 u.2.2, rows := fun l hl => ?_ }
  by_cases hl' : l < 5 * k
  · exact h'.rows l hl'
  · have := t.2 (l - 5 * k) (by omega)
    rw [h.rider.pointer, ride_add, show 5 * k + (l - 5 * k) = l by omega, hS] at this
    rw [keccak, ← this, show 208 * (g % 24) + 208 + 8 * l =
      208 * (g % 24) + (208 + 40 * k + 8 * (l - 5 * k)) by omega]

omit hc hg hJ in
/-- The end of a permutation keeps `rdi`, `rsp`, `r14`, `r15` and the vector registers but `s`. -/
theorem ride_block_keeps (s : BitVec 5) (o1 o2 : Nat) :
    (∀ r ∈ [7#4, 4#4, 14#4, 15#4], (aes_block s o1 o2).keeps_gpr r = true) ∧
      ∀ r, r ≠ s → (aes_block s o1 o2).keeps_vec r = true := by
  simp only [aes_block, prog.keeps_gpr, prog.keeps_vec]
  refine ⟨by decide +kernel, fun r hr => ?_⟩
  rw [bne_iff_ne.2 hr]
  clear hr
  revert r
  decide +kernel

theorem ride_end {s : BitVec 5} {o1 o2 o3 o4 : Nat}
    (hs : ∀ z m a, J 5 z m → J 5 (upd z s a) m) (h : ride_at c A g J x e f 5 5 E v) :
    reaches c.site c.rr c.ws (.seq (.run frodo_ride_end) <|
      .seq (.skip true o1 o2 (aes_block s o3 o4)) <| .run frodo_aes_compare) v fun w =>
      J 5 w.zmm w.mem ∧ aes_rider c A (g + 1) (w.regs 6#4) w.mem ∧ w.regs 7#4 = x 5 ∧
      w.regs 4#4 = c.sp - 144#64 ∧ w.regs 14#4 = c.scratch ∧ w.regs 15#4 = e ∧
      w.zf = some (decide (x 5 = e)) ∧ ∀ k, k < 18 → k ≠ 11 → c.site.slot w.mem k = f k := by
  refine reaches_seq (M := fun u => u.regs 6#4 = v.regs 6#4 + 208#64 ∧
      u.zf = some (decide (v.regs 6#4 + 208#64 = v.regs 14#4 + 4992#64)) ∧ u.zmm = v.zmm ∧
      u.mem = v.mem ∧ u.regs 7#4 = v.regs 7#4 ∧ u.regs 14#4 = v.regs 14#4 ∧
      u.regs 4#4 = v.regs 4#4 ∧ u.regs 15#4 = v.regs 15#4)
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
  rintro u - ⟨h6, hz, hv, hm, h7, h14, h4, h15⟩
  obtain ⟨hj, ⟨r7, r14, r4, r15⟩, hr, hrows, hf, -⟩ := h
  rw [r7] at h7
  rw [r14] at h14 hz
  rw [r4] at h4
  rw [r15] at h15
  rw [hr.pointer, ride_add] at h6 hz
  rw [← hv] at hj
  rw [← hm] at hj hr hrows hf
  replace hz : u.zf = some (decide (g % 24 = 23)) := by
    have key : ∀ t, t < 24 → (BitVec.ofNat 64 (208 * t + 208) = 4992#64 ↔ t = 23) := by decide
    rw [hz, Option.some.injEq, decide_eq_decide, BitVec.add_right_inj,
      key _ (Nat.mod_lt _ (by decide))]
  refine reaches_seq (M := fun w => J 5 w.zmm w.mem ∧ aes_rider c A (g + 1) (w.regs 6#4) w.mem ∧
      w.regs 7#4 = x 5 ∧ w.regs 4#4 = c.sp - 144#64 ∧ w.regs 14#4 = c.scratch ∧ w.regs 15#4 = e ∧
      ∀ k, k < 18 → k ≠ 11 → c.site.slot w.mem k = f k) ?_ fun w _ ⟨j, r, a, b, c, d, s⟩ =>
    reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => ⟨j, r, a, b, c, d, a ▸ d ▸ rfl, s⟩
  by_cases hlast : g % 24 = 23
  · rw [decide_eq_true hlast] at hz
    have kp := ride_block_keeps s o3 o4
    refine reaches_into hz (reaches_imp (reaches_within (fun _ hin => trace_within_within hin
      (regions_within_of_mem fun _ h => h) (regions_within_cons 0 (.tail _ (.tail _ (.head _)))
        (BitVec.add_zero _).symm (by omega) (regions_within_of_mem (by simp [aes_call.ws]))))
      (ride_block_run hc hg hlast _ h14 h4 hr fun l hl => ?_)) fun w hw ⟨r, hm⟩ =>
      ⟨?_, r, (runs_keeps_gpr hw (kp.1 _ (by decide))).trans h7,
        (runs_keeps_gpr hw (kp.1 _ (by decide))).trans h4,
        (runs_keeps_gpr hw (kp.1 _ (by decide))).trans h14,
        (runs_keeps_gpr hw (kp.1 _ (by decide))).trans h15, fun k hk hk' =>
        (runs_keeps_slot hw (show 18 ≤ 512 by decide) hk
          (by simpa [aes_block, prog.keeps_slot])).trans (hf k hk)⟩)
    · have := hrows l hl
      rw [hlast] at this
      rwa [ride_add, iter_p, keccak_f_eq]
    · rw [show w.zmm = upd u.zmm s (w.zmm s) from funext fun r =>
        if e : r = s then e ▸ (upd_same ..).symm
        else (runs_keeps_vec hw (kp.2 r e)).trans (upd_ne _ _ _ _ e).symm]
      exact hs _ _ _ (hJ _ _ _ _ hm hj)
  · rw [decide_eq_false hlast] at hz
    have e0 : (g + 1) % 24 = g % 24 + 1 := by omega
    have e1 : (g + 1) / 24 = g / 24 := by omega
    refine reaches_over hz ⟨hj, ⟨?_, fun l hl => ?_, hr.constants, e1 ▸ hr.blocks, e1 ▸ hr.next,
      hr.rate⟩, h7, h4, h14, h15, fun k hk _ => hf k hk⟩
    · rw [e0]
      exact h6
    · rw [e0, e1]
      exact hrows l hl

end round

/-- Five steps and a round. `J i` holds before step `i` of the five, at which `rdi` is `x i`. -/
theorem aes_ride_run {c : aes_call} (hc : c.ok) {A : List (BitVec 64)} (_hA : A.length = 25)
    {g : Nat} (hg : g < 24 * c.blocks) {step : prog} {s : BitVec 5} {o1 o2 o3 o4 : Nat}
    (J : Nat → (BitVec 5 → BitVec 512) → Memory → Prop) (x : Nat → BitVec 64)
    (hJ : ∀ i z m m', agrees_outside c.ridden m m' → J i z m → J i z m')
    (hs : ∀ z m a, J 5 z m → J 5 (upd z s a) m)
    (hstep : ∀ (i : Nat) (v : wide_state), i < 5 → J i v.zmm v.mem → v.regs 7#4 = x i →
      v.regs 14#4 = c.scratch → reaches c.site c.rr c.own step v fun w =>
        J (i + 1) w.zmm w.mem ∧ w.regs = upd v.regs 7#4 (x (i + 1)))
    (v : wide_state) (h0 : J 0 v.zmm v.mem) (h7 : v.regs 7#4 = x 0) (h14 : v.regs 14#4 = c.scratch)
    (h4 : v.regs 4#4 = c.sp - 144#64) (hr : aes_rider c A g (v.regs 6#4) v.mem) :
    reaches c.site c.rr c.ws (aes_ride step s o1 o2 o3 o4) v fun w =>
      J 5 w.zmm w.mem ∧ aes_rider c A (g + 1) (w.regs 6#4) w.mem ∧ w.regs 7#4 = x 5 ∧
      w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = c.scratch ∧ w.regs 15#4 = v.regs 15#4 ∧
      w.zf = some (decide (x 5 = v.regs 15#4)) ∧
      ∀ k, k < 18 → k ≠ 11 → c.site.slot w.mem k = c.site.slot v.mem k := by
  have h : ride_at c A g J x (v.regs 15#4) (c.site.slot v.mem) 0 0 (fun _ => True) v :=
    ⟨h0, ⟨h7, h14, h4, rfl⟩, hr, nofun, fun _ _ => rfl, trivial⟩
  rw [h4]
  exact ride_step hc hg hstep h (by decide) (fun _ _ h => h) fun _ h =>
    ride_theta hc hg hJ h fun _ h =>
    ride_step hc hg hstep h (by decide) (fun _ _ h => h) fun _ h =>
    ride_rho_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_chi_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_rho_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_step hc hg hstep h (by decide) (fun _ _ h => h) fun _ h =>
    ride_chi_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_rho_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_step hc hg hstep h (by decide) (fun _ _ h => h) fun _ h =>
    ride_chi_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_rho_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_chi_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_step hc hg hstep h (by decide) (fun _ _ h => h) fun _ h =>
    ride_rho_step hc hg hJ rfl h (by decide) fun _ h =>
    ride_chi_step hc hg hJ rfl h (by decide) fun _ h => ride_end hc hg hJ hs h

end FrodoAsm.X86
