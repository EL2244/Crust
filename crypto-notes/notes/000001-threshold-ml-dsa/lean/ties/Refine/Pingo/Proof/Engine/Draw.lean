import Refine.Pingo.Proof.Engine.Draw.Kept
import Refine.Pingo.Proof.Engine.Draw.Spread
import Refine.Pingo.Proof.Hash
/-! # Points of drawn values -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Dr
theorem Dr.bit_label_named : Named seeds.BIT "pingo/bit" := by
  unfold seeds.BIT; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
variable {Γ : Family} {R : Rig Γ} {p : Parts} (hw : Words64) (hp : IsParts p R)
include hw hp

theorem Dr.marks_loop {o} (ho : IsOrder R p o) (n s : Usize) (hn : n.val < 2 ^ 32) (hs : s.val < o.sets.val.length) (k : alloc.vec.Vec Lanes)
    (hk : k.val = .replicate ((n.val + 3) / 4 * Γ.turns) (Array.repeat 4#usize 0#u64)) :
    draw.masks_loop1_loop0 ⟨0#usize, stream.LANES⟩ p.seeds o.sets p.d.row.t p.d.row.n p.d.row.f p.d.row.active p.d.row.dev1 p.d.row.dev2 p.d.row.b
      p.d.row.level p.d.row.chain n k s ⦃ y r => y = p.seeds ∧ r.val.length = (n.val + 3) / 4 * Γ.turns ∧
      ∀ l < 4, Marks Γ r.val n.val l (p.seeds.sets.val[ent o.sets.val s.val l]!).val ⦄ := by
  unfold draw.masks_loop1_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec Lanes) => r.val.length = (n.val + 3) / 4 * Γ.turns ∧ (∀ w, ∀ l < 4, j ≤ l → cell r.val w l = 0) ∧
    ∀ l < j, Marks Γ r.val n.val l (p.seeds.sets.val[ent o.sets.val s.val l]!).val) _ _ _ _ (by simp) ⟨by simp [hk], fun w l hl _ => ?_, by simp⟩ ?_ ?_
  · rw [cell, hk]
    by_cases c : w < (n.val + 3) / 4 * Γ.turns
    · rw [rep_bang _ _ _ c, Sq.rep_get _ _ (by simpa using hl)]; rfl
    · rw [getElem!_neg (List.replicate _ _) _ (by simpa using c)]
      interval_cases l <;> rfl
  · rintro l it it' r hl e ⟨h1, h2, h3⟩
    have hl : l.val < 4 := lanes4 ▸ hl
    simp only [draw.masks_loop1_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with vget o.sets s hs as ⟨a, ha⟩
    step with Sq.get_spec a l (by simpa using hl) as ⟨i, hi⟩
    have ei : i.val = ent o.sets.val s.val l.val := by rw [hi, ha]; rfl
    step with vget p.seeds.sets i (ei ▸ ho.2.1 _ hs _ hl) as ⟨u, hu⟩
    step with kept_spec hw hp.row u n l hl hn r.slice h1 (fun w => h2 w _ hl le_rfl) as ⟨r', g1, g2, g3⟩
    refine ⟨_, rfl, g1.trans h1, fun w m hm q => (g2 w m (by omega)).trans (h2 w m hm (by omega)), fun m hm => ?_⟩
    by_cases c : m = l.val
    · rw [c, ← ei, ← hu]; exact g3
    · intro t ht x hx j hj
      rw [← h3 m (by omega) t ht x hx j hj]
      exact congrArg (Nat.testBit · _) (g2 _ m c)
  · rintro it it' r e ⟨h1, _, h3⟩
    simp only [draw.masks_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, h1, fun l hl => h3 l (lanes4 ▸ hl)⟩
theorem Dr.blocks_loop {o} (ho : IsOrder R p o) (B e s : Usize) (hs : s.val < o.sets.val.length) (x : ℕ → Bytes) (on : alloc.vec.Vec stream.Start)
    (hon : on.val.length = B.val ∧ ∀ b < B.val, Starts on.val[b]! "pingo/bit" (x b)) (v k : alloc.vec.Vec Lanes) (hv : v.val.length = e.val * B.val)
    (hk : k.val.length = e.val * Γ.turns) (four) :
    draw.masks_loop1_loop1 ⟨0#usize, B⟩ p.d.row.t p.d.row.n p.d.row.f p.d.row.active p.d.row.dev1 p.d.row.dev2 p.d.row.b p.d.row.level p.d.row.chain
      p.d.b p.d.low p.d.high p.d.far p.d.half p.d.tolerance p.d.extra p.set p.place p.seeds p.pairs o.sets o.weights p.d.row.t p.d.row.n p.d.row.f
      p.d.row.active p.d.row.dev1 p.d.row.dev2 p.d.row.b p.d.row.level p.d.row.chain e v on four k s ⦃ r _ => r.val.length = v.val.length ∧
      ∀ b < B.val, ∀ u < e.val, ∀ l < 4, cell r.val (b * e.val + u) l = cell v.val (b * e.val + u) l ^^^
        (wordOf (Sd.flowOf p.seeds "pingo/bit" (x b) (ent o.sets.val s.val l)) u &&& cell k.val (b % Γ.turns * e.val + u) l) ⦄ := by
  have tl := turns_le hp.row
  have big := v.property
  have big' := k.property
  unfold draw.masks_loop1_loop1
  refine index_loop _ (fun j (y : alloc.vec.Vec Lanes × stream.Four) => y.1.val.length = v.val.length ∧ ∀ b, ∀ u < e.val, ∀ l < 4, cell y.1.val (b * e.val + u) l =
    if b < j then cell v.val (b * e.val + u) l ^^^ (wordOf (Sd.flowOf p.seeds "pingo/bit" (x b) (ent o.sets.val s.val l)) u &&& cell k.val (b % Γ.turns * e.val + u) l)
    else cell v.val (b * e.val + u) l) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro b it it' ⟨r, f0⟩ hb e0 ⟨h1, h2⟩
    dsimp only at h1 h2
    have b1 : (b.val + 1) * e.val ≤ e.val * B.val := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
    have b2 : (b.val % Γ.turns + 1) * e.val ≤ e.val * Γ.turns := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.mod_lt _ tl.1)
    rw [add_mul, one_mul] at b1 b2
    simp only [draw.masks_loop1_loop1.body, e0, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with vget on b (by omega) as ⟨st, hst⟩
    step with start_spec hp ho s hs (hst ▸ hon.2 _ hb) f0 as ⟨f1, hf⟩
    step with turns_spec hp.row as ⟨t, ht⟩
    step as ⟨m, hm⟩
    rw [ht] at hm
    have b3 : m.val * e.val ≤ Usize.max := by rw [hm]; omega
    step as ⟨m', hm'⟩
    step as ⟨a, ha⟩
    step with add_kept_spec hw r.slice k.deref m' a e (by show _ ≤ r.val.length; omega) (by rw [deref_val, hm', hm]; omega) hf as ⟨f2, r', g1, g2⟩
    refine ⟨_, rfl, g1.trans h1, fun b' u hu l hl => ?_⟩
    refine (g2 _ l hl).trans ?_
    have h2' : cell r.slice.val (b' * e.val + u) l = _ := h2 b' u hu l hl
    rw [h2', ha]
    rcases lt_trichotomy b' b.val with c | c | c
    · have : (b' + 1) * e.val ≤ b.val * e.val := Nat.mul_le_mul_right _ c
      rw [add_mul, one_mul] at this
      rw [if_neg (by omega), if_pos c, if_pos (by omega)]
    · subst c
      rw [if_pos (by omega), if_neg (lt_irrefl _), if_pos (by omega), Nat.add_sub_cancel_left, hm', hm, deref_val]
    · have : (b.val + 1) * e.val ≤ b' * e.val := Nat.mul_le_mul_right _ c
      rw [add_mul, one_mul] at this
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rintro it it' ⟨r, f0⟩ e0 ⟨h1, h2⟩
    simp only [draw.masks_loop1_loop1.body, e0, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun b hb u hu l hl => by rw [h2 b u hu l hl, if_pos hb]⟩
omit hp in
theorem Dr.starts_loop (pid : Digest) (B : Usize) {a} (ha : ∀ x : Slice U8, x.length ≤ 95 → stream.Label.on a x ⦃ st => Starts st "pingo/bit" (bytes x.val) ⦄) :
    draw.masks_loop0 ⟨0#usize, B⟩ pid a (alloc.vec.Vec.with_capacity stream.Start B) ⦃ r => r.val.length = B.val ∧
      ∀ b < B.val, Starts r.val[b]! "pingo/bit" (input (bytes pid.val) [b]) ⦄ := by
  have big := hw.max
  unfold draw.masks_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec stream.Start) => r.val.length = j ∧ ∀ b < j, Starts r.val[b]! "pingo/bit" (input (bytes pid.val) [b])) _ _ _ _
    (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro b it it' r hb e ⟨h1, h2⟩
    simp only [draw.masks_loop0.body, e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step as ⟨n, hn⟩
    have lv : v.val.length = 64 := by simp [hv]
    step with extend_spec v n.to_slice (by simp; omega) as ⟨w, hw'⟩
    step with ha w.deref (by simp [hw', lv]) as ⟨st, hst⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', h1], fun i hi => ?_⟩
    rw [hr']
    by_cases c : i < b.val
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact h2 i c
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_singleton, show i = b.val by omega]
      have : bytes w.deref.val = input (bytes pid.val) [b.val] := by
        rw [deref_val, hw', hv, bytes_append]; simp [input, ← hn]
      exact this ▸ hst
  · rintro it it' r e h
    simp only [draw.masks_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem masks_spec {o} (ho : IsOrder R p o) (pid : Digest) (ℓ : Layout) (hb : ℓ.blocks.val = R.K.blocks) (ha : ℓ.attempts.val = R.K.size)
    (h0 : 0 < R.K.blocks * R.K.size) (h1 : R.K.blocks * R.K.size ≤ 2 ^ 16) : draw.masks p o pid ℓ ⦃ r => r.length = 13 * Γ.row.active ∧
      ∀ (a : Slot Γ) (l : Fin 13), ∀ w ∈ r.val[13 * a.val + l.val]?, IsWire R.τ ((R.K.blocks * R.K.size + 63) / 64) (R.K.blocks * R.K.size) w fun k =>
        R.π.point (without (Γ.seat R.K.j (k / R.K.size) a) fun U => ((R.K.bit (bytes pid.val) (k / R.K.size) (k % R.K.size) a l U).toNat : R.τ.E)) R.K.j ⦄ := by
  rw [← hb, ← ha] at h0 h1 ⊢
  have big := hw.max
  have b := hp.row.bounds.T
  have b' := hp.row.bounds.sizes.active
  have tl := turns_le hp.row
  have hA := hp.row.1.active
  have p1 : 0 < ℓ.attempts.val := Nat.pos_of_mul_pos_left h0
  have p2 : ℓ.attempts.val ≤ 2 ^ 16 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h0)).trans h1
  have p2' : ℓ.blocks.val ≤ 2 ^ 16 := (Nat.le_mul_of_pos_right _ p1).trans h1
  have p4 : ℓ.attempts.val * p.d.row.active.val ≤ 2 ^ 16 * 17 := Nat.mul_le_mul p2 (by omega)
  unfold draw.masks draw.bit_label
  step with label_on bit_label_named as ⟨lab, hlab⟩
  step as ⟨n, hn⟩
  step as ⟨e, he⟩
  have he : e.val = (n.val + 3) / 4 := by simpa using he
  have p5 : e.val * ℓ.blocks.val ≤ 2 ^ 20 * 2 ^ 16 := Nat.mul_le_mul (by omega) p2'
  have p6 : e.val * Γ.turns ≤ 2 ^ 20 * 17 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨w, hw'⟩
  step with alloc.vec.from_elem_spec _ _ w (clone_arr core.clone.CloneU64 (fun _ => rfl) _) as ⟨v, hv, _⟩
  step as ⟨m, hm⟩
  step as ⟨q, hq, _⟩
  simp only [stream.Four.idle, bind_tc_ok]
  step with starts_loop hw pid ℓ.blocks hlab as ⟨on, o1, o2⟩
  step with turns_spec hp.row as ⟨t, ht⟩
  have p7 : e.val * t.val ≤ Usize.max := by rw [ht]; omega
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec _ _ i (clone_arr core.clone.CloneU64 (fun _ => rfl) _) as ⟨k, hk, _⟩
  let G (b x l u : ℕ) (f : Flow) : R.τ.E := if u.testBit ((b % Γ.turns + x % Γ.row.active) % Γ.row.T) then 0 else ((bitsOf f (16 * x + l)).toNat : R.τ.E)
  have run (four) : draw.masks_loop1 ⟨0#usize, o.sets.len⟩ p.d.row.t p.d.row.n p.d.row.f p.d.row.active p.d.row.dev1 p.d.row.dev2 p.d.row.b p.d.row.level
      p.d.row.chain p.d.b p.d.low p.d.high p.d.far p.d.half p.d.tolerance p.d.extra p.set p.place p.seeds p.pairs o.sets o.weights ℓ.blocks p.d.row.t p.d.row.n
      p.d.row.f p.d.row.active p.d.row.dev1 p.d.row.dev2 p.d.row.b p.d.row.level p.d.row.chain n e v q on four k ⦃ _ r => r.val.length = 8 * w.val ∧
      ∀ b < ℓ.blocks.val, ∀ x < n.val, ∀ l < 13, wireAt R.τ r.val w.val (64 * (b * e.val) + 16 * x + l) =
        R.π.point (fun U => G b x l (word U.1) (R.K.ofSet "pingo/bit" (input (bytes pid.val) [b]) U)) R.K.j ⦄ := by
    unfold draw.masks_loop1
    refine index_loop _ (fun j (y : seeds.Seeds × alloc.vec.Vec Lanes × alloc.vec.Vec U64 × stream.Four × alloc.vec.Vec Lanes) => y.1 = p.seeds ∧
      y.2.1.val.length = w.val ∧ y.2.2.1.val.length = 8 * w.val ∧ y.2.2.2.2.val.length = i.val ∧ ∀ b < ℓ.blocks.val, ∀ x < n.val, ∀ l < 13,
      held R.τ o j y.2.1.val y.2.2.1.val (64 * (b * e.val) + 16 * x + l) = ∑ s ∈ range j, ∑ c ∈ range 4, R.τ.byte (wt o s c) *
        G b x l (p.seeds.sets.val[ent o.sets.val s c]!).val (Sd.flowOf p.seeds "pingo/bit" (input (bytes pid.val) [b]) (ent o.sets.val s c))) _ _ _ _ (by simp)
      ⟨rfl, by simp [hv], by simp [hq, hm], by simp [hk], fun b hb x hx l hl => ?_⟩ ?_ ?_
    · have : (b + 1) * e.val ≤ w.val := by rw [hw', mul_comm]; exact Nat.mul_le_mul_left _ hb
      rw [add_mul, one_mul] at this
      rw [hv, hq, hm]; exact held_zero _ _ _ _ _ (by omega)
    · rintro s it it' ⟨_, u, y, f0, k0⟩ hs e0 ⟨rfl, g1, g2, g3, g4⟩
      have hs : s.val < o.sets.val.length := by simpa using hs
      dsimp only at g1 g2 g3 g4
      simp only [draw.masks_loop1.body, e0, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      step with core.slice.Slice.fill.spec _ k0.slice (Array.repeat 4#usize 0#u64) (by rw [clone_arr core.clone.CloneU64 (fun _ => rfl)]; exact (spec_ok _).2 rfl) as ⟨k1, _, c1⟩
      step with marks_loop hw hp ho n s (by omega) hs ⟨k1⟩ (c1.trans (by rw [show k0.slice.length = i.val from g3, hi, ht, he])) as ⟨sd, k2, c2, c3, c4⟩
      subst c2
      step with blocks_loop hw hp ho ℓ.blocks e s hs _ on ⟨o1, o2⟩ u k2 (g1.trans hw') (he ▸ c3) f0 as ⟨u1, f1, d1, d2⟩
      step with flush_spec R.τ o ho.1 s hs u1.slice y.slice (by show y.val.length = 8 * u1.val.length; omega) as ⟨u2, y2, e1, e2, e3⟩
      refine ⟨_, rfl, rfl, e1.trans (d1.trans g1), e2.trans g2, by rw [c3, hi, ht, he], fun b hb x hx l hl => ?_⟩
      have : (b + 1) * e.val ≤ w.val := by rw [hw', mul_comm]; exact Nat.mul_le_mul_left _ hb
      rw [add_mul, one_mul] at this
      have x1 : (64 * (b * e.val) + 16 * x + l) / 64 = b * e.val + x / 4 := by omega
      have x2 : (64 * (b * e.val) + 16 * x + l) % 64 = 16 * (x % 4) + l := by omega
      refine (e3 _ (by show _ < 64 * u1.val.length; omega)).trans ?_
      refine (held_add R.τ o _ u.val u1.val y.val d1 (fun c _ => wordOf (Sd.flowOf p.seeds "pingo/bit" (input (bytes pid.val) [b]) (ent o.sets.val s.val c)) (x / 4) &&&
        cell k2.val (b % Γ.turns * e.val + x / 4) c) _ fun c hc => by rw [x1]; exact d2 b hb _ (by omega) c hc).trans ?_
      rw [g4 b hb x hx l hl, Finset.sum_range_succ _ s.val]
      refine congrArg _ (Finset.sum_congr rfl fun c hc => congrArg _ ?_)
      have mk := c4 c (Finset.mem_range.1 hc) _ (Nat.mod_lt b tl.1) x hx l (by omega)
      rw [slotBit, ← he, show (4 * (b % Γ.turns * e.val) + x) / 4 = b % Γ.turns * e.val + x / 4 by omega, show (4 * (b % Γ.turns * e.val) + x) % 4 = x % 4 by omega] at mk
      rw [x2, bitE, Nat.testBit_and, mk, word_bit _ _ _ (by omega), show 64 * (x / 4) + (16 * (x % 4) + l) = 16 * x + l by omega]
      simp only [G]
      split <;> simp_all
    · rintro it it' ⟨_, u, y, f0, k0⟩ e0 ⟨_, g1, g2, _, g4⟩
      simp only [draw.masks_loop1.body, e0, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, g2, fun b hb x hx l hl => ?_⟩
      have := g4 b hb x hx l hl
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      rw [held_end, g1, order_point hp ho _ _ (G b x l)] at this
      exact this
  step with run as ⟨u, r, r1, r2⟩
  step with wipe_lanes u
  rw [hA] at hn
  step with spread_spec hw (A := Γ.row.active) (by omega) p.d.row hA (by omega) ℓ h0 h1 r.deref (by rw [deref_val, r1, hw', he, hn]) as ⟨z, z1, z2⟩
  step with wipe_words r
  refine ⟨z1.1, fun a l y hy => ?_⟩
  have ey : y = z.val[13 * a.val + l.val]! := by rw [List.getElem!_eq_getElem?_getD, hy]; rfl
  refine ⟨ey ▸ z1.2 _ (by omega), fun j hj => ?_⟩
  have j1 : j / ℓ.attempts.val < ℓ.blocks.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
  have j2 : (j % ℓ.attempts.val + 1) * Γ.row.active ≤ n.val := hn ▸ Nat.mul_le_mul_right _ (Nat.mod_lt _ p1)
  rw [add_mul, one_mul] at j2
  have j3 : (j % ℓ.attempts.val * Γ.row.active + a.val) % Γ.row.active = a.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
  have := r2 _ j1 (j % ℓ.attempts.val * Γ.row.active + a.val) (by omega) l.val l.2
  refine Eq.trans ?_ (this.trans ?_)
  · refine Finset.sum_congr rfl fun c hc => ?_
    have := z2 a.val a.2 l.val l.2 c (Finset.mem_range.1 hc) j hj
    rw [wb, ← ey, aim, ← hn, ← he, ← hw', deref_val] at this
    generalize j % ℓ.attempts.val * Γ.row.active + a.val = x at this ⊢
    have lt := l.2
    rw [bitE, this, bitE, show (64 * (j / ℓ.attempts.val * e.val) + 16 * x + l.val) / 64 = j / ℓ.attempts.val * e.val + x / 4 by omega,
      show (64 * (j / ℓ.attempts.val * e.val) + 16 * x + l.val) % 64 = 16 * (x % 4) + l.val by omega]
  · refine congrArg (R.π.point · R.K.j) (funext fun U => ?_)
    have st : (Γ.seat R.K.j (j / ℓ.attempts.val) a).val = (j / ℓ.attempts.val % Γ.turns + a.val) % Γ.row.T := by simp [Family.seat]
    simp only [G, j3, ← st, Sd.testBit_word, without, Signer.bit]

end Refine.Pingo.Eng
