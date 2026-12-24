import Refine.OutsideTables.Proof.Draw.Sums
/-! # Sums over the first sets, and the lock keys -/
noncomputable section
namespace Refine.OutsideTables.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P Fp room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Roots (sget vget vmut rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open Refine.Frazil (Source Seeded Serves IsModulus WeighsG residues planes inSlot deg ringBits)
open Refine.Frazil.Draw (nth Near WordsAt Ahead inP wadd64 wmul64 wadd128 wmul128 nats_ext map_at sset)
open Refine.Frazil.Draw.Add (nth_eq nth_get nth_lt nth_set nth_take nth_drop from_mut slice_to)
open Refine.Frazil.Sources (D whole)
variable {σ : Source}

/-- The form over the first a sets. -/
def sumTo (σ : Source) {R : Type} [CommRing R] (π : ℕ → R) (z : R) (x : ℕ → R) (a : ℕ) : R :=
  ∑ b ∈ Finset.range a, x b * phi π z (σ.set b) σ.me
section
variable {R : Type} [CommRing R] (π : ℕ → R) (z : R) (x : ℕ → R)
theorem sumTo_all : sumTo σ π z x σ.keys.sets.val.length = σ.form π z 0 x := by simp [sumTo, Source.form, Source.giving]
theorem sumTo_succ (a : ℕ) : sumTo σ π z x (a + 1) = sumTo σ π z x a + x a * phi π z (σ.set a) σ.me := Finset.sum_range_succ ..
@[simp] theorem sumTo_zero : sumTo σ π z x 0 = 0 := by simp [sumTo]
end
def pointsTo (σ : Source) (s string block a : ℕ) : Vals :=
  (fun c => sumTo σ pointP (-(s : Fp)) (fun b => (σ.value P b (string + 2 * c) : ℕ)) a,
    fun c => sumTo σ (pointE σ.deg) (slotE σ.keys.terms s) (σ.pieceK (block + 2 * c)) a)
theorem pointsTo_all (s string block : ℕ) : pointsTo σ s string block σ.keys.sets.val.length = pointsAt σ s string block := by
  simp only [pointsTo, sumTo_all]; rfl
theorem pointsTo_zero (s string block : ℕ) : pointsTo σ s string block 0 = 0 := by simp only [pointsTo, sumTo_zero]; rfl
theorem deg_le (hk : Seeded σ.keys) : Degree σ.deg ∧ σ.deg ≤ 8 := ⟨(Proof.degree_of hk.valid).1, (Proof.degree_of hk.valid).1.bounds.2.1⟩
theorem set_at (hk : Seeded σ.keys) {a : ℕ} (h : a < σ.keys.sets.val.length) :
    (σ.keys.sets.val[a]!).val = σ.set a ∧ σ.set a < 2 ^ σ.keys.terms.n.val :=
  have e : (σ.keys.sets.val[a]!).val = σ.set a := (nats_at ..).symm
  ⟨e, e ▸ (Frazil.Sources.sets_facts hk).2 a h⟩

/-- The weights of set number a in slot s. -/
def Own (σ : Source) (s a : ℕ) (w : U64 × Usize) : Prop := IsP w.1 (phi pointP (-(s : Fp)) (σ.set a) σ.me) ∧ w.2.val < 2 ^ σ.deg ∧
  inE σ.deg w.2.val = phi (pointE σ.deg) (slotE σ.keys.terms s) (σ.set a) σ.me
theorem own_spec {s a : ℕ} {o} (h : Weighs σ.keys s o) (U : U32) (e : U.val = σ.set a) (hU : σ.set a < 2 ^ σ.keys.terms.n.val) :
    draw.Over.of o U ⦃ Own σ s a ⦄ := spec_mono (h U (e ▸ hU)).2 fun ⟨_, _⟩ g => by rw [e] at g; exact g
/-- One more set. -/
theorem add_set_sums (W : Words64) (hk : Seeded σ.keys) {l : Lens} {s string block a : ℕ} (x : draw.Sums)
    (hx : Summing σ.deg l x (pointsTo σ s string block a) (a % 2 ^ 14)) (p k : Slice U64) (hp : p.val.length = l.1) (hl : k.val.length = 4 * l.2)
    (ep : ∀ i < l.1, nth p.val i = σ.eight P a (string + 2 * i)) (ek : ∀ j < 4 * l.2, nth k.val j = number (read (σ.tape a) (16 * block + 8 * j) 8))
    (w : U64 × Usize) (hw : Own σ s a w) : draw.Sums.add x (p, k) w (decide ((a + 1) % 2 ^ 14 = 0)) ⦃ r =>
      Summing σ.deg l r (pointsTo σ s string block (a + 1)) ((a + 1) % 2 ^ 14) ⦄ := by
  obtain ⟨w1, w2⟩ := w
  refine spec_mono (sums_add W (deg_le hk).2 x hx (Nat.mod_lt _ (by norm_num)) p k hp hl w1 w2 hw.1 hw.2.1 _) fun r h => ?_
  rw [show (if decide ((a + 1) % 2 ^ 14 = 0) = true then 0 else a % 2 ^ 14 + 1) = (a + 1) % 2 ^ 14 by split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega] at h
  refine h.congr (fun i hi => ?_) fun i hi => ?_
  · simp only [pointsTo, Prod.fst_add, Pi.add_apply, sumTo_succ, ep i hi, Source.value, ZMod.natCast_mod]
  · simp only [pointsTo, Prod.snd_add, Pi.add_apply, sumTo_succ]
    rw [show inE σ.deg w2.val = _ from hw.2.2, Source.pieceK, Frazil.Sources.kOf_read,
      whole_congr fun t ht => by rw [ek _ (by omega), show 16 * block + 8 * (4 * i + t) = 16 * (block + 2 * i) + 8 * t by omega]]

theorem add_locks_spec (W : Words64) (hk : Seeded σ.keys) {a : ℕ} (ha : a < σ.keys.sets.val.length) (ws : Slice draw.Over) (U : U32) (eU : U.val = σ.set a)
    (x : Slice U64) (sums : Slice draw.Sums) (ho : sums.val.length ≤ ws.val.length ∧ ∀ s, ∀ o ∈ ws.val[s]?, Weighs σ.keys s o)
    (hx : x.val.length = 8 ∧ (∀ i < 4, nth x.val i = σ.eight P a (0 + 2 * i)) ∧ ∀ j < 4, nth x.val (4 + j) = number (read (σ.tape a) (16 * 2 + 8 * j) 8))
    (hs : ∀ s, ∀ y ∈ sums.val[s]?, Summing σ.deg (4, 1) y (pointsTo σ s 0 2 a) (a % 2 ^ 14)) :
    draw.add_locks ws U x (decide ((a + 1) % 2 ^ 14 = 0)) sums ⦃ r => r.val.length = sums.val.length ∧
      ∀ s, ∀ y ∈ r.val[s]?, Summing σ.deg (4, 1) y (pointsTo σ s 0 2 (a + 1)) ((a + 1) % 2 ^ 14) ⦄ := by
  unfold draw.add_locks draw.add_locks_loop
  refine index_loop _ (fun g (r : Slice draw.Sums) => r.val.length = sums.val.length ∧ ∀ s, ∀ y ∈ r.val[s]?,
    if s < g then Summing σ.deg (4, 1) y (pointsTo σ s 0 2 (a + 1)) ((a + 1) % 2 ^ 14) else Summing σ.deg (4, 1) y (pointsTo σ s 0 2 a) (a % 2 ^ 14))
    _ _ _ _ (by simp) ⟨rfl, by simpa using hs⟩ ?_ ?_
  · rintro g it it' y hg nx ⟨l, q⟩
    have hg : g.val < sums.val.length := by simpa using hg
    simp only [draw.add_locks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, back, hu, hback⟩
    refine spec_bind (split_at_spec x 4#usize (by simp [hx.1])) fun ⟨p, k⟩ ⟨hp, hk'⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨o, ho'⟩
    refine spec_bind (own_spec (ho.2 g.val o (by rw [ho']; exact List.getElem?_eq_getElem _)) U eU (set_at hk ha).2) fun w hw => ?_
    have := q g.val u (by rw [hu]; exact List.getElem?_eq_getElem _)
    rw [if_neg (by omega)] at this
    refine spec_bind (add_set_sums W hk u this p k (by simp [hp, hx.1]) (by simp [hk', hx.1]) (fun i hi => ?_) (fun j hj => ?_) w hw) fun z hz =>
      (spec_ok _).2 ⟨_, rfl, by simp [hback, l], fun s t ht => ?_⟩
    · rw [hp]; exact (nth_take _ hi).trans (hx.2.1 i hi)
    · rw [hk', nth_drop]; exact hx.2.2 j hj
    · rw [hback, Slice.set_val_eq, Option.mem_def, List.getElem?_set] at ht
      split at ht
      · subst s
        rw [if_pos (by omega)] at ht ⊢
        exact Option.some.inj ht ▸ hz
      · have := q s t ht
        rwa [if_congr (show s < g.val ↔ s < g.val + 1 by omega) rfl rfl] at this
  · rintro it it' y nx ⟨l, q⟩
    simp only [draw.add_locks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, l, fun s t ht => ?_⟩
    have := q s t ht
    rwa [if_pos (by have := (List.getElem?_eq_some_iff.1 ht).1; simp; omega)] at this

/-- A loop that appends a value with Q i at turn i. -/
theorem push_loop {T : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) (Q : ℕ → T → Prop)
    (n : Usize) (v : alloc.vec.Vec T) (hv : v.val = [])
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ y z, r = .cont (it', y) ∧ y.val = x.val ++ [z] ∧ Q i.val z ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.val.length = n.val ∧ ∀ s, ∀ y ∈ r.val[s]?, Q s y ⦄ := by
  refine index_loop _ (fun j (r : alloc.vec.Vec T) => r.val.length = j ∧ ∀ s, ∀ y ∈ r.val[s]?, Q s y) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro i it it' x hi e ⟨l, q⟩
    refine spec_mono (hs i it it' x hi e l) ?_
    rintro _ ⟨y, z, rfl, hy, hz⟩
    refine ⟨_, rfl, by simp [hy, l], fun t w hw => ?_⟩
    rw [hy, Option.mem_def, List.getElem?_append] at hw
    split at hw
    · exact q t w hw
    · obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hw
      obtain rfl : t = i.val := by simp at h1; omega
      simpa using hz
  · rintro it it' x e q
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, q⟩

theorem title_spec (s : String) (hs : Label s) (x : Digest) : seed_engine.hash.digest (toStr s) (Array.make 1#usize [x.to_slice]).to_slice ⦃ r =>
    bytes r.val = digest s (bytes x.val) ⦄ :=
  spec_mono (Proof.digest_spec s _ hs) fun r h => by rw [h]; simp [SeedEngine.joined, parts]
theorem room_spec : seed_engine.large.ROOM ⦃ r => r.val = room P ⦄ := inP.2.1
theorem P_range : 2 ^ 26 ≤ P ∧ P < 2 ^ 49 := by norm_num [P, q]

variable [X : Ext] {aes : Cipher}
theorem locks_spec (R : Standard X aes) {k} (hk : Seeded k) (kid : Digest) : draw.locks k kid ⦃ r => r.val.length = k.terms.slots.val ∧
    ∀ s, ∀ x ∈ r.val[s]?, Has (4, 1) x (lockAt (ofLocks aes k (bytes kid.val)) s) ⦄ := by
  have W := R.words
  have := umax W
  have s16 : k.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := hk.valid; omega
  have few := hk.seeds.2
  have H := Frazil.Sources.hands W X.toFrazil.toSeedEngine aes R.cipher k hk
  set σ := ofLocks aes k (bytes kid.val)
  unfold draw.locks
  simp only [lift, bind_tc_ok]
  refine spec_bind (title_spec _ (by unfold Label; decide) kid) fun nm hn => spec_bind (H.1 nm) fun pc hp => ?_
  rw [hn] at hp
  refine spec_bind (overs_spec W hk _ le_rfl) fun ws ho => spec_bind (Frazil.Draw.fromElem_spec _ _ rfl _) fun v hv => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold draw.locks_loop0 draw.locks_loop1 draw.locks_loop2
  refine spec_bind (push_loop _ (fun s y => Summing σ.deg (4, 1) y (pointsTo σ s 0 2 0) 0) _ _ rfl ?_ ?_) fun sums hs => ?_
  · intro i it it' x hi e l
    simp only [draw.locks_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (sums_new W σ.deg (l := (4, 1)) _ rfl (by simp)) fun y hy => spec_bind (alloc.vec.Vec.push_spec x y (by omega)) fun z hz => ?_
    exact (spec_ok _).2 ⟨_, _, rfl, hz, by rwa [pointsTo_zero]⟩
  · intro it it' x e
    simp only [draw.locks_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (H.2 pc _ hp).1 fun sets es => ?_
  refine spec_bind (index_loop _ (fun a (y : seed_engine.pieces.Pieces × alloc.vec.Vec draw.Sums × zeroize.Zeroizing (alloc.vec.Vec U64)) =>
      Opens y.1 k σ.title ∧ y.2.2.val.val.length = 8 ∧ y.2.1.val.length = k.terms.slots.val ∧
        ∀ s, ∀ z ∈ y.2.1.val[s]?, Summing σ.deg (4, 1) z (pointsTo σ s 0 2 a) (a % 2 ^ 14))
    (fun y : alloc.vec.Vec draw.Sums => y.val.length = k.terms.slots.val ∧ ∀ s, ∀ z ∈ y.val[s]?,
      Summing σ.deg (4, 1) z (pointsTo σ s 0 2 k.sets.val.length) (k.sets.val.length % 2 ^ 14)) _ _ _ (by simp)
    ⟨hp, by simp [hv], hs.1, by simpa using hs.2⟩ ?_ ?_) fun all ⟨la, qa⟩ => ?_
  · rintro a it it' ⟨pc, sums, x⟩ ha nx ⟨op, lx, ls, q⟩
    have ha : a.val < k.sets.val.length := by simpa [es] using ha
    dsimp only at op lx ls q
    simp only [draw.locks_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (H.2 pc _ op).1 fun sets es => ?_
    rw [sget sets a (by rw [es]; exact ha), es]
    simp only [lift, bind_tc_ok, Frazil.Sources.lendZ, Std.uncurry_apply_pair]
    refine spec_bind (((H.2 pc _ op).2.2 a ha).1 _ x.val (by simp [Short, runsOf, blocksIn]) (by simp [runsOf, blocksIn, lx])) fun ⟨pc', w⟩ ⟨op', ew⟩ => ?_
    have ahead := Frazil.Draw.ahead_of_words (t := σ.tape a.val) (l := w.val) (runs := [(0, 4)]) [] _ ew
    have lw : w.val.length = 8 := by simpa [runsOf, blocksIn, lx, wordsOf, runBytes, Mldsa.read] using congrArg List.length ew
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (vec_to_mut w 4#usize (by simp [lw])) fun ⟨u, back⟩ ⟨hu, hback⟩ => spec_bind room_spec fun bound hb => ?_
    have lu : u.val.length = 4 := by simp [hu, lw]
    refine spec_bind (Frazil.Draw.mend_spec R σ rfl hk pc' op' a 0#usize ha u bound P P_range hb (by simp [lu]) fun j hj => by
      rw [hu, nth_take _ (by simpa [lu] using hj)]; simpa using ahead.1.2 j (by omega)) fun m ⟨lm, qm⟩ => ?_
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨i1, h1⟩
    refine spec_bind (span_spec W) fun sp hsp => ?_
    rw [multiple_eq, h1, hsp]
    simp only [bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    have lb : (back m).val.length = 8 := by simp [hback, lw]
    refine spec_bind (add_locks_spec (σ := σ) W hk ha ws.deref _ (set_at (σ := σ) hk ha).1 _ sums.slice
      ⟨by rw [deref_val]; exact (ls.trans ho.1.symm).le, by rw [deref_val]; exact ho.2⟩ ⟨by rw [deref_val]; exact lb, fun i hi => ?_, fun j hj => ?_⟩ q)
      fun r ⟨lr, qr⟩ => (spec_ok _).2 ⟨_, rfl, op', lb, lr.trans ls, qr⟩
    · rw [deref_val, hback, nth_eq, List.getElem!_setSlice!_middle _ _ _ _ (by omega), ← nth_eq]
      simpa using qm i (by omega)
    · rw [deref_val, hback, nth_eq, List.getElem!_setSlice!_suffix _ _ _ _ (by omega), ← nth_eq]
      have := ahead.1.2 (4 + j) (by omega)
      rw [show 16 * 2 + 8 * j = 16 * 0 + 8 * (4 + j) by omega, ← this]; simp
  · rintro it it' ⟨pc, sums, x⟩ nx ⟨-, -, ls, q⟩
    simp only [draw.locks_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ls, by simpa [es] using q⟩
  refine spec_mono (push_loop _ (fun s y => Has (4, 1) y (lockAt σ s)) _ _ (with_capacity_val ..) ?_ ?_) fun r h => ⟨by simpa [la] using h.1, h.2⟩
  · intro i it it' x hi e l
    have hi : i.val < all.val.length := by simpa using hi
    simp only [draw.locks_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine spec_bind (Proof.small_spec k.terms hk.valid) fun sm hsm => ?_
    refine spec_bind (sums_finish W (by simp) y (qa i.val y (by rw [hy]; exact List.getElem?_eq_getElem _)) sm hsm) fun b hb => ?_
    refine spec_bind (alloc.vec.Vec.push_spec x b (by omega)) fun z hz => (spec_ok _).2 ⟨_, _, rfl, hz, ?_⟩
    rwa [show k.sets.val.length = σ.keys.sets.val.length from rfl, pointsTo_all] at hb
  · intro it it' x e
    simp only [draw.locks_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

end Refine.OutsideTables.Proof.Draw
