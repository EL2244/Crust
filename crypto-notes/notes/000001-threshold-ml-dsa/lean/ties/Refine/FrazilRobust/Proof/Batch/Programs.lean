import Refine.FrazilRobust.Proof.Batch.Shapes
import Refine.SeedEngine.Proof.Link.Alike
/-! # The programs are their scripts -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil.batch (Lift Kits Builder)
open frazil_robust.batch (Layout Opening Row Replies)
open seed_engine.program (Plan Program Wire Public)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof
open Refine.Frazil.Tables.Proof
variable {p : Profile} {s : items.Source}

/-! ## The lowest members of a set -/
theorem testBit_setOf (l : List ℕ) (j : ℕ) : (setOf l).testBit j = decide (j ∈ l) := by
  suffices h : ∀ U, (l.foldl (fun U j => U ||| 2 ^ j) U).testBit j = (U.testBit j || decide (j ∈ l)) by simpa [setOf] using h 0
  induction l with
  | nil => simp
  | cons a l ih => intro U; simp [ih, Nat.testBit_two_pow, Bool.or_assoc, eq_comm]
theorem setOf_rising {U : ℕ} (h : U < 2 ^ 32) : setOf (rising U) = U := Nat.eq_of_testBit_eq fun j => by
  rw [testBit_setOf]
  by_cases c : j < 32
  · simp [mem_rising, c]
  · simp [mem_rising, c, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))]
theorem rising_top {S T : ℕ} (h0 : S ≠ 0) (h : S.log2 < 32) (e : ∀ j, T.testBit j = (S.testBit j && decide (j ≠ S.log2))) : rising S = rising T ++ [S.log2] := by
  have r : List.range 32 = List.range S.log2 ++ S.log2 :: List.range' (S.log2 + 1) (31 - S.log2) := by
    rw [← List.range'_succ, List.range'_eq_map_range, ← List.range_add]; congr 1; omega
  have up (j) (hj : j ∈ List.range' (S.log2 + 1) (31 - S.log2)) : S.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (List.mem_range'_1.1 hj).1))
  rw [rising, rising, r, List.filter_append, List.filter_append, List.filter_cons_of_pos (Nat.testBit_log2 h0), List.filter_cons_of_neg (by simp [e]),
    (List.filter_eq_nil_iff (l := List.range' _ _)).2 fun j hj => by simp [up j hj],
    (List.filter_eq_nil_iff (l := List.range' _ _)).2 fun j hj => by simp [e, up j hj], List.append_nil]
  exact congrArg (· ++ _) (List.filter_congr fun j hj => by simp [e, (List.mem_range.1 hj).ne])
theorem lowest_spec (U : U32) (c : Usize) : batch.lowest U c ⦃ r => r.val = setOf ((rising U.val).take c.val) ⦄ := by
  unfold batch.lowest batch.lowest_loop
  refine loop.spec_decr_nat (fun S => (rising S.val).length) (fun S => rising S.val <+: rising U.val ∧ (c.val ≤ (rising S.val).length ∨ S = U)) _ _ _ ?_
    ⟨List.prefix_rfl, .inr rfl⟩
  rintro S ⟨h1, h2⟩
  unfold batch.lowest_loop.body
  step as ⟨n, hn⟩
  rw [← rising_length] at hn
  simp only [lift, bind_tc_ok]
  split
  · have lt : c.val < (rising S.val).length := by scalar_tac
    have s0 : S.val ≠ 0 := fun e => by rw [e, show rising 0 = [] by decide] at lt; simp at lt
    step with SeedEngine.Batch.Proof.Link.ilog2_spec S s0 as ⟨l, hl⟩
    have l32 := SeedEngine.Batch.Proof.Link.log2_lt S
    step as ⟨b, hb⟩
    have hb := one_shl (by omega) hb
    have := rising_top (T := (S &&& ~~~b).val) s0 l32 fun j => by
      rw [UScalar.val_and, Nat.testBit_and]
      by_cases c : j < 32
      · rw [show (~~~b).val = 2 ^ 32 - (b.val + 1) from (show (~~~b.bv).toNat = _ from BitVec.toNat_not).trans (by change 2 ^ 32 - 1 - b.val = _; omega),
          Nat.testBit_two_pow_sub_succ (n := 32) b.hBounds, hb, hl, Nat.testBit_two_pow]
        simp [c, eq_comm]
      · simp [Nat.testBit_lt_two_pow (S.hBounds.trans_le (Nat.pow_le_pow_right two_pos (by simpa using c)))]
    rw [this] at h1
    have l := congrArg List.length this
    rw [List.length_append, List.length_singleton] at l
    exact ⟨(List.prefix_append ..).trans h1, .inl (by omega), by omega⟩
  · have le : (rising S.val).length ≤ c.val := by scalar_tac
    rw [spec_ok]
    refine (setOf_rising S.hBounds).symm.trans (congrArg _ ?_)
    rcases h2 with h2 | rfl
    · rw [List.prefix_iff_eq_take.1 h1, le_antisymm le h2]
    · rw [List.take_of_length_le le]

/-! ## Replies under masks -/
theorem mapM_ok {α β : Type} {f : α → Result β} {g : α → β} (l : List α) (h : ∀ a, f a = ok (g a)) : l.mapM f = ok (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, h, ih]; simp [pure]
theorem mapM_snoc {α β : Type} (f : α → Option β) {l : List α} {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).mapM f = ((l.take i).mapM f).bind fun u => (f l[i]).map fun b => u ++ [b] := by
  rw [List.take_succ_eq_append_getElem h, List.mapM_append]
  cases (l.take i).mapM f <;> cases e : f l[i] <;> simp [e]
theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {u} (h : l.mapM f = some u) : List.Forall₂ (fun a b => f a = some b) l u := by
  induction l generalizing u with
  | nil => cases h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, e1, u, e2, rfl⟩ := h
    exact .cons e1 (ih e2)
variable {G : Plan} {ρ : Wire → Option Public}
theorem replies_spec (h : ∀ w, seed_engine.firm.lanes.Plan.reply G w = ok (ρ w)) (v : Slice Wire) :
    batch.replies G v ⦃ r => r.map (·.val) = v.val.mapM ρ ⦄ := by
  unfold batch.replies batch.replies_loop
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec Public × Bool) => x.1.val.length ≤ k ∧ (if x.2 then some x.1.val else none) = (v.val.take k).mapM ρ)
    (fun x => (if x.2 then some x.1.val else none) = v.val.mapM ρ) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨o, b⟩ hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    have := v.property
    dsimp only at h1 h2
    simp only [batch.replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat v i hi, h, mapM_snoc ρ hi, ← h2]
    cases ρ v.val[i.val]
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by cases b <;> rfl⟩
    · dsimp only
      step as ⟨o', ho⟩
      exact ⟨_, rfl, by simp [ho, h1], by cases b <;> simp [ho]⟩
  · rintro it it' ⟨o, b⟩ e ⟨-, h2⟩
    simp only [batch.replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h2⟩
  · rintro ⟨o, b⟩ e
    cases b <;> simpa using e
theorem keep_spec (h : ∀ w, seed_engine.firm.lanes.Plan.reply G w = ok (ρ w)) (L : Layout) (h0 : L.kept.val = []) :
    Layout.keep L G ⦃ b L' => L'.nonces = L.nonces ∧ L'.kits = L.kits ∧
      (if b then some (L'.kept.val.map (·.val)) else none) = L.kits.val.mapM fun l => l.verdicts.val.mapM ρ ⦄ := by
  unfold Layout.keep Layout.keep_loop
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec Public) × Bool) => x.1.val.length ≤ k ∧
    (if x.2 then some (x.1.val.map (·.val)) else none) = (L.kits.val.take k).mapM fun l => l.verdicts.val.mapM ρ)
    (fun x => (if x.2 then some (x.1.val.map (·.val)) else none) = L.kits.val.mapM fun l => l.verdicts.val.mapM ρ) _ _ _ (by simp) (by simp [h0]) ?_ ?_) ?_
  · rintro i it it' ⟨o, b⟩ hi e ⟨h1, h2⟩
    have hi : i.val < L.kits.val.length := by simpa using hi
    have := L.kits.property
    dsimp only at h1 h2
    simp only [Layout.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi, mapM_snoc _ hi, ← h2]
    refine spec_bind (replies_spec h _) fun r hr => ?_
    rw [Rust.deref_val] at hr
    rw [← hr]
    cases r
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by cases b <;> rfl⟩
    · dsimp only
      step as ⟨o', ho⟩
      exact ⟨_, rfl, by simp [ho, h1], by cases b <;> simp [ho]⟩
  · rintro it it' ⟨o, b⟩ e ⟨-, h2⟩
    simp only [Layout.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h2⟩
  · rintro ⟨o, b⟩ e
    exact (spec_ok _).2 ⟨rfl, rfl, e⟩

/-! ## The batch -/
/-- The lifts and kits that a slot adds. -/
def FitLifts (x : Array (alloc.vec.Vec Lift) 2#usize) : Prop := ∀ a < 2, Marked a (x.val[a]!).val
def FitKits (l : Kits) : Prop := l.circle.val.length = 22 ∧ l.low.val.length = 15 ∧ l.verdicts.val.length = 128
/-- What holds of all values that the code returns joins the relation. -/
theorem sim_known {α : Type} (x : Result α) {P : α → Prop} (h : ∀ a, x = ok a → P a) : Sim x x fun a b => a = b ∧ P b :=
  (Sim.refl x).also P P (fun _ _ e => e ▸ Iff.rfl) h
theorem slot_sim (F : Follow) (hp : Robust p) (hs : s.slots.val ≤ 9 ∧ s.order.attempts.val ≤ 128 ∧ s.order.kits.val ≤ 512) (b : Builder) (hb : Batch.Bare b)
    (k : Usize) (hk : k.val < s.slots.val) (U : U32) (L : Layout) (hl : L.nonces.val.length ≤ 32 ∧ L.kits.val.length ≤ 32) :
    Sim (Layout.slot L b (p, s) k U) (slotCalls p s U.val k.val b) fun a x => a.2 = x.2 ∧ Batch.Bare x.2 ∧ a.1.nonces.val = L.nonces.val ++ x.1.1 ∧
      a.1.kits.val = L.kits.val ++ x.1.2 ∧ a.1.kept = L.kept ∧ x.1.1.length = (if k.val < s.order.attempts.val then 1 else 0) ∧
      x.1.2.length = (if k.val < s.order.kits.val then 1 else 0) ∧ (∀ l ∈ x.1.1, FitLifts l) ∧ ∀ l ∈ x.1.2, FitKits l := by
  simp only [Layout.slot, slotCalls, Tables.Proof.run_bind, word_self, set_of rfl]
  refine .bind' (Batch.map_sim _ _) ?_
  rintro c _ rfl
  have last (L1 : Layout) (b1 : Builder) (h1 : Batch.Bare b1) (hl : L1.kits.val.length ≤ 32) (u : List (Array (alloc.vec.Vec Lift) 2#usize)) :
      Sim (if k < s.order.kits then (do
        let i ← frazil.items.in_slot s.order.kits s.slots k
        let (x, c2) ← Builder.kits b1 p i U
        let v ← alloc.vec.Vec.push L1.kits x
        ok ({ L1 with kits := v }, c2)) else ok (L1, b1))
      ((if k.val < s.order.kits.val then (do
        let y ← ([·]) <$> (fun c => Builder.kits c p (word (inSlotOf s.order.kits.val s.slots.val k.val)) U : StateT Builder Result _)
        pure (u, y)) else (do let y ← pure []; pure (u, y)) : StateT Builder Result _) b1)
      fun a x => a.2 = x.2 ∧ Batch.Bare x.2 ∧ a.1.nonces = L1.nonces ∧ a.1.kits.val = L1.kits.val ++ x.1.2 ∧ a.1.kept = L1.kept ∧ x.1.1 = u ∧
        x.1.2.length = (if k.val < s.order.kits.val then 1 else 0) ∧ ∀ l ∈ x.1.2, FitKits l := by
    by_cases h : k.val < s.order.kits.val
    · rw [if_pos (by scalar_tac), if_pos h, if_pos h, Tables.Proof.run_bind, run_map, bind_assoc]
      refine .step (in_slot_spec' _ _ k (by omega) (by omega) hk) fun i hi => ?_
      rw [← hi, word_self]
      refine .bind' (sim_known _ fun a e => kits_ok F hp h1 e) ?_
      rintro ⟨x, b2⟩ _ ⟨rfl, f1, f2⟩
      rw [bind_tc_ok]
      exact .step (alloc.vec.Vec.push_spec L1.kits x (by scalar_tac)) fun v hv => .ret ⟨rfl, f2, rfl, hv, rfl, rfl, rfl, fun _ m => List.mem_singleton.1 m ▸ f1⟩
    · rw [if_neg (by scalar_tac), if_neg h, if_neg h, pure_bind]
      exact .ret ⟨rfl, h1, rfl, by simp, rfl, rfl, rfl, by simp⟩
  by_cases h : k.val < s.order.attempts.val
  · rw [if_pos (by scalar_tac), if_pos h, if_pos h, Tables.Proof.run_bind, run_map, bind_assoc, bind_assoc_eq]
    refine .step (in_slot_spec' _ _ k (by omega) (by omega) hk) fun i hi => ?_
    rw [← hi, word_self, bind_assoc_eq]
    refine .bind' (sim_known _ fun a e => lifted_ok F (b := { b with program := c }) hb e) ?_
    rintro ⟨x, b1⟩ _ ⟨rfl, f1, f2⟩
    simp only [uncurry_apply_pair, bind_assoc_eq, bind_tc_ok]
    refine .step (alloc.vec.Vec.push_spec L.nonces x (by scalar_tac)) fun v hv => ?_
    refine (last { L with nonces := v } b1 f2 hl.2 [x]).mono ?_
    rintro a y ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact ⟨a1, a2, by rw [a3, a6, hv], a4, a5, by rw [a6]; rfl, a7, fun _ m => List.mem_singleton.1 (a6 ▸ m) ▸ f1, a8⟩
  · rw [if_neg (by scalar_tac), if_neg h, if_neg h, pure_bind, bind_tc_ok]
    refine (last L { b with program := c } hb hl.2 []).mono ?_
    rintro a y ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact ⟨a1, a2, by simp [a3, a6], a4, a5, by rw [a6]; rfl, a7, by simp [a6], a8⟩
theorem slots_sim (F : Follow) (hp : Robust p) (hs : s.slots.val ≤ 9 ∧ s.order.attempts.val ≤ 128 ∧ s.order.kits.val ≤ 512) (b : Builder) (hb : Batch.Bare b)
    (U : U32) : Sim (Layout.new_loop ⟨0#usize, s.slots⟩ p s.birth s.order s.rid s.slots b ⟨.new _, .new _, .new _⟩ U)
      ((List.range s.slots.val).mapM (slotCalls p s U.val) b) fun a x => a.1 = x.2 ∧ a.2.nonces.val = x.1.flatMap (·.1) ∧ a.2.kits.val = x.1.flatMap (·.2) ∧
        a.2.kept.val = [] ∧ a.2.nonces.val.length = min s.slots.val s.order.attempts.val ∧ a.2.kits.val.length = min s.slots.val s.order.kits.val ∧
        (∀ l ∈ a.2.nonces.val, FitLifts l) ∧ ∀ l ∈ a.2.kits.val, FitKits l := by
  unfold Layout.new_loop
  rw [mapM_eq, List.range_eq_range', foldlM_run]
  refine Sim.loop _ _ (fun k (a : Builder × Layout) (x : List (List (Array (alloc.vec.Vec Lift) 2#usize) × List Kits) × Builder) =>
    a.1 = x.2 ∧ a.2.nonces.val = x.1.flatMap (·.1) ∧ a.2.kits.val = x.1.flatMap (·.2) ∧ a.2.kept.val = [] ∧
      a.2.nonces.val.length = min k s.order.attempts.val ∧ a.2.kits.val.length = min k s.order.kits.val ∧
      (∀ l ∈ a.2.nonces.val, FitLifts l) ∧ (∀ l ∈ a.2.kits.val, FitKits l) ∧ Batch.Bare a.1) _ s.slots ?_ ?_ _ 0#usize _ _ (by simp) (by simpa using hb)
  · rintro k it it' ⟨c, out⟩ ⟨l, c'⟩ hk e ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    simp only [Layout.new_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .bind' (slot_sim F hp hs c h8 k hk U out (by omega)) ?_
    rintro ⟨out1, c1⟩ ⟨x, _⟩ ⟨rfl, a8, a1, a2, a3, a4, a5, a6, a7⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7
    refine .ret ⟨_, rfl, rfl, by simp [a1, h1], by simp [a2, h2], by rw [← h3, ← a3], ?_, ?_, ?_, ?_, a8⟩
    · show out1.nonces.val.length = _
      rw [a1, List.length_append, h4, a4]; split <;> omega
    · show out1.kits.val.length = _
      rw [a2, List.length_append, h5, a5]; split <;> omega
    · exact fun y hy => (List.mem_append.1 (a1 ▸ hy)).elim (h6 y) (a6 y)
    · exact fun y hy => (List.mem_append.1 (a2 ▸ hy)).elim (h7 y) (a7 y)
  · rintro it it' ⟨c, out⟩ t e h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
    exact ⟨(c, out), by simp only [Layout.new_loop.body, e, bind_tc_ok, uncurry_apply_pair], h0, h1, h2, h3, h4, h5, h6, h7⟩
theorem layout_sim (F : Follow) (hρ : ∀ G, ∃ ρ : Wire → _, ∀ w, seed_engine.firm.lanes.Plan.reply G w = ok (ρ w)) {g : Group} (hp : Robust g.profile) (hs : IsSource g s) (t) :
    Sim (Layout.new g.profile t s) (laidOut g.profile t s) fun a x => a = x ∧ ∀ L G, a = .Ok (L, G) → Shaped s L := by
  have z := source_sizes hp hs
  have := robust_sizes hp
  unfold Layout.new laidOut
  simp only [preparers_eq, bind_tc_ok, crew, set_of rfl]
  refine .bind' (.refl _) ?_
  rintro c _ rfl
  refine .step (P := fun y => y.1 = g.profile ∧ y.2.val = if 1 < s.slots.val then s.birth.preparers.val else
    setOf ((rising s.birth.preparers.val).take (g.profile.f.val + 1))) ?_ ?_
  · split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    · rw [if_neg (by scalar_tac)]
      step as ⟨i, hi⟩
      step with lowest_spec _ i as ⟨x, hx⟩
      rw [hx, hi]
  rintro ⟨_, U⟩ ⟨rfl, hU⟩
  rw [← hU, show frazil.profile.CIRCLE = 22#usize by simp [frazil.profile.CIRCLE], toVec_nil]
  refine .bind' (.refl _) ?_
  rintro c1 _ rfl
  refine .bind' (slots_sim F hp z.2.2 _ ⟨rfl, Batch.vector_of (by simp)⟩ U) ?_
  rintro ⟨b1, L⟩ ⟨x, _⟩ ⟨rfl, a1, a2, a3, a4, a5, a6, a7⟩
  dsimp only at a1 a2 a3 a4 a5 a6 a7
  refine .bind' (.refl _) ?_
  rintro (G | e) _ rfl
  swap
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact .ret ⟨rfl, by simp⟩
  obtain ⟨ρ, hρ⟩ := hρ G
  simp only [branch_ok, bind_tc_ok, mapM_ok _ fun l : Kits => mapM_ok l.verdicts.val hρ, List.mapM_map, ← a1, ← a2, toVec_self, Function.comp_def, id]
  refine .step (keep_spec hρ L a3) ?_
  rintro ⟨b, L'⟩ ⟨k1, k2, k3⟩
  rw [← k3]
  cases b
  · exact .ret ⟨rfl, by simp⟩
  refine .ret ⟨by simp [← k1, ← k2, Function.comp_def], fun L'' G' e => ?_⟩
  obtain ⟨rfl, -⟩ : L' = L'' ∧ G = G' := by simpa using e
  refine ⟨⟨k1 ▸ a4, k2 ▸ a5⟩, fun k hk a ha => ?_, k2 ▸ a7, ?_⟩
  · rw [liftsOf, List.getElem?_eq_getElem hk]
    exact a6 _ (k1 ▸ List.getElem_mem hk) a ha
  · have f := mapM_length k3.symm
    rw [k2]
    refine List.ext_getElem (by simpa using f.length_eq.symm) fun i h1 h2 => ?_
    have := (mapM_length (List.forall₂_iff_get.1 f |>.2 i (by simpa using h2) (by simpa using h1))).length_eq
    simpa [(a7 _ (List.getElem_mem _)).2.2] using this.symm

/-! ## The run for u -/
theorem opening_sim {g : Group} (hp : Robust g.profile) (hs : IsSource g s) (t) :
    Sim (Opening.new t s) (openedOut t s) fun a x => a = x ∧ ∀ O G, a = .Ok (O, G) → O.rows.val.length = min s.slots.val s.order.attempts.val := by
  have z := source_sizes hp hs
  unfold Opening.new openedOut
  simp only [preparers_eq, bind_tc_ok, crew, set_of rfl]
  iterate 4 refine .bind' (.refl _) ?_; rintro _ _ rfl
  refine .step (core.cmp.Ord.min.trait_default_Usize.spec s.slots s.order.attempts) fun n hn => ?_
  have hn : n.val = min s.slots.val s.order.attempts.val := by rw [hn]; simp
  rename_i c
  refine .bind' (R := fun a x => a.1 = x.2 ∧ a.2.val = x.1 ∧ x.1.length = n.val) ?_ ?_
  · unfold Opening.new_loop
    rw [← hn, mapM_eq, List.range_eq_range', foldlM_run]
    refine Sim.loop _ _ (fun k (a : Program × alloc.vec.Vec Row) (x : List Row × Program) => a.1 = x.2 ∧ a.2.val = x.1 ∧ x.1.length = k) _ n ?_ ?_ _ 0#usize _ _
      (by simp) (by simp)
    · rintro k it it' ⟨c, out⟩ ⟨l, c'⟩ hk e ⟨rfl, h1, h2⟩
      dsimp only at h1 h2
      simp only [Opening.new_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map, rowCalls, Tables.Proof.run_bind, Script.turnTo, Script.given, Script.opens,
        Script.star, toVec_nil, crew, set_of rfl, word_self, Batch.word_zero, bind_assoc, ← word_of BOTH_val]
      refine .step (in_slot_spec' _ _ k (by omega) (by omega) (by omega)) fun i hi => ?_
      have : i.val ≤ 128 := hi ▸ (inSlotOf_le z.1).trans z.2.2.2.1
      refine .bind' (Batch.map_sim _ _) ?_
      rintro c1 _ rfl
      refine .step (Usize.mul_spec (x := frazil.profile.BOTH) (y := i) (by rw [BOTH_val]; scalar_tac)) fun a ha => ?_
      rw [← hi, ← word_of (show a.val = 2816 * i.val by rw [ha, BOTH_val])]
      refine .bind' (.refl _) ?_
      rintro ⟨x, c2⟩ _ rfl
      refine .bind' (.refl _) ?_
      rintro ⟨key, c3⟩ _ rfl
      refine .step (Usize.mul_spec (x := 256#usize) (y := i) (by scalar_tac)) fun b hb => ?_
      rw [← word_of (show b.val = 256 * i.val by simpa using hb)]
      refine .bind' (.refl _) ?_
      rintro ⟨minus, c4⟩ _ rfl
      refine .bind' (.refl _) ?_
      rintro ⟨u, c5⟩ _ rfl
      simp only [uncurry_apply_pair, bind_tc_ok]
      exact .step (alloc.vec.Vec.push_spec out _ (by rw [h1]; scalar_tac)) fun v hv => .ret ⟨_, rfl, rfl, by rw [← h1]; exact hv, by simp [h2]⟩
    · rintro it it' ⟨c, out⟩ t e h
      exact ⟨(c, out), by simp only [Opening.new_loop.body, e, bind_tc_ok, uncurry_apply_pair], h⟩
  rintro ⟨c4, rows⟩ ⟨l, _⟩ ⟨rfl, rfl, a2⟩
  refine .step (core.num.Usize.div_ceil_spec s.order.attempts 8#usize (by simp)) fun b hb => ?_
  rw [← word_of (show b.val = (s.order.attempts.val + 7) / 8 by simpa using hb)]
  refine .bind' (.refl _) ?_
  rintro c5 _ rfl
  refine .bind' (.refl _) ?_
  rintro ⟨check, c6⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro ⟨G | e, c7⟩ _ rfl
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, toVec_self]
    refine .ret ⟨rfl, fun O G' e => ?_⟩
    obtain ⟨rfl, -⟩ : _ = O ∧ G = G' := by simpa using e
    exact a2.trans hn
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, passed_on]
    exact .ret ⟨rfl, by simp⟩
theorem name_spec (W : Words64) (g : Group) (s : items.Source) (last : Digest) :
    batch.name g s last ⦃ r => bytes r.val = runName g s (bytes last.val) ⦄ := by
  unfold batch.name runName
  have := huge W
  simp only [lift, bind_tc_ok, preparers_eq]
  step as ⟨a, ha⟩
  refine spec_bind (extend_spec a _ (by simp [ha]; omega)) fun b hb => ?_
  refine spec_bind (extend_spec b _ (by simp [hb, ha]; omega)) fun c hc => ?_
  refine spec_bind (extend_spec c _ (by simp [hc, hb, ha]; omega)) fun d hd => ?_
  step with SeedEngine.Proof.runName_spec as ⟨r, hr⟩
  simp [hr, hd, hc, hb, ha, u32_to_le, crew]
theorem programs (F : Follow) (hρ : ∀ G, ∃ ρ : Wire → _, ∀ w, seed_engine.firm.lanes.Plan.reply G w = ok (ρ w)) : Programs := fun W g t s hp hs => by
  have a := layout_sim F hρ hp hs t
  have b := opening_sim hp hs t
  refine ⟨?_, ?_, fun L G e => a.of_ok (fun _ _ h => h.2) e L G rfl, fun O G e => b.of_ok (fun _ _ h => h.2) e O G rfl, name_spec W g s⟩
  · simpa using (a.mono fun a x h => (h.1 : id a = x)).eq
  · simpa using (b.mono fun a x h => (h.1 : id a = x)).eq

end Refine.FrazilRobust.Proof.Parts
