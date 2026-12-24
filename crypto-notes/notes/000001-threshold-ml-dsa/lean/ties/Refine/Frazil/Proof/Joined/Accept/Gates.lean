import Refine.Frazil.Proof.Joined.Accept.Calls
import Refine.Frazil.Proof.Joined.Plan.Gates
/-! # Gates, lifts and kept forms break no rule -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift)
open Refine.Frazil.Batch (Builds call gates fair newLift newLifts)
open Refine.Frazil.Tables (vector slice close)
set_option maxRecDepth 8000
variable {α β : Type} {b b' : Builder} {c c' : Program} {n k v : ℕ} {J : Wire → Prop}

/-- All holders prepare, and they send from the present slot. -/
structure Staffed (b : Builder) : Prop where
  all : b.program.plan.parties.preparers = b.all ∧ b.all.val ≠ 0 ∧ 2 * b.program.plan.terms.f.val < Build.card b.all
  slot : 1 < b.program.plan.terms.slots.val ∧ b.program.packs = true ∨ b.program.slot = 0#usize
def CSt (v : ℕ) (b : Builder) (n : ℕ) : Prop := St b.program n ∧ Clean v b.program ∧ Staffed b
def CGo (J : Wire → Prop) (b b' : Builder) : Prop := Calm J b.program b'.program ∧ b'.all = b.all
abbrev SGo := CGo fun _ => False
def CBits (k : ℕ) (b : Builder) (w : Wire) (r : ℕ) : Prop := Live b.program w .Bit k r ∧ Near b.program w.val
theorem CGo.refl (J) (b : Builder) : CGo J b b := ⟨.refl _ _, rfl⟩
theorem CGo.trans {b''} (x : CGo J b b') (y : CGo J b' b'') : CGo J b b'' := ⟨x.1.trans y.1, y.2.trans x.2⟩
theorem CGo.any (x : SGo b b') : CGo J b b' := ⟨x.1.any, x.2⟩
theorem CGo.weaken {J'} (x : CGo J b b') (h : ∀ w, J w → J' w) : CGo J' b b' := ⟨x.1.weaken fun w _ => h w, x.2⟩
theorem CGo.bits {w r} (x : CGo J b b') (h : CBits k b w r) : CBits k b' w r := ⟨x.1.goes.live h.1, x.1.near h.2⟩
theorem CSt.mono {m} (h : CSt v b n) (e : n ≤ m) : CSt v b m := ⟨h.1.mono e, h.2⟩
theorem CGo.staffed (x : CGo J b b') (h : Staffed b) : Staffed b' := by
  obtain ⟨a, d⟩ := x.1.goes.1.fixed
  exact ⟨by rw [a, d, x.2]; exact h.all, by rw [a, x.1.slot, x.1.goes.2.2.2]; exact h.slot⟩
theorem set_self (U : U32) : Build.set U.val = U := UScalar.eq_of_val_eq (by
  show (BitVec.ofNat _ U.bv.toNat).toNat = U.bv.toNat
  simp)
theorem Staffed.sends (h : Staffed b) {ring} (r : ring = .Bit ∨ Build.Binary ring) (q : Prop) : Sends b.program ring (Build.set b.all.val) q := by
  rw [set_self]
  have := h.all
  refine ⟨⟨this.2.1, by rw [this.1]; exact Nat.and_self _, by unfold Build.Panel; split <;> omega⟩, h.slot.imp (⟨·, r, this.1.symm⟩) fun e => ?_⟩
  unfold Build.slotOf; rw [e, ite_self]
/-- A call on the program, with its state. -/
theorem call_cl {f : ℕ → Script.Calls α} {P : α → Program → Prop} {m} (s : Staffed b)
    (h : f b.all.val b.program ⦃ a c => St c m ∧ Clean v c ∧ Calm J b.program c ∧ P a c ⦄) :
    call f b ⦃ a b' => CSt v b' m ∧ CGo J b b' ∧ P a b'.program ⦄ := by
  unfold call
  rw [map_eq_pure_bind]
  exact spec_bind h fun ⟨_, _⟩ p => .ret ⟨⟨p.1, p.2.1, CGo.staffed (J := J) ⟨p.2.2.1, rfl⟩ s⟩, ⟨p.2.2.1, rfl⟩, p.2.2.2⟩
theorem list_cl (l : List α) (K : ℕ) (f : α → Builds β) (R : β → Builder → Prop) (h : CSt v b n) (hn : n + l.length * K < 2 ^ 31)
    (lasts : ∀ {y d d'}, SGo d d' → R y d → R y d')
    (hs : ∀ a ∈ l, ∀ d m, CSt v d m → m + K < 2 ^ 31 → f a d ⦃ y d' => CSt v d' (m + K) ∧ SGo d d' ∧ R y d' ⦄) :
    l.mapM f b ⦃ out b' => CSt v b' (n + l.length * K) ∧ SGo b b' ∧ out.length = l.length ∧ ∀ y ∈ out, R y b' ⦄ := by
  induction l generalizing b n with
  | nil => exact .ret ⟨by simpa using h, .refl _ _, rfl, by simp⟩
  | cons a l ih =>
    rw [List.length_cons, show n + (l.length + 1) * K = n + K + l.length * K by ring] at *
    rw [List.mapM_cons]
    refine then_spec (hs a (by simp) b n h (by omega)) fun y d ⟨s, g, r⟩ => ?_
    refine then_spec (ih s hn fun a ha => hs a (by simp [ha])) fun ys d' ⟨s', g', e, r'⟩ => ?_
    exact .ret ⟨s', g.trans g', by simp [e], fun z hz => (List.mem_cons.1 hz).elim (· ▸ lasts g' r) (r' z)⟩
/-- The same for items that read what stood before the list. -/
theorem list_from (l : List α) (K : ℕ) (f : α → Builds β) (R : β → Builder → Prop) (h : CSt v b n) (hn : n + l.length * K < 2 ^ 31)
    (lasts : ∀ {y d d'}, SGo d d' → R y d → R y d')
    (hs : ∀ a ∈ l, ∀ d m, SGo b d → CSt v d m → m + K < 2 ^ 31 → f a d ⦃ y d' => CSt v d' (m + K) ∧ SGo d d' ∧ R y d' ⦄) :
    l.mapM f b ⦃ out b' => CSt v b' (n + l.length * K) ∧ SGo b b' ∧ out.length = l.length ∧ ∀ y ∈ out, R y b' ⦄ := by
  induction l generalizing b n with
  | nil => exact .ret ⟨by simpa using h, .refl _ _, rfl, by simp⟩
  | cons a l ih =>
    rw [List.length_cons, show n + (l.length + 1) * K = n + K + l.length * K by ring] at *
    rw [List.mapM_cons]
    refine then_spec (hs a (by simp) b n (.refl _ _) h (by omega)) fun y d ⟨s, g, r⟩ => ?_
    refine then_spec (ih s hn fun a ha d' m g' => hs a (by simp [ha]) d' m (g.trans g')) fun ys d' ⟨s', g', e, r'⟩ => ?_
    exact .ret ⟨s', g.trans g', by simp [e], fun z hz => (List.mem_cons.1 hz).elim (· ▸ lasts g' r) (r' z)⟩
/-- A form on bits keeps the rules. -/
theorem bits_fair {u : alloc.vec.Vec (Wire × Wire)} {q : List (ℕ × ℕ)} {x y} (k0 : 0 < k) (h0 : u.val ≠ [] ∨ x.isSome)
    (hp : List.Forall₂ (fun a d => CBits k b a.1 d.1 ∧ CBits k b a.2 d.2) u.val q) (hx : Option.Rel (CBits k b) x y) :
    Fair v b.program ⟨u, x, none⟩ .Bit k ∧ readyOf b.program ⟨u, x, none⟩ + 1 = depth.keep q y ∧
      ∀ w ∈ reads ⟨u, x, none⟩, ¬ Own b.program.plan w := by
  obtain ⟨a, r⟩ := form_facts (c := b.program) (ring := .Bit) (k := k) (y := y) h0 (hp.imp fun _ _ t => ⟨t.1.1, t.2.1⟩) (by cases hx; exacts [.some ‹CBits ..›.1, .none])
  have e' : reads ⟨u, x, none⟩ = formWires ⟨u, x, none⟩ := by simp [reads, starWires]
  refine ⟨⟨a, fun w hw => ?_, ⟨by simp [Build.Inner], nofun, k0⟩, nofun⟩, r, fun w hw o => by simpa [Build.Binary, (a.wires w (e' ▸ hw)).2.1] using o.2.1⟩
  simp only [e', formWires, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at hw
  rcases hw with ⟨z, hz, hw⟩ | ⟨z, rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have := (List.forall₂_iff_get.1 hp).2 i hi (hp.length_eq ▸ hi)
    simp at hw; rcases hw with rfl | rfl
    exacts [this.1.2, this.2.2]
  · cases hx; exact ‹CBits ..›.2

/-- A lift on k lanes that no wire reads modulo 2 yet. -/
def Unused (c : Program) (k : ℕ) (l : Lift) : Prop := ∃ m : Usize, Live c l.drawn (.Z m) k 0 ∧ Sourced c.plan l.drawn ∧ Near c l.drawn.val ∧ Fresh c.plan l.drawn
theorem CGo.unused {l} (g : CGo J b b') (h : Unused b.program k l) (j : ¬ J l.drawn) : Unused b'.program k l :=
  let ⟨m, a, d, e, f⟩ := h; ⟨m, g.1.goes.live a, g.1.goes.grows.sourced d, g.1.near e, g.1.fresh f j⟩
abbrev drawns (l : List Lift) : List Wire := l.map (·.drawn)

variable (E : Engine) (W : Words64) {U : ℕ} (k0 : 0 < k) (hU : k + 1024 = U)
include E W k0 hU
theorem steady_cl : SteadyTo 180 gates (CSt v) SGo (CBits k) U := by
  refine ⟨.refl _, CGo.trans, CSt.mono, CGo.bits, fun {b n l s} one h hn h0 hl r => ?_, fun {b n p q x y} h hn h0 hp hx d => ?_⟩
  · have u := slice_val (l := l) (by omega)
    have r' : List.Forall₂ (Live b.program · .Bit k ·) l s := r.imp fun _ _ t => t.1
    refine call_cl (f := fun _ c => Program.sum_of c (slice l) one) (P := fun w c => Live c w .Bit k _ ∧ Near c w.val) h.2.2
      (spec_mono (sumOf_cl E W h.1 h.2.1 (l := slice l) (k := k) one (u.symm ▸ h0) (by rw [u]; exact fun w hw => live_mem r' hw) (fun w hw => ?_) k0
        (by rw [u]; omega) hn) fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2.1, ?_, t.2.2.2⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (u ▸ hw)
      exact ((List.forall₂_iff_get.1 r).2 i hi (r.length_eq ▸ hi)).2
    · have := t.1.2.2.1
      rwa [u, rounds_eq r'] at this
  · have u := vector_val (small_of (hU ▸ hn))
    obtain ⟨a, r, o⟩ := bits_fair (v := v) (u := vector p) k0 (u.symm ▸ h0) (u.symm ▸ hp) hx
    exact call_cl (f := Script.keep ⟨vector p, x, none⟩) (P := fun w c => Live c w .Bit k _ ∧ Near c w.val) h.2.2
      (spec_mono (keep_cl E W h.1 h.2.1 a (h.2.2.sends (.inl rfl) _) o (r ▸ d) (price_bits.trans (by rw [u, hU])) hn)
        fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2.1, r ▸ t.1.2.2.1, t.2.2.2⟩)
theorem fair_cl (count : ℕ) (h : CSt v b n) (hn : n + count * (2 * U) < 2 ^ 31) : fair count k b ⦃ l b' =>
    CSt v b' (n + count * (2 * U)) ∧ SGo b b' ∧ List.Forall₂ (CBits k b') l (List.replicate count 0) ⦄ := by
  refine spec_mono (list_cl (List.range count) (2 * U) _ (fun w d => CBits k d w 0) h (by simpa) CGo.bits fun _ _ d m s hm =>
    call_cl (f := fun _ => Script.source .Bit k) (P := fun w c => Live c w .Bit k 0 ∧ Near c w.val) s.2.2
      (spec_mono (source_cl E W s.1 s.2.1 (ring := .Bit) (.inl (.inl rfl)) (by simp [Build.Inner]) k0 (by simp only [Build.room]; omega) hm)
        fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2.1, t.1.2.2.1, t.2.2.2.1⟩)) fun ⟨l, d⟩ ⟨s, g, e, r⟩ => ⟨by simpa using s, g, ?_⟩
  exact List.forall₂_iff_get.2 ⟨by simpa using e, fun i h1 h2 => by simpa using r _ (List.getElem_mem h1)⟩
theorem newLift_cl {m : ℕ} (hm : 1 ≤ m ∧ m ≤ 41) (mv : m ≤ v) (h : CSt v b n) (hn : n + 7 * U < 2 ^ 31) :
    newLift m k b ⦃ l b' => CSt v b' (n + 7 * U) ∧ SGo b b' ∧ Unused b'.program k l ∧ b.program.plan.nodes.val.length ≤ l.drawn.val ⦄ := by
  unfold newLift
  refine call_cl (P := fun l c => Unused c k l ∧ b.program.plan.nodes.val.length ≤ l.drawn.val) h.2.2 ?_
  have a := source_cl E W h.1 h.2.1 (ring := .Z (Script.word m)) (K := 2 * U) (ring_ok hm) (by simp [Build.Inner]) k0
    (by have := room_Z (Script.word m) k; omega) (by omega)
  refine then_spec a fun ρ c ⟨⟨s, g, l, d⟩, cl, st, nr, fr, new⟩ => ?_
  have fr := fr ⟨_, rfl⟩
  split
  · have u : (Script.vec [(ρ, ρ)]).val = [(ρ, ρ)] := vec_val (by simp)
    obtain ⟨a, r⟩ := form_facts (v := Script.vec [(ρ, ρ)]) (x := some ρ) (q := [(0, 0)]) (.inr rfl) (u.symm ▸ .cons ⟨l, l⟩ .nil) (.some l)
    have sf : Staffed { b with program := c } := CGo.staffed (J := fun _ => False) ⟨st, rfl⟩ h.2.2
    refine map_spec (opens_cl E W s cl (k := k) ⟨a, by simp [reads, formWires, starWires, u, nr], ⟨by simp [Build.Inner], fun n e => ?_, k0⟩, nofun⟩
      (sf.sends (.inr ⟨_, rfl⟩) _) (fun _ _ _ => ⟨ρ, u, rfl, rfl⟩) (by rw [Nat.max_zero, r]; decide) (K := 5 * U)
      (by simp [price, u, room_Z, starWires]; omega) (by omega)) fun u c' ⟨⟨s', g'⟩, cl', st', _⟩ =>
      ⟨s'.mono (by omega), cl', st.trans st', ⟨_, g'.live l, g'.grows.sourced d, st'.near nr, st'.fresh fr id⟩, new⟩
    cases e; exact (wval (by omega)).trans_le mv
  · exact .ret ⟨s.mono (by omega), cl, st, ⟨_, l, d, nr, fr⟩, new⟩
theorem lifts_cl {m : ℕ} (hm : m ≤ 41) (mv : m ≤ v) : ∀ (l : List ℕ) {b : Builder} {n : ℕ}, (∀ i ∈ l, i < m) → CSt v b n →
    n + l.length * (7 * U) < 2 ^ 31 → l.mapM (fun i => newLift (m - i) k) b ⦃ out b' => CSt v b' (n + l.length * (7 * U)) ∧ SGo b b' ∧
      out.length = l.length ∧ (∀ x ∈ out, Unused b'.program k x ∧ b.program.plan.nodes.val.length ≤ x.drawn.val) ∧ (drawns out).Nodup ⦄
  | [], b, n, _, h, _ => .ret ⟨by simpa using h, .refl _ _, rfl, by simp, by simp⟩
  | a :: l, b, n, hl, h, hn => by
    rw [List.length_cons, show n + (l.length + 1) * (7 * U) = n + 7 * U + l.length * (7 * U) by ring] at *
    rw [List.mapM_cons]
    have := hl a (by simp)
    refine then_spec (newLift_cl E W k0 hU (by omega) (by omega) h (by omega)) fun y d ⟨s, g, r, new⟩ => ?_
    refine then_spec (lifts_cl hm mv l (fun i hi => hl i (by simp [hi])) s hn) fun ys d' ⟨s', g', e, r', nd⟩ => ?_
    refine .ret ⟨s', g.trans g', by simp [e], fun z hz => (List.mem_cons.1 hz).elim (· ▸ ⟨g'.unused r id, new⟩)
      fun hz => ⟨(r' z hz).1, g.1.goes.1.nodes.1.trans (r' z hz).2⟩, List.nodup_cons.2 ⟨fun q => ?_, nd⟩⟩
    obtain ⟨z, hz, q⟩ := List.mem_map.1 q
    have := (r' z hz).2; have := r.choose_spec.1.1.1
    have e : z.drawn.val = y.drawn.val := congrArg (·.val) q
    omega
theorem newLifts_cl {m count : ℕ} (hm : count ≤ m ∧ m ≤ 41) (mv : m ≤ v) (h : CSt v b n) (hn : n + count * (7 * U) < 2 ^ 31) :
    newLifts m count k b ⦃ out b' => CSt v b' (n + count * (7 * U)) ∧ SGo b b' ∧
      out.length = count ∧ (∀ x ∈ out, Unused b'.program k x ∧ b.program.plan.nodes.val.length ≤ x.drawn.val) ∧ (drawns out).Nodup ⦄ := by
  simpa [newLifts] using lifts_cl E W k0 hU hm.2 mv (List.range count) (fun i hi => by have := List.mem_range.1 hi; omega) h (by simpa)
theorem under_cl (N : ℕ) {further y r₀} (hr : r₀ < 180) (hy' : ∀ x ∈ y, x ≤ r₀) : ∀ {forms s} {lifts : List Lift} {b : Builder} {n : ℕ}, CSt v b n →
    n + forms.length * ((N + 5) * U) < 2 ^ 31 → List.Forall₂ (FormRel (CBits k b)) forms s → Option.Rel (CBits k b) further y →
    (∀ t ∈ forms, Form.Small N t ∧ (Form.Named t ∨ further.isSome)) → (∀ t ∈ s, FormUpto r₀ t) →
    (∀ l ∈ lifts.take forms.length, Unused b.program k l) → (drawns (lifts.take forms.length)).Nodup →
    Batch.under further forms lifts b ⦃ r b' => CSt v b' (n + forms.length * ((N + 5) * U)) ∧ CGo (· ∈ drawns lifts) b b' ∧ r.2 ≤ r₀ + 1 ∧
      r.2 * 512 ≤ n + forms.length * ((N + 5) * U) ⦄
  | _, _, lifts, b, n, h, _, .nil, _, _, _, _, _ => by
    rw [show Batch.under further [] lifts = pure (lifts, 0) by cases lifts <;> rfl]
    exact .ret ⟨by simpa using h, .refl _ _, by simp, by simp⟩
  | _, _, [], b, n, h, _, .cons _ _, _, _, _, _, _ => .ret ⟨h.mono (by omega), .refl _ _, by simp, by simp⟩
  | t :: forms, u :: s, l :: lifts, b, n, h, hn, .cons a rest, hy, hf, ub, hl, nd => by
    have S := steady_cl (v := v) E W k0 hU
    obtain ⟨⟨sm, sm'⟩, nm⟩ := hf t (by simp)
    rw [List.length_cons, List.take_succ_cons] at hl nd
    rw [List.length_cons, show n + (forms.length + 1) * ((N + 5) * U) =
      n + U + (N + 4) * U + forms.length * ((N + 5) * U) by ring] at *
    unfold Batch.under
    refine then_spec (close_ok' S h (by omega) a hy sm' nm (ub u (by simp)) hy') fun x b1 ⟨s1, g1, e1, n1, e2, r1, u1⟩ => ?_
    have le : (x.1.length + 4) * U ≤ (N + 4) * U := Nat.mul_le_mul_right _ (by rw [e1]; omega)
    have z := vector_val (l := x.1) (small_of (n := 0) (U := k) (by rw [hU]; omega))
    obtain ⟨f1, f2, f3⟩ := bits_fair (v := v) (b := b1) (u := vector x.1) (q := (close depth u y).1) k0 (z.symm ▸ n1)
      (by rw [z, e1, e2]; exact a.products.imp fun _ _ p => ⟨g1.bits p.1, g1.bits p.2⟩) r1
    have dp : readyOf b1.program ⟨vector x.1, x.2, none⟩ + 1 ≤ r₀ + 1 := by
      rw [f2]; exact Depth.keep_upto (by rw [e2]; exact (ub u (by simp)).1) u1
    obtain ⟨m, l1, l2, l3, l4⟩ := g1.unused (hl l (by simp)) id
    refine then_spec (call_cl (f := fun all => Script.keepUnder ⟨vector x.1, x.2, none⟩ all l.drawn) (J := (l.drawn = ·)) s1.2.2
      (spec_mono (keepUnder_cl E W s1.1 s1.2.1 f1 (s1.2.2.sends (.inl rfl) _) l1 l3 l2 l4 rfl f3 (by omega) (K := (N + 4) * U)
        (price_bits.trans (by rw [z, hU]; exact le)) (by omega)) fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2, t.1.2.2⟩)) fun e b2 ⟨s2, g2, t2, r2⟩ => ?_
    refine then_spec (call_cl (f := fun _ => Script.readyAt e) (J := fun _ => False) (P := fun a _ => a ≤ r₀ + 1 ∧ a * 512 ≤ _) s2.2.2
      (spec_mono (readyAt_ok E W s2.1 t2) fun ⟨_, _⟩ ⟨e3, r3, r4⟩ => ⟨e3 ▸ s2.1, e3 ▸ s2.2.1, e3 ▸ .refl _ _, by rw [r3, r2]; exact dp, r4⟩))
      fun r b3 ⟨s3, g3, r3, r4⟩ => ?_
    have g : CGo (l.drawn = ·) b b3 := (g1.any.trans g2).trans g3.any
    obtain ⟨nd1, nd2⟩ := List.nodup_cons.1 nd
    refine then_spec (under_cl N hr hy' s3 hn (rest.imp fun _ _ p => ⟨p.1.imp fun _ _ z => ⟨g.bits z.1, g.bits z.2⟩, p.2.imp fun _ _ => g.bits, p.3⟩)
      (by cases hy; exacts [.some (g.bits ‹_›), .none]) (fun z hz => hf z (by simp [hz])) (fun z hz => ub z (by simp [hz]))
      (fun z hz => g.unused (hl z (by simp [hz])) fun q => nd1 (List.mem_map.2 ⟨z, hz, q.symm⟩)) nd2)
      fun z b4 ⟨s4, g4, z1, z2⟩ => .ret ⟨s4, (g.weaken fun _ q => by simp [← q]).trans (g4.weaken fun _ q => by simp [q]), max_le r3 z1, ?_⟩
    show max r z.2 * 512 ≤ _
    omega

end Refine.Frazil.Joined
