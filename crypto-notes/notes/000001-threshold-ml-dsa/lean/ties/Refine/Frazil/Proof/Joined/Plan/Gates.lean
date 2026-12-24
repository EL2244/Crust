import Refine.Frazil.Proof.Joined.Plan.Places
import Refine.Frazil.Proof.Joined.Depth
import Refine.Frazil.Proof.Joined.Lively
/-! # The gates, lifts and kept forms of a batch -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift)
open Refine.Frazil.Batch (Builds call gates fair newLift newLifts)
open Refine.Frazil.Tables (vector slice close)
set_option maxRecDepth 8000
variable {α β : Type} {b : Builder} {c c' : Program} {n k : ℕ}

abbrev BSt (b : Builder) (n : ℕ) : Prop := St b.program n
abbrev BGo (b b' : Builder) : Prop := Go [] b.program b'.program
abbrev Bits (k : ℕ) (b : Builder) (w : Wire) (r : ℕ) : Prop := Live b.program w .Bit k r
theorem then_spec {C : Type} {x : StateT C Result α} {f : α → StateT C Result β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → f a d ⦃ r => Q r ⦄) : (x >>= f) c ⦃ r => Q r ⦄ :=
  spec_bind (m := x c) h fun ⟨a, d⟩ p => k a d p
theorem map_spec {C : Type} {x : StateT C Result α} {f : α → β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → Q (f a, d)) : (f <$> x) c ⦃ r => Q r ⦄ :=
  spec_bind (m := x c) h fun ⟨a, d⟩ p => .ret (k a d p)
theorem call_spec {f : ℕ → Script.Calls α} {P : α → Program → Prop} (h : f b.all.val b.program ⦃ a c => P a c ⦄) :
    call f b ⦃ a b' => P a b'.program ⦄ := by
  unfold call
  rw [map_eq_pure_bind]
  exact spec_bind h fun ⟨_, _⟩ p => .ret p
/-- A map over a list, at the cost K for each item. -/
theorem list_ok (l : List α) (K : ℕ) (f : α → Builds β) (R : α → β → Builder → Prop) (h : BSt b n) (hn : n + l.length * K < 2 ^ 31)
    (lasts : ∀ {a y d d'}, BGo d d' → R a y d → R a y d')
    (hs : ∀ a ∈ l, ∀ d m, BGo b d → BSt d m → m + K < 2 ^ 31 → f a d ⦃ y d' => BSt d' (m + K) ∧ BGo d d' ∧ R a y d' ⦄) :
    l.mapM f b ⦃ out b' => BSt b' (n + l.length * K) ∧ BGo b b' ∧ List.Forall₂ (R · · b') l out ⦄ := by
  induction l generalizing b n with
  | nil => exact .ret ⟨by simpa using h, .refl _, .nil⟩
  | cons a l ih =>
    rw [List.length_cons, show n + (l.length + 1) * K = n + K + l.length * K by ring] at *
    rw [List.mapM_cons]
    refine then_spec (hs a (by simp) b n (.refl _) h (by omega)) fun y d ⟨s, g, r⟩ => ?_
    refine then_spec (ih s hn fun a ha d' m g' => hs a (by simp [ha]) d' m (g.trans g')) fun ys d' ⟨s', g', r'⟩ => ?_
    exact .ret ⟨s', g.trans g', .cons (lasts g' r) r'⟩
/-- The same for items that give wires. -/
theorem list_go (φ : β → List ℕ) (l : List α) (K : ℕ) (f : α → Builds β) (R : α → β → Builder → Prop) (h : BSt b n) (hn : n + l.length * K < 2 ^ 31)
    (lasts : ∀ {a y d d'}, Goes d.program d'.program → R a y d → R a y d')
    (hs : ∀ a ∈ l, ∀ d m, Goes b.program d.program → BSt d m → m + K < 2 ^ 31 →
      f a d ⦃ y d' => BSt d' (m + K) ∧ Go (φ y) d.program d'.program ∧ R a y d' ⦄) :
    l.mapM f b ⦃ out b' => BSt b' (n + l.length * K) ∧ Go (out.flatMap φ) b.program b'.program ∧ List.Forall₂ (R · · b') l out ⦄ := by
  induction l generalizing b n with
  | nil => exact .ret ⟨by simpa using h, .refl _, .nil⟩
  | cons a l ih =>
    rw [List.length_cons, show n + (l.length + 1) * K = n + K + l.length * K by ring] at *
    rw [List.mapM_cons]
    refine then_spec (hs a (by simp) b n (.refl _) h (by omega)) fun y d ⟨s, g, r⟩ => ?_
    refine then_spec (ih s hn fun a ha d' m g' => hs a (by simp [ha]) d' m (g.goes.trans g')) fun ys d' ⟨s', g', r'⟩ => ?_
    exact .ret ⟨s', List.flatMap_cons ▸ g.trans g', .cons (lasts g'.goes r) r'⟩
theorem vector_val {l : List α} (h : l.length < 2 ^ 32) : (vector l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [vector, this]
theorem slice_val {l : List α} (h : l.length < 2 ^ 32) : (slice l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [slice, this]
theorem rounds_eq {ring} {l : List Wire} {s} (h : List.Forall₂ (Live c · ring k ·) l s) : l.map (fun x => (node c.plan x.val).ready.val) = s := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, ih, a.2.2]
theorem live_mem {ring} {l : List Wire} {s} (h : List.Forall₂ (Live c · ring k ·) l s) {w} (hw : w ∈ l) : ∃ r, Live c w ring k r := by
  induction h with
  | nil => cases hw
  | cons a _ ih => exact (List.mem_cons.1 hw).elim (fun e => ⟨_, e ▸ a⟩) ih
/-- A form on live wires. -/
theorem form_facts {ring} {v : alloc.vec.Vec (Wire × Wire)} {q : List (ℕ × ℕ)} {x y} (h0 : v.val ≠ [] ∨ x.isSome)
    (hp : List.Forall₂ (fun a b => Live c a.1 ring k b.1 ∧ Live c a.2 ring k b.2) v.val q) (hx : Option.Rel (Live c · ring k ·) x y) :
    Names c ⟨v, x, none⟩ ring k ∧ readyOf c ⟨v, x, none⟩ + 1 = depth.keep q y := by
  have all : List.Forall₂ (Live c · ring k ·) ((v.val.flatMap fun a => [a.1, a.2]) ++ x.toList) ((q.flatMap fun a => [a.1, a.2]) ++ y.toList) := by
    refine List.rel_append ?_ (by cases hx; exacts [.cons ‹_› .nil, .nil])
    generalize v.val = p at hp
    clear h0
    induction hp with
    | nil => exact .nil
    | cons a _ ih => exact .cons a.1 (.cons a.2 ih)
  have e : formWires ⟨v, x, none⟩ = ((v.val.flatMap fun a => [a.1, a.2]) ++ x.toList).map (·.val) := by
    simp [formWires, List.map_flatMap]
  have e' : reads ⟨v, x, none⟩ = formWires ⟨v, x, none⟩ := by simp [reads, starWires]
  refine ⟨⟨?_, fun w hw => ?_, fun w hw => ?_⟩, ?_⟩
  · rw [e]
    rcases h0 with h0 | h0
    · obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil h0; simp [e]
    · obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h0; simp
  · rw [e', e] at hw; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw; exact (live_mem all ha).choose_spec.1
  · rw [e] at hw; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw; exact (live_mem all ha).choose_spec.2.1
  · rw [readyOf, e', e, List.map_map]
    exact congrArg (Build.most · + 1) (rounds_eq all)
theorem price_bits {v x} : price c ⟨v, x, none⟩ .Bit k 0 ≤ (v.val.length + 4) * (k + 1024) := by
  simp only [price, Build.room, starWires, Option.toList, List.flatMap_nil, List.map_nil, List.sum_nil]
  have : (k + 63) / 64 ≤ k + 1 := by omega
  nlinarith
theorem Goes.option {ring x y} (g : Goes c c') (h : Option.Rel (Live c · ring k ·) x y) : Option.Rel (Live c' · ring k ·) x y := by
  cases h; exacts [.some (g.live ‹_›), .none]
theorem Go.option {l ring x y} (g : Go l c c') (h : Option.Rel (Live c · ring k ·) x y) : Option.Rel (Live c' · ring k ·) x y := g.goes.option h
theorem room_Z (m k) : Build.room (.Z m) k = k := rfl
theorem small_of {p U : ℕ} (h : n + (p + 4) * (U + 1024) < 2 ^ 31) : p < 2 ^ 32 := by nlinarith

/-- A lift on k lanes, whose kept bit stands after round r. -/
def Lft (c : Program) (k r : ℕ) (l : Lift) : Prop := ∃ m : Usize, Live c l.drawn (.Z m) k 0 ∧ Sourced c.plan l.drawn ∧
  (∀ s ∈ l.square, Told c.plan s (.Z m) k 1) ∧ ∀ e ∈ l.kept, Told c.plan e .Bit k r
theorem Goes.lft {r l} (g : Goes c c') (h : Lft c k r l) : Lft c' k r l :=
  let ⟨m, a, b, d, e⟩ := h; ⟨m, g.live a, g.grows.sourced b, fun s hs => g.grows.told (d s hs), fun s hs => g.grows.told (e s hs)⟩
theorem Go.lft {i r l} (g : Go i c c') (h : Lft c k r l) : Lft c' k r l := g.goes.lft h
theorem Lft.mono {r r' l} (h : Lft c k r l) (hr : r ≤ r') : Lft c k r' l :=
  let ⟨m, a, b, d, e⟩ := h; ⟨m, a, b, d, fun s hs => (e s hs).mono hr⟩
/-- The last round of the forms that are kept under lifts. -/
def underDepth (y : Option ℕ) : List (Tables.Form ℕ) → ℕ → ℕ
  | t :: forms, m + 1 => max (depth.keep (close depth t y).1 (close depth t y).2) (underDepth y forms m)
  | _, _ => 0
theorem ring_ok {m : ℕ} (h : 1 ≤ m ∧ m ≤ 41) : Build.RingOk (.Z (Script.word m)) :=
  .inr (.inl ⟨_, .inl rfl, by rw [show (Script.word m).val = m from wval (by omega)]; exact h⟩)

variable (E : Engine) (W : Words64)
include E W
theorem keep_gate {p : List (Wire × Wire)} {q : List (ℕ × ℕ)} {x y} (h : BSt b n) (hn : n + (p.length + 4) * (k + 1024) < 2 ^ 31)
    (h0 : p ≠ [] ∨ x.isSome) (hp : List.Forall₂ (fun a d => Bits k b a.1 d.1 ∧ Bits k b a.2 d.2) p q) (hx : Option.Rel (Bits k b) x y) :
    gates.keep p x b ⦃ w b' => BSt b' (n + (p.length + 4) * (k + 1024)) ∧ BGo b b' ∧ Bits k b' w (depth.keep q y) ∧ Kept b'.program.plan w ⦄ := by
  have v := vector_val (small_of hn)
  obtain ⟨a, r⟩ := form_facts (v := vector p) (v.symm ▸ h0) (v.symm ▸ hp) hx
  exact spec_mono (call_spec (f := Script.keep ⟨vector p, x, none⟩) (keep_go E W h a b.all.val (price_bits.trans (by rw [v])) hn))
    fun ⟨_, _⟩ t => ⟨t.1, t.2.1, r ▸ t.2.2.1, t.2.2.2.1⟩
theorem steady (k : ℕ) : Steady gates BSt BGo (Bits k) (k + 1024) := by
  refine ⟨fun _ => .refl _, fun a b => a.trans b, St.mono, Go.live, fun {b n l s} one h hn h0 hl r => ?_, fun h hn h0 hp hx =>
    spec_mono (keep_gate E W h hn h0 hp hx) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, t.2.2.1⟩⟩
  have v := slice_val (l := l) (by omega)
  refine spec_mono (call_spec (f := fun _ c => Program.sum_of c (slice l) one) (sumOf_go E W h (l := slice l) (k := k) one (v.symm ▸ h0)
    (by rw [v]; exact fun w hw => live_mem r hw) (by rw [v]; omega) hn)) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, ?_⟩
  have := t.2.2.1
  rwa [v, rounds_eq r] at this
theorem fair_ok (count : ℕ) (h : BSt b n) (hn : n + count * (2 * (k + 1024)) < 2 ^ 31) : fair count k b ⦃ l b' =>
    BSt b' (n + count * (2 * (k + 1024))) ∧ BGo b b' ∧ List.Forall₂ (Bits k b') l (List.replicate count 0) ⦄ := by
  refine spec_mono (list_ok (List.range count) (2 * (k + 1024)) _ (fun _ w d => Bits k d w 0) h (by simpa) Go.live fun _ _ d m _ s hm =>
    spec_mono (call_spec (f := fun _ => Script.source .Bit k) (source_go E W s (ring := .Bit) (k := k) (.inl (.inl rfl))
      (by simp only [Build.room]; omega) hm)) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, t.2.2.1⟩)
    fun ⟨l, d⟩ ⟨s, g, r⟩ => ⟨by simpa using s, g, ?_⟩
  have e : l.length = count := by simpa using r.length_eq.symm
  exact List.forall₂_iff_get.2 ⟨by simp [e], fun i h1 h2 => by simpa using (List.forall₂_iff_get.1 r).2 i (by simpa using h2) h1⟩
theorem newLift_ok {m : ℕ} (hm : 1 ≤ m ∧ m ≤ 41) (h : BSt b n) (hn : n + 7 * (k + 1024) < 2 ^ 31) :
    newLift m k b ⦃ l b' => BSt b' (n + 7 * (k + 1024)) ∧ BGo b b' ∧ Lft b'.program k 0 l ⦄ := by
  generalize hU : k + 1024 = U at *
  have h1 : k + Build.room (.Z (Script.word m)) k + 4 ≤ 2 * U := (room_Z _ k).symm ▸ (by omega : k + k + 4 ≤ 2 * U)
  have a := source_go E W h (ring_ok hm) h1 (by omega)
  unfold newLift
  refine call_spec (P := fun l c => St c (n + 7 * U) ∧ Go [] b.program c ∧ Lft c k 0 l) ?_
  refine then_spec a fun ρ c ⟨s, g, l, d⟩ => ?_
  split
  · have v : (Script.vec [(ρ, ρ)]).val = [(ρ, ρ)] := vec_val (by simp)
    obtain ⟨a, r⟩ := form_facts (v := Script.vec [(ρ, ρ)]) (x := some ρ) (q := [(0, 0)]) (.inr rfl) (v.symm ▸ .cons ⟨l, l⟩ .nil) (.some l)
    refine map_spec (opens_go E W s a _ 0 (K := 5 * U) (by simp [price, v, room_Z, starWires]; omega) (by omega))
      fun u c' ⟨s', g', t, _⟩ => ⟨s'.mono (by omega), g.trans g', _, g'.live l, g'.grows.sourced d, fun x hx => ?_, by simp⟩
    cases hx
    rwa [Nat.max_zero, r] at t
  · exact .ret ⟨s.mono (by omega), g, _, l, d, by simp, by simp⟩
theorem newLifts_ok {m count : ℕ} (hm : count ≤ m ∧ m ≤ 41) (h : BSt b n) (hn : n + count * (7 * (k + 1024)) < 2 ^ 31) :
    newLifts m count k b ⦃ l b' => BSt b' (n + count * (7 * (k + 1024))) ∧ BGo b b' ∧ l.length = count ∧ ∀ x ∈ l, Lft b'.program k 0 x ⦄ := by
  refine spec_mono (list_ok (List.range count) (7 * (k + 1024)) _ (fun _ x d => Lft d.program k 0 x) h (by simpa) Go.lft
    fun i hi d _ _ s hd => newLift_ok E W (by have := List.mem_range.1 hi; omega) s hd)
    fun ⟨l, d⟩ ⟨s, g, r⟩ => ⟨by simpa using s, g, by simpa using r.length_eq.symm, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact (List.forall₂_iff_get.1 r).2 i (r.length_eq ▸ hi) hi
theorem under_ok (N : ℕ) {further y} : ∀ {forms s} {lifts : List Lift} {b : Builder} {n : ℕ}, BSt b n →
    n + forms.length * ((N + 5) * (k + 1024)) < 2 ^ 31 → List.Forall₂ (FormRel (Bits k b)) forms s → Option.Rel (Bits k b) further y →
    (∀ t ∈ forms, Form.Small N t ∧ (Form.Named t ∨ further.isSome)) → (∀ l ∈ lifts, Lft b.program k 0 l) →
    Batch.under further forms lifts b ⦃ r b' => BSt b' (n + forms.length * ((N + 5) * (k + 1024))) ∧ BGo b b' ∧ r.1.length = lifts.length ∧
      (∀ l ∈ r.1, Lft b'.program k r.2 l) ∧ r.2 = underDepth y s lifts.length ∧
      r.2 * 512 ≤ n + forms.length * ((N + 5) * (k + 1024)) ∧ (forms ≠ [] → lifts ≠ [] → 1 ≤ r.2) ⦄
  | _, _, lifts, b, n, h, _, .nil, _, _, hl => by
    rw [show Batch.under further [] lifts = pure (lifts, 0) by cases lifts <;> rfl]
    exact .ret ⟨by simpa using h, .refl _, rfl, hl, by cases lifts <;> rfl, by simp, by simp⟩
  | _, _, [], b, n, h, _, .cons _ _, _, _, hl => .ret ⟨h.mono (by omega), .refl _, rfl, hl, rfl, by simp, by simp⟩
  | t :: forms, u :: s, l :: lifts, b, n, h, hn, .cons a rest, hy, hf, hl => by
    have S := steady E W k
    obtain ⟨⟨sm, sm'⟩, nm⟩ := hf t (by simp)
    rw [List.length_cons, show n + (forms.length + 1) * ((N + 5) * (k + 1024)) =
      n + (k + 1024) + (N + 4) * (k + 1024) + forms.length * ((N + 5) * (k + 1024)) by ring] at *
    unfold Batch.under
    refine then_spec (close_ok S h (by omega) a hy sm' nm) fun x b1 ⟨s1, g1, e1, n1, e2, r1⟩ => ?_
    have le : (x.1.length + 4) * (k + 1024) ≤ (N + 4) * (k + 1024) := Nat.mul_le_mul_right _ (by rw [e1]; omega)
    have v := vector_val (l := x.1) (small_of (n := 0) (U := k) (by omega))
    obtain ⟨f1, f2⟩ := form_facts (c := b1.program) (v := vector x.1) (q := (close depth u y).1) (v.symm ▸ n1)
      (by rw [v, e1, e2]; exact a.products.imp fun _ _ p => ⟨g1.live p.1, g1.live p.2⟩) r1
    obtain ⟨m, l1, l2, l3, -⟩ := g1.lft (hl l (by simp))
    refine then_spec (call_spec (f := fun all => Script.keepUnder ⟨vector x.1, x.2, none⟩ all l.drawn) (keepUnder_go E W s1 f1 b1.all.val l1.1 (K := (N + 4) * (k + 1024)) (price_bits.trans (by rw [v]; exact le)) (by omega)))
      fun e b2 ⟨s2, g2, t2, r2⟩ => ?_
    refine then_spec (call_spec (f := fun _ => Script.readyAt e) (readyAt_ok E W s2 t2)) fun r b3 ⟨e3, r3, r4⟩ => ?_
    have g := g1.trans g2
    rw [← e3] at g s2 t2 g2
    refine then_spec (under_ok N s2 hn (rest.imp fun _ _ p => ⟨p.1.imp fun _ _ z => ⟨g.live z.1, g.live z.2⟩, p.2.imp fun _ _ => g.live, p.3⟩)
      (g.option hy) (fun z hz => hf z (by simp [hz])) fun z hz => g.lft (hl z (by simp [hz])))
      fun z b4 ⟨s4, g4, z1, z2, z3, z4, _⟩ => .ret ⟨s4, g.trans g4, by simp [z1], fun j hj => ?_, ?_, ?_, fun _ _ => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · refine ⟨m, (g2.trans g4).live l1, (g2.trans g4).grows.sourced l2, fun q hq => (g2.trans g4).grows.told (l3 q hq), fun q hq => ?_⟩
        cases hq
        exact (g4.grows.told t2).mono (by rw [r3, r2]; exact le_max_left ..)
      · exact (z2 j hj).mono (le_max_right ..)
    · show max r z.2 = _
      rw [r3, r2, f2, z3]; rfl
    · show max r z.2 * 512 ≤ _
      omega
    · show 1 ≤ max r z.2
      omega

end Refine.Frazil.Joined
