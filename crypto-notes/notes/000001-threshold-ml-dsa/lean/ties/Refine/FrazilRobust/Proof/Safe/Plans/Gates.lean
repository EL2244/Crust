import Refine.FrazilRobust.Proof.Safe.Plans.Calls
import Refine.FrazilRobust.Proof.Safe.Plans.Count
import Refine.Frazil.Proof.Joined.Lively
import Refine.Frazil.Proof.Batch.Kits
/-! # Gates, lifts and kept forms -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.Frazil (Script.source Script.given Script.low Script.keep Script.keepUnder Script.opens Script.output Script.readyAt Script.word Script.vec
  Script.linear)
open frazil.batch (Builder Lift Kits)
open Refine.Frazil.Batch (Builds call gates fair newLift newLifts under digitForms Bare)
open Refine.Frazil.Tables (vector slice close)
open Refine.Frazil.Joined (depth SteadyTo FormRel FormUpto Upto Form.Small Form.Named Lively digitsOf)
set_option maxRecDepth 8000
variable {α β : Type} {b b' : Builder} {c c' : Program} {n k a w : ℕ} {J : Wire → Prop}

def CSt (b : Builder) (n : ℕ) : Prop := St b.all b.program n ∧ Bare b
def CGo (J : Wire → Prop) (a w : ℕ) (b b' : Builder) : Prop := Go J a w b.program b'.program ∧ b'.all = b.all
abbrev SGo := CGo fun _ => False
abbrev Bits (k : ℕ) (b : Builder) (w : Wire) (r : ℕ) : Prop := Live b.program w .Bit k r
theorem CGo.refl (J) (b : Builder) : CGo J 0 0 b b := ⟨.refl _ _, rfl⟩
theorem CGo.trans {b'' a' w'} (x : CGo J a w b b') (y : CGo J a' w' b' b'') : CGo J (a + a') (w + w') b b'' := ⟨x.1.trans y.1, y.2.trans x.2⟩
theorem CGo.weaken {J' a' w'} (x : CGo J a w b b') (h : ∀ w, J w → J' w) (ha : a ≤ a') (hw : w ≤ w') : CGo J' a' w' b b' :=
  ⟨x.1.weaken (fun w _ => h w) ha hw, x.2⟩
theorem CGo.any (x : SGo a w b b') : CGo J a w b b' := x.weaken nofun le_rfl le_rfl
theorem CGo.le {a' w'} (x : CGo J a w b b') (ha : a ≤ a') (hw : w ≤ w') : CGo J a' w' b b' := x.weaken (fun _ => id) ha hw
theorem CSt.mono {m} (h : CSt b n) (e : n ≤ m) : CSt b m := ⟨h.1.mono e, h.2⟩
/-- A call on the program, with its state. -/
theorem call_go {f : ℕ → Frazil.Script.Calls α} {P : α → Program → Prop} {m} (s : Bare b)
    (h : f b.all.val b.program ⦃ x c => St b.all c m ∧ Go J a w b.program c ∧ P x c ⦄) :
    call f b ⦃ x b' => CSt b' m ∧ CGo J a w b b' ∧ P x b'.program ⦄ := by
  unfold call
  rw [map_eq_pure_bind]
  exact spec_bind h fun ⟨_, _⟩ p => .ret ⟨⟨p.1, s⟩, ⟨p.2.1, rfl⟩, p.2.2⟩
/-- A circuit that keeps K places at most. -/
theorem counted_go {K m P} {y : StateT (Builder × ℕ) Result α} {x : Builds α} (t : Tally K P y x) (Q : α → Builder → Prop)
    (q : y (b, 0) ⦃ a s => CSt s.1 m ∧ (∃ j, s.2 = 0 + j ∧ SGo (j * (k + 8)) 0 b s.1) ∧ Q a s.1 ⦄) :
    x b ⦃ a b' => CSt b' m ∧ SGo (K * (k + 8)) 0 b b' ∧ Q a b' ⦄ :=
  t.spec q fun _ _ _ z ⟨p, ⟨_, e, g⟩, r⟩ => ⟨p, g.le (Nat.mul_le_mul_right _ (by dsimp only at e; omega)) le_rfl, r⟩
theorem vector_val {l : List α} (h : l.length < 2 ^ 32) : (vector l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [vector, this]
theorem slice_val {l : List α} (h : l.length < 2 ^ 32) : (slice l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [slice, this]
theorem rounds_eq {ring} {l : List Wire} {s} (h : List.Forall₂ (Live c · ring k ·) l s) : l.map (fun x => (node c.plan x.val).ready.val) = s := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, ih, a.2.2.1]
theorem live_mem {ring} {l : List Wire} {s} (h : List.Forall₂ (Live c · ring k ·) l s) {w} (hw : w ∈ l) : ∃ r, Live c w ring k r := by
  induction h with
  | nil => cases hw
  | cons a _ ih => exact (List.mem_cons.1 hw).elim (fun e => ⟨_, e ▸ a⟩) ih
/-- A form on live wires. -/
theorem form_facts {U ring} (S : St U c n) {v : alloc.vec.Vec (Wire × Wire)} {q : List (ℕ × ℕ)} {x y} (h0 : v.val ≠ [] ∨ x.isSome)
    (hp : List.Forall₂ (fun a b => Live c a.1 ring k b.1 ∧ Live c a.2 ring k b.2) v.val q) (hx : Option.Rel (Live c · ring k ·) x y) :
    Names c ⟨v, x, none⟩ ring k ∧ Full.readyOf c ⟨v, x, none⟩ + 1 = depth.keep q y := by
  have all : List.Forall₂ (Live c · ring k ·) ((v.val.flatMap fun a => [a.1, a.2]) ++ x.toList) ((q.flatMap fun a => [a.1, a.2]) ++ y.toList) := by
    refine List.rel_append ?_ (by cases hx; exacts [.cons ‹_› .nil, .nil])
    generalize v.val = p at hp
    clear h0
    induction hp with
    | nil => exact .nil
    | cons a _ ih => exact .cons a.1 (.cons a.2 ih)
  have e : formWires ⟨v, x, none⟩ = ((v.val.flatMap fun a => [a.1, a.2]) ++ x.toList).map (·.val) := by
    simp [formWires, List.map_flatMap]
  refine ⟨⟨?_, fun w hw => ?_⟩, ?_⟩
  · rw [e]
    rcases h0 with h0 | h0
    · obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil h0; simp [e]
    · obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h0; simp
  · rw [e] at hw; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    obtain ⟨_, l⟩ := live_mem all ha
    exact ⟨l.1, l.2.1, l.2.2.2, (S.node l.1.1).plain.1⟩
  · rw [Full.readyOf, e, List.map_map]
    exact congrArg (most · + 1) (rounds_eq all)
theorem Go.option {ring x y} (g : Go J a w c c') (h : Option.Rel (Live c · ring k ·) x y) : Option.Rel (Live c' · ring k ·) x y := by
  cases h; exacts [.some (g.live ‹_›), .none]
theorem CGo.form {t s} (g : CGo J a w b b') (h : FormRel (Bits k b) t s) : FormRel (Bits k b') t s :=
  ⟨h.1.imp fun _ _ z => ⟨g.1.live z.1, g.1.live z.2⟩, h.2.imp fun _ _ => g.1.live, h.3⟩

/-- A lift on k lanes, whose kept bit is in after round r, and one that no wire reads modulo 2 yet. -/
def Lft (P : Plan) (k r : ℕ) (l : Lift) : Prop := Sourced P l.drawn ∧ (∃ m : Usize, IsWire P l.drawn.val (.Z m) k ∧
  ∀ s ∈ l.square, Told P s (.Z m) k 1) ∧ ∀ e ∈ l.kept, Told P e .Bit k r
def Unused (c : Program) (k : ℕ) (l : Lift) : Prop := ∃ m : Usize, Live c l.drawn (.Z m) k 0 ∧ Sourced c.plan l.drawn ∧ Fresh c.plan l.drawn
theorem Grows.lft {P P' r l} (g : Grows P P') (h : Lft P k r l) : Lft P' k r l :=
  let ⟨a, ⟨m, b, d⟩, e⟩ := h; ⟨g.sourced a, ⟨m, g.isWire b, fun s hs => g.told (d s hs)⟩, fun s hs => g.told (e s hs)⟩
theorem Lft.mono {P r r' l} (h : Lft P k r l) (hr : r ≤ r') : Lft P k r' l := ⟨h.1, h.2.1, fun s hs => ⟨(h.2.2 s hs).1, (h.2.2 s hs).2.trans hr⟩⟩
theorem CGo.unused {l} (g : CGo J a w b b') (h : Unused b.program k l) (j : ¬ J l.drawn) : Unused b'.program k l :=
  let ⟨m, a, d, f⟩ := h; ⟨m, g.1.live a, g.1.grows.sourced d, g.1.fresh f j⟩
abbrev drawns (l : List Lift) : List Wire := l.map (·.drawn)

variable (E : Engine) (W : Words64) {U : ℕ} (k0 : 0 < k) (hU : k + 1024 = U)
include E W k0 hU
theorem sum_gate {l s} (one) (h : CSt b n) (hn : n + U < 2 ^ 31) (h0 : l ≠ []) (hl : l.length ≤ 400) (r : List.Forall₂ (Bits k b) l s) :
    gates.sum l one b ⦃ x b' => CSt b' (n + U) ∧ SGo 0 0 b b' ∧ Bits k b' x (depth.sum s one) ⦄ := by
  have u := slice_val (l := l) (by omega)
  refine call_go (f := fun _ c => Program.sum_of c (slice l) one) (P := fun w c => Live c w .Bit k _) h.2
    (spec_mono (sumOf_go E W h.1 (l := slice l) (k := k) one (u.symm ▸ h0) (by rw [u]; exact fun w hw => live_mem r hw) k0
      (by rw [u]; omega) hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, ?_⟩)
  have := t.2.2
  rwa [u, rounds_eq r] at this
theorem keep_gate {p q x y} (h : CSt b n) (hn : n + (p.length + 4) * U < 2 ^ 31) (h0 : p ≠ [] ∨ x.isSome)
    (hp : List.Forall₂ (fun a d => Bits k b a.1 d.1 ∧ Bits k b a.2 d.2) p q) (hx : Option.Rel (Bits k b) x y) (d : Id.run (depth.keep q y) ≤ 180) :
    gates.keep p x b ⦃ z b' => CSt b' (n + (p.length + 4) * U) ∧ SGo (k + 8) 0 b b' ∧ Bits k b' z (depth.keep q y) ∧
      (node b'.program.plan z.val).op = .Shown ⦄ := by
  have u := vector_val (l := p) (by nlinarith)
  obtain ⟨a, r⟩ := form_facts h.1 (v := vector p) (u.symm ▸ h0) (u.symm ▸ hp) hx
  exact call_go (f := Script.keep ⟨vector p, x, none⟩) (P := fun w c => Live c w .Bit k _ ∧ (node c.plan w.val).op = .Shown) h.2
    (spec_mono (keep_go E W h.1 a rfl k0 (r ▸ d) rfl (by rw [u, hU]) hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, r ▸ t.2.2.1, t.2.2.2⟩)
theorem keep_shown {p} {q : List (ℕ × ℕ)} {x y z} (h : CSt b n) (hn : n + (p.length + 4) * U < 2 ^ 31) (h0 : p ≠ [] ∨ x.isSome)
    (hp : List.Forall₂ (fun a d => Bits k b a.1 d.1 ∧ Bits k b a.2 d.2) p q) (hx : Option.Rel (Bits k b) x y) (e : gates.keep p x b = ok (z, b')) :
    z.val < b'.program.plan.nodes.val.length ∧ (node b'.program.plan z.val).op = .Shown := by
  have u := vector_val (l := p) (by nlinarith)
  obtain ⟨a, -⟩ := form_facts h.1 (v := vector p) (u.symm ▸ h0) (u.symm ▸ hp) hx
  have sh := h.1.short (by omega)
  obtain ⟨e1, -, r, i, A⟩ := keep_adds sh ⟨vector p, x, none⟩ b.all
  change (fun x => (x.1, { b with program := x.2 })) <$> Script.keep ⟨vector p, x, none⟩ b.all.val b.program = _ at e
  rw [(keep_run E W h.1 a rfl k0 rfl (by rw [u, hU]) hn).2] at e
  generalize SeedEngineFirm.Builder.keep ⟨vector p, x, none⟩ b.all 0#usize b.program = v at e e1 A
  obtain ⟨rfl, rfl⟩ : v.1 = z ∧ { b with program := v.2 } = b' := by simpa using (show ok _ = _ from (map_pure _ _).symm.trans e)
  rw [e1, wval (by have := sh.1; omega)]
  exact ⟨by simp [A.nodes], congrArg (·.op) (A.new (i := 1) (by simp))⟩
/-- The gates, with a count of the kept places. -/
theorem steady' : SteadyTo 180 (counted gates) (fun s => CSt s.1) (fun s s' => ∃ j, s'.2 = s.2 + j ∧ SGo (j * (k + 8)) 0 s.1 s'.1) (fun s => Bits k s.1) U :=
  ⟨fun _ => ⟨0, rfl, (CGo.refl _ _).le (Nat.zero_le _) le_rfl⟩, fun ⟨i, a, x⟩ ⟨j, d, y⟩ => ⟨i + j, by omega, (x.trans y).le (Nat.add_mul ..).ge le_rfl⟩,
    CSt.mono, fun ⟨_, _, g⟩ => g.1.live,
    fun one h hn h0 hl r => spec_bind (sum_gate E W k0 hU one h hn h0 hl r) fun ⟨_, _⟩ t => .ret ⟨t.1, ⟨0, rfl, t.2.1.le (Nat.zero_le _) le_rfl⟩, t.2.2⟩,
    fun h hn h0 hp hx d => spec_bind (keep_gate E W k0 hU h hn h0 hp hx d) fun ⟨_, _⟩ t => .ret ⟨t.1, ⟨1, rfl, t.2.1.le (by omega) le_rfl⟩, t.2.2.1⟩⟩
theorem fair_go : ∀ (l : List ℕ) {b : Builder} {n : ℕ}, CSt b n → n + l.length * (2 * U) < 2 ^ 31 →
    l.mapM (fun _ => call fun _ => Script.source .Bit k) b ⦃ x b' =>
      CSt b' (n + l.length * (2 * U)) ∧ SGo 0 0 b b' ∧ List.Forall₂ (Bits k b') x (List.replicate l.length 0) ⦄
  | [], _, _, h, _ => .ret ⟨by simpa using h, .refl _ _, .nil⟩
  | _ :: l, b, n, h, hn => by
    rw [List.length_cons, show n + (l.length + 1) * (2 * U) = n + 2 * U + l.length * (2 * U) by ring] at *
    rw [List.mapM_cons]
    refine then_spec (call_go (f := fun _ => Script.source .Bit k) (P := fun w c => Live c w .Bit k 0) h.2 (spec_mono (source_go E W h.1 (.inl rfl) k0
      (K := 2 * U) (by simp only [Build.room]; omega) (by omega)) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, t.2.2.1⟩)) fun _ _ ⟨s, g, r⟩ => ?_
    exact then_spec (fair_go l s hn) fun _ _ ⟨s', g', r'⟩ => .ret ⟨s', g.trans g', .cons (g'.1.live r) r'⟩
theorem newLift_go {m : ℕ} (hm : 1 ≤ m ∧ m ≤ 22) (h : CSt b n) (hn : n + 7 * U < 2 ^ 31) : newLift m k b ⦃ l b' => CSt b' (n + 7 * U) ∧ SGo 0 k b b' ∧
    Unused b'.program k l ∧ Lft b'.program.plan k 0 l ∧ b.program.plan.nodes.val.length ≤ l.drawn.val ∧ (1 < m → b'.program.plan.lines.val ≠ []) ⦄ := by
  unfold newLift
  refine call_go (P := fun l c => Unused c k l ∧ Lft c.plan k 0 l ∧ b.program.plan.nodes.val.length ≤ l.drawn.val ∧ (1 < m → c.plan.lines.val ≠ [])) h.2 ?_
  have v : (Script.word m).val = m := wval (by omega)
  have a := source_go E W h.1 (ring := .Z (Script.word m)) (K := 3 * U) (.inr ⟨_, rfl, by omega⟩) k0 (by show k + 2 * k + 4 ≤ _; omega) (by omega)
  refine then_spec a fun ρ c ⟨s, g, l, d, fr, new⟩ => ?_
  have fr := fr ⟨_, rfl⟩
  split
  · have u : (Script.vec [(ρ, ρ)]).val = [(ρ, ρ)] := vec_val (by simp)
    obtain ⟨a, r⟩ := form_facts s (v := Script.vec [(ρ, ρ)]) (x := some ρ) (q := [(0, 0)]) (.inr rfl) (u.symm ▸ .cons ⟨l, l⟩ .nil) (.some l)
    refine map_spec (opens_go E W s a rfl k0 (by rw [r]; decide) ⟨rfl, by omega⟩ (by rw [set_self]; exact s.sends _) (fun _ _ _ => ⟨ρ, u, rfl, rfl⟩) (K := 4 * U)
      (by rw [u]; simp; omega) (by omega)) fun u c' ⟨s', g', t, y⟩ => ⟨s'.mono (by omega), (g.trans g').weaken (fun _ _ => id) le_rfl (by omega),
        ⟨_, g'.live l, g'.grows.sourced d, g'.fresh fr id⟩, ⟨g'.grows.sourced d, ⟨_, g'.grows.isWire l.2.1, ?_⟩, nofun⟩, new, fun _ => y⟩
    rintro _ ⟨⟩
    rwa [r] at t
  · exact .ret ⟨s.mono (by omega), g.weaken (fun _ _ => id) le_rfl (by omega), ⟨_, l, d, fr⟩, ⟨d, ⟨_, l.2.1, nofun⟩, nofun⟩, new, fun z => absurd z ‹_›⟩
theorem lifts_go {m : ℕ} (hm : m ≤ 22) : ∀ (l : List ℕ) {b : Builder} {n : ℕ}, (∀ i ∈ l, i < m) → CSt b n → n + l.length * (7 * U) < 2 ^ 31 →
    l.mapM (fun i => newLift (m - i) k) b ⦃ out b' => CSt b' (n + l.length * (7 * U)) ∧ SGo 0 (l.length * k) b b' ∧ out.length = l.length ∧
      (∀ x ∈ out, Unused b'.program k x ∧ Lft b'.program.plan k 0 x ∧ b.program.plan.nodes.val.length ≤ x.drawn.val) ∧ (drawns out).Nodup ⦄
  | [], b, n, _, h, _ => .ret ⟨by simpa using h, (CGo.refl _ _).le le_rfl (Nat.zero_le _), rfl, by simp, by simp⟩
  | a :: l, b, n, hl, h, hn => by
    rw [List.length_cons, show n + (l.length + 1) * (7 * U) = n + 7 * U + l.length * (7 * U) by ring] at *
    rw [List.mapM_cons]
    have := hl a (by simp)
    refine then_spec (newLift_go E W k0 hU (by omega) h (by omega)) fun y d ⟨s, g, r, t, new, _⟩ => ?_
    refine then_spec (lifts_go hm l (fun i hi => hl i (by simp [hi])) s hn) fun ys d' ⟨s', g', e, r', nd⟩ => ?_
    refine .ret ⟨s', (g.trans g').le le_rfl (by rw [Nat.succ_mul]; omega), by simp [e], fun z hz => (List.mem_cons.1 hz).elim
      (· ▸ ⟨g'.unused r id, g'.1.grows.lft t, new⟩) fun hz => ⟨(r' z hz).1, (r' z hz).2.1, g.1.grows.le.trans (r' z hz).2.2⟩, List.nodup_cons.2 ⟨fun q => ?_, nd⟩⟩
    obtain ⟨z, hz, q⟩ := List.mem_map.1 q
    have := (r' z hz).2.2; have := t.1.1
    have e : z.drawn.val = y.drawn.val := congrArg (·.val) q
    omega
theorem newLifts_go {m count : ℕ} (hm : count ≤ m ∧ m ≤ 22) (h : CSt b n) (hn : n + count * (7 * U) < 2 ^ 31) :
    newLifts m count k b ⦃ out b' => CSt b' (n + count * (7 * U)) ∧ SGo 0 (count * k) b b' ∧ out.length = count ∧
      (∀ x ∈ out, Unused b'.program k x ∧ Lft b'.program.plan k 0 x ∧ b.program.plan.nodes.val.length ≤ x.drawn.val) ∧ (drawns out).Nodup ⦄ := by
  simpa [newLifts] using lifts_go E W k0 hU hm.2 (List.range count) (fun i hi => by have := List.mem_range.1 hi; omega) h (by simpa)
theorem under_go (N : ℕ) {further y r₀} (hr : r₀ < 180) (hy' : ∀ x ∈ y, x ≤ r₀) : ∀ {forms s} {lifts : List Lift} {b : Builder} {n : ℕ}, CSt b n →
    n + forms.length * ((N + 5) * U) < 2 ^ 31 → List.Forall₂ (FormRel (Bits k b)) forms s → Option.Rel (Bits k b) further y →
    (∀ t ∈ forms, Form.Small N t ∧ (Form.Named t ∨ further.isSome)) → (∀ t ∈ s, FormUpto r₀ t) →
    (∀ l ∈ lifts.take forms.length, Unused b.program k l) → (drawns (lifts.take forms.length)).Nodup → (∀ l ∈ lifts, Lft b.program.plan k 0 l) →
    under further forms lifts b ⦃ r b' => CSt b' (n + forms.length * ((N + 5) * U)) ∧ CGo (· ∈ drawns lifts) (forms.length * (k + 8)) 0 b b' ∧
      (r.2 ≤ r₀ + 1 ∧ r.2 ≤ top b'.program.plan ∧ (forms ≠ [] → lifts ≠ [] → 1 ≤ r.2)) ∧ r.1.length = lifts.length ∧ ∀ l ∈ r.1, Lft b'.program.plan k r.2 l ⦄
  | _, _, lifts, b, n, h, _, .nil, _, _, _, _, _, hl => by
    rw [show under further [] lifts = pure (lifts, 0) by cases lifts <;> rfl]
    exact .ret ⟨by simpa using h, (CGo.refl _ _).le (Nat.zero_le _) le_rfl, by simp, rfl, hl⟩
  | _, _, [], b, n, h, _, .cons _ _, _, _, _, _, _, hl => .ret ⟨h.mono (by omega), (CGo.refl _ _).le (Nat.zero_le _) le_rfl, by simp, rfl, hl⟩
  | t :: forms, u :: s, l :: lifts, b, n, h, hn, .cons a rest, hy, hf, ub, hl, nd, hL => by
    obtain ⟨⟨sm, sm'⟩, nm⟩ := hf t (by simp)
    rw [List.length_cons, List.take_succ_cons] at hl nd
    rw [List.length_cons, show n + (forms.length + 1) * ((N + 5) * U) = n + U + (N + 4) * U + forms.length * ((N + 5) * U) by ring] at *
    unfold under
    refine then_spec (counted_go (close_count gates t further) (fun x d => x.1 = t.products ∧ (x.1 ≠ [] ∨ x.2.isSome) ∧ (close depth u y).1 = u.products ∧
        Option.Rel (Bits k d) x.2 (close depth u y).2 ∧ ∀ x ∈ (close depth u y).2, x ≤ r₀)
      (Frazil.Joined.close_ok' (steady' E W k0 hU) (c := (b, 0)) h (by omega) a hy sm' nm (ub u (by simp)) hy')) fun x b1 ⟨s1, g1, e1, n1, e2, r1, u1⟩ => ?_
    have le : (x.1.length + 4) * U ≤ (N + 4) * U := Nat.mul_le_mul_right _ (by rw [e1]; omega)
    have z := vector_val (l := x.1) (by have := Nat.le_mul_of_pos_right (x.1.length + 4) (show 0 < U by omega); omega)
    obtain ⟨f1, f2⟩ := form_facts s1.1 (v := vector x.1) (q := (close depth u y).1) (z.symm ▸ n1)
      (by rw [z, e1, e2]; exact a.products.imp fun _ _ p => ⟨g1.1.live p.1, g1.1.live p.2⟩) r1
    have dp : Full.readyOf b1.program ⟨vector x.1, x.2, none⟩ + 1 ≤ r₀ + 1 := by
      rw [f2]; exact Frazil.Joined.Depth.keep_upto (by rw [e2]; exact (ub u (by simp)).1) u1
    obtain ⟨m, l1, l2, l4⟩ := g1.unused (hl l (by simp)) id
    refine then_spec (call_go (f := fun all => Script.keepUnder ⟨vector x.1, x.2, none⟩ all l.drawn) (J := (l.drawn = ·)) s1.2
      (keepUnder_go E W s1.1 f1 rfl k0 (by omega) rfl (K := (N + 4) * U) (by rw [z, hU]; exact le) (by omega) l1 l2 l4)) fun e b2 ⟨s2, g2, t2, r2⟩ => ?_
    refine then_spec (call_go (f := fun _ => Script.readyAt e) (J := fun _ => False) (a := 0) (w := 0) (m := n + U + (N + 4) * U)
      (P := fun a c => c = b2.program ∧ a = (shown b2.program.plan e.val).ready.val) s2.2
      (spec_mono (readyAt_go t2.1) fun ⟨_, _⟩ ⟨e3, r3⟩ => ⟨e3 ▸ s2.1, e3 ▸ .refl _ _, e3, r3⟩)) fun r b3 ⟨s3, g3, e3, r3⟩ => ?_
    have g : CGo (l.drawn = ·) _ _ b b3 := (g1.any.trans g2).trans g3.any
    obtain ⟨nd1, nd2⟩ := List.nodup_cons.1 nd
    refine then_spec (under_go N hr hy' s3 hn (rest.imp fun _ _ => g.form) (g.1.option hy) (fun z hz => hf z (by simp [hz]))
      (fun z hz => ub z (by simp [hz])) (fun z hz => g.unused (hl z (by simp [hz])) fun q => nd1 (List.mem_map.2 ⟨z, hz, q.symm⟩)) nd2
      fun z hz => g.1.grows.lft (hL z (by simp [hz]))) fun z b4 ⟨s4, g4, ⟨z1, z2, _⟩, z3, z4⟩ => .ret ⟨s4,
        ((g.weaken (fun _ q => by simp [← q]) le_rfl le_rfl).trans (g4.weaken (fun _ q => by simp [q]) le_rfl le_rfl)).le (by rw [Nat.succ_mul]; omega) le_rfl,
        ⟨max_le (by omega) z1, max_le ?_ z2, fun _ _ => le_max_of_le_left (by omega)⟩, by simp [z3], fun j hj => ?_⟩
    · exact (r3 ▸ s2.1.publics.1 _ (bang_mem t2.1)).trans (g3.1.grows.trans g4.1.grows).top
    · rcases List.mem_cons.1 hj with rfl | hj
      · have q := (g.1.grows.trans g4.1.grows).lft (hL l (by simp))
        refine ⟨q.1, q.2.1, ?_⟩
        rintro _ ⟨⟩
        exact (g3.1.grows.trans g4.1.grows).told ⟨t2, r3 ▸ le_max_left ..⟩
      · exact (z4 j hj).mono (le_max_right ..)

end Refine.RobustPlans
