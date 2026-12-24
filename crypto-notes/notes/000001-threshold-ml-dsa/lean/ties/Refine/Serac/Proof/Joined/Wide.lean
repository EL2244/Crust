import Refine.Serac.Proof.Joined.Builder
import Refine.Serac.Proof.Joined.Sim
import Refine.Serac.Proof.Once.Cases
import Refine.Serac.Proof.Order
/-! # Calls on values modulo 2^n and P return, and Join -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring node step IsWire IsShown RunOk FlowOk)
open Refine.SeedEngine.Batch.Build (word vec Built Extends word_val set_val calls_holds Keeps)
open Refine.NunatakCores (Build Build.call Build.source Build.given Build.open Build.product latest word32 Source Given Wired Disclosed Replies)
open Refine.NunatakCores.Proof
open nunatak_cores.circuit (Builder)
attribute [local instance] anyRing

abbrev Alive := NunatakCores.Proof.Live
/-- The rings of the caller's wires. -/
def Ringed (r : Ring) : Prop := r = .Bit ∨ r = .Residue ∨ r = .K ∨ r = .F ∨ r = .P ∨ ∃ b, r = .Z b ∧ 1 ≤ b.val ∧ b.val ≤ 41
theorem ringed_z {b : ℕ} (h : 1 ≤ b) (h' : b ≤ 41) : Ringed (.Z (word b)) :=
  .inr (.inr (.inr (.inr (.inr ⟨_, rfl, by rw [word_val (by omega)]; omega⟩))))
theorem Ringed.ok {r} (h : Ringed r) : Batch.Build.RingOk r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨b, rfl, h⟩
  exacts [Batch.Build.ok_bit, Batch.Build.ok_res, Batch.Build.ok_k, Batch.Build.ok_f, Batch.Build.ok_p, Batch.Build.ok_z h]
theorem Ringed.room {r} (h : Ringed r) (k : ℕ) : Batch.Build.room r k ≤ 11 * k + 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨b, rfl, -⟩ <;> simp only [Batch.Build.room] <;> omega
/-- The second form of a source. -/
theorem second_live {c : Program} {c' : Builder} {w a : Wire} {x y G i} (h : Batch.Build.Made c c'.program w x) (e : x.op = .Second G i)
    (h' : Batch.Build.Made c c'.program a y) (e' : y.op = .Drawn G i) (d : Batch.Build.Reads c'.P a.val .Source .All) : Alive c' w := by
  obtain ⟨G', i', b, u, v, -⟩ := d
  cases (h'.node ▸ e' : (node c'.P a.val).op = _).symm.trans b
  refine ⟨h.has, h.has.1, fun G i z => ?_⟩
  rcases z with z | z <;> cases (h.node ▸ e : (node c'.P w.val).op = _).symm.trans z
  exact ⟨u, v⟩
/-- u is the reply to a kept place on bits, and it is stored. -/
def Stores (P : Plan) (u : Public) (k : ℕ) : Prop := ∃ x, Replies P u .Bit k x ∧ (step P x).public = some u ∧ (step P x).read = true
theorem stores_grows {P P' : Plan} (g : Grows P P') {u k} (h : Stores P u k) : Stores P' u k := by
  obtain ⟨x, a, b⟩ := h; exact ⟨x, g.replies a, (g.step_eq a.2.2.1).2 ▸ b⟩
theorem shown_grows {P P' : Plan} (g : Grows P P') {u r k} (h : IsShown P u r k) : Batch.shown P' u = Batch.shown P u := (g.shown _ h.1).2

variable (W : Words64) {M n : ℕ} {c : Builder} (h : St M c n)
include W h
theorem source_wide {r k} (hn : n + (12 * k + 3) < 2 ^ 31) (hr : Ringed r) :
    Build.source .All r k c ⦃ w c' => St M c' (n + (12 * k + 3)) ∧ Any c c' ∧ Alive c' w ∧ Source c'.P w r k .All ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .source .All r (word k)) (K := 12 * k + 3) hr.ok (by have := hr.room k; simp only [Batch.Build.Call.cost, v]; omega) hn
  obtain ⟨op, a, d, -⟩ := Batch.Build.source_effect' m
  have := made_wired a
  simp only [v] at this
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.1 _ _ _ m)) ⟨h.same b m.steps (by omega), e.any, reads_live a d, this, d⟩
theorem given_wide {r k t} (hn : n + (k + t + 1) < 2 ^ 31) (hr : Ringed r) (hb : r ≠ .Bit) :
    Build.given r k t 0 c ⦃ w c' => St M c' (n + (k + t + 1)) ∧ Any c c' ∧ Alive c' w ∧ Given c'.P w r k t 0 ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .given r (word k) (word t) (word32 0)) (K := k + t + 1) hr.ok (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
    fun e => absurd e hb
  obtain ⟨a, -⟩ := Batch.Build.given_effect' m
  have x := made_wired a
  simp only [v, u, Batch.Build.set_val (show 0 < 2 ^ 32 by norm_num)] at x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.1 _ _ _ _ m)) ⟨h.same b m.steps (by omega), e.any, made_live a, x, by rw [a.node]⟩
/-- An open place on a form whose first wire a lies modulo 2^b. -/
theorem open_form {f : Form} {a b k t U K j} (hn : n + (K + j * M) < 2 ^ 31) (ht : t + 1 ≤ latest c.P + j) (fw : (Batch.formWires f)[0]? = some a)
    (ha : IsWire c.P a (.Z b) k) (hl : ∀ w ∈ Batch.reads f, Batch.Build.Has c.program w ∧ (node c.P w).ready.val ≤ t)
    (hK : (f.products.val.length + 2) * (k + 1) + k + ((Batch.starWires f).map fun w => (node c.P w).count.val).sum + 5 ≤ K) :
    Build.open f U c ⦃ u c' => St M c' (n + (K + j * M)) ∧ Any c c' ∧ Disclosed c'.P u (.Z b) k ∧
      (Batch.shown c'.P u.val).ready.val ≤ t + 1 ∧ (node c.P a).ready.val + 1 ≤ (Batch.shown c'.P u.val).ready.val ⦄ := by
  have hd : Batch.Build.head c.program f = node c.P a := by simp [Batch.Build.head, fw]
  obtain ⟨m, g, e⟩ := h.may (x := .open f (word32 U) 0#usize) (K := K) ⟨fun z => by simp [z] at fw, fun w hw => (hl w hw).1⟩
    (by simp only [Batch.Build.Call.cost, hd, ha.2.1, ha.2.2, Batch.Build.room, show (0#usize).val = 0 from rfl]; exact hK) (by omega)
  obtain ⟨x, y, -⟩ := Batch.Build.open_effect m
  have r := Batch.Build.sends_round (kind := .Open) (.inr m)
  have z := ready_all (c := c) (f := f) (t := t) fun w hw => (hl w hw).2
  have z' : (node c.P a).ready.val ≤ Batch.Build.readyOf c.program f :=
    Batch.Build.le_most (List.mem_map_of_mem (List.mem_append_left _ (List.mem_of_getElem? fw)))
  have s := told_shown x
  have p := placed_step y
  rw [show (0#usize).val = 0 from rfl, Nat.max_zero] at r
  simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.2.1, ha.2.2] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨h.later (j := j) ⟨let ⟨i, u, v⟩ := g.1; ⟨i, by omega, v⟩, g.2⟩ y (by show _ ≤ _; rw [r]; omega) (by omega),
    e.any, ⟨_, ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]⟩, by rw [p.2]; rfl, by rw [p.2]⟩, by rw [x.2.2]; show _ ≤ _; rw [r]; omega,
    by rw [x.2.2]; show _ ≤ _; rw [r]; omega⟩
theorem square_total {A b k} (hn : n + (16 * k + 11 + M) < 2 ^ 31) (h1 : 1 ≤ b) (h2 : b ≤ 41) : square A b k c ⦃ x c' =>
    St M c' (n + (16 * k + 11 + M)) ∧ Any c c' ∧ Alive c' x.1 ∧ Source c'.P x.1 (.Z (word b)) k .All ∧ Disclosed c'.P x.2 (.Z (word b)) k ∧
      (Batch.shown c'.P x.2.val).ready.val = 1 ⦄ := by
  unfold square
  refine seq (source_wide W h (by omega) (ringed_z h1 h2)) fun a d ⟨u, v, l, s⟩ => ?_
  have fw := product_wires a a (some a)
  refine seq (open_form W u (f := Build.product a a (some a)) (t := 0) (K := 4 * k + 8) (j := 1) (by omega) (by omega) (by simp [fw]) s.1.1
    (by rw [reads_eq rfl, fw]; simpa using ⟨l.1, s.1.2.1⟩) (by rw [no_star rfl]; simp [Build.product, vec_val (l := [(a, a)]) (by simp)]; omega))
    fun o d' ⟨u', v', x, y, z⟩ => .ret ⟨u'.mono (by omega), v.trans v', v'.live l, v'.grows.source s, x, by have := s.1.2.1; dsimp only; omega⟩
theorem low_ok {a : Wire} {r k} (hn : n + 1 < 2 ^ 31) (hl : Alive c a) (ha : Source c.P a r k .All) :
    Build.call (Program.low · a) c ⦃ w c' => St M c' (n + 1) ∧ Any c c' ∧ Bits k c' w ⦄ := by
  obtain ⟨m, b, e⟩ := h.may (x := .low a) (K := 1) hl.1 le_rfl hn ⟨hl, ha.1.2.1⟩
  have x := (Batch.Build.low_effect m).1
  have s := made_wired x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 _ m)) ⟨h.same b m.steps (by omega), e.any, made_live x (by simp [Batch.Build.lowNode]),
    ha.1.1.2.2 ▸ s.1, s.2.1.trans_le (ha.1.2.1.trans_le (Nat.zero_le _))⟩
theorem sourceUp_ok {k} (hn : n + (2 * k + 4) < 2 ^ 31) : Build.call (Program.source_up · (word k)) c ⦃ x c' => St M c' (n + (2 * k + 4)) ∧ Any c c' ∧
    Alive c' x.1 ∧ Source c'.P x.1 (.Z 17#usize) k .All ∧ Alive c' x.2 ∧ Wired c'.P x.2 .P k 0 0 ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .sourceUp (word k)) (K := 2 * k + 4) trivial (by simp only [Batch.Build.Call.cost, v]; omega) hn
  obtain ⟨G, i, a, a', d, -⟩ := Batch.Build.sourceUp_effect m
  have x := made_wired a
  have y := made_wired a'
  have z : Batch.zRing 17 = .Z 17#usize := congrArg seed_engine.program.Ring.Z (UScalar.eq_of_val_eq ((word_val (n := 17) (by norm_num)).trans rfl))
  simp only [v, z] at x y
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 _ m)) ⟨h.same b m.steps (by omega), e.any, reads_live a d, ⟨x, d⟩, second_live a' rfl a rfl d, y⟩
theorem sourceDown_ok {k} (hn : n + (2 * k + 4) < 2 ^ 31) : Build.call (Program.source_down · (word k)) c ⦃ x c' => St M c' (n + (2 * k + 4)) ∧ Any c c' ∧
    Alive c' x.1 ∧ Source c'.P x.1 .P k .All ∧ Alive c' x.2 ∧ Wired c'.P x.2 (.Z 41#usize) k 0 0 ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .sourceDown (word k)) (K := 2 * k + 4) trivial (by simp only [Batch.Build.Call.cost, v]; omega) hn
  obtain ⟨G, i, a, a', d, -⟩ := Batch.Build.sourceDown_effect m
  have x := made_wired a
  have y := made_wired a'
  have z : Batch.zRing 41 = .Z 41#usize := congrArg seed_engine.program.Ring.Z (UScalar.eq_of_val_eq ((word_val (n := 41) (by norm_num)).trans rfl))
  simp only [v, z] at x y
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ m)) ⟨h.same b m.steps (by omega), e.any, reads_live a d, ⟨x, d⟩, second_live a' rfl a rfl d, y⟩
theorem keepUnder_ok {a b w : Wire} {e : Option Wire} {k U} (hk : k ≤ M) (hn : n + (5 * M + 9) < 2 ^ 31) (ha : Bits k c a) (hb : Bits k c b)
    (he : ∀ x ∈ e, Bits k c x) (hw : Alive c w) (h0 : (node c.P w.val).ready.val = 0) : Build.call (Program.keep_under · (Build.product a b e) (word32 U) 0#usize w) c ⦃ x c' =>
      St M c' (n + (5 * M + 9)) ∧ Any c c' ∧ Stores c'.P x.2 k ∧ 1 ≤ (Batch.shown c'.P x.2.val).ready.val ∧ (Batch.shown c'.P x.2.val).ready.val ≤ latest c'.P ⦄ := by
  have fw := product_wires a b e
  have all : ∀ y ∈ Batch.formWires (Build.product a b e), ∃ z : Wire, y = z.val ∧ Bits k c z := by
    rw [fw]; intro y hy; simp at hy
    rcases hy with rfl | rfl | ⟨x, hx, rfl⟩
    exacts [⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩, ⟨_, rfl, he x hx⟩]
  have hd : Batch.Build.head c.program (Build.product a b e) = node c.P a.val := by simp [Batch.Build.head, fw]
  obtain ⟨m, g, e'⟩ := h.may (x := .keepUnder (Build.product a b e) (word32 U) 0#usize w) (K := 5 * M + 9)
    ⟨⟨by simp [fw], fun y hy => let ⟨_, u, v⟩ := all y (reads_eq (f := Build.product a b e) rfl ▸ hy); u ▸ v.1.1⟩, hw.1⟩
    (by have : Batch.Build.room .Bit k ≤ k + 1 := room_bit k
        simp only [Batch.Build.Call.cost, no_star (f := Build.product a b e) rfl, hd, ha.2.1.2.1, ha.2.1.2.2, show (0#usize).val = 0 from rfl]
        simp only [Build.product, vec_val (l := [(a, b)]) (by simp), List.length_singleton]; omega) hn ⟨hw, h0⟩
  obtain ⟨-, x, -, y, -⟩ := Batch.Build.keepUnder_effect m
  have r := Batch.Build.under_round m
  have z := ready_le (c := c) (f := Build.product a b e) (t := latest c.P) fun y hy => let ⟨_, u, v⟩ := all y hy; u ▸ v.2.2
  have s := told_shown x
  have p := placed_step y
  rw [show (0#usize).val = 0 from rfl, Nat.max_zero] at r
  simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.2.1.2.1, ha.2.1.2.2] at s
  refine spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2 _ _ _ _ m)) ⟨h.later (j := 1) g y (by show _ ≤ _; rw [r]; omega) (by omega), e'.any,
    ⟨_, ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]⟩, by rw [p.2], by rw [p.2]⟩, by rw [x.2.2]; show _ ≤ _; rw [r]; omega, ?_⟩
  show _ ≤ latest _
  rw [latest_placed y, x.2.2]; exact le_max_right ..
/-- An open place on one wire modulo 2^b, and a star if there is one. All its wires stand after round t. -/
theorem open_wide {a : Wire} {star : Option (Wire × Wire)} {b k t U} (hk : k ≤ M) (hn : n + (7 * M + 7) < 2 ^ 31) (ht : t ≤ latest c.P + 1)
    (ha : Alive c a ∧ IsWire c.P a.val (.Z b) k ∧ (node c.P a.val).ready.val ≤ t)
    (hs : ∀ x ∈ star, ∀ w ∈ [x.1, x.2], Alive c w ∧ (node c.P w.val).count.val ≤ M ∧ (node c.P w.val).ready.val ≤ t) :
    Build.open ⟨vec [], some a, star⟩ U c ⦃ u c' => St M c' (n + (7 * M + 7)) ∧ Any c c' ∧ Disclosed c'.P u (.Z b) k ∧
      (Batch.shown c'.P u.val).ready.val ≤ t + 1 ∧ (node c.P a.val).ready.val + 1 ≤ (Batch.shown c'.P u.val).ready.val ⦄ := by
  have fw : Batch.formWires ⟨vec [], some a, star⟩ = [a.val] := by simp [Batch.formWires]
  refine spec_mono (open_form W h (f := ⟨vec [], some a, star⟩) (t := t) (K := 5 * M + 7) (j := 2) (by omega) (by omega) (by simp [fw]) ha.2.1 ?_ ?_)
    fun ⟨_, _⟩ ⟨u, v⟩ => ⟨u.mono (by omega), v⟩
  · rw [Batch.reads, fw]
    cases star with
    | none => simpa [Batch.starWires] using ⟨ha.1.1, ha.2.2⟩
    | some x =>
      have := hs x rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
      intro w hw
      simp [Batch.starWires] at hw
      rcases hw with rfl | rfl | rfl
      exacts [⟨ha.1.1, ha.2.2⟩, ⟨this.1.1.1, this.1.2.2⟩, ⟨this.2.1.1, this.2.2.2⟩]
  · cases star with
    | none => simp [Batch.starWires]; omega
    | some x =>
      have := hs x rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
      simp [Batch.starWires]; omega

omit h in
/-- Join returns on a plan that keeps the rules. -/
theorem joins_ok [serac.Ext] {α : Type} {aes} (sh : key.Share) {k} (hk : Either k) (s q) (hq : q.body.val.length < 2 ^ 32)
    {l : Answer (α × Plan)} (hl : ∀ a, l = .Ok a → RunOk a.2 ∧ FlowOk a.2 ∧ a.2.parties.outsiders = 0#u32) :
    ∃ r, joins sh k s q l = .ok r ∧ ∀ a, r = .Ok a → ∃ x, l = .Ok (a.1.2, x.plan) ∧ Between aes a.1.1 x := by
  cases l with
  | Err e => exact ⟨.Err e, rfl, fun _ z => nomatch z⟩
  | Ok y =>
    obtain ⟨R, F, no⟩ := hl y rfl
    rw [joins]
    split
    · exact ⟨.Err .Order, rfl, fun _ z => nomatch z⟩
    obtain ⟨o, e, m⟩ := start_ok (aes := aes) W hk R F s q hq no
    rw [e, bind_tc_ok]
    cases o with
    | Err z => exact ⟨.Err z, rfl, fun _ z => nomatch z⟩
    | Ok a =>
      obtain ⟨x, b, p, -⟩ := m a rfl
      exact ⟨.Ok ((a.1, y.1), a.2), rfl, fun _ z => by cases z; exact ⟨x, by rw [p], b⟩⟩
omit W h in
/-- What admit has tested. -/
theorem admitted_facts {P : party.Party} {b s q o places} (e : admitted P b = .ok (s, q, o, places)) : q.body.val.length < 2 ^ 32 ∧
    Ordered P.share.group.profile o ∧ Chosen P.share.group.profile o.signers.val ∧ q.preparers.val = everyone P.share.group.profile := by
  unfold admitted at e
  iterate 2 obtain ⟨_, -, e⟩ := Signing.bind_ok e
  obtain ⟨_, a, e⟩ := Signing.bind_ok e
  obtain ⟨_, -, e⟩ := Signing.bind_ok e
  obtain ⟨_, c, e⟩ := Signing.bind_ok e
  obtain ⟨_, d, e⟩ := Signing.bind_ok e
  iterate 3 obtain ⟨_, -, e⟩ := Signing.bind_ok e
  cases e
  unfold NunatakCores.requestOf at a
  split at a
  · rename_i ex
    cases a; exact ⟨ex.choose_spec.1.1, (orderOf_ok c).1, (Signing.need_ok d).1, (Signing.need_ok d).2.1⟩
  · cases a

end Refine.Serac.Proof.Joined
