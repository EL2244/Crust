import Refine.NunatakCores.Proof.Layout.Born
import Refine.NunatakCores.Proof.Fields
import Refine.NunatakCores.Proof.Begun
/-! # The calls of the script return, at these costs and with these results -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
set_option linter.unusedSectionVars false
open Batch.Build (calls_holds)

/-- Whether all wires are kept on fields. They are, unless a file says otherwise. -/
class Fl where on : Prop
@[reducible] def anyRing : Fl := ⟨False⟩
instance (priority := low) onFields : Fl := ⟨True⟩
variable [Fl]
/-- The program is built with a size of n at most, and each node is tidy, reads live wires and, on fields, has a plain ring. St adds that M times the last round is at most n. -/
def Whole (x : Program) (n : ℕ) : Prop := (∃ k ≤ n, Built x k) ∧
  ∀ y ∈ x.plan.nodes.val, (Tidy y ∧ ∀ a ∈ Batch.operands y.op, Lives x a) ∧ (Fl.on → PlainRing y.ring)
def St (M : ℕ) (c : circuit.Builder) (n : ℕ) : Prop := Whole c.program n ∧ latest c.program.plan * M ≤ n
/-- The guards stay, and new wires take public coefficients from J alone. -/
def ExtJ (J : ℕ → Prop) (c c' : circuit.Builder) : Prop := Extends c.program c'.program ∧
  (c'.wide = c.wide ∧ Batch.Build.kindOf c'.program.plan = Batch.Build.kindOf c.program.plan) ∧
  ∀ y ∈ c'.program.plan.nodes.val, (∀ u ∈ Batch.coefficients y.op, J u) ∨ ∃ z ∈ c.program.plan.nodes.val, z.op = y.op
abbrev Ext := ExtJ fun _ => False
/-- The plan so far, and a wire that later calls may name. -/
abbrev _root_.nunatak_cores.circuit.Builder.P (c : circuit.Builder) : Plan := c.program.plan
def Live (c : circuit.Builder) (w : Wire) : Prop := Lives c.program w.val
/-- Vectors of k bits that stand by the last round so far. -/
def Bits (k : ℕ) (c : circuit.Builder) (w : Wire) : Prop := Live c w ∧ IsWire c.P w.val .Bit k ∧ (node c.P w.val).ready.val ≤ latest c.P
def Pubs (k : ℕ) (c : circuit.Builder) (u : Public) : Prop := IsShown c.P u.val .Bit k ∧ (shown c.P u.val).ready.val ≤ latest c.P

theorem countedJ (M : ℕ) (J : ℕ → Prop) : Counted (St M) (ExtJ J) :=
  ⟨fun _ => ⟨.refl _, ⟨rfl, rfl⟩, fun y hy => .inr ⟨y, hy, rfl⟩⟩, fun a b => ⟨a.1.trans b.1, ⟨b.2.1.1.trans a.2.1.1, b.2.1.2.trans a.2.1.2⟩, fun y hy =>
    (b.2.2 y hy).elim .inl fun ⟨z, hz, e⟩ => e ▸ a.2.2 z hz⟩, fun ⟨⟨⟨k, a, b⟩, t⟩, d⟩ h => ⟨⟨⟨k, a.trans h, b⟩, t⟩, d.trans h⟩⟩
theorem countedSt (M : ℕ) : Counted (St M) Ext := countedJ M _
theorem ExtJ.weaken {J J' c c'} (h : ExtJ J c c') (hJ : ∀ u, J u → J' u) : ExtJ J' c c' :=
  ⟨h.1, h.2.1, fun y hy => (h.2.2 y hy).imp_left fun a u hu => hJ u (a u hu)⟩
theorem Ext.any {J c c'} (h : Ext c c') : ExtJ J c c' := ExtJ.weaken h fun _ => False.elim
theorem ExtJ.grows {J c c'} (h : ExtJ J c c') : Grows c.P c'.P := grows_of_extends h.1
theorem ExtJ.live {J c c' w} (h : ExtJ J c c') (l : Live c w) : Live c' w := Lives.later l h.1
theorem ExtJ.bits {J k c c' w} (h : ExtJ J c c') (l : Bits k c w) : Bits k c' w :=
  ⟨h.live l.1, h.grows.isWire l.2.1, h.grows.ready l.2.1.1 ▸ l.2.2.trans h.grows.latest⟩
theorem ExtJ.pubs {J k c c' u} (h : ExtJ J c c') (l : Pubs k c u) : Pubs k c' u :=
  ⟨h.grows.isShown l.1, (h.grows.shown _ l.1.1).2 ▸ l.2.trans h.grows.latest⟩
theorem Ext.grows {c c'} (h : Ext c c') : Grows c.P c'.P := ExtJ.grows h
theorem Ext.live {c c' w} (h : Ext c c') (l : Live c w) : Live c' w := ExtJ.live h l
theorem Ext.bits {k c c' w} (h : Ext c c') (l : Bits k c w) : Bits k c' w := ExtJ.bits h l
theorem Source.bits {c w k f} (l : Live c w) (h : Source c.P w .Bit k f) : Bits k c w := ⟨l, h.1.1, by rw [h.1.2.1]; omega⟩
/-- The tie or the factors exist. -/
def Factored (c : circuit.Builder) : Factors → Prop
  | .Direct i _ => i.val < c.P.ties.val.length
  | .Given s => s.val < c.P.factors.val.length
/-- The sets of a family are those of holders. -/
def Plain (c : circuit.Builder) : Family → Prop
  | .All => True
  | .Known j _ => j.val < 32
  | .One U => U.val < 2 ^ c.P.terms.n.val

open Batch.Build (Call May) in
theorem St.mayJ (J : ℕ → Prop) {M c n} (h : St M c n) {x : Call} {K} (ok : x.Ok c.program) (hk : x.cost c.program ≤ K) (hn : n + K < 2 ^ 31)
    (fit : Fit J c.program x) (q : OnPlain x ∨ ¬ Fl.on := by first | exact .inl trivial | exact .inr id) :
    May c.program x ∧ Whole (x.next c.program) (n + K) ∧ ExtJ J c { c with program := x.next c.program } := by
  obtain ⟨⟨⟨k, a, b⟩, t⟩, -⟩ := h
  have m : May c.program x := ⟨k, b, ok, by omega⟩
  refine ⟨m, ⟨⟨n + K, le_rfl, .call x b ok (by omega) hn⟩, fun y hy => ⟨?_, fun o => plain_next m (fun z hz => (t z hz).2 o) (q.resolve_right fun g => g o) y hy⟩⟩, m.extends,
    ⟨rfl, kind_next _ x fun U b e => by subst e; exact fit⟩, fun y hy => ?_⟩
  · rcases born x _ y hy with ⟨z, hz, e1, e2, e3⟩ | e
    · have := (t z hz).1.1
      exact ⟨by unfold Tidy at *; rwa [← e1, ← e2, ← e3], fun a ha => ((t z hz).1.2 a (e1 ▸ ha)).later m.extends⟩
    · exact ⟨(e.fits fit).1.1, fun a ha => ((e.fits fit).1.2 a ha).later m.extends⟩
  · exact (born x _ y hy).symm.imp (fun e => (e.fits fit).2) fun ⟨z, hz, e, _⟩ => ⟨z, hz, e⟩
open Batch.Build (Call May) in
theorem St.may {M c n} (h : St M c n) {x : Call} {K} (ok : x.Ok c.program) (hk : x.cost c.program ≤ K) (hn : n + K < 2 ^ 31)
    (fit : Fit (fun _ => False) c.program x := by trivial) (q : OnPlain x ∨ ¬ Fl.on := by first | exact .inl trivial | exact .inr id) :
    May c.program x ∧ Whole (x.next c.program) (n + K) ∧ Ext c { c with program := x.next c.program } := h.mayJ _ ok hk hn fit q
theorem call_eq {α : Type} {f : Program → Result (α × Program)} {c : circuit.Builder} {r} (e : f c.program = ok r) :
    call f c = ok (r.1, { c with program := r.2 }) := by cases r; simp [call, e]
theorem act_eq {f : Program → Result Program} {c : circuit.Builder} {r} (e : f c.program = ok r) :
    act f c = ok ((), { c with program := r }) := by simp [act, e]
theorem latest_same {P P' : Plan} (e : P'.steps = P.steps) : latest P' = latest P := by simp [latest, e]
theorem latest_placed {c c' : Program} {p s} (h : Batch.Build.Placed c c' p s) : latest c'.plan = max (latest c.plan) s.round.val := by
  have := Batch.Build.most_append (c.plan.steps.val.map (·.round.val)) [s.round.val]
  simp only [latest, h.2, List.map_append]; simpa [Batch.Build.most] using this
theorem placed_step {c c' : Program} {p s} (h : Batch.Build.Placed c c' p s) : p < c'.plan.steps.val.length ∧ step c'.plan p = s := by
  obtain ⟨rfl, e⟩ := h; simp [step, e]
theorem St.same {M c n m} (h : St M c n) {x : Program} (b : Whole x m) (e : x.plan.steps = c.program.plan.steps) (hm : n ≤ m) :
    St M { c with program := x } m := ⟨b, by rw [latest_same e]; exact h.2.trans hm⟩
theorem St.later {M c n m p s j} (h : St M c n) {x : Program} (b : Whole x m) (e : Batch.Build.Placed c.program x p s)
    (hs : s.round.val ≤ latest c.P + j) (hm : n + j * M ≤ m) : St M { c with program := x } m := by
  refine ⟨b, ?_⟩
  rw [latest_placed e]
  have : max (latest c.P) s.round.val * M ≤ (latest c.P + j) * M := Nat.mul_le_mul_right _ (by omega)
  have := h.2
  simp only [circuit.Builder.P, Nat.add_mul] at *; omega
theorem made_wired {c c' : Program} {w x} (h : Batch.Build.Made c c' w x) : Wired c'.plan w x.ring x.count.val x.ready.val x.known.val :=
  ⟨⟨h.has.1, by rw [h.node], by rw [h.node]⟩, by rw [h.node], by rw [h.node]⟩
theorem made_live {c : Program} {c' : circuit.Builder} {w x} (h : Batch.Build.Made c c'.program w x) (e : ∀ G i, x.op ≠ .Drawn G i ∧ x.op ≠ .Second G i := by simp) :
    Live c' w := ⟨h.has, h.has.1, fun G i a => (h.node ▸ a : x.op = _ ∨ x.op = _).elim (absurd · (e G i).1) (absurd · (e G i).2)⟩
theorem reads_live {c : Program} {c' : circuit.Builder} {w x f} (h : Batch.Build.Made c c'.program w x)
    (d : Batch.Build.Reads c'.P w.val .Source f) : Live c' w := ⟨h.has, h.has.1, fun G i a => by
  obtain ⟨G', i', b, u, v, -⟩ := d
  rcases a with a | a <;> cases a.symm.trans b
  exact ⟨u, v⟩⟩
theorem told_shown {c c' : Program} {u x} (h : Batch.Build.Told c c' u x) (k : ¬ Batch.IsPicks x := by simp [Batch.IsPicks]) :
    IsShown c'.plan u.val x.ring x.count.val := ⟨h.2.1, by rw [h.2.2], by rw [h.2.2], by rwa [h.2.2]⟩
theorem room_bit (k : ℕ) : Batch.Build.room .Bit k ≤ k + 1 := by simp only [Batch.Build.room]; omega
theorem knows_val {c : circuit.Builder} {M n} (h : St M c n) {f} (hf : Plain c f) : (Batch.Build.knows c.program f).val = knowers c.P f := by
  obtain ⟨⟨⟨k, -, b⟩, -⟩, -⟩ := h
  have hn : c.P.terms.n.val ≤ 31 := b.sound.terms.2.2.1
  cases f with
  | All => rfl
  | Known j V =>
    have hj : j.val < 32 := hf
    simp only [Batch.Build.knows, Batch.Build.one, knowers, Nat.mod_eq_of_lt hj]
    exact set_val (Nat.pow_lt_pow_right (by norm_num) hj)
  | One U =>
    have hU : U.val < 2 ^ c.P.terms.n.val := hf
    have h2 : 2 ^ c.P.terms.n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have e : (Batch.Build.holders c.program).val = 2 ^ c.P.terms.n.val - 1 := set_val ((Nat.sub_le ..).trans_lt h2)
    simp only [Batch.Build.knows, knowers]
    rw [UScalar.val_and, e]
    show _ &&& (~~~U.bv).toNat = _
    rw [BitVec.toNat_not, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨d, hd⟩ : 2 ^ c.P.terms.n.val ∣ 2 ^ 32 := pow_dvd_pow _ (by omega)
    have : U.bv.toNat = U.val := rfl
    have d1 : 1 ≤ d := by rcases d with _ | d <;> simp_all
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le d1
    rw [show 2 ^ 32 - 1 - U.bv.toNat = 2 ^ c.P.terms.n.val - 1 - U.val + 2 ^ c.P.terms.n.val * d by
      rw [this, hd, Nat.mul_add]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
theorem b_slots {c : circuit.Builder} {M n} (h : St M c n) : c.P.terms.slots.val ≤ 32 := by
  obtain ⟨⟨⟨k, -, b⟩, -⟩, -⟩ := h
  have : Valid c.P.terms := b.sound.terms
  unfold Valid at this; omega
theorem slice_val {α : Type} {l : List α} (h : l.length < 2 ^ 32) : (vec l).slice.val = l := vec_val h
theorem product_wires (a b : Wire) (e) : formWires (product a b e) = [a.val, b.val] ++ e.toList.map (·.val) := by
  simp [formWires, product, vec_val (l := [(a, b)]) (by simp)]
theorem reads_eq {f : Form} (s : f.star = none) : Batch.reads f = formWires f := by simp [Batch.reads, Batch.starWires, s]
theorem no_star {f : Form} (s : f.star = none) (g : ℕ → ℕ) : ((Batch.starWires f).map g).sum = 0 := by simp [Batch.starWires, s]
theorem ready_all {c : circuit.Builder} {f : Form} {t} (h : ∀ w ∈ Batch.reads f, (node c.P w).ready.val ≤ t) : Batch.Build.readyOf c.program f ≤ t :=
  Batch.Build.most_le (by simpa using h)
theorem ready_le {c : circuit.Builder} {f : Form} {t} (h : ∀ w ∈ formWires f, (node c.P w).ready.val ≤ t) (s : f.star = none := by rfl) :
    Batch.Build.readyOf c.program f ≤ t := ready_all (reads_eq s ▸ h)

variable (W : Words64) {M : ℕ} {c : circuit.Builder} {n : ℕ} (h : St M c n)
include W
theorem ready_ok' {w : Wire} (hw : w.val < c.P.nodes.val.length) : Gate.ready gates w c ⦃ _a c' => c' = c ⦄ := by
  have : gates.ready c w = ok _ := (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw).1
  unfold Gate.ready; rw [this, bind_tc_ok]; exact .ret rfl
theorem steadyJ (J : ℕ → Prop) {k : ℕ} (hk : k ≤ M) :
    Steady gates (St M) (ExtJ J) (Bits k) (fun c u => Pubs k c u ∧ J u.val) (M + 8) := by
  have gate : ∀ {c : circuit.Builder} {n w x t} {y : Batch.Build.Call}, St M c n → Batch.Build.May c.program y → Whole (y.next c.program) (n + 1) →
      ExtJ J c { c with program := y.next c.program } → (y.next c.program).plan.steps = c.program.plan.steps →
      Batch.Build.Made c.program (y.next c.program) w x → x.ring = .Bit → x.count.val = k → x.ready = t → t.val ≤ latest c.P → (∀ G i, x.op ≠ .Drawn G i ∧ x.op ≠ .Second G i) →
      St M { c with program := y.next c.program } (n + 1) ∧ ExtJ J c { c with program := y.next c.program } ∧
        Bits k { c with program := y.next c.program } w := fun h m b e s a h1 h2 h3 h4 h5 =>
    ⟨h.same b s (by omega), e, made_live a h5, h1 ▸ h2 ▸ (made_wired a).1, (made_wired a).2.1.trans_le ((h3 ▸ h4).trans e.grows.latest)⟩
  refine ⟨countedJ M J, ExtJ.bits, fun e a => ⟨e.pubs a.1, a.2⟩, fun _ a => ready_ok' W a.2.1.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro c n a b h hn ha hb
    obtain ⟨m, u, e⟩ := h.mayJ J (x := .xor a b) (K := 1) ⟨ha.1.1, hb.1.1⟩ le_rfl hn ⟨ha.1, hb.1⟩
    obtain ⟨t, ht, x, -⟩ := Batch.Build.xor_effect m
    exact spec_of_eq (call_eq (f := (Program.xor · a b)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.1 _ _ m)) (gate h m u e m.steps x rfl ha.2.1.2.2 rfl (ht ▸ max_le ha.2.2 hb.2.2) (by simp))
  · intro c n a h hn ha
    obtain ⟨m, u, e⟩ := h.mayJ J (x := .not a) (K := 1) ha.1.1 le_rfl hn ha.1
    exact spec_of_eq (call_eq (f := (Program.not · a)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.1 _ m))
      (gate h m u e m.steps (Batch.Build.not_effect m).1 rfl ha.2.1.2.2 rfl ha.2.2 (by simp))
  · intro c n a p h hn ha ⟨hp, hj⟩
    obtain ⟨m, u, e⟩ := h.mayJ J (x := .and a p) (K := 1) ⟨ha.1.1, hp.1.1⟩ le_rfl hn ⟨hj, ha.1⟩
    obtain ⟨t, ht, x, -⟩ := Batch.Build.withPublic_effect (.And a p) (.inl m)
    exact spec_of_eq (call_eq (f := (Program.and · a p)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.1 _ _ m)) (gate h m u e m.steps x rfl hp.1.2.2.1 rfl (ht ▸ max_le ha.2.2 hp.2) (by simp))
  · intro c n a p h hn ha ⟨hp, hj⟩
    obtain ⟨m, u, e⟩ := h.mayJ J (x := .flip a p) (K := 1) ⟨ha.1.1, hp.1.1⟩ le_rfl hn ⟨hj, ha.1⟩
    obtain ⟨t, ht, x, -⟩ := Batch.Build.withPublic_effect (.Flip a p) (.inr m)
    exact spec_of_eq (call_eq (f := (Program.flip · a p)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.1 _ _ m)) (gate h m u e m.steps x rfl hp.1.2.2.1 rfl (ht ▸ max_le ha.2.2 hp.2) (by simp))
  · intro c n l e h hn h0 hl he
    have v : (vec l).val = l := vec_val (by nlinarith)
    have all : ∀ w ∈ formWires ⟨vec l, e, none⟩, ∃ a : Wire, w = a.val ∧ Bits k c a := by
      intro w hw
      simp only [formWires, v, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at hw
      rcases hw with ⟨x, hx, hw⟩ | ⟨x, hx, rfl⟩
      · simp at hw; rcases hw with rfl | rfl; exacts [⟨_, rfl, (hl x hx).1⟩, ⟨_, rfl, (hl x hx).2⟩]
      · exact ⟨x, rfl, he x hx⟩
    obtain ⟨x0, l0, rfl⟩ := List.exists_cons_of_ne_nil h0
    have hd : Batch.Build.head c.program ⟨vec (x0 :: l0), e, none⟩ = node c.P x0.1.val := by simp [Batch.Build.head, formWires, v]
    have ha := (hl x0 (by simp)).1
    obtain ⟨m, b, e'⟩ := h.may (x := .keep ⟨vec (x0 :: l0), e, none⟩ c.wide 0#usize) (K := ((x0 :: l0).length + 3) * (M + 8))
      ⟨by simp [formWires, v], fun w hw => let ⟨_, a, b⟩ := all w (reads_eq (f := ⟨vec (x0 :: l0), e, none⟩) rfl ▸ hw); a ▸ b.1.1⟩
      (by have := room_bit k
          simp only [Batch.Build.Call.cost, no_star (f := ⟨vec (x0 :: l0), e, none⟩) rfl, hd, ha.2.1.2.1, ha.2.1.2.2, v, show (0#usize).val = 0 from rfl]; nlinarith) hn
    obtain ⟨x, ⟨_, _, y⟩, -⟩ := Batch.Build.keep_effect m
    have r := Batch.Build.sends_round (kind := .Kept) (.inl m)
    have z := ready_le (c := c) (f := ⟨vec (x0 :: l0), e, none⟩) (t := latest c.P) fun w hw => let ⟨_, a, b⟩ := all w hw; a ▸ b.2.2
    have s := made_wired x
    refine spec_of_eq (call_eq (f := (Program.keep · ⟨vec (x0 :: l0), e, none⟩ c.wide 0#usize)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m))
      ⟨h.later (j := 1) b y (by show _ ≤ _; rw [r]; scalar_tac) (by nlinarith), e'.any, made_live x, ?_, ?_⟩
    · have := s.1; simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.2.1.2.1, ha.2.1.2.2] at this; exact this
    · show _ ≤ latest _
      rw [latest_placed y, s.2.1]; exact le_max_right ..
theorem steady {k : ℕ} (hk : k ≤ M) : Steady gates (St M) Ext (Bits k) (fun c u => Pubs k c u ∧ False) (M + 8) := steadyJ W _ hk
include h
theorem count_ok {w r k} (hw : IsWire c.P w.val r k) : look (Program.count · w) c ⦃ a c' => a = k ∧ c' = c ⦄ := by
  simp only [look, (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw.1).2, bind_tc_ok]; exact .ret ⟨hw.2.2, rfl⟩
theorem ready_ok {w : Wire} (hw : w.val < c.P.nodes.val.length) : Gate.ready gates w c ⦃ a c' => a = (node c.P w.val).ready.val ∧ c' = c ⦄ := by
  have : gates.ready c w = ok _ := (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw).1
  unfold Gate.ready; rw [this, bind_tc_ok]; exact .ret ⟨rfl, rfl⟩
theorem ready_public_ok {u : Public} (hu : u.val < c.P.publics.val.length) :
    look (Program.ready_public · u) c ⦃ a c' => a = (shown c.P u.val).ready.val ∧ c' = c ⦄ := by
  simp only [look, ((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu, bind_tc_ok]; exact .ret ⟨rfl, rfl⟩
theorem turn_ok {s} (hn : n + 1 < 2 ^ 31) (hs : s < c.P.terms.slots.val) : turn s c ⦃ _a c' => St M c' (n + 1) ∧ Ext c c' ⦄ := by
  have v := b_slots h
  obtain ⟨m, b, e⟩ := h.may (x := .turnTo (word s)) (K := 1) (by show (word s).val < _; rwa [word_val (by omega)]) le_rfl hn
  exact spec_of_eq (act_eq (((calls_holds W).2 c.program).1 _ m)) ⟨h.same b m.steps (by omega), e⟩
theorem output_ok {k w} (hn : n + 1 < 2 ^ 31) (hw : Bits k c w) :
    act (Program.output · w) c ⦃ _a c' => St M c' (n + 1) ∧ Ext c c' ∧ Output c'.P w k ⦄ := by
  obtain ⟨m, b, e⟩ := h.may (x := .output w) (K := 1) hw.1.1 le_rfl hn
  have := e.bits hw
  exact spec_of_eq (act_eq (((calls_holds W).2 c.program).2.1 _ m)) ⟨h.same b m.steps (by omega), e, this.2.1, (Batch.Build.output_effect m).1, this.2.2⟩
theorem source_ok {f r k} (hn : n + (2 * k + 3) < 2 ^ 31) (hr : r = .Bit ∨ r = .Residue) (hf : Plain c f) :
    source f r k c ⦃ w c' => St M c' (n + (2 * k + 3)) ∧ Ext c c' ∧ Live c' w ∧ Source c'.P w r k f ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .source f r (word k)) (K := 2 * k + 3) (q := .inl (show PlainRing r from hr.imp_right .inl)) (by rcases hr with rfl | rfl <;> simp [Batch.Build.Call.Ok, Batch.Build.RingOk, PlainRing])
    (by have := room_bit k; rcases hr with rfl | rfl <;> simp only [Batch.Build.Call.cost, v] <;> [omega; (simp only [Batch.Build.room]; omega)]) hn
  obtain ⟨op, a, d, -⟩ := Batch.Build.source_effect' m
  have := made_wired a
  simp only [v, knows_val h hf] at this
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.1 _ _ _ m)) ⟨h.same b m.steps (by omega), e, reads_live a d, e.grows.knowers f ▸ this, d⟩
theorem paired_ok {k} (hn : n + (2 * k + 4) < 2 ^ 31) : call (Program.paired · (word k)) c ⦃ x c' => St M c' (n + (2 * k + 4)) ∧ Ext c c' ∧
    Live c' x.1 ∧ Source c'.P x.1 .Residue k .All ∧ Live c' x.2 ∧ Source c'.P x.2 .Residue k .All ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .paired (word k)) (K := 2 * k + 4) trivial (by simp only [Batch.Build.Call.cost, v]; omega) hn
  obtain ⟨op, op', a, a', d, d', -⟩ := Batch.Build.paired_effect m
  have x := made_wired a; have y := made_wired a'
  simp only [v] at x y
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.1 _ m)) ⟨h.same b m.steps (by omega), e, reads_live a d, ⟨x, d⟩, reads_live a' d', y, d'⟩
theorem input_ok {j k} (hk : k ≤ M) (hn : n + (2 * M + 7) < 2 ^ 31) (hj : j < 32) :
    input j k c ⦃ w c' => St M c' (n + (2 * M + 7)) ∧ Ext c c' ∧ Bits k c' w ∧ Input c'.P w j k ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word j).val = j := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .input (word j) .Bit (word k) 1#usize) (K := 2 * M + 7) (q := .inl (show PlainRing .Bit from .inl rfl)) (.inl (.inl rfl))
    (by have := room_bit k; simp only [Batch.Build.Call.cost, v]; scalar_tac) hn
  obtain ⟨a, ⟨y, z, d⟩, -⟩ := Batch.Build.input_effect m
  have x := made_wired a
  have o : (Batch.Build.one (word j)).val = 2 ^ j := by
    simp only [Batch.Build.one, u, Nat.mod_eq_of_lt hj]; exact set_val (Nat.pow_lt_pow_right (by norm_num) hj)
  simp only [v, o] at x
  refine spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ m)) ⟨h.later (j := 1) b d (by show 1 ≤ _; omega) (by omega), e, ⟨made_live a, x.1, ?_⟩, x, by rw [a.node]⟩
  show _ ≤ latest _
  rw [latest_placed d, x.2.1]; exact le_max_right ..
theorem given_ok {r k t U} (hn : n + (k + t + 1) < 2 ^ 31) (hr : PlainRing r) (hU : U < 2 ^ 32) (ht : r = .Bit → t = 0 := by simp) :
    given r k t U c ⦃ w c' => St M c' (n + (k + t + 1)) ∧ Ext c c' ∧ Live c' w ∧ Given c'.P w r k t U ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .given r (word k) (word t) (word32 U)) (K := k + t + 1) (q := .inl hr) (.inl hr) (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
    fun e => u.trans (ht e)
  obtain ⟨a, -⟩ := Batch.Build.given_effect' m
  have x := made_wired a
  simp only [v, u, set_val hU] at x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.1 _ _ _ _ m)) ⟨h.same b m.steps (by omega), e, made_live a, x, by rw [a.node]⟩
theorem of_set_ok {U : U32} {k} (hn : n + (k + 1) < 2 ^ 31) (hU : U.val < 2 ^ c.P.terms.n.val) :
    call (Program.of_set · U (word k) 0#usize) c ⦃ w c' => St M c' (n + (k + 1)) ∧ Ext c c' ∧ Bits k c' w ∧
      Wired c'.P w .Bit k 0 (knowers c'.P (.One U)) ∧ (node c'.P w.val).op = .OfSet U ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .ofSet U (word k) 0#usize) (K := k + 1) trivial (by simp only [Batch.Build.Call.cost, v]; scalar_tac) hn
  obtain ⟨a, -⟩ := Batch.Build.ofSet_effect m
  have x := made_wired a
  simp only [v, knows_val h (f := .One U) hU] at x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.1 _ _ _ m)) ⟨h.same b m.steps (by omega), e, ⟨made_live a, x.1, by rw [a.node]; exact Nat.zero_le _⟩,
    e.grows.knowers _ ▸ x, by rw [a.node]⟩
theorem given_public_ok {k t} (hn : n + (k + t + 1) < 2 ^ 31) : call (Program.given_public · (word k) (word t)) c ⦃ u c' =>
    St M c' (n + (k + t + 1)) ∧ Ext c c' ∧ IsShown c'.P u.val .Bit k ∧ (shown c'.P u.val).given = true ∧ (shown c'.P u.val).ready.val = t ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .givenPublic (word k) (word t)) (K := k + t + 1) trivial (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
  obtain ⟨a, -⟩ := Batch.Build.givenPublic_effect m
  have x := told_shown a
  simp only [v] at x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.1 _ _ m)) ⟨h.same b m.steps (by omega), e, x, by rw [a.2.2], by rw [a.2.2]; exact u⟩
/-- If all parts stand at once and are known to j alone, so is the result. -/
theorem concat_ok {l : List (Wire × ℕ × ℕ)} {k} (hk : (l.map (·.2.2)).sum = k) (hn : n + (k + l.length + 1) < 2 ^ 31)
    (hl : ∀ x ∈ l, (∃ m, Bits m c x.1) ∧ x.2.1 < 2 ^ 32) : concat l c ⦃ w c' => St M c' (n + (k + l.length + 1)) ∧ Ext c c' ∧ Bits k c' w ∧
      (∃ v, (node c'.P w.val).op = .Concat v ∧ v.val.map (·.1) = l.map (·.1)) ∧ ∀ j < 32, l ≠ [] →
        (∀ x ∈ l, (node c.P x.1.val).ready.val = 0 ∧ (node c.P x.1.val).known.val = 2 ^ j) → Wired c'.P w .Bit k 0 (2 ^ j) ⦄ := by
  have each : ∀ x ∈ l, (word x.2.2).val = x.2.2 := fun x hx =>
    word_val ((List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.2.2)) hx)).trans_lt (by omega))
  set l' := l.map fun x => (x.1, word x.2.1, word x.2.2) with hl'
  have v : (vec l').slice.val = l' := slice_val (by simp [hl']; omega)
  have sum : (l'.map (·.2.2.val)).sum = k := by
    rw [← hk, hl', List.map_map]; congr 1; exact List.map_congr_left each
  obtain ⟨m, b, e⟩ := h.may (x := .concat l') (K := k + l.length + 1) (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨⟨_, a⟩, z⟩ := hl y hy
      exact ⟨a.1.1, by show (word _).val < 2 ^ 32; rwa [word_val z]⟩) (by simp only [Batch.Build.Call.cost, sum]; simp [hl']) hn
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hl y hy).1.choose_spec.1
  obtain ⟨k', t, known, u, h1, h2, h3, h4, a, -⟩ := Batch.Build.concat_effect m
  have x := made_wired a
  simp only [h1, sum] at x
  refine spec_of_eq (call_eq ((((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.1 (vec l').slice (v.symm ▸ m)).trans (by rw [v])))
    ⟨h.same b m.steps (by omega), e, ⟨made_live a, x.1, ?_⟩, ⟨u, by rw [a.node], by rw [h4, hl', List.map_map]; rfl⟩, fun j hj h0 hx => ?_⟩
  · refine x.2.1.trans_le (h2 ▸ (Batch.Build.most_le ?_).trans e.grows.latest)
    intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    exact (hl y' hy').1.choose_spec.2.2
  · have t0 : t.val = 0 := h2 ▸ Nat.le_zero.1 (Batch.Build.most_le fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy; exact (hx y' hy').1.le)
    have k0 : known.val = 2 ^ j := Nat.eq_of_testBit_eq fun i => by
      rw [Bool.eq_iff_iff, h3, Nat.testBit_two_pow, decide_eq_true_iff]
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h0
      refine ⟨fun ⟨_, z⟩ => ?_, ?_⟩
      · have := z _ (List.mem_map_of_mem hy)
        simp only [Batch.Build.wire] at this
        rwa [(hx y hy).2, Nat.testBit_two_pow, decide_eq_true_iff] at this
      · rintro rfl; refine ⟨hj, fun z hz => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        simp only [Batch.Build.wire]; rw [(hx y hy).2]; simp
    rwa [t0, k0] at x
theorem numbers_ok {j} {l : List (Wire × ℕ)} {f : Factors} (hn : n + (16 * l.length + 1) < 2 ^ 31) (hl : ∀ x ∈ l, Live c x.1)
    (hf : Factored c f) :
    numbers j l f c ⦃ _a c' => St M c' (n + (16 * l.length + 1)) ∧ Ext c c' ⦄ := by
  set l' := l.map fun x => (x.1, word32 x.2) with hl'
  have v : (vec l').slice.val = l' := slice_val (by simp [hl']; omega)
  obtain ⟨m, b, e⟩ := h.may (x := .numbers (word j) l' f) (K := 16 * l.length + 1)
    ⟨fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hl y hy).1, by cases f <;> exact hf⟩ (by simp [Batch.Build.Call.cost, hl']) hn
  exact spec_of_eq (act_eq ((((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (vec l').slice _ (v.symm ▸ m)).trans (by rw [v]; rfl))) ⟨h.same b m.steps (by omega), e⟩
theorem claim_ok {a b : Wire} {e k} (hn : n + 2 * (k + 1) < 2 ^ 31) (ha : Bits k c a) (hb : Live c b) (he : ∀ x ∈ e, Live c x) :
    act (Program.claim · (product a b e)) c ⦃ _a c' => St M c' (n + 2 * (k + 1)) ∧ Ext c c' ⦄ := by
  obtain ⟨m, b', e'⟩ := h.may (x := .claim (product a b e)) (K := 2 * (k + 1)) ⟨by simp [product_wires], by
      rw [reads_eq rfl, product_wires]; intro w hw; simp at hw; rcases hw with rfl | rfl | ⟨x, hx, rfl⟩; exacts [ha.1.1, hb.1, (he x hx).1]⟩
    (by simp only [Batch.Build.Call.cost, Batch.Build.head, product_wires]; simp [product, vec_val (l := [(a, b)]) (by simp), ha.2.1.2.2, Batch.starWires]) hn
  exact spec_of_eq (act_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ m)) ⟨h.same b' m.steps (by omega), e'⟩
theorem tie_ok {w} (hn : n + 1 < 2 ^ 31) (hw : Live c w) : call (Program.tie · w) c ⦃ t c' => St M c' (n + 1) ∧ Ext c c' ∧
    t.val < c'.P.ties.val.length ∧ sides c'.P t.val = [w.val] ⦄ := by
  obtain ⟨m, b, e⟩ := h.may (x := .tie w) (K := 1) hw.1 le_rfl hn
  obtain ⟨-, x, y, -⟩ := Batch.Build.tie_effect m
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ m)) ⟨h.same b m.steps (by omega), e, x ▸ Nat.lt_succ_self _, y⟩
theorem factors_ok {k} (hn : n + (k + 1) < 2 ^ 31) : call (Program.factors · (word k) 0#usize) c ⦃ f c' => St M c' (n + (k + 1)) ∧ Ext c c' ∧
    ∃ s, f = .Given s ∧ (nats c'.P.factors.val)[s.val]? = some k ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .factors (word k) 0#usize) (K := k + 1) trivial (by simp only [Batch.Build.Call.cost, v]; scalar_tac) hn
  obtain ⟨s, x, y, z, -⟩ := Batch.Build.factors_effect m
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ m)) ⟨h.same b m.steps (by omega), e, s, x, by simp [circuit.Builder.P, z, y, nats, v]⟩
theorem open_ok {a : Wire} {k U} (hk : k ≤ M) (hn : n + (3 * M + 8) < 2 ^ 31) (ha : Bits k c a) :
    «open» ⟨vec [], some a, none⟩ U c ⦃ u c' => St M c' (n + (3 * M + 8)) ∧ Ext c c' ∧ Disclosed c'.P u .Bit k ⦄ := by
  have fw : formWires ⟨vec [], some a, none⟩ = [a.val] := by simp [formWires]
  have hd : Batch.Build.head c.program ⟨vec [], some a, none⟩ = node c.P a.val := by simp [Batch.Build.head, fw]
  obtain ⟨m, b, e⟩ := h.may (x := .open ⟨vec [], some a, none⟩ (word32 U) 0#usize) (K := 3 * M + 8) ⟨by simp [fw], by rw [reads_eq rfl]; simpa [fw] using ha.1.1⟩
    (by have := room_bit k; simp only [Batch.Build.Call.cost, no_star (f := ⟨vec [], some a, none⟩) rfl, hd, ha.2.1.2.1, ha.2.1.2.2, Batch.Build.vec_nil]; scalar_tac) hn
  obtain ⟨x, y, -⟩ := Batch.Build.open_effect m
  have r := Batch.Build.sends_round (kind := .Open) (.inr m)
  have z := ready_le (c := c) (f := ⟨vec [], some a, none⟩) (t := latest c.P) (by simpa [fw] using ha.2.2)
  have s := told_shown x
  have p := placed_step y
  simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.2.1.2.1, ha.2.1.2.2] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨h.later (j := 1) b y (by show _ ≤ _; rw [r]; scalar_tac) (by omega), e,
    _, ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]⟩, by rw [p.2]; rfl, by rw [p.2]⟩
theorem square_ok {a : Wire} {k U f} (hn : n + (4 * k + 8 + M) < 2 ^ 31) (hl : Live c a) (ha : Source c.P a .Residue k f) :
    «open» (product a a none) U c ⦃ u c' => St M c' (n + (4 * k + 8 + M)) ∧ Ext c c' ∧ Disclosed c'.P u .Residue k ∧ (shown c'.P u.val).ready.val = 1 ⦄ := by
  have fw := product_wires a a none
  have hd : Batch.Build.head c.program (product a a none) = node c.P a.val := by simp [Batch.Build.head, fw]
  obtain ⟨m, b, e⟩ := h.may (x := .open (product a a none) (word32 U) 0#usize) (K := 4 * k + 8 + M) ⟨by simp [fw], by rw [reads_eq rfl]; simpa [fw] using hl.1⟩
    (by simp only [Batch.Build.Call.cost, no_star (f := product a a none) rfl, hd, ha.1.1.2.1, ha.1.1.2.2, Batch.Build.room]
        simp only [product, vec_val (l := [(a, a)]) (by simp)]; scalar_tac) hn
  obtain ⟨x, y, -⟩ := Batch.Build.open_effect m
  have r := Batch.Build.sends_round (kind := .Open) (.inr m)
  have z := ready_le (c := c) (f := product a a none) (t := 0) (by simpa [fw] using ha.1.2.1)
  have r1 : (Batch.Build.sends c.program .Open (product a a none) (word32 U) 0#usize).round.val = 1 := by rw [r]; scalar_tac
  have s := told_shown x
  have p := placed_step y
  simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.1.1.2.1, ha.1.1.2.2] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨h.later (j := 1) b y (by show _ ≤ _; rw [r1]; omega) (by omega), e,
    ⟨_, ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]⟩, by rw [p.2]; rfl, by rw [p.2]⟩, by rw [x.2.2]; exact r1⟩
theorem sum_ok {U : U32} {k t} (ht : t ≤ latest c.P + 2) (hn : n + (k + t + 2 + 2 * M) < 2 ^ 31) : call (Program.sum · U (word k) (word t)) c ⦃ x c' =>
    St M c' (n + (k + t + 2 + 2 * M)) ∧ Ext c c' ∧ Placed c'.P x.1 .Sum .Residue k U.val t ∧ Replies c'.P x.2 .Residue k x.1.val ∧
      (step c'.P x.1.val).public = some x.2 ∧ (step c'.P x.1.val).voids = none ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .sum U (word k) (word t)) (K := k + t + 2 + 2 * M) trivial (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
  obtain ⟨x, y, -⟩ := Batch.Build.sum_effect m
  have s := told_shown x
  have p := placed_step y
  simp only [v] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨h.later (j := 2) b y (u.trans_le ht) (by omega), e,
    ⟨p.1, by rw [p.2]; rfl, by rw [p.2]; rfl, by rw [p.2]; exact v, by rw [p.2]; rfl, by rw [p.2]; exact u⟩,
    ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]; rfl⟩, by rw [p.2], by rw [p.2]; rfl⟩
theorem cut_ok {U : U32} {k t y} (ht : t ≤ latest c.P + 2) (hn : n + (32 * k + t + 3 + 2 * M) < 2 ^ 31) : call (Program.cut · U (word k) y (word t)) c ⦃ x c' =>
    St M c' (n + (32 * k + t + 3 + 2 * M)) ∧ Ext c c' ∧ Placed c'.P x.1 (.Cut y) .Residue k U.val t ∧ Replies c'.P x.2.1 .Residue k x.1.val ∧
      (step c'.P x.1.val).public = some x.2.1 ∧ (step c'.P x.1.val).voids = some x.2.2 ∧
      Replies c'.P x.2.2 .Bit (k / max y.group.val 1 * (members U.val).card) x.1.val ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .cut U (word k) y (word t)) (K := 32 * k + t + 3 + 2 * M) trivial
    (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
  obtain ⟨g, hg, x, x', z, -⟩ := Batch.Build.cut_effect m
  have s := told_shown x
  have s' := told_shown x'
  have p := placed_step z
  simp only [v, hg, Batch.Build.card] at s s'
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ m)) ⟨h.later (j := 2) b z (u.trans_le ht) (by omega), e,
    ⟨p.1, by rw [p.2]; rfl, by rw [p.2]; rfl, by rw [p.2]; exact v, by rw [p.2]; rfl, by rw [p.2]; exact u⟩,
    ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]; rfl⟩, by rw [p.2], by rw [p.2], s', by rw [x'.2.2], p.1, by rw [x'.2.2, p.2]; rfl⟩
theorem loose_ok {r k v U t} (ht : t ≤ latest c.P + 1) (hn : n + (12 * k + t + 5 + M) < 2 ^ 31) (hr : r = .K ∨ r = .F) (hU : U < 2 ^ 32) :
    call (Program.loose · r (word k) (word v) (word32 U) (word t)) c ⦃ x c' => St M c' (n + (12 * k + t + 5 + M)) ∧ Ext c c' ∧ Loose c'.P x r k v U t ⦄ := by
  have v' : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.may (x := .loose r (word k) (word v) (word32 U) (word t)) (K := 12 * k + t + 5 + M) (q := .inl (show PlainRing r from .inr (.inr hr)))
    (by rcases hr with rfl | rfl <;> simp [Batch.Build.Call.Ok, Batch.Build.RingOk, PlainRing])
    (by rcases hr with rfl | rfl <;> simp only [Batch.Build.Call.cost, v', u, Batch.Build.room] <;> omega) hn
  obtain ⟨op, x, -, z, -⟩ := Batch.Build.loose_effect m
  have s := (made_wired x).1
  have p := placed_step z
  simp only [v'] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ m)) ⟨h.later (j := 1) b z (u.trans_le ht) (by omega), e,
    ⟨p.1, by rw [p.2]; rfl, by rw [p.2]; rfl, by rw [p.2]; exact v', by rw [p.2]; exact set_val hU, by rw [p.2]; exact u⟩, by rw [p.2], s⟩

end Refine.NunatakCores.Proof
