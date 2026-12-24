import Refine.NunatakCores.Proof.Layout.Passes.Fine
/-! # The calls of the script are not refused -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
set_option linter.unusedSectionVars false
open Batch.Build (calls_holds Admits Panel Sendable sends card)

variable [Sl]
section
variable {g : Ghost} {M n : ℕ} {c : circuit.Builder}
theorem Fine.prep (f : Fine g c) {j} (h : Prep g j) : c.program.plan.parties.preparers.val.testBit j :=
  (show c.program.plan.parties.preparers = _ from f.sets.1) ▸ (SeedEngine.Proof.mem_members.1 h).2
/-- The panel is large enough, not empty, and among the preparers. -/
def Takes (c : circuit.Builder) (U : U32) (products : Prop) : Prop := Panel c.program U products ∧ U.val ≠ 0 ∧ Inside U c.P.parties.preparers
theorem Fine.wide (f : Fine g c) (products : Prop) : Takes c c.wide products := by
  have := f.many
  have e : c.program.plan.terms.f = g.p.f := f.terms.2.2
  refine ⟨by rw [Panel, f.sets.2.1, e]; split <;> omega, ne_zero_of (by rw [f.sets.2.1]; omega), ?_⟩
  rw [f.sets.1, f.sets.2.1]; exact Nat.and_self _
theorem Fine.panel (f : Fine g c) {U} {products : Prop} (h : Seated g U g.p.f.val) (hp : ¬ products) : Takes c (word32 U) products :=
  ⟨by have e : c.program.plan.terms.f = g.p.f := f.terms.2.2
      simpa [Panel, hp, e] using (f.seated h).1, (f.seated h).2⟩
theorem Fine.signers (f : Fine g c) : g.r.signers.val ≠ 0 ∧ Inside g.r.signers c.P.parties.preparers :=
  ⟨f.row.2.1.signers.1, f.sets.1 ▸ within_of f.row.2.1.signers.2⟩
theorem Fine.target (f : Fine g c) {v} (h : Prep g v) : (word v).val ∈ Batch.allTargets c.program.plan := by
  have a := (SeedEngine.Proof.mem_members.1 h).1
  rw [word_val (by omega)]
  have := f.prep h
  simp [Batch.allTargets, listed, Batch.preparers, a, this]
/-- What keep and open ask. -/
def Sends (c : circuit.Builder) (kind : Kind) (f : Form) (U : U32) : Prop := let s := sends c.program kind f U 0#usize
  c.program.refused = false ∧ Sendable c.program kind f U 0#usize ∧ 0 < s.count.val ∧ U.val ≠ 0 ∧ Inside U c.P.parties.preparers
omit [Sl] in
theorem starred {f : Form} {ring} (hr : ring = .Bit ∨ ring = .Residue) (e : (node c.P (formWires f)[0]!).ring = ring) (hs : f.star = none) :
    Batch.Build.Starred c.program f :=
  ⟨by rw [show (Batch.Build.head c.program f).ring = ring from e]; rcases hr with rfl | rfl <;> simp [Batch.Build.Inner], by simp [hs]⟩
theorem St.sendable (h : St g M c n) {kind f U ring k} (hr : ring = .Bit ∨ ring = .Residue ∧ kind = .Open) (k0 : 0 < k) (h0 : formWires f ≠ [])
    (hf : ∀ w ∈ formWires f, IsWire c.P w ring k ∧ (node c.P w).slot.val = Sl.s) (hU : Takes c U (f.products.val ≠ []))
    (hp : Sl.s = 0 ∨ U = c.P.parties.preparers) (hs : f.star = none := by rfl) : Sends c kind f U := by
  obtain ⟨s1, s2, s3⟩ := h.shaped (hr.imp_right (·.1)) h0 hf
  refine ⟨h.2.ok, ⟨s1, by simpa only [hs, Option.isSome_none, Bool.false_eq_true, or_false] using hU.1, ?_,
    starred (hr.imp_right (·.1)) s2.2.1 hs⟩, k0.trans_eq s2.2.2.symm, hU.2⟩
  by_cases z : Sl.s = 0
  · exact .inr (s3.trans z)
  · have := h.2.row.2.2
    have e : c.program.plan.terms.slots = g.p.slots := h.2.terms.1
    exact .inl (Batch.Build.sends_packed h.2.packs (by rw [e]; omega)
      (by rw [show (Batch.Build.head c.program f).ring = ring from s2.2.1]; tauto) (hp.resolve_left z))
omit [Sl] in
theorem slot_bit (c : Program) : c.slot = Batch.Build.slotOf c .Bit := by simp [Batch.Build.slotOf]
/-- A new wire in its slot. -/
theorem Fine.lives (f : Fine g c) {x : Program} {w y t} (a : Batch.Build.Made c.program x w y) (l : Proof.Live { c with program := x } w)
    (hs : y.slot = Batch.Build.slotOf c.program y.ring) (ht : y.ring = .Bit → y.ready.val ≤ t) : LiveAt t { c with program := x } w := by
  refine ⟨l, ?_⟩
  simp only [circuit.Builder.P, a.node]
  exact ⟨fun e => ⟨by rw [hs, e, ← slot_bit]; exact f.slot, ht e⟩, fun e => by rw [hs, e]; simp [Batch.Build.slotOf]⟩
omit [Sl] in
theorem known_by {f : Form} {j} (hj : j < 32) (h : ∀ w ∈ formWires f, (node c.P w).known.val.testBit j) :
    (Batch.Build.knownBy c.program f).val ≠ 0 := by
  have : ∀ (l : List ℕ) (x : U32), x.val.testBit j → (∀ w ∈ l, (node c.P w).known.val.testBit j) →
      (l.foldl (fun k w => k &&& (node c.P w).known) x).val.testBit j := by
    intro l; induction l with
    | nil => exact fun _ a _ => a
    | cons w l ih => exact fun x a b => ih _ (by rw [UScalar.val_and, Nat.testBit_and, a, b w (by simp)]; rfl) fun w hw => b w (by simp [hw])
  have := this _ (word32 (2 ^ 32 - 1)) (by rw [set_val (by norm_num), Nat.testBit_two_pow_sub_one]; simpa) h
  intro e
  have : (Batch.Build.knownBy c.program f).val.testBit j := this
  rw [e] at this; simp at this
end

variable (W : Words64) {g : Ghost} {M : ℕ} {c : circuit.Builder} {n : ℕ} (h : St g M c n)
include W
theorem keep_ok {k : ℕ} (hk : k ≤ M) (k0 : 0 < k) {t c n l e} (tc : t < Sl.cap) (h : St g M c n) (hn : n + (l.length + 3) * (M + 8) < 2 ^ 31) (h0 : l ≠ [])
    (hl : ∀ x ∈ l, BitsAt t k c x.1 ∧ BitsAt t k c x.2) (he : ∀ a ∈ e, BitsAt t k c a) : Gate.keep gates l e c ⦃ w c' =>
      St g M c' (n + (l.length + 3) * (M + 8)) ∧ Ext c c' ∧ BitsAt (t + 1) k c' w ∧ c'.P.lines.val ≠ [] ⦄ := by
  have v : (vec l).val = l := vec_val (by nlinarith)
  have all : ∀ w ∈ formWires ⟨vec l, e, none⟩, ∃ a : Wire, w = a.val ∧ BitsAt t k c a := by
    intro w hw
    simp only [formWires, v, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at hw
    rcases hw with ⟨x, hx, hw⟩ | ⟨x, hx, rfl⟩
    · simp at hw; rcases hw with rfl | rfl; exacts [⟨_, rfl, (hl x hx).1⟩, ⟨_, rfl, (hl x hx).2⟩]
    · exact ⟨x, rfl, he x hx⟩
  obtain ⟨x0, l0, rfl⟩ := List.exists_cons_of_ne_nil h0
  have hd : Batch.Build.head c.program ⟨vec (x0 :: l0), e, none⟩ = node c.P x0.1.val := by simp [Batch.Build.head, formWires, v]
  have ha := (hl x0 (by simp)).1
  obtain ⟨m, b, e'⟩ := h.1.may (x := .keep ⟨vec (x0 :: l0), e, none⟩ c.wide 0#usize) (K := ((x0 :: l0).length + 3) * (M + 8))
    ⟨by simp [formWires, v], fun w hw => let ⟨_, a, b⟩ := all w (reads_eq (f := ⟨vec (x0 :: l0), e, none⟩) rfl ▸ hw); a ▸ b.1.1.1⟩
    (by have := room_bit k
        simp only [Batch.Build.Call.cost, no_star (f := ⟨vec (x0 :: l0), e, none⟩) rfl, hd, ha.2.1.2.1, ha.2.1.2.2, v, show (0#usize).val = 0 from rfl]; nlinarith) hn
  obtain ⟨x, ⟨_, _, y⟩, ok⟩ := Batch.Build.keep_effect m
  have sd := h.sendable (kind := .Kept) (.inl rfl) k0 (by simp [formWires, v]) (fun w hw => let ⟨_, a, b⟩ := all w hw; a ▸ ⟨b.2.1, b.slot⟩) (h.2.wide _)
    (.inr (h.2.sets.2.1.trans h.2.sets.1.symm))
  have ok := ok.2 ⟨sd.1, sd.2.1, by simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.2.1.2.1, ← slot_bit]; exact (h.here ha.slot).symm, sd.2.2⟩
  have zt := ready_le (c := c) (f := ⟨vec (x0 :: l0), e, none⟩) (t := t) fun w hw => let ⟨_, a, b⟩ := all w hw; a ▸ b.ready
  have r := Batch.Build.sends_round (kind := .Kept) (.inl m)
  have z := ready_le (c := c) (f := ⟨vec (x0 :: l0), e, none⟩) (t := latest c.P) fun w hw => let ⟨_, a, b⟩ := all w hw; a ▸ b.2.2
  have s := made_wired x
  refine spec_of_eq (call_eq (f := (Program.keep · ⟨vec (x0 :: l0), e, none⟩ c.wide 0#usize)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m))
    ⟨⟨h.1.later (j := 1) b y (by show _ ≤ _; rw [r]; show max _ 0 + 1 ≤ _; omega) (by nlinarith), h.2.next m ok trivial (by show max _ 0 < _; omega)⟩, e',
      ⟨h.2.lives x (made_live x) rfl fun _ => r.trans_le (by show max _ 0 + 1 ≤ _; omega), ?_, ?_⟩, ?_⟩
  · have := s.1; simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.2.1.2.1, ha.2.1.2.2] at this; exact this
  · show _ ≤ latest _
    rw [latest_placed y, s.2.1]; exact le_max_right ..
  · obtain ⟨_, s⟩ := h.sound
    have := s.lines_le; have := s.small
    show (Batch.Build.snoc c.program.plan.lines _).val ≠ []
    rw [Batch.Build.snoc_val _ (by omega)]; simp
theorem gradedJ (J : ℕ → Prop) {k : ℕ} (hk : k ≤ M) (k0 : 0 < k) : Graded gates (St g M) (ExtJ J) (BitsAt · k)
    (fun t c u => (Pubs k c u ∧ (shown c.P u.val).ready.val ≤ t) ∧ J u.val) (M + 8) Sl.cap := by
  have gate : ∀ {c : circuit.Builder} {n w x t u} {y : Batch.Build.Call}, St g M c n → Batch.Build.May c.program y → Whole (y.next c.program) (n + 1) →
      ExtJ J c { c with program := y.next c.program } → (y.next c.program).plan.steps = c.program.plan.steps →
      Batch.Build.Made c.program (y.next c.program) w x → x.ring = .Bit → x.count.val = k → x.ready = t → t.val ≤ latest c.P → t.val ≤ u →
      x.slot = c.program.slot → (∀ G i, x.op ≠ .Drawn G i ∧ x.op ≠ .Second G i) → (y.next c.program).refused = false → Calm y → Timed Sl.cap c.program y →
      St g M { c with program := y.next c.program } (n + 1) ∧ ExtJ J c { c with program := y.next c.program } ∧
        BitsAt u k { c with program := y.next c.program } w := fun h m b e s a h1 h2 h3 h4 h6 h7 h5 ok q tm =>
    ⟨⟨h.1.same b s (by omega), h.2.next m ok q tm⟩, e, h.2.lives a (made_live a h5) (by rw [h7, h1]; exact slot_bit _) fun _ => h3 ▸ h6,
      h1 ▸ h2 ▸ (made_wired a).1, (made_wired a).2.1.trans_le ((h3 ▸ h4).trans e.grows.latest)⟩
  refine ⟨countedJ g M J, fun e a => a.up e, fun e a => ⟨⟨a.1.1, a.1.2.trans e⟩, a.2⟩, ExtJ.bits,
    fun e a => ⟨⟨Proof.ExtJ.pubs e a.1.1, (e.grows.shown _ a.1.1.1.1).2 ▸ a.1.2⟩, a.2⟩, fun _ a => ready_ok' W a.2.1.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t c n a b h hn ha hb
    obtain ⟨m, u, e⟩ := h.1.mayJ J (x := .xor a b) (K := 1) ⟨ha.1.1.1, hb.1.1.1⟩ le_rfl hn ⟨ha.1.1, hb.1.1⟩
    obtain ⟨t, ht, x, ok⟩ := Batch.Build.xor_effect m
    exact spec_of_eq (call_eq (f := (Program.xor · a b)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.1 _ _ m)) (gate h m u e m.steps x rfl ha.2.1.2.2 rfl (ht ▸ max_le ha.2.2 hb.2.2)
      (ht ▸ max_le ha.ready hb.ready) rfl (by simp)
      (ok.2 ⟨h.2.ok, h.isBits ha ha.2.1.2.2, h.isBits hb ha.2.1.2.2, k0.trans_eq ha.2.1.2.2.symm⟩) trivial trivial)
  · intro t c n a h hn ha
    obtain ⟨m, u, e⟩ := h.1.mayJ J (x := .not a) (K := 1) ha.1.1.1 le_rfl hn ha.1.1
    exact spec_of_eq (call_eq (f := (Program.not · a)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.1 _ m))
      (gate h m u e m.steps (Batch.Build.not_effect m).1 rfl ha.2.1.2.2 rfl ha.2.2 ha.ready rfl (by simp)
        ((Batch.Build.not_effect m).2.2 ⟨h.2.ok, h.isBits ha ha.2.1.2.2, k0.trans_eq ha.2.1.2.2.symm⟩) trivial trivial)
  · intro t c n a p h hn ha ⟨⟨hp, hq⟩, hj⟩
    obtain ⟨m, u, e⟩ := h.1.mayJ J (x := .and a p) (K := 1) ⟨ha.1.1.1, hp.1.1⟩ le_rfl hn ⟨hj, ha.1.1⟩
    obtain ⟨t, ht, x, ok⟩ := Batch.Build.withPublic_effect (.And a p) (.inl m)
    exact spec_of_eq (call_eq (f := (Program.and · a p)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.1 _ _ m)) (gate h m u e m.steps x rfl hp.1.2.2.1 rfl (ht ▸ max_le ha.2.2 hp.2)
      (ht ▸ max_le ha.ready hq) rfl (by simp)
      (ok.2 ⟨h.2.ok, h.isBits ha hp.1.2.2.1, hp.1.2.1, k0.trans_eq hp.1.2.2.1.symm⟩) trivial trivial)
  · intro t c n a p h hn ha ⟨⟨hp, hq⟩, hj⟩
    obtain ⟨m, u, e⟩ := h.1.mayJ J (x := .flip a p) (K := 1) ⟨ha.1.1.1, hp.1.1⟩ le_rfl hn ⟨hj, ha.1.1⟩
    obtain ⟨t, ht, x, ok⟩ := Batch.Build.withPublic_effect (.Flip a p) (.inr m)
    exact spec_of_eq (call_eq (f := (Program.flip · a p)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.1 _ _ m)) (gate h m u e m.steps x rfl hp.1.2.2.1 rfl (ht ▸ max_le ha.2.2 hp.2)
      (ht ▸ max_le ha.ready hq) rfl (by simp)
      (ok.2 ⟨h.2.ok, h.isBits ha hp.1.2.2.1, hp.1.2.1, k0.trans_eq hp.1.2.2.1.symm⟩) trivial trivial)
  · exact fun tc h hn h0 hl he => spec_mono (keep_ok W hk k0 tc h hn h0 hl he) fun ⟨_, _⟩ u => ⟨u.1, u.2.1.any, u.2.2.1⟩
theorem steady {k : ℕ} (hk : k ≤ M) (k0 : 0 < k) : Graded gates (St g M) Ext (BitsAt · k)
    (fun t c u => (Pubs k c u ∧ (shown c.P u.val).ready.val ≤ t) ∧ False) (M + 8) Sl.cap := gradedJ W _ hk k0
variable [Dp]
include h
theorem count_ok {w r k} (hw : IsWire c.P w.val r k) : look (Program.count · w) c ⦃ a c' => a = k ∧ c' = c ⦄ := by
  simp only [look, (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw.1).2, bind_tc_ok]; exact .ret ⟨hw.2.2, rfl⟩
theorem ready_ok {w : Wire} (hw : w.val < c.P.nodes.val.length) : Gate.ready gates w c ⦃ a c' => a = (node c.P w.val).ready.val ∧ c' = c ⦄ := by
  have : gates.ready c w = ok _ := (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw).1
  unfold Gate.ready; rw [this, bind_tc_ok]; exact .ret ⟨rfl, rfl⟩
theorem ready_public_ok {u : Public} (hu : u.val < c.P.publics.val.length) :
    look (Program.ready_public · u) c ⦃ a c' => a = (shown c.P u.val).ready.val ∧ c' = c ⦄ := by
  simp only [look, ((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu, bind_tc_ok]; exact .ret ⟨rfl, rfl⟩
theorem turn_ok {s} (hn : n + 1 < 2 ^ 31) (hs : s < g.p.slots.val) :
    turn s c ⦃ _a c' => @St ⟨s, Sl.cap, Sl.big⟩ g M c' (n + 1) ∧ Ext c c' ⦄ := by
  have v := b_slots h.1
  have e0 : c.P.terms.slots = g.p.slots := h.2.terms.1
  have u : (word s).val = s := word_val (by rw [e0] at v; omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .turnTo (word s)) (K := 1) (by show (word s).val < c.P.terms.slots.val; rwa [u, e0]) le_rfl hn
  have f := h.2
  exact spec_of_eq (act_eq (((calls_holds W).2 c.program).1 _ m)) ⟨⟨h.1.same b m.steps (by omega),
    @Fine.mk ⟨s, Sl.cap, Sl.big⟩ _ _ ⟨f.row.1, f.row.2.1, hs⟩ f.ok f.terms f.sets f.clear f.ties f.load u (f.deep.next m trivial) f.plain f.packs f.early f.bundled⟩, e⟩
theorem output_ok {k w} (hn : n + 1 < 2 ^ 31) (hw : Bits k c w) :
    act (Program.output · w) c ⦃ _a c' => St g M c' (n + 1) ∧ Ext c c' ∧ Output c'.P w k ⦄ := by
  obtain ⟨m, b, e⟩ := h.1.may (x := .output w) (K := 1) hw.1.1.1 le_rfl hn
  have := ExtJ.bits e hw
  exact spec_of_eq (act_eq (((calls_holds W).2 c.program).2.1 _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.next m (h.2.ok)⟩, e, this.2.1, (Batch.Build.output_effect m).1, this.2.2⟩
theorem source_ok {f r k} (hn : n + (2 * k + 3) < 2 ^ 31) (hr : r = .Bit ∨ r = .Residue) (hf : Plain c f) (k0 : 0 < k)
    (ha : Admits c.program f) :
    source f r k c ⦃ w c' => St g M c' (n + (2 * k + 3)) ∧ Ext c c' ∧ Live c' w ∧ Source c'.P w r k f ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .source f r (word k)) (K := 2 * k + 3) (q := .inl (show PlainRing r from hr.imp_right .inl)) (by rcases hr with rfl | rfl <;> simp [Batch.Build.Call.Ok, Batch.Build.RingOk, PlainRing])
    (by have := room_bit k; rcases hr with rfl | rfl <;> simp only [Batch.Build.Call.cost, v] <;> [omega; (simp only [Batch.Build.room]; omega)]) hn
  have pl : PlainRing r := hr.imp_right .inl
  obtain ⟨op, a, d, ok⟩ := Batch.Build.source_effect m pl
  have := made_wired a
  simp only [v, knows_val h.1 hf] at this
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.1 _ _ _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.next m (ok.2 ⟨h.2.ok, ha, k0.trans_eq v.symm⟩) pl⟩, e,
    h.2.lives a (reads_live a d) rfl fun _ => Nat.zero_le _, e.grows.knowers f ▸ this, d⟩
theorem input_ok {j k} (hk : k ≤ M) (hn : n + (2 * M + 7) < 2 ^ 31) (hj : j < 32) (k0 : 0 < k) (hp : Prep g j) :
    input j k c ⦃ w c' => St g M c' (n + (2 * M + 7)) ∧ Ext c c' ∧ Bits k c' w ∧ Input c'.P w j k ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word j).val = j := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .input (word j) .Bit (word k) 1#usize) (K := 2 * M + 7) (q := .inl (show PlainRing .Bit from .inl rfl)) (.inl (.inl rfl))
    (by have := room_bit k; simp only [Batch.Build.Call.cost, v]; scalar_tac) hn
  obtain ⟨a, ⟨y, z, d⟩, ok⟩ := Batch.Build.input_effect m
  have x := made_wired a
  have o : (Batch.Build.one (word j)).val = 2 ^ j := by
    simp only [Batch.Build.one, u, Nat.mod_eq_of_lt hj]; exact set_val (Nat.pow_lt_pow_right (by norm_num) hj)
  simp only [v, o] at x
  refine spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ m)) ⟨⟨h.1.later (j := 1) b d (by show 1 ≤ _; omega) (by omega), h.2.next m (ok.2 ⟨h.2.ok, .inl rfl, by rwa [u], by rw [u]; exact h.2.prep hp, k0.trans_eq v.symm, by simp⟩) (.inl rfl)
    (Sl.big.trans' (by simp))⟩, e, ⟨h.2.lives a (made_live a) rfl fun _ => Dp.one, x.1, ?_⟩, x, by rw [a.node]⟩
  show _ ≤ latest _
  rw [latest_placed d, x.2.1]; exact le_max_right ..
theorem given_ok {r k t U} (hn : n + (k + t + 1) < 2 ^ 31) (hr : PlainRing r) (hU : U < 2 ^ 32) (k0 : 0 < k) (hb : U = 0 ∨ r = .Bit := by simp)
    (ht : r = .Bit → t = 0 := by simp) (tc : t ≤ 2 := by omega) :
    given r k t U c ⦃ w c' => St g M c' (n + (k + t + 1)) ∧ Ext c c' ∧ Live c' w ∧ Given c'.P w r k t U ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .given r (word k) (word t) (word32 U)) (K := k + t + 1) (q := .inl hr) (.inl hr) (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
    fun e => u.trans (ht e)
  obtain ⟨a, ok⟩ := Batch.Build.given_effect m hr
  have x := made_wired a
  simp only [v, u, set_val hU] at x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.1 _ _ _ _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.next m (ok.2 ⟨h.2.ok, hb.imp_left fun x => by rw [set_val hU, x], k0.trans_eq v.symm⟩) hr
    (u.trans_le (tc.trans Sl.big))⟩, e, h.2.lives a (made_live a) rfl fun z => (u.trans (ht z)).trans_le (Nat.zero_le _), x, by rw [a.node]⟩
theorem of_set_ok {U : U32} {k} (hn : n + (k + 1) < 2 ^ 31) (hU : U.val < 2 ^ c.P.terms.n.val) (k0 : 0 < k)
    (ha : Admits c.program (.One U)) :
    call (Program.of_set · U (word k) 0#usize) c ⦃ w c' => St g M c' (n + (k + 1)) ∧ Ext c c' ∧ Bits k c' w ∧
      Wired c'.P w .Bit k 0 (knowers c'.P (.One U)) ∧ (node c'.P w.val).op = .OfSet U ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .ofSet U (word k) 0#usize) (K := k + 1) trivial (by simp only [Batch.Build.Call.cost, v]; scalar_tac) hn
  obtain ⟨a, ok⟩ := Batch.Build.ofSet_effect m
  have x := made_wired a
  simp only [v, knows_val h.1 (f := .One U) hU] at x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.1 _ _ _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.next m (ok.2 ⟨h.2.ok, ha, k0.trans_eq v.symm⟩) trivial (Nat.zero_le _)⟩, e,
    ⟨h.2.lives a (made_live a) (slot_bit _) fun _ => Nat.zero_le _, x.1, by rw [a.node]; exact Nat.zero_le _⟩,
    e.grows.knowers _ ▸ x, by rw [a.node]⟩
theorem given_public_ok {k t} (hn : n + (k + t + 1) < 2 ^ 31) (tc : t ≤ Sl.cap) : call (Program.given_public · (word k) (word t)) c ⦃ u c' =>
    St g M c' (n + (k + t + 1)) ∧ Ext c c' ∧ IsShown c'.P u.val .Bit k ∧ (shown c'.P u.val).given = true ∧ (shown c'.P u.val).ready.val = t ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .givenPublic (word k) (word t)) (K := k + t + 1) trivial (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
  obtain ⟨a, -⟩ := Batch.Build.givenPublic_effect m
  have x := told_shown a
  simp only [v] at x
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.1 _ _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.next m (h.2.ok) trivial (u.trans_le tc)⟩, e, x, by rw [a.2.2], by rw [a.2.2]; exact u⟩
/-- If all parts stand at once and are known to j alone, so is the result. -/
theorem concat_ok {l : List (Wire × ℕ × ℕ)} {k} (hk : (l.map (·.2.2)).sum = k) (hn : n + (k + l.length + 1) < 2 ^ 31)
    (hl : ∀ x ∈ l, (∃ m, Bits m c x.1) ∧ x.2.1 < 2 ^ 32) (k0 : 0 < k) (hb : ∀ x ∈ l, x.2.1 + x.2.2 ≤ (node c.P x.1.val).count.val) : concat l c ⦃ w c' => St g M c' (n + (k + l.length + 1)) ∧ Ext c c' ∧ Bits k c' w ∧
      (∃ v, (node c'.P w.val).op = .Concat v ∧ v.val.map (·.1) = l.map (·.1)) ∧ ∀ j < 32, l ≠ [] →
        (∀ x ∈ l, (node c.P x.1.val).ready.val = 0 ∧ (node c.P x.1.val).known.val = 2 ^ j) → Wired c'.P w .Bit k 0 (2 ^ j) ⦄ := by
  have each : ∀ x ∈ l, (word x.2.2).val = x.2.2 := fun x hx =>
    word_val ((List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.2.2)) hx)).trans_lt (by omega))
  set l' := l.map fun x => (x.1, word x.2.1, word x.2.2) with hl'
  have v : (vec l').slice.val = l' := slice_val (by simp [hl']; omega)
  have sum : (l'.map (·.2.2.val)).sum = k := by
    rw [← hk, hl', List.map_map]; congr 1; exact List.map_congr_left each
  obtain ⟨m, b, e⟩ := h.1.may (x := .concat l') (K := k + l.length + 1) (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨⟨_, a⟩, z⟩ := hl y hy
      exact ⟨a.1.1.1, by show (word _).val < 2 ^ 32; rwa [word_val z]⟩) (by simp only [Batch.Build.Call.cost, sum]; simp [hl']) hn
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hl y hy).1.choose_spec.1.1
  obtain ⟨k', t, known, u, h1, h2, h3, h4, a, ok⟩ := Batch.Build.concat_effect m
  have x := made_wired a
  simp only [h1, sum] at x
  refine spec_of_eq (call_eq ((((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.1 (vec l').slice (v.symm ▸ m)).trans (by rw [v])))
    ⟨⟨h.1.same b m.steps (by omega), h.2.next m (ok.2 ⟨h.2.ok, by rw [h1, sum]; exact k0, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨⟨_, a⟩, z⟩ := hl y hy
      exact ⟨h.isBits a a.2.1.2.2, by simp only [word_val z, each y hy]; exact hb y hy⟩⟩)⟩, e, ⟨h.2.lives a (made_live a) (slot_bit _) fun _ => ?_, x.1, ?_⟩, ⟨u, by rw [a.node], by rw [h4, hl', List.map_map]; rfl⟩, fun j hj h0 hx => ?_⟩
  · refine h2 ▸ Batch.Build.most_le ?_
    intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    exact (hl y' hy').1.choose_spec.ready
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
theorem numbers_ok {j k} {l : List (Wire × ℕ)} {f : Factors} (hn : n + (16 * l.length + 1) < 2 ^ 31)
    (hl : ∀ x ∈ l, (Live c x.1 ∧ IsWire c.P x.1.val .Bit k) ∧ Owned j c x.1) (hf : Serve c k f) (hp : Prep g j) (hs : (l.map (·.2)).sum < 2 ^ 23) :
    numbers j l f c ⦃ _a c' => St ⟨g.p, g.r, g.k - 1, Function.update g.B j (g.B j + k)⟩ M c' (n + (16 * l.length + 1)) ∧ Ext c c' ⦄ := by
  set l' := l.map fun x => (x.1, word32 x.2) with hl'
  have v : (vec l').slice.val = l' := slice_val (by simp [hl']; omega)
  have j32 := (SeedEngine.Proof.mem_members.1 hp).1
  have u : (word j).val = j := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .numbers (word j) l' f) (K := 16 * l.length + 1)
    ⟨fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hl y hy).1.1.1.1, by
      cases f
      exacts [hf.2.1, by simpa [nats] using (List.getElem?_eq_some_iff.1 hf.2).1]⟩ (by simp [Batch.Build.Call.cost, hl']) hn
  obtain ⟨s0, s⟩ := h.sound
  have cnt : (Batch.Build.countOf c.program f).val = k ∧ c.P.ties.val ≠ [] := by
    cases f with
    | Direct i a =>
      obtain ⟨-, y, w, z, x⟩ := hf
      have : Batch.tied c.program.plan i.val = k := by simp [Batch.tied, show sides c.program.plan i.val = [w] from z, show _ = k from x.2.2]
      have := (s.wire x.1).2.1; have := s.small; have := x.2.2
      exact ⟨by simp only [Batch.Build.countOf, *]; exact word_val (by simp only [circuit.Builder.P] at *; omega), List.ne_nil_of_length_pos (by omega)⟩
    | Given i =>
      obtain ⟨a, x⟩ := List.getElem?_eq_some_iff.1 hf.2
      have a' : i.val < c.program.plan.factors.val.length := by simpa [nats] using a
      exact ⟨by simpa [Batch.Build.countOf, nats, a'] using x, hf.1⟩
  obtain ⟨⟨y, -, z⟩, t, -⟩ := Batch.Build.numbers_effect m
  have each : l'.map (·.2.val) = l.map (·.2) := by
    rw [hl', List.map_map]
    exact List.map_congr_left fun x hx => set_val ((List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.2)) hx)).trans_lt (hs.trans (by norm_num)))
  refine spec_of_eq (act_eq ((((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (vec l').slice _ (v.symm ▸ m)).trans (by rw [v]; rfl)))
    ⟨⟨h.1.same b m.steps (by omega), h.2.after m ((Batch.Build.need_refused ..).2 ⟨h.2.ok, ?_, by rwa [u], by rw [u]; exact h.2.prep hp, by rwa [each],
      fun x hx => ?_⟩) trivial m.slot trivial ?_ fun i => ?_⟩, e⟩
  · rintro i a rfl; exact hf.1
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, o⟩ := hl y hy
    exact ⟨a.2.2.1, UScalar.eq_of_val_eq (a.2.2.2.trans cnt.1.symm), by rw [u]; exact o.2⟩
  · have := h.2.ties.1
    simp only [Batch.Build.Call.next, z, t, List.length_append, List.length_singleton, circuit.Builder.P] at *
    exact ⟨by omega, fun x => (cnt.2 x).elim⟩
  · have := h.2.load i
    simp only [Batch.Build.Call.next, load, z, List.filter_append, List.map_append, List.sum_append, circuit.Builder.P] at *
    by_cases x : j = i
    · subst x; simp [u, cnt.1]; omega
    · simp [u, x, Function.update_of_ne (Ne.symm x)]; omega
theorem claim_ok {a b : Wire} {e k j} (hn : n + 2 * (k + 1) < 2 ^ 31) (ha : Bits k c a) (hb : Bits k c b) (he : ∀ x ∈ e, Bits k c x)
    (hj : j < 32) (oa : Owned j c a) (ob : Owned j c b) (oe : ∀ x ∈ e, Owned j c x) :
    act (Program.claim · (product a b e)) c ⦃ _a c' => St g M c' (n + 2 * (k + 1)) ∧ Ext c c' ⦄ := by
  obtain ⟨m, b', e'⟩ := h.1.may (x := .claim (product a b e)) (K := 2 * (k + 1)) ⟨by simp [product_wires], by
      rw [reads_eq rfl, product_wires]; intro w hw; simp at hw; rcases hw with rfl | rfl | ⟨x, hx, rfl⟩; exacts [ha.1.1.1, hb.1.1.1, (he x hx).1.1.1]⟩
    (by simp only [Batch.Build.Call.cost, Batch.Build.head, product_wires]; simp [product, vec_val (l := [(a, b)]) (by simp), ha.2.1.2.2, Batch.starWires]) hn
  have all : ∀ w ∈ formWires (product a b e), (IsWire c.P w .Bit k ∧ (node c.P w).slot.val = Sl.s) ∧ (node c.P w).known.val.testBit j := by
    rw [product_wires]; intro w hw; simp at hw; rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    exacts [⟨⟨ha.2.1, ha.slot⟩, oa.2⟩, ⟨⟨hb.2.1, hb.slot⟩, ob.2⟩, ⟨⟨(he x hx).2.1, (he x hx).slot⟩, (oe x hx).2⟩]
  obtain ⟨s1, s2⟩ := h.shaped (.inl rfl) (by simp [product_wires]) fun w hw => (all w hw).1
  exact spec_of_eq (act_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ m)) ⟨⟨h.1.same b' m.steps (by omega), h.2.next m ((Batch.Build.claim_effect m).2 ⟨h.2.ok, s1, s2.1.2.1, known_by hj fun w hw => (all w hw).2, starred (.inl rfl) s2.1.2.1 rfl⟩)⟩, e'⟩
theorem tie_ok {w k} (hn : n + 1 < 2 ^ 31) (hw : Live c w) (hr : IsWire c.P w.val .Residue k) : call (Program.tie · w) c ⦃ t c' =>
    St ⟨g.p, g.r, g.k + 1, g.B⟩ M c' (n + 1) ∧ Ext c c' ∧ (t.val < c'.P.ties.val.length ∧ sides c'.P t.val = [w.val]) ∧
      ∀ a : U32, a.val < q → Serve c' k (.Direct t a) ⦄ := by
  obtain ⟨m, b, e⟩ := h.1.may (x := .tie w) (K := 1) hw.1.1 le_rfl hn
  obtain ⟨u, x, y, -, z, -, -, ok⟩ := Batch.Build.tie_effect m
  refine spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.after m
    (ok.2 ⟨h.2.ok, hr.2.1, hw.2.2 hr.2.1⟩) trivial m.slot trivial ?_ fun i => ?_⟩, e, ⟨x ▸ Nat.lt_succ_self _, y⟩,
    fun a ha => ⟨ha, x ▸ Nat.lt_succ_self _, _, y, e.grows.isWire hr⟩⟩
  · have := h.2.ties.1
    simp only [Batch.Build.Call.next, z, circuit.Builder.P] at this ⊢
    exact ⟨by omega, fun v => absurd (congrArg List.length v) (by simp only [List.length_nil]; omega)⟩
  · have := h.2.load i
    simpa only [Batch.Build.Call.next, load, z] using this
theorem factors_ok {k} (hn : n + (k + 1) < 2 ^ 31) : call (Program.factors · (word k) 0#usize) c ⦃ f c' => St g M c' (n + (k + 1)) ∧ Ext c c' ∧
    ∃ s, f = .Given s ∧ (nats c'.P.factors.val)[s.val]? = some k ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .factors (word k) 0#usize) (K := k + 1) trivial (by simp only [Batch.Build.Call.cost, v]; scalar_tac) hn
  obtain ⟨s, x, y, z, -⟩ := Batch.Build.factors_effect m
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.next m (h.2.ok) trivial (Nat.zero_le _)⟩, e, s, x, by simp [circuit.Builder.P, z, y, nats, v]⟩
theorem open_ok {a : Wire} {k U} (hk : k ≤ M) (hn : n + (3 * M + 8) < 2 ^ 31) (ha : Bits k c a) (k0 : 0 < k)
    (hU : Seated g U g.p.f.val ∧ (Sl.s = 0 ∨ U = g.r.preparers.val)) (tc : Dp.t < Sl.cap) :
    «open» ⟨vec [], some a, none⟩ U c ⦃ u c' => St g M c' (n + (3 * M + 8)) ∧ Ext c c' ∧ Disclosed c'.P u .Bit k ⦄ := by
  have fw : formWires ⟨vec [], some a, none⟩ = [a.val] := by simp [formWires]
  have hd : Batch.Build.head c.program ⟨vec [], some a, none⟩ = node c.P a.val := by simp [Batch.Build.head, fw]
  obtain ⟨m, b, e⟩ := h.1.may (x := .open ⟨vec [], some a, none⟩ (word32 U) 0#usize) (K := 3 * M + 8) ⟨by simp [fw], by rw [reads_eq rfl]; simpa [fw] using ha.1.1.1⟩
    (by have := room_bit k; simp only [Batch.Build.Call.cost, no_star (f := ⟨vec [], some a, none⟩) rfl, hd, ha.2.1.2.1, ha.2.1.2.2, Batch.Build.vec_nil]; scalar_tac) hn
  obtain ⟨x, y, ok⟩ := Batch.Build.open_effect m
  have r := Batch.Build.sends_round (kind := .Open) (.inr m)
  have z := ready_le (c := c) (f := ⟨vec [], some a, none⟩) (t := latest c.P) (by simpa [fw] using ha.2.2)
  have zt := ready_le (c := c) (f := ⟨vec [], some a, none⟩) (t := Dp.t) (by simpa [fw] using ha.ready)
  have s := told_shown x
  have p := placed_step y
  simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.2.1.2.1, ha.2.1.2.2] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨⟨h.1.later (j := 1) b y (by show _ ≤ _; rw [r]; scalar_tac) (by omega), h.2.next m (ok.2 (h.sendable (kind := .Open) (.inl rfl) k0 (by simp [fw])
      (by simpa [fw] using ⟨ha.2.1, ha.slot⟩) (h.2.panel hU.1 (by simp)) (hU.2.imp_right fun x => by
        rw [x, h.2.sets.1]; exact (Batch.Build.set_eq rfl).symm))) trivial (by show max _ 0 < _; omega)⟩, e,
    _, ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]⟩, by rw [p.2]; rfl, by rw [p.2]⟩
theorem square_ok {a : Wire} {k U f} (hn : n + (4 * k + 8 + M) < 2 ^ 31) (hl : Proof.Live c a) (hs : (node c.P a.val).slot.val = Sl.s)
    (ha : Source c.P a .Residue k f) (k0 : 0 < k)
    (hU : U = c.wide.val) :
    «open» (product a a none) U c ⦃ u c' => St g M c' (n + (4 * k + 8 + M)) ∧ Ext c c' ∧ Disclosed c'.P u .Residue k ∧ (shown c'.P u.val).ready.val = 1 ⦄ := by
  have fw := product_wires a a none
  have hd : Batch.Build.head c.program (product a a none) = node c.P a.val := by simp [Batch.Build.head, fw]
  obtain ⟨m, b, e⟩ := h.1.may (x := .open (product a a none) (word32 U) 0#usize) (K := 4 * k + 8 + M) ⟨by simp [fw], by rw [reads_eq rfl]; simpa [fw] using hl.1⟩
    (by simp only [Batch.Build.Call.cost, no_star (f := product a a none) rfl, hd, ha.1.1.2.1, ha.1.1.2.2, Batch.Build.room]
        simp only [product, vec_val (l := [(a, a)]) (by simp)]; scalar_tac) hn
  obtain ⟨x, y, ok⟩ := Batch.Build.open_effect m
  have r := Batch.Build.sends_round (kind := .Open) (.inr m)
  have z := ready_le (c := c) (f := product a a none) (t := 0) (by simpa [fw] using ha.1.2.1)
  have r1 : (Batch.Build.sends c.program .Open (product a a none) (word32 U) 0#usize).round.val = 1 := by rw [r]; scalar_tac
  have s := told_shown x
  have p := placed_step y
  simp only [Batch.Build.sends, Batch.Build.bare, hd, ha.1.1.2.1, ha.1.1.2.2] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨⟨h.1.later (j := 1) b y (by show _ ≤ _; rw [r1]; omega) (by omega), h.2.next m (ok.2 (h.sendable (kind := .Open) (.inr ⟨rfl, rfl⟩) k0 (by simp [fw])
      (by simpa [fw] using ⟨ha.1.1, hs⟩) (by rw [hU, show word32 c.wide.val = c.wide from (Batch.Build.set_eq rfl).symm]; exact h.2.wide _)
      (.inr (by rw [hU, show word32 c.wide.val = c.wide from (Batch.Build.set_eq rfl).symm]; exact h.2.sets.2.1.trans h.2.sets.1.symm)))) trivial
      (by have := Sl.big; show max _ 0 < _; omega)⟩, e,
    ⟨_, ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]⟩, by rw [p.2]; rfl, by rw [p.2]⟩, by rw [x.2.2]; exact r1⟩
theorem paired_ok {k} (hn : n + (2 * k + 4) < 2 ^ 31) (k0 : 0 < k) : call (Program.paired · (word k)) c ⦃ x c' => St g M c' (n + (2 * k + 4)) ∧ Ext c c' ∧
    Source c'.P x.1 .Residue k .All ∧ Proof.Live c' x.2 ∧ (node c'.P x.2.val).slot.val = Sl.s ∧ Source c'.P x.2 .Residue k .All ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .paired (word k)) (K := 2 * k + 4) trivial (by simp only [Batch.Build.Call.cost, v]; omega) hn
  obtain ⟨op, op', a, a', d, d', ok⟩ := Batch.Build.paired_effect m
  have x := made_wired a; have y := made_wired a'
  simp only [v] at x y
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.1 _ m)) ⟨⟨h.1.same b m.steps (by omega), h.2.next m (ok.2 ⟨h.2.ok, k0.trans_eq v.symm⟩)⟩, e,
    ⟨x, d⟩, reads_live a' d', by rw [a'.node]; exact h.2.slot, y, d'⟩
theorem sum_ok {U : U32} {k t} (tc : t ≤ Sl.cap) (k0 : 0 < k) (t0 : 0 < t) (hU : U = g.r.signers) (ht : t ≤ latest c.P + 2) (hn : n + (k + t + 2 + 2 * M) < 2 ^ 31) : call (Program.sum · U (word k) (word t)) c ⦃ x c' =>
    St g M c' (n + (k + t + 2 + 2 * M)) ∧ Ext c c' ∧ Placed c'.P x.1 .Sum .Residue k U.val t ∧ Replies c'.P x.2 .Residue k x.1.val ∧
      (step c'.P x.1.val).public = some x.2 ∧ (step c'.P x.1.val).voids = none ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .sum U (word k) (word t)) (K := k + t + 2 + 2 * M) trivial (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
  obtain ⟨x, y, ok⟩ := Batch.Build.sum_effect m
  have s := told_shown x
  have p := placed_step y
  simp only [v] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨⟨h.1.later (j := 2) b y (u.trans_le ht) (by omega), h.2.next m (ok.2 ⟨h.2.ok, k0.trans_eq v.symm, t0.trans_eq u.symm, hU ▸ h.2.signers⟩) trivial (u.trans_le tc)⟩, e,
    ⟨p.1, by rw [p.2]; rfl, by rw [p.2]; rfl, by rw [p.2]; exact v, by rw [p.2]; rfl, by rw [p.2]; exact u⟩,
    ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]; rfl⟩, by rw [p.2], by rw [p.2]; rfl⟩
theorem cut_ok {U : U32} {k t y} (tc : t ≤ Sl.cap) (k0 : 0 < k) (t0 : 0 < t) (hU : U = g.r.signers)
    (hy : 0 < y.group.val ∧ y.group.val ∣ k ∧ 0 < y.kept.val ∧ y.kept.val ≤ y.bits.val ∧ y.bits.val ≤ 13 ∧ y.offset.val < 2 ^ 13) (ht : t ≤ latest c.P + 2) (hn : n + (32 * k + t + 3 + 2 * M) < 2 ^ 31) : call (Program.cut · U (word k) y (word t)) c ⦃ x c' =>
    St g M c' (n + (32 * k + t + 3 + 2 * M)) ∧ Ext c c' ∧ Placed c'.P x.1 (.Cut y) .Residue k U.val t ∧ Replies c'.P x.2.1 .Residue k x.1.val ∧
      (step c'.P x.1.val).public = some x.2.1 ∧ (step c'.P x.1.val).voids = some x.2.2 ∧
      Replies c'.P x.2.2 .Bit (k / max y.group.val 1 * (members U.val).card) x.1.val ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .cut U (word k) y (word t)) (K := 32 * k + t + 3 + 2 * M) trivial
    (by simp only [Batch.Build.Call.cost, v, u]; omega) hn
  obtain ⟨g', hg, x, x', z, ok⟩ := Batch.Build.cut_effect m
  have s := told_shown x
  have s' := told_shown x'
  have p := placed_step z
  simp only [v, hg, Batch.Build.card] at s s'
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ m)) ⟨⟨h.1.later (j := 2) b z (u.trans_le ht) (by omega), h.2.next m (ok.2 ⟨h.2.ok, by rwa [v], k0.trans_eq v.symm, t0.trans_eq u.symm, hU ▸ h.2.signers⟩) trivial (u.trans_le tc)⟩, e,
    ⟨p.1, by rw [p.2]; rfl, by rw [p.2]; rfl, by rw [p.2]; exact v, by rw [p.2]; rfl, by rw [p.2]; exact u⟩,
    ⟨s, by rw [x.2.2], p.1, by rw [x.2.2, p.2]; rfl⟩, by rw [p.2], by rw [p.2], s', by rw [x'.2.2], p.1, by rw [x'.2.2, p.2]; rfl⟩
theorem loose_ok {r k v U t} (tc : t ≤ Sl.cap) (s0 : Sl.s = 0) (ht : t ≤ latest c.P + 1) (hn : n + (12 * k + t + 5 + M) < 2 ^ 31) (hr : r = .K ∨ r = .F) (hU : U < 2 ^ 32)
    (k0 : 0 < k) (t0 : 0 < t) (hv : Prep g v) (hP : Seated g U (2 * g.p.f.val)) :
    call (Program.loose · r (word k) (word v) (word32 U) (word t)) c ⦃ x c' => St g M c' (n + (12 * k + t + 5 + M)) ∧ Ext c c' ∧ Loose c'.P x r k v U t ⦄ := by
  have v' : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, b, e⟩ := h.1.may (x := .loose r (word k) (word v) (word32 U) (word t)) (K := 12 * k + t + 5 + M) (q := .inl (show PlainRing r from .inr (.inr hr)))
    (by rcases hr with rfl | rfl <;> simp [Batch.Build.Call.Ok, Batch.Build.RingOk, PlainRing])
    (by rcases hr with rfl | rfl <;> simp only [Batch.Build.Call.cost, v', u, Batch.Build.room] <;> omega) hn
  obtain ⟨op, x, -, z, ok⟩ := Batch.Build.loose_effect m
  have s := (made_wired x).1
  have p := placed_step z
  simp only [v'] at s
  exact spec_of_eq (call_eq (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ m)) ⟨⟨h.1.later (j := 1) b z (u.trans_le ht) (by omega), h.2.next m (ok.2 ⟨h.2.ok, hr, h.2.target hv, by simpa [Panel, h.2.terms.2.2] using (h.2.seated hP).1, h.2.slot.trans s0, k0.trans_eq v'.symm, t0.trans_eq u.symm, (h.2.seated hP).2.2⟩) (.inr (.inr hr)) (u.trans_le tc)⟩, e,
    ⟨p.1, by rw [p.2]; rfl, by rw [p.2]; rfl, by rw [p.2]; exact v', by rw [p.2]; exact set_val hU, by rw [p.2]; exact u⟩, by rw [p.2], s⟩
theorem xor_own {a b : Wire} {k j} (hk : k ≤ M) (k0 : 0 < k) (hn : n + 1 < 2 ^ 31) (ha : Bits k c a ∧ Owned j c a) (hb : Bits k c b ∧ Owned j c b) :
    xor a b c ⦃ w c' => St g M c' (n + 1) ∧ Ext c c' ∧ Bits k c' w ∧ Owned j c' w ⦄ := by
  obtain ⟨m, -⟩ := h.1.may (x := .xor a b) (K := 1) ⟨ha.1.1.1.1, hb.1.1.1.1⟩ le_rfl hn ⟨ha.1.1.1, hb.1.1.1⟩
  obtain ⟨t, -, x, -⟩ := Batch.Build.xor_effect m
  obtain ⟨⟨w, d⟩, e, u⟩ := spec_imp_exists ((steady W hk k0).xor h hn ha.1 hb.1)
  have e' := (call_eq (f := (Program.xor · a b)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.1 _ _ m)).symm.trans e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e')
  refine spec_of_eq e ⟨u.1, u.2.1, u.2.2, x.has.1, ?_⟩
  rw [x.node, UScalar.val_and, Nat.testBit_and]; simp [Batch.Build.wire, show _ = true from ha.2.2, show _ = true from hb.2.2]
theorem not_own {a : Wire} {k j} (hk : k ≤ M) (k0 : 0 < k) (hn : n + 1 < 2 ^ 31) (ha : Bits k c a ∧ Owned j c a) :
    Gate.not gates a c ⦃ w c' => St g M c' (n + 1) ∧ Ext c c' ∧ Bits k c' w ∧ Owned j c' w ⦄ := by
  obtain ⟨m, -⟩ := h.1.may (x := .not a) (K := 1) ha.1.1.1.1 le_rfl hn ha.1.1.1
  obtain ⟨x, -⟩ := Batch.Build.not_effect m
  obtain ⟨⟨w, d⟩, e, u⟩ := spec_imp_exists ((steady W hk k0).not h hn ha.1)
  have e' := (call_eq (f := (Program.not · a)) (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.1 _ m)).symm.trans e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e')
  exact spec_of_eq e ⟨u.1, u.2.1, u.2.2, x.has.1, by rw [x.node]; exact ha.2.2⟩

end Refine.NunatakCores.Proof.Pass
