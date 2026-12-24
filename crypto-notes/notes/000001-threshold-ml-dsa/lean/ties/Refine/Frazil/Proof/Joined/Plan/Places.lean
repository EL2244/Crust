import Refine.Frazil.Proof.Joined.Plan.Calls
/-! # Kept and open places -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
variable {c : Program} {n : ℕ} {f : Form} {ring : Ring} {k K : ℕ}

/-- The form names live wires, and those of its sum have this ring and count. -/
structure Names (c : Program) (f : Form) (ring : Ring) (k : ℕ) : Prop where
  some : formWires f ≠ []
  has : ∀ w ∈ reads f, Has c w
  wires : ∀ w ∈ formWires f, IsWire c.plan w ring k
theorem Names.head (h : Names c f ring k) : (Build.head c f).ring = ring ∧ (Build.head c f).count.val = k :=
  (h.wires _ (bang_mem (List.length_pos_iff.2 h.some))).2
/-- What a place costs, with 512 for its round. -/
def price (c : Program) (f : Form) (ring : Ring) (k after : ℕ) : ℕ := (f.products.val.length + 2) * (k + 1) + Build.room ring k +
  ((starWires f).map fun w => (node c.plan w).count.val).sum + after * 513 + 520
/-- A place gives the wire. -/
def Kept (P : Plan) (w : Wire) : Prop := IsOp P w .Shown ∧ ∃ s ∈ P.steps.val, s.round = (node P w.val).ready
theorem Grows.kept {P P' w} (g : Grows P P') (h : Kept P w) : Kept P' w :=
  ⟨g.isOp h.1, let ⟨s, a, b⟩ := h.2; ⟨s, g.steps.subset a, by rw [(g.node _ h.1.1).2.1]; exact b⟩⟩
set_option maxRecDepth 8000 in
theorem sends_facts (h : St c n) (hf : Names c f ring k) (kind U) {after : ℕ} (hk : price c f ring k after ≤ K) (hn : n + K < 2 ^ 31) :
    let s := Build.sends c kind f U (word after)
    s.ring = ring ∧ s.count.val = k ∧ s.round.val = max (readyOf c f) after + 1 ∧ s.round.val * 512 ≤ n + K ∧ s.form = some f ∧ s.mask = none ∧
      (f.products.val.length + 2) * ((Build.head c f).count.val + 1) + Build.room (Build.head c f).ring (Build.head c f).count.val +
        ((starWires f).map fun w => (node c.plan w).count.val).sum + (word after).val + 5 ≤ K ∧ 8 ≤ K := by
  have := h.readyOf_le hf.has
  unfold price at hk
  have v : (word after).val = after := wval (by omega)
  have r : (Build.sends c kind f U (word after)).round.val = max (readyOf c f) after + 1 := by
    show (word _).val = _; rw [v, wval (by omega)]
  exact ⟨hf.head.1, hf.head.2, r, by rw [r]; omega, rfl, rfl, by rw [hf.head.1, hf.head.2, v]; omega, by omega⟩

theorem keep_eq (f U a) (c : Program) : Build.keep f U a c =
    let s := Build.sends c .Kept f U a
    let d := Build.drawn .Mask .All s.ring s.count false (Build.need c (Build.Sendable c .Kept f U a ∧ Build.slotOf c s.ring = s.slot))
    let u := Build.addShown s.ring s.count s.round false d.2
    let o := Build.newNode s.ring s.count s.round 0#u32 .Shown u.2
    (o.1, Build.addLine s.ring s.count f (some o.1) none (some s.slot) 0
      (Build.addStep { s with mask := some d.1, «public» := some u.1, out := some o.1 } o.2).2) := rfl
/-- The reply, the wire and the place after a mask. -/
theorem after_mask (h : St c n) (hn : n + 8 < 2 ^ 31) {d : Program} {y} (D : Adds c d [y] [] []) (s : Step) (g : Public → Wire → Step) :
    let u := Build.addShown s.ring s.count s.round false d
    let o := Build.newNode s.ring s.count s.round 0#u32 .Shown u.2
    u.1 = word c.plan.publics.val.length ∧ o.1 = word (c.plan.nodes.val.length + [y].length) ∧
    Adds c (Build.addLine s.ring s.count f (some o.1) none (some s.slot) 0 (Build.addStep (g u.1 o.1) o.2).2)
      ([y] ++ [⟨s.ring, s.count, s.round, 0#u32, false, Build.slotOf d s.ring, false, .Shown⟩]) [⟨s.ring, s.count, s.round, false⟩] [g u.1 o.1] := by
  have l := h.lengths
  have a1 := D.nodes; have a2 := D.publics; have a3 := D.steps
  simp only [List.append_nil] at a2 a3
  exact ⟨by rw [← a2]; rfl, by rw [← List.length_append, ← a1]; rfl,
    (snoc_val (v := d.plan.nodes) (by rw [a1]; simp; omega)).trans (by rw [a1, List.append_assoc]; rfl),
    (snoc_val (v := d.plan.publics) (by rw [a2]; omega)).trans (by rw [a2]), (snoc_val (v := d.plan.steps) (by rw [a3]; omega)).trans (by rw [a3]),
    D.regions, D.same⟩

variable (E : Engine) (W : Words64) (h : St c n) (hf : Names c f ring k)
include E W h hf
theorem opens_go (U after : ℕ) (hk : price c f ring k after ≤ K) (hn : n + K < 2 ^ 31) : Script.opens f U after c ⦃ u c' =>
    St c' (n + K) ∧ Go [] c c' ∧ Told c'.plan u ring k (max (readyOf c f) after + 1) ∧ (∀ w ∈ reads f, Read c'.plan w) ∧
      ∃ p < c'.plan.steps.val.length, (step c'.plan p).public = some u ∧ (step c'.plan p).round.val ≤ max (readyOf c f) after + 1 ∧
        (step c'.plan p).mask = none ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, ck, k8⟩ := sends_facts h hf .Open (Build.set U) hk hn
  have l := h.lengths
  have ok : (Call.open f (Build.set U) (word after)).Ok c := ⟨hf.some, hf.has⟩
  set s := Build.sends c .Open f (Build.set U) (word after)
  have A : Adds c (Build.open f (Build.set U) (word after) c).2 [] [⟨s.ring, s.count, s.round, false⟩]
      [{ s with «public» := some (word c.plan.publics.val.length) }] :=
    ⟨by simp; rfl, snoc_val (v := c.plan.publics) (by omega), snoc_val (v := c.plan.steps) (by omega), Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨a, g⟩ := h.next E ok ck hn A (by simp; omega) (by simpa using s4) (by simp [s6])
  obtain ⟨t, -, m⟩ := A.told h (by omega) rfl rfl (.inl s6)
  simp only [s1, s2, s3] at t
  have b : step (Build.open f (Build.set U) (word after) c).2.plan c.plan.steps.val.length =
      { s with «public» := some (word c.plan.publics.val.length) } := by simp [step, A.steps]
  exact of_eq ((made E W c).opens _ _ _ (h.may ok ck hn)) ⟨a, A.pure g (by simp), t, fun w hw => ⟨_, m, f, s5, hw⟩,
    c.plan.steps.val.length, (by simp [A.steps] : _ < (Build.open f (Build.set U) (word after) c).2.plan.steps.val.length),
    congrArg (·.public) b, (congrArg (·.round.val) b).trans_le s3.le, (congrArg (·.mask) b).trans s6⟩
theorem opens_ok (U after : ℕ) (hk : price c f ring k after ≤ K) (hn : n + K < 2 ^ 31) : Script.opens f U after c ⦃ u c' =>
    St c' (n + K) ∧ Goes c c' ∧ Told c'.plan u ring k (max (readyOf c f) after + 1) ∧ (∀ w ∈ reads f, Read c'.plan w) ∧
      ∃ p < c'.plan.steps.val.length, (step c'.plan p).public = some u ∧ (step c'.plan p).round.val ≤ max (readyOf c f) after + 1 ∧
        (step c'.plan p).mask = none ⦄ :=
  spec_mono (opens_go E W h hf U after hk hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩
theorem keep_go (U : ℕ) (hk : price c f ring k 0 ≤ K) (hn : n + K < 2 ^ 31) : Script.keep f U c ⦃ w c' =>
    St c' (n + K) ∧ Go [] c c' ∧ Live c' w ring k (readyOf c f + 1) ∧ Kept c'.plan w ∧ ∀ w ∈ reads f, Read c'.plan w ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, ck, k8⟩ := sends_facts h hf .Kept (Build.set U) hk hn
  have l := h.lengths
  have z : (0#usize) = word 0 := by apply UScalar.eq_of_val_eq; rw [wval (by omega)]; rfl
  have ok : (Call.keep f (Build.set U) (word 0)).Ok c := ⟨hf.some, hf.has⟩
  have q := keep_eq f (Build.set U) (word 0) c
  dsimp only at q
  have N := fun ns us ss A a b d => h.next E ok ck hn (ns := ns) (us := us) (ss := ss) A a b d
  have R := (made E W c).keep _ _ _ (h.may ok ck hn)
  simp only [Call.next] at N
  generalize Build.sends c .Kept f (Build.set U) (word 0) = s at *
  subst s1
  obtain ⟨e, r, i, sl, D, -⟩ := drawn_adds h (by omega) .Mask s.ring s.count false
    (Build.Sendable c .Kept f (Build.set U) (word 0) ∧ Build.slotOf c s.ring = s.slot)
  generalize Build.drawn .Mask .All s.ring s.count false _ = d at *
  obtain ⟨-, e2, A⟩ := after_mask (f := f) h (by omega) D s fun u o => { s with mask := some d.1, «public» := some u, out := some o }
  have m : d.1.val = c.plan.nodes.val.length := by rw [e, wval (by omega)]
  rw [q] at N R
  obtain ⟨a, g⟩ := N _ _ _ A (by simp; omega) (by simpa using s4) (by simp [m])
  have last := Adds.last h (by omega) A (by simp) (by simp [m]) e2
  obtain ⟨x, y⟩ := live_of last s2 s3
  have mem := A.steps ▸ List.mem_append_right c.plan.steps.val (List.mem_singleton_self _)
  rw [Nat.max_zero] at x
  unfold Script.keep
  rw [z]
  exact of_eq R ⟨a, A.pure g (by simp), x, ⟨y, _, mem, by rw [last.2]⟩, fun w hw => ⟨_, mem, f, s5, hw⟩⟩
theorem keep_ok (U : ℕ) (hk : price c f ring k 0 ≤ K) (hn : n + K < 2 ^ 31) : Script.keep f U c ⦃ w c' =>
    St c' (n + K) ∧ Goes c c' ∧ Live c' w ring k (readyOf c f + 1) ∧ Kept c'.plan w ∧ ∀ w ∈ reads f, Read c'.plan w ⦄ :=
  spec_mono (keep_go E W h hf U hk hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩
set_option maxRecDepth 8000 in
theorem keepUnder_go (U : ℕ) {w : Wire} (hw : Has c w.val) (hk : price c f ring k 0 ≤ K) (hn : n + K < 2 ^ 31) : Script.keepUnder f U w c ⦃ u c' =>
    St c' (n + K) ∧ Go [] c c' ∧ Told c'.plan u ring k (readyOf c f + 1) ∧ (shown c'.plan u.val).ready.val = readyOf c f + 1 ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, ck, k8⟩ := sends_facts h hf .Kept (Build.set U) hk hn
  have l := h.lengths
  have z : (0#usize) = word 0 := by apply UScalar.eq_of_val_eq; rw [wval (by omega)]; rfl
  have ok : (Call.keepUnder f (Build.set U) (word 0) w).Ok c := ⟨⟨hf.some, hf.has⟩, hw⟩
  have N := fun ns us ss A a b d => h.next E ok ck hn (ns := ns) (us := us) (ss := ss) A a b d
  have R := (made E W c).keepUnder _ _ _ _ (h.may ok ck hn)
  simp only [Call.next] at N
  unfold Build.keepUnder at N R
  generalize Build.sends c .Kept f (Build.set U) (word 0) = s at *
  subst s1
  extract_lets s' d u o p at N R
  have D : Adds c d.2 [⟨.Bit, (node c.plan w.val).count, (node c.plan w.val).ready, 0#u32, false, Build.slotOf c .Bit, false, .Low w⟩] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  have m : d.1.val = c.plan.nodes.val.length := wval (n := c.plan.nodes.val.length) (by omega)
  clear_value d
  obtain ⟨e1, -, A⟩ := after_mask (f := f) h (by omega) D s
    fun u o => { s with mask := some d.1, «public» := some u, out := some o, read := true }
  have r := h.ready_le hw.1
  obtain ⟨a, g⟩ := N _ _ _ A (by simp; omega) (by simp [s4]; omega) (by simp [m])
  obtain ⟨t, e, -⟩ := A.told h (by omega) e1 rfl (.inr rfl)
  simp only [s2, s3, Nat.max_zero] at t
  unfold Script.keepUnder
  rw [z, show Script.set U = Build.set U from rfl, R]
  exact of_eq (map_pure _ _) ⟨a, A.pure g (by simp), t, (congrArg (·.ready.val) e).trans (by simpa using s3)⟩
theorem keepUnder_ok (U : ℕ) {w : Wire} (hw : Has c w.val) (hk : price c f ring k 0 ≤ K) (hn : n + K < 2 ^ 31) : Script.keepUnder f U w c ⦃ u c' =>
    St c' (n + K) ∧ Goes c c' ∧ Told c'.plan u ring k (readyOf c f + 1) ∧ (shown c'.plan u.val).ready.val = readyOf c f + 1 ⦄ :=
  spec_mono (keepUnder_go E W h hf U hw hk hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩

end Refine.Frazil.Joined
