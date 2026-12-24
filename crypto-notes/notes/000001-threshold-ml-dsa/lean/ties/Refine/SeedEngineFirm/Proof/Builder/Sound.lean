import Refine.SeedEngineFirm.Proof.Builder.Each
/-! # What built programs keep -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Tallied)
open Build (word vec snoc need card word_val vec_val snoc_val need_refused)
open Full (Firm Own Core Rest Unclosed Ruled Turning Marks Adds Even Wider fixedOf mem_get settle)
variable {c d : Program} {n m z : ℕ} {P Q : Plan}

/-- The holders, the senders and the locks. -/
structure Kind (P : Plan) : Prop where
  senders : P.terms.n.val = 3 * P.terms.f.val + 1 ∧ P.terms.slots.val = P.terms.f.val + 1 ∧ P.parties.outsiders.val = 0 ∧
    P.parties.wide = P.parties.preparers ∧ span P + 2 * P.terms.f.val = card P.parties.preparers ∧
    (P.parties.folds = true ↔ card P.parties.preparers ≤ 3 * P.terms.f.val)
  narrow : P.run = false → listed P.parties.narrow.val = (listed (preparers P)).take (P.terms.f.val + 1)
  locks : if P.run then locks P = [] else
    List.Forall₂ (fun p j => IsPlace P p (.Note (word j)) .Bit 512 ∧ (step P p).round.val = 1) (locks P) (listed (preparers P))
/-- The lines under all checks. -/
def allUnder (P : Plan) : List ℕ := (bareTallies P).flatMap fun k => k.tests.val.flatMap Slots.order
structure Tallies (c : Program) : Prop where
  batch : c.plan.run = false → bareTallies c.plan = []
  audit : IsAudit c.plan → (bareTallies c.plan).length ≤ 1
  far : (bareTallies c.plan).Pairwise fun a b => a.commit.val + 1 < b.commit.val ∨ b.commit.val + 1 < a.commit.val
  pre : c.plan.ties.val = [] → c.plan.numbers.val = [] → ∀ k ∈ bareTallies c.plan, Pre c.plan k
  once : (allUnder c.plan).Nodup
  covered : ∀ i : ℕ, c.growth.covered.val[i]! = true ↔ i ∈ allUnder c.plan
/-- The rules of programs that are not refused. -/
structure Unrefused (c : Program) : Prop where
  kind : Kind c.plan
  settled : ∀ G ∈ c.plan.regions.val.take c.growth.regions.val, G.family = .All ∧ G.also.val = 0
  taken : ∀ w < c.growth.nodes.val, (∀ U, (node c.plan w).op ≠ .OfSet U) ∧ ((node c.plan w).op = .Given → (node c.plan w).known.val = 0)
  bare : ∀ p, IsBare c.plan p → BareOk c.plan p
  summed : ∀ a ∈ summed c.plan, SumOk c.plan a
  appended : c.plan.run = false → ∀ F ∈ c.plan.firm, F.appended = (0#usize, 0#usize)
  tallies : Tallies c
structure Sound (c : Program) (n : ℕ) : Prop where
  firm : Firm c n
  small : n < 2 ^ 31
  ruled : Ruled c
  turning : Turning c
  even : Even none c
  modes : 0 < span c.plan ∧ (IsAudit c.plan → c.plan.run = true)
  shut : ∀ G ∈ c.plan.regions.val.take c.growth.regions.val, G.apart = true
  unwide : (∀ x ∈ c.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) → firmBits c.plan = 0
  rest : c.refused = false → Unrefused c

theorem fixed_parts (e : fixedOf Q = fixedOf P) : span Q = span P ∧ (IsAudit Q ↔ IsAudit P) ∧ locks Q = locks P := by
  unfold fixedOf at e
  cases x : Q.firm <;> cases y : P.firm <;> simp_all [span, IsAudit, locks]
theorem Kind.wider (k : Kind P) (W : Wider P Q) : Kind Q := by
  obtain ⟨e1, -, e2⟩ := fixed_parts W.firm
  refine ⟨by rw [W.terms, W.parties, e1]; exact k.senders, by rw [W.run, W.terms, W.parties, W.preparers]; exact k.narrow, ?_⟩
  have := k.locks
  rw [W.run, e2, W.preparers]
  split <;> rename_i o <;> simp only [o, if_true, Bool.false_eq_true, if_false] at this
  · exact this
  · exact this.imp fun p j x => by unfold IsPlace; rw [W.step x.1.1]; exact ⟨⟨x.1.1.trans_le W.steps.length_le, x.1.2⟩, x.2⟩
theorem unwide_wider (W : Wider P Q) (h : ∀ x ∈ Q.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) :
    ∀ x ∈ P.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k := fun x hx => by
  obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hx
  rw [Batch.Proof.node_eq hw, ← (W.fields hw).1]
  exact h _ (mem_get (hw.trans_le W.nodes))
theorem take_shut (h : Firm c n) (e : d.growth.regions = c.growth.regions)
    (p : c.plan.regions.val.take c.growth.regions.val <+: d.plan.regions.val) :
    d.plan.regions.val.take d.growth.regions.val = c.plan.regions.val.take c.growth.regions.val := by
  have e' := List.prefix_iff_eq_take.1 p
  rw [List.length_take, min_eq_left h.grown.2.2.2.1] at e'
  rw [e, ← e']
/-- Lines under a check keep their names. -/
theorem names_keep (h : Firm c n) (p : (bareLines c.plan).take c.growth.covered.val.length <+: bareLines d.plan) {i : ℕ}
    (hi : c.growth.covered.val[i]! = true) : (line d.plan i).«name» = (line c.plan i).«name» := by
  have lt : i < c.growth.covered.val.length := by
    by_contra o
    rw [getElem!_neg c.growth.covered.val i o] at hi; cases hi
  have l := h.grown.1
  have l2 := p.length_le
  simp only [bareLines, List.length_take, List.length_map] at l2
  have := congrArg Line.«name» (p.getElem (i := i) (by simp [bareLines]; omega))
  simp only [bareLines, List.getElem_take, List.getElem_map] at this
  rw [← Batch.Proof.line_eq (by omega), ← Batch.Proof.line_eq (by omega), this]
theorem Sound.turn (S : Sound c n) (f : Firm d m) (hm : m < 2 ^ 31) (T : Turn z c d) (E : Edits c d) : Sound d m := by
  obtain ⟨_, a⟩ := T.marks
  have W := a.wider
  obtain ⟨e1, e2, -⟩ := fixed_parts W.firm
  have tk := take_shut S.firm a.fixed.2.1 (T.shut _ (List.take_prefix ..) S.shut)
  refine ⟨f, hm, T.ruled S.ruled, S.turning.marks S.firm a, T.even S.even, by rw [e1, e2, W.run]; exact S.modes, tk ▸ S.shut,
    fun x => T.calm.firm.2.trans (S.unwide (unwide_wider W x)), fun ok => ?_⟩
  have u := S.rest (a.refused ok)
  have g := (S.ruled (a.refused ok)).1
  have t := u.tallies
  have eb := T.calm.firm.1
  have ea : allUnder d.plan = allUnder c.plan := by unfold allUnder; rw [eb]
  refine ⟨u.kind.wider W, tk ▸ u.settled, fun w hw => ?_, fun p hp => (E.bare.2 p hp).elim (fun y => (u.bare p y).wider W) fun y => y.2 ok,
    fun x hx => (E.summed x hx).elim (fun y => (u.summed x y).wider W T.calm.lists.1 g.nodes) fun y => y ok S.ruled, fun r F hF => ?_,
    by rw [eb, W.run]; exact t.batch, by rw [eb, e2]; exact t.audit, eb ▸ t.far, fun x y k hk => ?_, ea ▸ t.once,
    fun i => by rw [T.calm.growth.2, ea]; exact t.covered i⟩
  · rw [T.calm.growth.1] at hw
    have lt := hw.trans_le S.firm.grown.2.2.1
    rw [W.op lt, (W.fields lt).2.2.2.1]; exact u.taken w hw
  · obtain ⟨G, hG⟩ := firm_some S.firm
    rcases E.appended ok F hF G hG with y | y
    · exact y.trans (u.appended (W.run ▸ r) G hG)
    · cases r.symm.trans (W.run.trans y.2.2)
  · have x' := List.prefix_nil.1 (x ▸ T.calm.lists.1)
    have y' := List.prefix_nil.1 (y ▸ T.calm.lists.2)
    exact (t.pre x' y' k (eb ▸ hk)).mono W a.lines a.fresh ⟨alloc.vec.Vec.ext _ _ (x.trans x'.symm), alloc.vec.Vec.ext _ _ (y.trans y'.symm)⟩
      (fun _ i hi => names_keep S.firm T.lines ((t.covered i).2 (List.mem_flatMap.2 ⟨k, eb ▸ hk, hi⟩))) fun _ => T.calm.rounds.2
theorem turn_settle (h : Firm c n) : Turn z c (settle c) :=
  have := h.small
  have a := ((Adds.refl h.under).settle (by omega)).1
  ⟨⟨_, (Marks.refl h.under).settle (by omega)⟩, a.lines.2.2, a.regions.2, Full.Ruled.settle h, calm_settle h, fun v => v.settle,
    List.take_prefix ..⟩
theorem Sound.settle (S : Sound c n) : Sound (settle c) n := S.turn S.firm.settle S.small (turn_settle (z := 0) S.firm) (edits_of rfl)
theorem Sound.mono (S : Sound c n) (h : n ≤ m) (hm : m < 2 ^ 31) : Sound c m := { S with firm := S.firm.mono h (by omega), small := hm }
theorem Sound.named (S : Sound c n) (i π : Usize) (h : 4 * π.val ≤ n) : Sound (Full.named i π c) n :=
  have a := (S.turn (S.firm.need (c.plan.run ∧ π.val < 2 ^ 16)) S.small (turn_need (z := 0) S.firm _) (edits_of rfl)).settle
  { a with
    firm := S.firm.named i π h, ruled := S.ruled.named S.firm i π, turning := S.turning.named S.firm i π, even := a.even.same
    rest := fun ok => let u := a.rest ok; { u with tallies := { u.tallies with } } }

end Refine.SeedEngineFirm.Builder
