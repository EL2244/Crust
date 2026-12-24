import Refine.SeedEngine.Witness.Plan
import Refine.SeedEngine.Witness.Keys
import Refine.SeedEngine.Proof.Long.Witness
import Refine.SeedEngine.Proof.Plan.Seals
import Refine.SeedEngine.Proof.Keys.Keyed
/-! # Outside calls that keep their laws, and states that a target reaches -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

/-- The calls on AES can keep their laws while to_line returns. -/
theorem aligned (aes : Cipher) : ∃ X : seed_engine.Ext, Aes X aes ∧ Aligns X := by
  obtain ⟨Y, h, -⟩ := aes_witness ⟨fun _ => .fail .panic, fun _ _ _ => .fail .panic, fun _ _ _ _ _ => .fail .panic, fun _ => .fail .panic,
    fun _ => .fail .panic, fun _ _ => .fail .panic, fun _ _ => .fail .panic⟩ aes
  exact ⟨{ Y with ext_to_line := fun _ => .ok 0#usize }, ⟨h.1, h.2, h.3⟩, fun _ => (WP.spec_ok _).2 trivial⟩

variable (aes : Cipher) {P : Plan}
/-- Keys on the terms of a plan admit some request with the parties of the plan. -/
theorem admits (h : Framed P) {k : keys.Keys} (e1 : k.terms = P.terms) (hj : k.me.val ∈ allTargets P) : ∃ q s, Admits q k s ∧ q.body.val = [] ∧
    P.parties.preparers = q.preparers ∧ P.parties.outsiders = q.outsiders ∧ printOf k = saltPrint s := by
  generalize me : k.me.val = j at hj
  have tg : ∀ a b c d, targets ⟨a, b, P.parties.preparers, P.parties.outsiders, c, d⟩ = members (preparers P ||| P.parties.outsiders.val) := by
    intro a b c d; ext i; simp only [targets, Finset.mem_union, mem_members, Nat.testBit_or, Bool.or_eq_true, preparers]; tauto
  have m : j ∈ members (preparers P ||| P.parties.outsiders.val) := mem_members.2 (mem_listed.1 hj)
  have c := members_le (preparers P ||| P.parties.outsiders.val)
  let q : name.Request := ⟨k.«name», k.«name», P.parties.preparers, P.parties.outsiders, .new U8,
    v (List.replicate (members (preparers P ||| P.parties.outsiders.val)).card k.«name»)⟩
  have s : q.salts.val = List.replicate (members (preparers P ||| P.parties.outsiders.val)).card k.«name» := by
    simp only [q, v, alloc.vec.Vec.from_val]; exact List.take_of_length_le (by simp; omega)
  have A : Admits q k ⟨k.«name», k.«name», k.«name», k.«seal».map fun s => ⟨s.print⟩⟩ := by
    refine ⟨⟨rfl, rfl, rfl, Finset.disjoint_left.2 fun i a b => ?_, fun i a => ?_, ?_, e1 ▸ h.parties.2.2.1, ?_⟩, ?_⟩
    · have := congrArg (·.testBit i) h.parties.2.1
      simp only [Nat.testBit_and, Nat.zero_testBit, preparers] at this
      rw [(mem_members.1 a).2, (mem_members.1 b).2] at this
      cases this
    · rw [tg] at a; exact e1 ▸ Finset.mem_range.1 (members_subset h.parties.1 a)
    · rw [tg, me]; exact m
    · rw [tg, s, List.length_replicate]
    · rw [s, List.getElem?_replicate, if_pos]
      rw [place, tg, me]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, m, lt_irrefl j⟩)
  exact ⟨q, _, A, rfl, rfl, rfl, by simp [printOf, saltPrint, Function.comp_def]⟩
variable (h : RunOk P) (o : FlowOk P)
include h o
/-- A target joins a batch on keys that the plan serves. -/
theorem joins {k : keys.Keys} (F : Either k) (e1 : k.terms = P.terms) (hj : k.me.val ∈ allTargets P) (g : GuardedAs P k) :
    ∃ x, Reached aes x ∧ x.On k ∧ x.plan = P ∧ x.stage = .Joined ∧ x.done = 0 ∧ x.kept.length = 32 ∧
      x.waiting = (List.range (rounds P + 1)).map (waitsAt P) ∧ x.link = none ∧ x.claims = [] ∧ x.mem.stars = [] := by
  obtain ⟨q, s, A, b, a1, a2, a3⟩ := admits h.plain.toFramed e1 hj
  refine ⟨_, .start k s q (.new U8) P _ _ F h o (by simp [b]) (if_pos ⟨A, e1.symm, a1, a2, a3, g⟩), ⟨rfl, rfl, e1, rfl⟩, rfl, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl⟩
  refine List.foldlRecOn (motive := fun b : Common.Bytes => b.length = 32) _ _ (by simp) fun b hb a _ => ?_
  simp [xorBytes, hb, joinMac, Refine.Mldsa.read]
/-- It passes the test of Join on the sum that it expects, and then holds its sources and masks. -/
theorem ready_on {k : keys.Keys} (F : Either k) (e1 : k.terms = P.terms) (hj : k.me.val ∈ allTargets P) (g : GuardedAs P k) :
    ∃ x, Reached aes x ∧ x.On k ∧ x.plan = P ∧ x.stage = .Ready ∧ x.done = 0 ∧ x.waiting = (List.range (rounds P + 1)).map (waitsAt P) ∧
      x.claims = [] ∧ (P.link = none → x.link = none ∧ ∃ m : Mem, m.stars = [] ∧ x.mem = drawn aes P k .Mask x.rid m) := by
  obtain ⟨x, R, on, rfl, s, d, l, wa, li, cl, st⟩ := joins aes h o F e1 hj g
  rw [on.1] at hj
  have big := @usize_big
  let b : Slice U8 := .from (x.kept.map fun c => .ofNatCore c.val c.isLt) (by simp [l]; omega)
  have e : bytes b.val = x.kept := by
    simp only [b, Slice.from_val, bytes, List.map_map]
    exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
  have N : x.plan.link.isSome → StartNeeds x.plan x.me (drawn aes x.plan k .Mask x.rid (drawn aes x.plan k .Source x.rid x.mem)) := by
    intro c d hd e w hw
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨a, -, -, t, -⟩ := (o.link n hn).2.2.2.2 d hd
    obtain ⟨a, G, i, g1, g2⟩ := a w hw
    have kn : Knows x.plan w x.me := e ▸ t _ (by simp [hw])
    replace g1 := g1.resolve_right fun g => by
      have := (h.plain.nodes _ a.1).2.2.2.2
      simp only [g] at this
      simp [Knows, this.2.2.2.1] at kn
    have := (o.drawn _ a.1 G i g1 _ (h.plain.target_lt hj)).1 kn
    simp only [drawn, drawnOn, g1, g2, on.1, this, reduceCtorEq, false_and, and_self, if_true, if_false, total]
    split <;> simp [Vec.There]
  have : ∃ a, x.take aes k (bytes b.val) = .ok a ∧ a.2.On k ∧ a.2.plan = x.plan ∧ a.2.stage = .Ready ∧ a.2.done = 0 ∧ a.2.waiting = x.waiting ∧
      a.2.claims = [] ∧ (x.plan.link = none → a.2.link = none ∧ ∃ m : Mem, m.stars = [] ∧ a.2.mem = drawn aes x.plan k .Mask a.2.rid m) := by
    rw [e, Party.take, if_pos ⟨on, s⟩, Party.joined, if_neg (not_not.2 l), if_neg (not_not.2 rfl)]
    dsimp only
    split
    · rename_i c
      rw [need, if_pos (N c)]
      exact ⟨_, rfl, on, rfl, rfl, d, rfl, cl, fun n => by simp [n] at c⟩
    · exact ⟨_, rfl, on, rfl, rfl, d, rfl, cl, fun _ => ⟨li, drawn aes x.plan k .Source x.rid x.mem, st, rfl⟩⟩
  obtain ⟨a, e, p⟩ := this
  exact ⟨_, .take x k b a R F e, wa ▸ p⟩
/-- So does each target of a plan with no guards. -/
theorem ready (n : P.seals = none) {j : ℕ} (hj : j ∈ allTargets P) : ∃ x, Reached aes x ∧ x.plan = P ∧ x.me = j ∧ x.stage = .Ready ∧ x.done = 0 := by
  have lt := h.plain.target_lt hj
  have := h.plain.n_le
  obtain ⟨k, F, e1, e2⟩ := Refine.SeedEngine.Witness.fits P.terms h.plain.terms (u ⟨j, by omega⟩) lt
  have me : k.me.val = j := by rw [e2]; rfl
  obtain ⟨x, R, on, a, b, c, -⟩ := ready_on aes h o F.either e1 (me ▸ hj) ((guardedAs_plain F.plain).2 n)
  exact ⟨x, R, a, on.1 ▸ me, b, c⟩
omit h o
/-- In each of the five plans each target does so, the outsiders too. -/
theorem reached : ∀ P ∈ plans, ∀ j ∈ allTargets P, ∃ x, Reached aes x ∧ x.plan = P ∧ x.me = j ∧ x.stage = .Ready :=
  fun P hP _ hj => (ready aes (rules_met P hP).1 (rules_met P hP).2.1 (fields_met P hP).unguarded hj).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem outsider : sums.terms.f.val = 2 ∧ 6 ∈ allTargets sums ∧ (preparers sums).testBit 6 = false := by decide +kernel

end Refine.SeedEngine.Batch.Witness
