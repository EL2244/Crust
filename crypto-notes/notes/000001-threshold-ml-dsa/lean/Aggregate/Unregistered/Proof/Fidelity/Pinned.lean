import Aggregate.Circuit.Proof.Fidelity.PinnedKind
import Aggregate.Unregistered.Proof.Fidelity.InnerEnd
import Aggregate.Unregistered.Proof.Fidelity.PinnedSystem
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Top.Any Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Any

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned.Any

open Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (unit dry unfill)
open Aggregate.Iop.Fidelity.Shown.Any (sorts System Doms Ok)
open Aggregate.Iop.Fidelity.PinsTie.Any
open Aggregate.Iop.Fidelity.Tie (Cert Terms read mats layOf addrOf recorded placement)
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.Inner.Any (pinnedClasses cols₁)
open Aggregate.Iop.InnerGame.Any (Head trees firstBoundary boundaryAt machineRounds)
open Aggregate.Iop.Fields (K E4)

section Free
variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (u : (ℕ → K) → ℕ → K)

theorem top_free (c : Pins.Any.Cls) (S S' : Stack) (a b d : List (Step K)) :
    innerSteps { X with U := u } φ (c.top S) a b d = innerSteps X φ (c.top S') a b d := rfl

theorem rows_free (M : Any.Rm K) :
    Rows.Any.machineSteps { X with U := u } φ M = Rows.Any.machineSteps X φ M := by
  simp only [Rows.Any.machineSteps, Rows.Any.r2Steps, Rows.Any.r6Steps, Link.Any.xlinkS, Link.Any.rootsS,
    Tree.denseWithS, Tree.tree4S, Tree.denseS, layers_free]
  rfl

theorem half_free (n : ℕ) : BoolHalf.Any.steps { X with U := u } φ n = BoolHalf.Any.steps X φ n := rfl

end Free

theorem steps_unit (x : Row) (S : Stack) (u : (ℕ → K) → ℕ → K) :
    innerSteps (unit u) embAlg (x.c.top S) (Rows.Any.machineSteps (unit u) embAlg (x.tabs.rm β 0))
      (BoolHalf.Any.steps (unit u) embAlg x.c.n) (Opening.steps (unit u) embAlg x.c.sched) = steps x := by
  unfold unit steps
  rw [top_free limbs embAlg u x.c S ⟨0, 0, 4⟩, rows_free, half_free, open_free]

theorem forced {nm : sorts.Dig} {y : All.Any.Circuit} {x : Row} {p} {L : Terms}
    (hx : x ∈ classes) (hc : x.c = y.c) (hs : Sizes y x)
    (hk : ∀ (Z : Digested) s, Z.M = x.tabs.rm β s →
      Top.Any.Stacked Z y.S.mu y.S.m y.cz (Stack.keyOf L)) : (made nm y x p L).Forced := by
  obtain ⟨c, k, pl, S⟩ := y
  obtain rfl : x.c = c := hc
  intro u σ ts own dg com cnt
  have F := pinned_forces (tied_unit u) hx S hs.2.2.2.2.2.2.1 σ (All.Any.Circuit.cz ⟨x.c, k, pl, S⟩) (Stack.keyOf L) hk
    (own.getD · []) (Any.tableSalt ops ts) dg com cnt
  refine F.mono fun o h1 ⟨_, a, b, c, d, e⟩ _ _ _ _ => ⟨_, a, map_vals b.1 b.2, map_vals c.1 c.2, d, ?_⟩
  rw [stepsOf, steps_unit, ← opened_eq] at e
  rw [← opened_eq]
  dsimp only [made, kind]
  generalize Top.Any.runOf (unit u) embAlg σ (x.c.top S) (opened σ) o.rest = t at e ⊢
  cases t
  exact e

theorem kind_follows {x : Row} (hx : x ∈ classes) (s clear ρ) (h16 : 16 < s)
    (hs : s ≤ 2 ^ x.pins.n) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) :
    FollowsQ (InnerGame.Any.innerQ wd Ran.e4 ((x.cls.head Top.clearAt s clear).on ρ 0 0)) (steps x) := by
  have mem : (x.pins, x.tabs) ∈ Any.pinnedClasses := has_all.1 ▸ List.mem_map_of_mem hx
  let l : Circuit.Unregistered.KOk.KInner := ⟨0, 0, List.replicate (s - 16) ([], []), 0⟩
  have el : l.s = s := by
    show 16 + (List.replicate (s - 16) _).length = s
    rw [List.length_replicate]; omega
  have fits : Digested.Fits { (x.cls.head Top.clearAt s clear).on ρ 0 0 with l := l } := by
    have := (Any.pinned_tables.2.2 _ mem cols₁ l
      (by constructor <;> (simp only [l, List.length_replicate]; omega)) Any.pinned_tables.2.1).1
    simp only [Any.pinnedInner, el] at this
    exact this
  exact inner_follows_pinned tied_limbs hx ⟨0, 0, 4⟩ rfl ((has_all.2 x hx).2 Top.clearAt s clear ρ 0 0) rfl ⟨l, fits⟩ Row wd

theorem kind_ok {x : Row} (hx : x ∈ classes) : (kind x).Ok doms := by
  have c := class_all x hx ⟨0, 0, 4⟩
  exact ⟨has_all.1 ▸ List.mem_map_of_mem hx, rfl, c.2.2.1.1, c.2.2.1.2, rfl, rfl, rfl, rfl, rfl,
    steps_sound x hx, steps_lead x hx, fun s clear ρ h16 hs => ⟨steps_rounds x hx s clear ρ,
      steps_sites x hx s clear ρ, fun Row _ wd => kind_follows hx s clear ρ h16 hs Row wd⟩⟩

theorem before_call {x : Row} (hx : x ∈ classes) {st} (h : (kind x).Admits st) :
    x.cls.before.map Fields.word <+: st.msg.2.1.reverse.headD [] := by
  have l : (x.cls.before.map Fields.word).length = 16 := by
    rw [List.length_map]
    rcases mem_classes hx with rfl | rfl | rfl <;> rfl
  rw [← first_call (kind x) (show 17 ≤ _ + 2928 + 4 by omega), ← l]
  obtain ⟨t, ht⟩ := h.2.1
  rw [← ht]
  exact ⟨[], (List.append_nil _).trans List.take_left.symm⟩

theorem free_mem {nm y x p L} (k : Fin (y.S.mu + y.S.m + 6))
    (hk : zOf y.S.mu y.S.m y.cz k = none) : k ∈ (made nm y x p L).pinned.S :=
  (@mem_filter _ _ (fun a => (zOf y.S.mu y.S.m y.cz a).decidableEqNone) _ _).2 ⟨mem_univ k, hk⟩

theorem doms_ok : doms.msgList < 2 ^ 24 ∧ doms.key < 2 ^ 24 ∧ doms.key ≠ doms.msgList ∧ ∀ x,
    (x = doms.leaf ∨ x = doms.node ∨ ∃ n, x = doms.regLeaf n ∨ x = doms.regNode n) →
    x < 2 ^ 24 ∧ x ≠ doms.msgList ∧ x ≠ doms.key :=
  ⟨by decide, by decide, by decide, fun x hx => apart_all.1 x (hx.imp id fun h => h.imp id Or.inr)⟩

theorem ok_of_tables (name : ℕ → sorts.Dig) (file : ℕ → List UInt8)
    (hT : ∀ b ∈ bytes, ∃ c ∈ Any.pinnedClasses, Stack.Any.test (Stack.Any.wants c.2) c.1.n b (file b) = true)
    (inj : Set.InjOn name {b | b ∈ bytes}) : Ok (systems name file) doms := by
  have get : ∀ z ∈ systems name file, ∃ b ∈ bytes, ∃ y x p L, Has name file b y x p L ∧
      z = made (name b) y x p L := fun z hz => by
    obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 hz
    obtain ⟨y, x, p, L, h⟩ := has_of_tables name hT hb
    exact ⟨b, hb, y, x, p, L, h, Option.some.inj (e.symm.trans h.system)⟩
  refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun z hz z' hz' st a a' => ?_, rfl, doms_ok⟩
  · obtain ⟨b, -, y, x, p, L, h, rfl⟩ := get z hz
    obtain ⟨hx, -, s₁, s₂, s₀, s₃, s₄, s₅, -, -, s₈, -⟩ := h.cls
    exact ⟨⟨s₁, s₂, s₀, s₃, s₄, h.key, fun k hk => free_mem k hk⟩, s₅, s₈.symm,
      kind_ok hx, forced hx h.cls.2.1 h.cls.2.2 h.stacked⟩
  · obtain ⟨b, hb, y, x, p, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', x', p', L', h', rfl⟩ := get z' hz'
    obtain rfl : b = b' := inj hb hb' e
    exact congrArg Shown.Any.System.pinned (Option.some.inj (h.system.symm.trans h'.system))
  · obtain ⟨b, hb, y, x, p, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', x', p', L', h', rfl⟩ := get z' hz'
    exact congrArg kind (apart_all.2 x h.cls.1 x' h'.cls.1 _ (before_call h.cls.1 a)
      (before_call h'.cls.1 a'))

theorem pinned_ok : OkStmt := fun ts name file _ hP inj => ⟨ok_of_tables name file (fun b hb => (hP b hb).2) inj,
  fun b hb => let ⟨_, _, _, _, h⟩ := has_of name hP hb
    ⟨_, h.system, List.mem_filterMap.2 ⟨b, hb, h.system⟩, h.recording ts⟩⟩

end Aggregate.Iop.Fidelity.Pinned.Any
