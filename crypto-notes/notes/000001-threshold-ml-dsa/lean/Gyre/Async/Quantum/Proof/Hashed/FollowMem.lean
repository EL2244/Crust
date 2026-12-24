import Gyre.Async.Proof.Digests.NamedSend
import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Quantum.Proof.Hashed.FollowMove
import Gyre.Async.Quantum.Proof.Hashed.TurnBase
import Gyre.Async.Witness.Keys.SignVal
open Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async Gyre.Async.Rename Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (T : Sh K A P) (x : Proc P A)

theorem findSome_proc {β : Type} (φ φ' : Fact P A → Option β) (t : β → β) (h : ∀ y, φ' (T.fact x y) = (φ y).map t) :
    (T.proc x).mem.findSome? φ' = (x.mem.findSome? φ).map t := by
  simp only [Sh.proc, List.findSome?_map]
  induction x.mem with
  | nil => rfl
  | cons y l ih =>
    simp only [List.findSome?_cons, Function.comp_apply, h]
    cases φ y <;> simp [ih]
theorem findSome_same {β : Type} (φ : Fact P A → Option β) (h : ∀ y, φ (T.fact x y) = φ y) :
    (T.proc x).mem.findSome? φ = x.mem.findSome? φ := by
  simpa using findSome_proc T x φ φ id fun y => by simp [h]
theorem any_same (φ : Fact P A → Bool) (h : ∀ y, φ (T.fact x y) = φ y) : (T.proc x).mem.any φ = x.mem.any φ := by
  simp only [Sh.proc, List.any_map, Function.comp_def, h]
@[simp] theorem party_proc : (T.proc x).party = x.party := rfl
@[simp] theorem life_proc : (T.proc x).life = x.life := rfl
@[simp] theorem up_proc : (T.proc x).up = x.up := rfl
@[simp] theorem logs_proc : (T.proc x).logs = x.logs := rfl
@[simp] theorem lg_proc : (T.proc x).lg = x.lg := rfl
theorem pay_name (ex : Bool) (s : Sid P A) (src dst : ℕ) (y : Pay P A) : (T.pay ex s src dst y).name = y.name := by
  cases y <;> rfl
theorem frames_proc (s : Sid P A) (h : ℕ) :
    (T.proc x).frames s h = (x.frames s h).map (T.pay (T.m.c.honest s h) s h (Mv.position x.party s)) := by
  simp only [Proc.frames, Sh.proc, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun y _ => ?_
  cases y <;> try rfl
  simp only [Sh.fact, Function.comp_apply]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e; rfl
  · rfl
theorem frame_proc (s : Sid P A) (h : ℕ) (nm : Name) :
    (T.proc x).frame s h nm = (x.frame s h nm).map (T.pay (T.m.c.honest s h) s h (Mv.position x.party s)) := by
  simp only [Proc.frame, frames_proc, List.find?_map, Function.comp_def, pay_name]
theorem firstHd_proc : (T.proc x).firstHd = x.firstHd := by
  funext s b i
  exact findSome_same T x _ fun y => by cases y <;> rfl
theorem joinedAt_proc (s : Sid P A) :
    (T.proc x).joinedAt s = (x.joinedAt s).map fun y => (y.1, T.μ.share s y.1 y.2) := by
  refine findSome_proc T x _ _ _ fun y => ?_
  cases y <;> try rfl
  simp only [Sh.fact, Move₃.fact, Move₂.fact]
  split_ifs with e
  · subst e; rfl
  · rfl
theorem live_proc (c c' : Ctx K A P) (s : Sid P A) :
    c'.live (T.proc x) s = (c.live x s).map fun y => (y.1, T.μ.share s y.1 y.2) := by
  have e : c'.current (T.proc x) s = c.current x s := rfl
  unfold Ctx.live
  rw [e, joinedAt_proc]
  split_ifs <;> rfl
theorem heldDec_proc : (T.proc x).heldDec = x.heldDec := by
  funext s k
  exact findSome_same T x _ fun y => by cases y <;> rfl
theorem gateDeal_proc : Ctx.gateDeal .none (T.proc x) = Ctx.gateDeal .none x := by
  funext s b
  simp only [Ctx.gateDeal, Ctx.gateDec, heldDec_proc, Faults.none, Bool.false_eq_true, if_false]
theorem heldDeals_proc : Ctx.heldDeals .none (T.proc x) = Ctx.heldDeals .none x := by
  funext s k
  simp only [Ctx.heldDeals, gateDeal_proc]
theorem prevFor_proc (c c' : Ctx K A P) (h : c'.dealTag = c.dealTag) :
    c'.prevFor .none (T.proc x) = c.prevFor .none x := by
  funext s b
  have e : c'.shapes .none s = c.shapes .none s := by
    funext ds
    simp only [Ctx.shapes, Ctx.shape, h]
  simp only [Ctx.prevFor, heldDeals_proc, e]
theorem countedHere_proc : Ctx.countedHere .none (T.proc x) = Ctx.countedHere .none x := by
  funext s b i
  simp only [Ctx.countedHere, gateDeal_proc]
theorem dealtAt_proc (s : Sid P A) (b : ℕ) : (T.proc x).dealtAt s b =
    (x.dealtAt s b).map fun z => (T.m.keys s z.2.b (Mv.position x.party s) z.1, z.2) := by
  refine findSome_proc T x _ _ _ fun y => ?_
  cases y <;> try rfl
  simp only [Sh.fact]
  split_ifs with e
  · obtain ⟨rfl, -⟩ := e; rfl
  · rfl
theorem dealtHd_proc : (T.proc x).dealtHd = x.dealtHd := by
  funext s b
  simp only [Proc.dealtHd, dealtAt_proc, Option.map_map, Function.comp_def]
theorem has_plain (y : Fact P A) (h : ∀ z, T.fact x z = y ↔ z = y) : (T.proc x).has y = x.has y := by
  simp only [Proc.has, Sh.proc, List.mem_map, h, exists_eq_right]
theorem provedIn_proc : (T.proc x).provedIn = x.provedIn := by
  funext s st run
  exact any_same T x _ fun y => by cases y <;> rfl
theorem heldProof_proc (s : Sid P A) (st : Step) (run j : ℕ) :
    (T.proc x).heldProof s st run j = (x.heldProof s st run j).map (T.pf s st run j) := by
  refine findSome_proc T x _ _ _ fun y => ?_
  cases y <;> try rfl
  simp only [Sh.fact]
  split_ifs with e
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
  · rfl
theorem mem_proc {y} (h : y ∈ x.mem) : T.fact x y ∈ (T.proc x).mem := List.mem_map_of_mem h
theorem of_mem {y} (h : y ∈ (T.proc x).mem) : ∃ z ∈ x.mem, T.fact x z = y := List.mem_map.1 h
theorem has_fellBack (s : Sid P A) : (T.proc x).has (.fellBack s) = x.has (.fellBack s) :=
  has_plain T x _ fun z => by cases z <;> simp [Sh.fact, Move₃.fact, Move₂.fact]
variable (σ : State P A)
theorem running_state (pid : ℕ) : (T.state σ).running pid = (σ.running pid).map T.proc := by
  simp only [State.running, Sh.state, List.getElem?_map]
  cases σ.procs[pid]? with
  | none => rfl
  | some y => by_cases h : y.up = true <;> simp [Option.filter, h, Sh.proc]
@[simp] theorem sigs_state : (T.state σ).sigs = σ.sigs := rfl
theorem procs_state : (T.state σ).procs = σ.procs.map T.proc := rfl
theorem had_proved {s st run j y'} : (T.state σ).Had (.proved s st run j y') ↔
    ∃ y, σ.Had (.proved s st run j y) ∧ y' = T.pf s st run j y := by
  constructor
  · rintro ⟨_, hx, hz⟩
    obtain ⟨x, hx0, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, hz0, e⟩ := of_mem T x hz
    clear hz hx
    cases z <;> simp only [Sh.fact, Move₃.fact, Move₂.fact, reduceCtorEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Fact.proved.inj e
    exact ⟨_, ⟨x, hx0, hz0⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, hz⟩, rfl⟩
    exact ⟨_, List.mem_map_of_mem hx, mem_proc T x hz⟩
end Gyre.Async.Hashed.Follow.Mir
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Both Gyre.Async.Game Gyre.Async.Base
variable {L : Type} [Field L] [Algebra Fq L] (T : Sh Fq (V L) ℕ) (x : Proc ℕ (V L)) (σ : State ℕ (V L))
theorem positionOf_proc (s : Sd L) : positionOf (T.proc x) s = positionOf x s := by
  simp only [positionOf, joinedAt_proc, Option.map_map, Function.comp_def]
theorem used_state : used (T.state σ) = used σ := by
  simp only [used, Sh.state, List.flatMap_map]
  refine List.flatMap_congr fun x _ => ?_
  simp only [Sh.proc, List.filterMap_map]
  exact List.filterMap_congr fun y _ => by cases y <;> rfl
theorem sel_proc (s : Sd L) (l : ℕ) (n : Name) : (T.proc x).mem.findSome? (sel s l n) =
    (x.mem.findSome? (sel s l n)).map (T.pay true s (Mv.position x.party s) l) := by
  refine findSome_proc T x _ _ _ fun y => ?_
  cases y <;> try rfl
  simp only [Sh.fact, sel, pay_name]
  split_ifs with c
  · obtain ⟨rfl, rfl, -⟩ := c; rfl
  · rfl
end Gyre.Async.Hashed.Follow.Mir
