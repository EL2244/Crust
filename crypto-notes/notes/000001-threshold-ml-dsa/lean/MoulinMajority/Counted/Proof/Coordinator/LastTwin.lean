import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.GameBDef
import MoulinMajority.Counted.Proof.Programs.GameBill
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Proof.Packed.SizeForms
open Cost MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}

def Inv (d : Approvals.Hosts G) : Prop := (d.committees.map (·.1)).Nodup ∧
  ∀ g ∈ d.spent, g.2.joins = false → g.2.r.name = [] ∨ ∃ e ∈ d.disk, e.1 = g.1 ∧ e.2.name = g.2.r.name
def madeKey (g : Party G × Grant G) : Party G × Bytes × Bytes := (g.1, g.2.r.name, g.2.new)
def handKey (g : Party G × Grant G) : Party G × Bytes × Bool × Bytes × Bytes × Shared.Gauss.Key × Vec 6 Fq :=
  (g.1, g.2.r.name, g.2.joins, g.2.new, g.2.r.committee, g.2.r.rho, g.2.r.t)
variable (d : Approvals.Hosts G)
def Unmade (ρ : ℕ) : Prop := ∃ j ∈ G.members ρ \ G.corrupt, ∀ y ∈ d.committees.lookup ρ, (j, [], y) ∉ d.spent.map madeKey
def Unhanded (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (name : Bytes) : Prop := ∃ j ∈ (S ∪ G.members ρ) \ G.corrupt,
  ∀ y ∈ d.committees.lookup ρ, ∀ y' ∈ d.committees.lookup key.committee, (j, name, decide (j ∉ S), y, y', key.rho, key.t) ∉ d.spent.map handKey
def nameOf (h : Party G) : Bytes := (d.disk.lookup h).elim [] (·.name)
def Lacks : Task G → Prop
  | .keygen ρ => Unmade d ρ
  | .reshare S key ρ => ((S.sort (· ≤ ·)).find? (· ∉ G.corrupt)).elim (∀ name, Unhanded d S key ρ name) fun h =>
      Unhanded d S key ρ [] ∧ Unhanded d S key ρ (nameOf d h)
  | _ => False
def Ungranted' (s : State G) : Prop := ∃ a ∈ s.runs, Lacks d a.transcript.task
def lost' (level : ℕ) (o : LayerOutput G (End G)) (s : State G) : X Bool := do
  let named ← o.1.2.1.elim (pure false) fun y => ByteBlame.ends (BlameFails level) y s
  pure ((← outputWins o.2.1 o.2.2 s o.1.1) || (← broken' () s) || decide (SharesMisfiled o.2.2 s ∨ Ungranted' o.2.2 s) || named)

variable {d}
theorem lookup_iff {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ {a b}, l.lookup a = some b ↔ (a, b) ∈ l
  | [], _, _, _ => by simp
  | (x, y) :: l, h, a, b => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
    by_cases e : a = x
    · subst e
      have : (a, b) ∉ l := fun m => h.1 (List.mem_map.2 ⟨_, m, rfl⟩)
      simp [this, eq_comm]
    · rw [beq_false_of_ne e, lookup_iff h.2]; simp [e]
theorem unmade_iff (i : Inv d) (ρ : ℕ) : Unmade d ρ ↔
    ∃ j ∈ G.members ρ \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = [] ∧ (ρ, g.2.new) ∈ d.committees) := by
  refine exists_congr fun j => and_congr_right fun _ => ⟨fun h g m e => h _ ((lookup_iff i.1).2 e.2.2) ?_, fun h y e m => ?_⟩
  · exact List.mem_map.2 ⟨g, m, by simp [madeKey, e.1, e.2.1]⟩
  · obtain ⟨g, m, u⟩ := List.mem_map.1 m
    simp only [madeKey, Prod.mk.injEq] at u
    exact h g m ⟨u.1, u.2.1, u.2.2 ▸ (lookup_iff i.1).1 e⟩
theorem unhanded_iff (i : Inv d) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (name : Bytes) : Unhanded d S key ρ name ↔
    ∃ j ∈ (S ∪ G.members ρ) \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = name ∧ (g.2.joins ↔ j ∉ S) ∧
      (ρ, g.2.new) ∈ d.committees ∧ (key.committee, g.2.r.committee) ∈ d.committees ∧ g.2.r.rho = key.rho ∧ g.2.r.t = key.t) := by
  refine exists_congr fun j => and_congr_right fun _ => ⟨fun h g m e =>
    h _ ((lookup_iff i.1).2 e.2.2.2.1) _ ((lookup_iff i.1).2 e.2.2.2.2.1) ?_, fun h y e y' e' m => ?_⟩
  · refine List.mem_map.2 ⟨g, m, ?_⟩
    have : g.2.joins = decide (j ∉ S) := Bool.eq_iff_iff.2 (by rw [e.2.2.1, decide_eq_true_iff])
    simp only [handKey, e.1, e.2.1, this, e.2.2.2.2.2.1, e.2.2.2.2.2.2]
  · obtain ⟨g, m, u⟩ := List.mem_map.1 m
    simp only [handKey, Prod.mk.injEq] at u
    obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := u
    exact h g m ⟨u1, u2, by rw [u3, decide_eq_true_iff], u4 ▸ (lookup_iff i.1).1 e, u5 ▸ (lookup_iff i.1).1 e', u6, u7⟩
theorem two_names (i : Inv d) (n : (d.disk.map (·.1)).Nodup) {S : Finset (Party G)} {key ρ h} (m : h ∈ S) (c : h ∉ G.corrupt) :
    Unhanded d S key ρ [] ∧ Unhanded d S key ρ (nameOf d h) ↔ ∀ name, Unhanded d S key ρ name := by
  refine ⟨fun u name => ?_, fun u => ⟨u _, u _⟩⟩
  by_contra v
  have w := v
  rw [unhanded_iff i] at w
  have : ¬ ∀ g ∈ d.spent, _ := fun z => w ⟨h, mem_sdiff.2 ⟨mem_union_left _ m, c⟩, z⟩
  push Not at this
  obtain ⟨g, mg, e1, e2, e3, -⟩ := this
  rcases i.2 g mg (by simpa [m] using e3) with e | ⟨e, me, e4, e5⟩
  · exact v (by rw [← e2, e]; exact u.1)
  · have : d.disk.lookup h = some e.2 := (lookup_iff n).2 (by rw [← e1, ← e4]; exact me)
    exact v (by rw [← e2, ← e5]; simpa [nameOf, this] using u.2)
theorem ungranted_iff (i : Inv d) {s : State G} (n : ¬ SharesMisfiled d s) : Ungranted' d s ↔ RunUnapproved d s := by
  have n := not_not.1 n
  refine exists_congr fun a => and_congr_right fun _ => ?_
  cases a.transcript.task with
  | keygen ρ => exact unmade_iff i ρ
  | batch => rfl
  | reshare S key ρ =>
    refine Iff.trans ?_ (forall_congr' (unhanded_iff i S key ρ))
    simp only [Lacks]
    cases e : (S.sort (· ≤ ·)).find? (· ∉ G.corrupt) with
    | none => rfl
    | some h => exact two_names i (n.2.1 ▸ n.1) (by simpa using List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)
theorem shareAt_iff : ∀ {l : List (Party G × KeyInfo × Vals)}, (l.map (·.1)).Nodup → ∀ {j key v},
    shareAt l (j, key) = some v ↔ (j, key, v) ∈ l
  | [], _, _, _, _ => by simp [shareAt]
  | (x, y, z) :: l, h, j, key, v => by
    rw [List.map_cons, List.nodup_cons] at h
    have ih := shareAt_iff h.2 (j := j) (key := key) (v := v)
    rw [shareAt] at ih ⊢
    rw [List.find?_cons, List.mem_cons, ← ih]
    by_cases e : x = j ∧ y = key
    · obtain ⟨rfl, rfl⟩ := e
      have : (x, y, v) ∉ l := fun m => h.1 (List.mem_map.2 ⟨_, m, rfl⟩)
      rw [ih]; simp [this, eq_comm]
    · rw [decide_eq_false e]
      have : ¬ (j, key, v) = (x, y, z) := fun u => e (by simp_all)
      simp [this]
theorem lost_eq (level : ℕ) (o : LayerOutput G (End G)) (s : State G) (i : Inv o.2.2) : lost level o s = lost' level o s := by
  unfold lost lost'
  refine congrArg (Prog.bind _) (funext fun named => congrArg (Prog.bind _) (funext fun w => ?_))
  unfold inconsistent broken'
  refine (bind_bind _ _ _).trans (Eq.trans (congrArg (Prog.bind _) (funext fun l => ?_)) (bind_bind _ _ _).symm)
  refine congrArg Prog.ret ?_
  by_cases u : SharesMisfiled o.2.2 s
  · simp [u]
  · have e (A key x) : Newest s A key x ↔ s.Consistent A key x := by
      simp only [Newest, State.Consistent, shareAt_iff (not_not.1 u).1]
    simp only [e, ungranted_iff i u]
end MoulinMajority.Counted.Cheaters
