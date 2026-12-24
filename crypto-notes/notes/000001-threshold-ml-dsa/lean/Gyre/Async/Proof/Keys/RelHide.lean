import Gyre.Async.Proof.Fallback.RelMove
import Gyre.Async.Proof.Keygen.RelNews
import Gyre.Async.Statement.Game.Run
open Gyre.Async.Base Gyre.Async.Fallback Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Both Classical
variable {L : Type} [Field L] [Algebra Fq L] {μ : Move₃ Fq (V L) ℕ} {σ : State ℕ (V L)}

theorem positionOf_moved (x : Proc ℕ (V L)) : positionOf (μ.proc x) = positionOf (μ.toMove₂.proc x) := by
  funext s; simp only [positionOf, Moved.joinedAt]
theorem veilFact_moved (p : Base.Setup L) (x : Proc ℕ (V L)) : p.veilFact (μ.proc x) = p.veilFact (μ.toMove₂.proc x) := by
  funext y; cases y <;> simp only [Setup.veilFact, positionOf_moved]
def mute : Fact ℕ (V L) → Fact ℕ (V L) | .given q s _ => .given q s [] | .decoded s _ => .decoded s [] | y => y
theorem hidden_fact {p : Base.Setup L} (h : p.Names μ.toMove₂) (x : Proc ℕ (V L)) (y : Fact ℕ (V L)) :
    mute (bare (p.veilFact (μ.proc x) (μ.fact x y))) = mute (bare (p.veilFact x y)) := by
  rw [veilFact_moved]
  have := congrArg mute (seen_fact h x y)
  cases y <;> exact this
theorem hide_moved {p : Game.Setup L} (h : p.toSetup.Names μ.toMove₂) (ha : Addressed σ)
    (hg : ∀ y ∈ σ.net, ∀ s j v, y.x.2 = .give s j v → p.cor y.x.1 → μ.Γ s j = 0) : p.hide (μ.state σ) = p.hide σ := by
  simp only [Setup.hide, Setup.blank₂, blank, Move₃.state, List.map_map]
  congr 1
  · refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_def]
    congr 1
    simp only [Move₃.proc, List.map_map]
    exact List.map_congr_left fun y _ => hidden_fact h x y
  · refine List.map_congr_left fun y hy => ?_
    obtain ⟨pid, q', q, m⟩ := y
    cases m with
    | frame fr =>
      simp only [Function.comp, Move₃.msg, Move₂.msg]
      rw [veilPay_pay h fun hp => ?_]
      have := ((pair_both ..).1 hp).2 fr.dst (by simp)
      rw [ha _ hy fr rfl] at this
      simpa using this
    | give s j v =>
      simp only [Function.comp, Move₃.msg]
      by_cases hc : p.cor q = true
      · have e : ∀ a, μ.add s j a v = v := fun a => by
          unfold Move₃.add
          rw [hg _ hy s j v rfl hc]
          exact List.ext_getElem (by simp) fun _ _ _ => by simp
        simp only [hc, if_true, e]
      · simp only [hc, Bool.false_eq_true, if_false]
    | obj => rfl

theorem resolve₂_moved (p : Base.Setup L) (τ ς o) (a : Act ℕ (V L)) :
    p.resolve₂ τ ς o (μ.state σ) a = p.resolve₂ τ ς o (μ.toMove₂.state σ) a := by
  unfold Setup.resolve₂
  split
  · rw [Moved.running, Two.running_state]
    cases σ.running _ <;> simp only [Option.map_none, Option.map_some, positionOf_moved]
  · rw [Moved.running, Two.running_state]
    cases σ.running _ <;> simp only [Option.map_none, Option.map_some, positionOf_moved]
  · rw [Moved.running, Two.running_state]
    cases σ.running _ with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some, positionOf_moved]
      exact Moved.find _ (fun _ _ _ => rfl) fun _ _ => rfl
  · unfold Setup.unveil
    simp only [Move₃.state, Move₂.state, List.findSome?_map]
    congr 7
    funext x
    exact Moved.find _ (fun _ _ _ => rfl) fun _ _ => rfl
  · unfold resolve
    split <;> try rfl
    rw [Moved.running, Two.running_state]
    cases σ.running _ <;> simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, Moved.joinedAt]
theorem image_fixed (ν : Move₂ Fq (V L) ℕ) {pid : ℕ} {b : Local ℕ (V L)} (h : ∀ x, ν.act x b = b) :
    imageOf ν σ (.loc pid b) = .loc pid b := by
  simp only [imageOf, h]
  cases σ.running pid <;> rfl
theorem resolve_moved {p : Game.Setup L} {τ τ' : Place (V L) → V L} {ς} (h : keys τ' = keys τ)
    (hn : p.toSetup.Names μ.toMove₂) (a : Act ℕ (V L)) :
    p.resolve τ' (p.open ς) (μ.state σ) a = (p.resolve τ ς σ a).map (imageOf μ.toMove₂ σ) := by
  unfold Setup.resolve
  split
  · split_ifs <;> rfl
  · rfl
  · rw [Option.map_some, image_fixed _ fun _ => rfl]
  · rw [resolve₂_moved, resolve_state h hn]
theorem resolve₂_kings {p : Base.Setup L} {τ ς o} {a b : Act ℕ (V L)} (h : p.resolve₂ τ ς o σ a = some b) {pid s st}
    (e : b = .loc pid (.arith (.toKings s st))) : a = b := by
  unfold Setup.resolve₂ at h
  split at h
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    cases e
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    cases e
  · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · split at h <;> cases h
      cases e
    · cases h
  · cases h
    cases e
  · rcases (Base.resolve_some h).2 with rfl | ⟨_, _, _, _, _, -, rfl⟩
    · rfl
    · cases e
theorem resolve_same {p : Game.Setup L} {τ ς} {a b : Act ℕ (V L)} (h : p.resolve τ ς σ a = some b) :
    (∀ pid s, b = .loc pid (.join s) → a = b) ∧ ∀ pid s st,
      b = .loc pid (.arith (.showPts s st)) ∨ b = .loc pid (.arith (.toKings s st)) → a = b := by
  unfold Setup.resolve at h
  split at h
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · cases h
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · cases h
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · exact ⟨(Fallback.resolve_some h).2.1, fun pid s st e => e.elim ((Fallback.resolve_some h).2.2 pid s st) (resolve₂_kings h)⟩

def usedOf : Fact ℕ (V L) → Option (Sd L × Step × Pub ℕ (V L)) := fun | .used s st _ pub => some (s, st, pub) | _ => none
theorem used_def (σ : State ℕ (V L)) : used σ = σ.procs.flatMap (·.mem.filterMap usedOf) := rfl
theorem usedOf_fact (x y) : usedOf (μ.fact x y) = usedOf y := by cases y <;> rfl
theorem usedOf_none (y : Fact ℕ (V L)) (h : ∀ s st run pub, y ≠ .used s st run pub) : usedOf y = none := by
  cases y <;> first | rfl | exact (h _ _ _ _ rfl).elim
theorem used_mem {s st pub} : (s, st, pub) ∈ used σ ↔ ∃ run, σ.Had (.used s st run pub) := by
  rw [used_def, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
    cases y <;> cases e
    exact ⟨_, x, hx, hy⟩
  · rintro ⟨run, x, hx, hy⟩
    exact ⟨x, hx, List.mem_filterMap.2 ⟨_, hy, rfl⟩⟩
theorem used_moved : used (μ.state σ) = used σ := by rw [used_def, used_def, Moved.found_state usedOf usedOf_fact]
theorem capped_congr {p : Game.Setup L} {σ' : State ℕ (V L)} (h : used σ' = used σ) : p.Capped σ' ↔ p.Capped σ := by
  unfold Setup.Capped
  rw [h]
theorem dedup_le {β : Type} [DecidableEq β] {l l' : List β} (h : ∀ y ∈ l', y ∈ l) : l'.dedup.length ≤ l.dedup.length :=
  ((List.nodup_dedup l').subperm fun y hy => List.mem_dedup.2 (h y (List.mem_dedup.1 hy))).length_le
theorem capped_mono {p : Game.Setup L} {σ' : State ℕ (V L)} (hc : p.Capped σ)
    (h : ∀ s st run pub, (∃ r, st = .w r) ∨ st = .coms ∨ st = .rho → σ'.Had (.used s st run pub) → σ.Had (.used s st run pub)) :
    p.Capped σ' := by
  have k : ∀ s st pub, (∃ r, st = .w r) ∨ st = .coms ∨ st = .rho → (s, st, pub) ∈ used σ' → (s, st, pub) ∈ used σ :=
    fun s st pub hs hm => let ⟨run, e⟩ := used_mem.1 hm; used_mem.2 ⟨run, h s st run pub hs e⟩
  refine ⟨(dedup_le fun y hy => ?_).trans hc.1, (dedup_le fun y hy => ?_).trans hc.2.1, (dedup_le fun y hy => ?_).trans hc.2.2⟩
  · obtain ⟨⟨s, st, pub⟩, hz, e⟩ := List.mem_filterMap.1 hy
    refine List.mem_filterMap.2 ⟨_, k s st pub ?_ hz, e⟩
    cases st <;> first | exact .inl ⟨_, rfl⟩ | cases e
  · obtain ⟨⟨s, st, pub⟩, hz, e⟩ := List.mem_filterMap.1 hy
    refine List.mem_filterMap.2 ⟨_, k s st pub ?_ hz, e⟩
    cases st <;> first | exact .inr (.inr rfl) | cases e
  · obtain ⟨⟨s, st, pub⟩, hz, e⟩ := List.mem_flatMap.1 hy
    refine List.mem_flatMap.2 ⟨_, k s st pub ?_ hz, e⟩
    cases st <;> first | exact .inr (.inl rfl) | cases e
end Gyre.Async.Coupling
