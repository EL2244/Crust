import Aggregate.Inner.Proof.Game.Tree
import Aggregate.Inner.Proof.GameBase.Ctl
import Aggregate.Inner.Proof.WalkGame.Top

set_option linter.unusedSectionVars false

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Oracle Aggregate.Iop.WalkGame
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt step_checks
open Aggregate.Iop.InnerGame hiding half IsC0 trees Pinned Head Reader reading counts outline_eq runs_r7 runs_machine_of runs_machine runs_link1
open Aggregate.Iop.Inner.Trees

namespace Aggregate.Iop.Mod.InnerGame

section Machine
variable {E : Type} [Field E] [Fintype E] {K : Type} [Field K] [Algebra (ZMod 2) K] [Algebra K E]

attribute [local irreducible] Rm.r6

section
variable (hE : Bits E 256) (c : ℕ) (M : Rm K)
include hE

theorem runs_r7 (a b d : E) : Runs (Mach.r7 c M a b d) M.n :=
  runs_check <| ((runs_mach (runs_poly hE _) _ _).then fun _ => runs_send fun _ =>
    runs_check (runs_ret _)).cast (by simp)

theorem runs_machine_of {xlink : (ℕ → E) → E → E → Prot (LinkOut E)} {x a b f d : ℕ}
    (hx : ∀ u v w, Runs (xlink u v w) x) (h2 : ∀ (u : ℕ → E) v, Runs (M.r2 u v) a)
    (h3 : ∀ (u : ℕ → E) v, Runs (M.r3 u v) b) (h4 : ∀ u v w, Runs (M.r45 (E := E) u v w) f)
    (h6 : ∀ (u v : ℕ → E) w, Runs (M.r6 u v w) d) (t : Items K) :
    Runs (Mach.machine c M xlink t) (1 + (M.lr + 1) + x + a + b + f + d + M.n) := by
  unfold Mach.machine
  refine Runs.cast (runs_ground (m := M.n + d + f + b + a + x + (M.lr + 1)) (hE.fin 14)
    (by norm_num) fun dr => runs_check ?_) (by omega)
  refine Runs.then (runs_r1 hE M _ _) fun _ => ?_
  refine Runs.then (hx _ _ _) fun _ => ?_
  refine Runs.then (h2 _ _) fun _ => ?_
  refine Runs.then (h3 _ _) fun _ => ?_
  refine Runs.then (h4 _ _ _) fun _ => ?_
  refine Runs.then (h6 _ _ _) fun _ => ?_
  exact Runs.cast (Runs.then (runs_r7 hE c M _ _ _) fun _ => runs_ret _) (Nat.zero_add _)

theorem runs_machine (h1 : 3 ≤ M.lm) (h2 : 3 ≤ M.lmc) (h3 : M.lck = 2)
    {xlink : (ℕ → E) → E → E → Prot (LinkOut E)} {x : ℕ} (hx : ∀ a b d, Runs (xlink a b d) x)
    (t : Items K) : Runs (Mach.machine c M xlink t)
    (1 + (M.lr + 1) + x + (layerRounds (M.lmc + 1) (layers 5) 0 + M.lc + 1) +
      (7 * (M.lc + 1) + 31 + (M.l3 + 2)) + (M.lv1 + 2) +
      (layerRounds M.lm (layers 7) (M.cut + 1) +
        (M.cut + 4 + 8 + 2 * (M.lm + (M.cut + 4) + 4) + 2) + 1) + M.n) := by
  have := runs_machine_of hE c M hx (runs_r2 hE M h2) (runs_r3 hE M) (runs_r45 hE M h3)
    (runs_r6 hE M h1) t
  with_reducible exact this

end

end Machine

open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] positions

theorem cases_of {Z : Inner.Statement} (hp : Z.pins ∈ [pins8, pins10, pins12]) (hn : Z.M.n = Z.pins.n)
    (hs : (Z.M.n, Z.M.lr, Z.M.le, Z.M.lc, Z.M.lmc, Z.M.lm) ∈ shapes) :
    (Z.pins = pins8 ∧ firstBoundary Z = 745) ∨
    (Z.pins = pins10 ∧ firstBoundary Z = 811) ∨ (Z.pins = pins12 ∧ firstBoundary Z = 886) := by
  simp only [shapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp hs
  rcases hp with hp | hp | hp <;> rw [hp] at hn <;>
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ <;>
    first
    | (rw [h0] at hn; exact absurd hn (by decide))
    | (first
        | refine Or.inl ⟨hp, ?_⟩
        | refine Or.inr (Or.inl ⟨hp, ?_⟩)
        | refine Or.inr (Or.inr ⟨hp, ?_⟩)
       unfold firstBoundary machineRounds Rm.lv1 Rm.cut Rm.hb Rm.l3
       rw [hp, h0, h1, h2, h3, h4, h5]
       decide +kernel)

variable {Z : Statement} {T : Sorts} {Row : Type} [Inhabited Row] (wd : Row → ℕ → K)
  (e4 : (Fin 4 → K) → E4)

theorem pins_cases (h : Pinned Z) : (Z.pins = pins8 ∧ firstBoundary Z.old = 745) ∨
    (Z.pins = pins10 ∧ firstBoundary Z.old = 811) ∨ (Z.pins = pins12 ∧ firstBoundary Z.old = 886) :=
  cases_of (Z := Z.old) h.1.1 h.1.2.2.2.1 h.2.2

theorem counts (h : Pinned Z) : Counts Z.pins (firstBoundary Z.old) := by
  rcases pins_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1]
  exacts [counts_pins.1, counts_pins.2.1, counts_pins.2.2]

theorem guards (h : Pinned Z) : Guards Z.pins (firstBoundary Z.old) := by
  rcases pins_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1] <;> decide +kernel

theorem outline_eq (b : Labels T) (Z : Statement) :
    (trees b Z).map (fun t => (t.round, t.capLog, t.steps)) = outline Z.pins (firstBoundary Z.old) :=
  Iop.InnerGame.outline_eq b Z.old

theorem iruns_inner (h : Pinned Z) :
    IRuns ((outline Z.pins (firstBoundary Z.old)).map Prod.fst) (innerQ wd e4 Z) 2 0 (innerRounds Z.old) := by
  obtain ⟨-, -, c3, c4, c5, c6, c7, c8, c9, c10⟩ := counts h
  obtain ⟨⟨-, hM, -, hn, -⟩, hck, -⟩ := h
  have hs : ∀ o, Runs (sampled Z.pins.g₁ o) 1 := fun _ =>
    runs_many bitsE c10 fun _ => runs_send fun _ => runs_ret _
  have hq : Bits (Query Z.pins.t Z.pins.capLog → Fin (2 ^ 64)) (64 * Z.pins.t) := by
    have := (bits_fin 64).pi (ι := Query Z.pins.t Z.pins.capLog)
    rwa [card_query c9] at this
  have hm : ∀ t, Runs (Z.parts.machine t) (machineRounds Z.M) := fun t =>
    (runs_machine bitsE 6 Z.M hM.sizes.2.2.2.1 hM.sizes.2.2.2.2.1 hck
      (runs_xlink bitsE Z.pins.n Z.pins.g₁) t).cast
      (by simp only [machineRounds, botRounds, denseRounds_eq, hn])
  have hall : innerRounds Z.old = firstBoundary Z.old + leftFrom (Z.pins.toOpen ∅ ∅).levels
    (Z.pins.toOpen ∅ ∅).c₀ (some (Z.pins.toOpen ∅ ∅).c₁) := c4
  generalize (outline Z.pins (firstBoundary Z.old)).map Prod.fst = rs at c3 c5 c6
  have ho := fun c cs (out : List (Leaving E4)) => iruns_opening (rs := rs) wd e4
    (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ c cs out
    (2 * Z.pins.n + 12 + 1 + machineRounds Z.M + 1 + (Z.pins.n + 56)) c3
  have hfb : firstBoundary Z.old = 2 * Z.pins.n + 12 + 1 + machineRounds Z.M + 1 + (Z.pins.n + 56) +
    (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) + (1 + Z.pins.g₁.kappa) := rfl
  replace ho : ∀ c cs (out : List (Leaving E4)), IRuns rs (openingQ wd e4
      (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ c cs out) 4
      (2 * Z.pins.n + 12 + 1 + machineRounds Z.M + 1 + (Z.pins.n + 56))
      (leftFrom (Z.pins.toOpen ∅ ∅).levels (Z.pins.toOpen ∅ ∅).c₀ (some (Z.pins.toOpen ∅ ∅).c₁) +
        (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) +
        (1 + Z.pins.g₁.kappa)) := ho
  rw [hall, hfb]
  generalize leftFrom (Z.pins.toOpen ∅ ∅).levels (Z.pins.toOpen ∅ ∅).c₀
    (some (Z.pins.toOpen ∅ ∅).c₁) = x at ho
  generalize machineRounds Z.M = y at ho hm
  generalize hz : x + (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) +
    (1 + Z.pins.g₁.kappa) = z at ho
  have hA : Runs Z.parts.frontA (Z.pins.n + 3) := runs_frontA bitsK (pinsOf Z.pins 18) c7
  have hB : ∀ l₀ l₁ p v, Runs (Z.parts.boolean l₀ l₁ p v) (Z.pins.n + 56) := fun _ _ _ _ =>
    runs_boolean bitsE Z.old.bool8 c7 _ _ _ _ _
  have hL : Runs Z.parts.link1 1 := runs_one bitsE fun _ => runs_ret _
  unfold innerQ
  refine iruns_next (runs_many bitsE (by omega) fun _ => runs_send fun _ => hA.map _)
    (Z.pins.n + 4) (z + (Z.pins.n + 58 + y) + (Z.pins.n + 8)) (by omega) (by omega) fun a => ?_
  refine iruns_commit c5 fun _ => iruns_next (hs 0) (Z.pins.n + 5)
    (z + (Z.pins.n + 58 + y) + (Z.pins.n + 7)) rfl rfl fun s₂ => ?_
  refine iruns_next (runs_ground (hq.prod (bitsK.fin 9)) (by omega) fun _ => runs_ret _)
    (Z.pins.n + 6) (z + (Z.pins.n + 58 + y) + (Z.pins.n + 6)) rfl rfl fun d =>
    ⟨by norm_num, fun rows => ?_⟩
  refine iruns_next ((runs_roundsTree bitsK _ _ _ _ _).then fun _ => runs_send fun _ => runs_ret _)
    (2 * Z.pins.n + 12) (z + (Z.pins.n + 58 + y)) (by omega) (by omega) fun items => ?_
  refine iruns_commit c6 fun _ => iruns_next (hs 1) (2 * Z.pins.n + 13)
    (z + (Z.pins.n + 57 + y)) rfl (by omega) fun s₃ => ?_
  exact iruns_next ((hm items).then fun m => hL.then fun l₁ => (hB _ _ _ _).map _) _ z
    (by omega) (by omega) fun o => ho _ _ _

theorem inner_shape : ShapeStmt := by
  intro T Row _ wd e4 b hd ρ R ok Z
  have h : Pinned Z := ok.pinned ρ R
  have hr := iruns_inner wd e4 h
  obtain ⟨c1, c2, -⟩ := counts h
  have e := outline_eq b Z
  have e' : (outline Z.pins (firstBoundary Z.old)).map Prod.fst =
      (trees b Z).map WalkGame.Shape.round := by
    rw [← e, List.map_map]; rfl
  refine ⟨hr.ordered, (e' ▸ hr).timed, hr.rounds, fun U => hr.fair U, ?_, fun r hr0 => ?_⟩
  · rw [entries_eq, e]
    have h1 : ((trees b Z).map fun t => places t.capLog t.steps) =
        (outline Z.pins (firstBoundary Z.old)).map fun t => places t.2.1 t.2.2 := by
      rw [← e, List.map_map]; rfl
    have h2 : (trees b Z).head?.map WalkGame.Shape.rowLen = some (218 + np Z.pins.n) := rfl
    have h3 : innerRounds Z.old = firstBoundary Z.old + ((Z.pins.levels.take Z.pins.levels.length).map
      fun lv => 2 + lv.fold).sum + 1 + (Z.pins.bounds.getLast?.map Boundary.tot).getD 0 := rfl
    rw [h1, h2, h3, show hd.pins.n = Z.pins.n from rfl]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at c1 ⊢
    rcases c1 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact .inl ⟨a, b, c, d, by rw [a]; rfl⟩
    · exact .inr (.inl ⟨a, b, c, d, by rw [a]; rfl⟩)
    · exact .inr (.inr ⟨a, b, c, d, by rw [a]; rfl⟩)
  · rw [entries_eq, e]
    by_cases hm : r ∈ (outline Z.pins (firstBoundary Z.old)).map Prod.fst
    · exact c2 r hm hr0
    · rw [entriesOf_off _ hm]; omega

theorem inner_within (b : Labels T) (h : Pinned Z) :
    Within ((trees b Z).map fun t => t.capLog + t.steps.sum) (innerQ wd e4 Z) := by
  obtain ⟨-, -, g3, g4, g5, g6, g7, g8, g9, g10⟩ := guards h
  have e : ((trees b Z).map fun t => t.capLog + t.steps.sum) =
      (outline Z.pins (firstBoundary Z.old)).map fun t => t.2.1 + t.2.2.sum := by
    rw [← outline_eq b Z, List.map_map]; rfl
  rw [e]
  generalize ((outline Z.pins (firstBoundary Z.old)).map fun t => t.2.1 + t.2.2.sum) = ds at *
  unfold innerQ
  refine within_after (fun a => ?_) _
  refine fun _ => within_after (fun s₂ => ?_) _
  refine within_after (fun d => ?_) _
  refine ⟨fun q => ?_, fun rows => within_after (fun items => ?_) _⟩
  · rw [g4]
    have := (mem_positions _).1 (mem_coe.2 (TreeProof.query_mem g3 d.1 q))
    exact index_lt g3 this.1 this.2
  · refine fun _ => within_after (fun s₃ => ?_) _
    refine within_after (fun o => ?_) _
    exact within_opening wd e4 _ _ _ _ _ _ ⟨g5, g7⟩ ⟨g6, g8, g9⟩ g10

theorem inner_located (b : Labels T) (h : Pinned Z) {j : ℕ} {t : WalkGame.Shape T}
    (ht : (trees b Z)[j]? = some t) : ∀ x < 2 ^ (t.capLog + t.steps.sum),
    ∃! p, locate (trees b Z) p = some (j, [], x) := by
  suffices H : ∀ x < 2 ^ (t.capLog + t.steps.sum), ∃ p, locate (trees b Z) p = some (j, [], x) from
    fun x hx => let ⟨p, hp⟩ := H x hx; ⟨p, hp, fun _ hp' => locate_inj hp' hp⟩
  obtain ⟨g1, g2, -⟩ := guards h
  have e : (outline Z.pins (firstBoundary Z.old)).map Prod.fst = (trees b Z).map WalkGame.Shape.round := by
    rw [← outline_eq b Z, List.map_map]; rfl
  rw [e] at g1
  refine located_of_apart ?_ ht
  obtain ⟨t₀, t₁, rest, hts, h0, h1, hf⟩ : ∃ t₀ t₁ rest, trees b Z = t₀ :: t₁ :: rest ∧
      t₀.round = t₁.round ∧ t₀.first + 2 ^ t₀.capLog ≤ t₁.first ∧ True :=
    ⟨_, _, _, rfl, rfl, by simp [proofTree], trivial⟩
  rw [hts] at g1 ⊢
  simp only [List.map_cons, List.tail_cons] at g1
  rw [CapsApart, List.pairwise_map, List.pairwise_cons]
  have g := List.pairwise_map.1 (show ((t₁ :: rest).map WalkGame.Shape.round).Pairwise (· ≠ ·) from g1)
  refine ⟨fun t' ht' => ?_, g.imp fun h => Or.inl h⟩
  rcases List.mem_cons.1 ht' with rfl | ht'
  · exact Or.inr h1
  · exact Or.inl (h0 ▸ (List.pairwise_cons.1 g).1 t' ht')

end Aggregate.Iop.Mod.InnerGame
