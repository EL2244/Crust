import Aggregate.Inner.Proof.GameBase.Shape
import Aggregate.Unregistered.Proof.Games.InnerRounds
import Aggregate.Unregistered.Proof.Games.InnerTree
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Any


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.InnerGame.Any

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner hiding Parts Rm leafItem packB
open Aggregate.Iop.Inner.Any (Parts Rm leafItem packB pinnedClasses cols₁ any6 any8 any10)
open Aggregate.Iop.FoldGame.Any (Pair caps foldGame Rooms)
open Aggregate.Iop.Fields (K E4)

variable {Row : Type} [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)

theorem outline_eq {T : Sorts} (b : Labels T) (Z : Digested) :
    (trees b Z).map (fun t => (t.round, t.capLog, t.steps)) = outline Z.pins (firstBoundary Z) := by
  simp only [trees, outline, List.map_append, List.map_map]
  rfl

def Counts (P : Inner.Pins) (fb : ℕ) : Prop :=
  let o := outline P fb
  let O := P.toOpen ∅ ∅
  let all := fb + ((P.levels.take P.levels.length).map fun lv => 2 + lv.fold).sum + 1 +
    (P.bounds.getLast?.map Boundary.tot).getD 0
  (P.n, all, entriesOf o 0 + 1, (o.map fun t => places t.2.1 t.2.2).sum) ∈
    [(6, 779, 145, 9523984), (8, 839, 145, 17650448), (10, 905, 161, 60117792)] ∧
  (∀ r ∈ o.map Prod.fst, r ≠ 0 → entriesOf o r ≤ 128) ∧
  fitsFrom (o.map Prod.fst) 4 fb O.levels O.c₀ (some O.c₁) = true ∧
  all = fb + leftFrom O.levels O.c₀ (some O.c₁) ∧ (o.map Prod.fst)[2]? = some (P.n + 4) ∧
  (o.map Prod.fst)[3]? = some (2 * P.n + 12) ∧ P.n ≤ 12 ∧ P.t ≤ 50 ∧ P.t < 2 ^ (P.capLog + 1) ∧
  P.g₁.logMsg + 6 + (P.g₁.kappa - 1) ≤ 29

instance (P : Inner.Pins) (fb : ℕ) : Decidable (Counts P fb) := by unfold Counts; infer_instance

theorem counts_pins : Counts any6 757 ∧ Counts any8 815 ∧ Counts any10 879 := by
  decide +kernel

def Shaped (Z : Digested) : Prop :=
  Z.pins ∈ [any6, any8, any10] ∧ Z.M.n = Z.pins.n ∧ Z.M.lck = 2 ∧ 3 ≤ Z.M.lm ∧ 3 ≤ Z.M.lmc ∧
    (Z.M.n, Z.M.lr, Z.M.le, Z.M.lc, Z.M.lmc, Z.M.lm) ∈ shapes

theorem Pinned.shaped {Z : Digested} (h : Pinned Z) : Shaped Z :=
  ⟨h.1.pin, h.1.sizes.2.1, h.1.lines.2.2.2.2, h.1.ok.sizes.2.2.2.1, h.1.ok.sizes.2.2.2.2.1, h.2⟩

theorem counts {Z : Digested} (h : Shaped Z) : Counts Z.pins (firstBoundary Z) := by
  obtain ⟨hp, hn, -, -, -, hs⟩ := h
  have key : ∀ (P : Inner.Pins) (fb : ℕ), Z.pins = P → firstBoundary Z = fb → Counts P fb →
      Counts Z.pins (firstBoundary Z) := fun _ _ e1 e2 h => by rw [e2, e1]; exact h
  simp only [shapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp hs
  rcases hp with hp | hp | hp <;> rw [hp] at hn <;>
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ <;>
    first
    | (rw [h0] at hn; exact absurd hn (by decide))
    | (first
        | refine key _ _ hp ?_ counts_pins.1
        | refine key _ _ hp ?_ counts_pins.2.1
        | refine key _ _ hp ?_ counts_pins.2.2
       unfold firstBoundary machineRounds Any.Rm.lv1 Any.Rm.cut Any.Rm.hb Any.Rm.l3
       rw [hp, h0, h1, h2, h3, h4, h5]
       decide +kernel)

theorem iruns_inner {Z : Digested} (h : Shaped Z) :
    IRuns ((outline Z.pins (firstBoundary Z)).map Prod.fst) (innerQ wd e4 Z) 2 0 (innerRounds Z) := by
  obtain ⟨-, -, c3, c4, c5, c6, c7, c8, c9, c10⟩ := counts h
  obtain ⟨-, hn, hck, hlm, hlmc, -⟩ := h
  have hs : ∀ o, Runs (sampled Z.pins.g₁ o) 1 := fun _ =>
    runs_many bitsE c10 fun _ => runs_send fun _ => runs_ret _
  have hq : Bits (Query Z.pins.t Z.pins.capLog → Fin (2 ^ 64)) (64 * Z.pins.t) := by
    have := (bits_fin 64).pi (ι := Query Z.pins.t Z.pins.capLog)
    rwa [card_query c9] at this
  have hm : ∀ t, Runs (Z.parts.machine t) (machineRounds Z.M) := fun t =>
    (runs_machine bitsE Z.M hlm hlmc hck
      (runs_xlink bitsE Z.pins.n Z.pins.g₁) t).cast
      (by simp only [machineRounds, botRounds, denseRounds_eq, hn])
  have hall : innerRounds Z = firstBoundary Z + leftFrom (Z.pins.toOpen ∅ ∅).levels
    (Z.pins.toOpen ∅ ∅).c₀ (some (Z.pins.toOpen ∅ ∅).c₁) := c4
  generalize (outline Z.pins (firstBoundary Z)).map Prod.fst = rs at c3 c5 c6
  have ho := fun c cs (out : List (Leaving E4)) => iruns_opening (rs := rs) wd e4
    (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ c (Any.Open.pad cs) out
    (2 * Z.pins.n + 12 + 1 + machineRounds Z.M + (Z.pins.n + 64)) c3
  have hfb : firstBoundary Z = 2 * Z.pins.n + 12 + 1 + machineRounds Z.M + (Z.pins.n + 64) +
    (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) + (1 + Z.pins.g₁.kappa) := rfl
  replace ho : ∀ c cs (out : List (Leaving E4)), IRuns rs (openingQ wd e4
      (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ c cs out) 4
      (2 * Z.pins.n + 12 + 1 + machineRounds Z.M + (Z.pins.n + 64))
      (leftFrom (Z.pins.toOpen ∅ ∅).levels (Z.pins.toOpen ∅ ∅).c₀ (some (Z.pins.toOpen ∅ ∅).c₁) +
        (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) +
        (1 + Z.pins.g₁.kappa)) := fun c cs out => by
    rw [openingQ_eq]
    exact ho c cs out
  rw [hall, hfb]
  generalize leftFrom (Z.pins.toOpen ∅ ∅).levels (Z.pins.toOpen ∅ ∅).c₀
    (some (Z.pins.toOpen ∅ ∅).c₁) = x at ho
  generalize machineRounds Z.M = y at ho hm
  generalize hz : x + (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) +
    (1 + Z.pins.g₁.kappa) = z at ho
  have hA : Runs Z.parts.frontA (Z.pins.n + 3) := runs_frontA bitsK Z.front c7
  have hB : ∀ l p v, Runs (Z.parts.boolean l p v) (Z.pins.n + 64) := fun _ _ _ =>
    runs_boolean bitsE Z.bool8 c7 _ _ _ _
  unfold innerQ
  refine iruns_next (runs_many bitsE (by omega) fun _ => runs_send fun _ => hA.map _)
    (Z.pins.n + 4) (z + (Z.pins.n + 65 + y) + (Z.pins.n + 8)) (by omega) (by omega) fun a => ?_
  refine iruns_commit c5 fun _ => iruns_next (hs 0) (Z.pins.n + 5)
    (z + (Z.pins.n + 65 + y) + (Z.pins.n + 7)) rfl rfl fun s₂ => ?_
  refine iruns_next (runs_ground (hq.prod (bitsK.fin 9)) (by omega) fun _ => runs_ret _)
    (Z.pins.n + 6) (z + (Z.pins.n + 65 + y) + (Z.pins.n + 6)) rfl rfl fun d =>
    ⟨by norm_num, fun rows => ?_⟩
  refine iruns_next ((runs_roundsTree bitsK _ _ _ _ _).then fun _ => runs_send fun _ => runs_ret _)
    (2 * Z.pins.n + 12) (z + (Z.pins.n + 65 + y)) (by omega) (by omega) fun items => ?_
  refine iruns_commit c6 fun _ => iruns_next (hs 1) (2 * Z.pins.n + 13)
    (z + (Z.pins.n + 64 + y)) rfl (by omega) fun s₃ => ?_
  exact iruns_next ((hm items).then fun m => (hB _ _ _).map _) _ z
    (by omega) (by omega) fun o => ho _ _ _

theorem inner_shape : InnerShapeStmt := by
  refine ⟨fun T Row _ wd e4 lb h ρ a b hP => ?_, by decide +kernel, by decide +kernel, by simp only [caps]; norm_num⟩
  have hr : IRuns ((outline h.blank.pins (firstBoundary h.blank)).map Prod.fst) (innerQ wd e4 (h.on ρ a b)) 2 0
      (innerRounds h.blank) := iruns_inner wd e4 (Z := h.on ρ a b) hP.shaped
  obtain ⟨c1, c2, -⟩ := counts hP.shaped
  have e := outline_eq lb h.blank
  have e' : (outline h.blank.pins (firstBoundary h.blank)).map Prod.fst = (trees lb h.blank).map Shape.round := by
    rw [← e, List.map_map]; rfl
  refine ⟨hr.ordered, (e' ▸ hr).timed, hr.rounds, fun U => hr.fair U, ?_, fun r hr0 => ?_⟩
  · rw [entries_eq, e]
    have : ((trees lb h.blank).map fun t => places t.capLog t.steps) =
        (outline h.blank.pins (firstBoundary h.blank)).map fun t => places t.2.1 t.2.2 := by
      rw [← e, List.map_map]; rfl
    rw [this]
    exact c1
  · rw [entries_eq, e]
    by_cases hm : r ∈ (outline h.blank.pins (firstBoundary h.blank)).map Prod.fst
    · exact c2 r hm hr0
    · rw [entriesOf_off _ hm]; omega

end Aggregate.Iop.InnerGame.Any
