import Aggregate.Inner.Proof.GameBase.Tree
import Aggregate.Inner.Proof.Tables.Pinned
import Aggregate.Inner.Statement.Game
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame.TreeProof Aggregate.Iop.MessageClaim


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt step_checks
open Aggregate.Iop.Inner.Open hiding Pins
open Aggregate.Iop.InnerGame (column index sampled openingQ shapes)
open Aggregate.Iop.InnerGame.TreeProof hiding front_eq tailQ itemsQ midQ itemsQ_eq ids_sub parts_eq opening_eq rel_tail rel_mid rel_leaf

namespace Aggregate.Iop.Mod.InnerGame

open Aggregate.Iop.Fields (K E4)

noncomputable abbrev Head.M (h : Head) : Rm K := (h.on [] 0).M

def Pinned (Z : Statement) : Prop :=
  Z.Fits ∧ Z.M.lck = 2 ∧ (Z.M.n, Z.M.lr, Z.M.le, Z.M.lc, Z.M.lmc, Z.M.lm) ∈ shapes

theorem Head.Ok.tables {h : Head} (ok : h.Ok) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) :
    (h.on ρ R).Fits ∧ ((h.on ρ R).Counted → Means Mod.pinned (h.on ρ R).M (h.on ρ R).l h.pins.t ∧
      Solves Mod.pinned 6 (h.on ρ R).M (h.on ρ R).l h.pins.t h.pins.g₁) :=
  pinned_tables _ ok.1 _ _ _ _ ok.2.1 ok.2.2.1 ok.2.2.2

theorem class_shapes : ∀ c ∈ pinnedClasses,
    (c.2.n, c.2.lr, c.2.le, c.2.lc, c.2.lmc, c.2.lm) ∈ shapes := by decide +kernel

theorem Head.Ok.pinned {h : Head} (ok : h.Ok) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) :
    Pinned (h.on ρ R) := ⟨(ok.tables ρ R).1, rfl, class_shapes _ ok.1⟩

namespace TreeProof

variable {Row : Type} [Inhabited Row] {wd : Row → ℕ → K} {e4 : (Fin 4 → K) → E4} {κ : ENNReal}

attribute [local irreducible] positions

theorem front_eq {T : Type} (Z : Statement) (t₀ : Items K) (q : Items K → Prot T) :
    (Z.parts.frontB t₀).bind q = (frontB pinned β (pinsOf Z.pins 18) Z.l t₀).bind q := rfl

noncomputable def tailQ (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (Z : Statement) (p : ℕ → E4)
    (v : E4) (s₂ : Claim E4) (items : Items K) : Iop Row (List (Leaving E4)) :=
  .commit 3 Unit fun _ => .after (sampled Z.pins.g₁ 1) fun s₃ =>
  .after ((Z.parts.machine items).bind fun m => Z.parts.link1.bind fun l₁ =>
    (Z.parts.boolean m.link0 l₁ p v).map fun o => (m, o)) fun o =>
  openingQ wd e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ o.2.1
    (Parts.nine s₂ s₃ o.1) (o.2.2 :: List.ofFn o.1.wires)

noncomputable def itemsQ (wd : Row → ℕ → K) (l : InnerStmt) (n t : ℕ) (rows : Fin t → Row)
    (t₀ : Items K) (mu : Fin 9 → K) (qs : List (ℕ × ℕ)) (s : Inner.Rounds K) (fu : Read K 2 2) :
    Items K := fun π i =>
  if h : 5 * n + 278 ≤ i ∧ i - (5 * n + 278) < t then half wd n π (rows ⟨_, h.2⟩)
  else packB pinned β l n t t₀ mu qs s fu π i

noncomputable def midQ (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (Z : Statement) (p : ℕ → E4)
    (v : E4) (t₀ : Items K) : Iop Row (List (Leaving E4)) :=
  .commit 2 Unit fun _ => .after (sampled Z.pins.g₁ 0) fun s₂ =>
  .after (ground Z.pins.gReg
    ((Query Z.pins.t Z.pins.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret) fun d =>
  .read 0 Z.pins.t
    (fun q => index Z.pins.capLog ((queryList Z.pins.t Z.pins.capLog d.1).getD q 0)) fun rows =>
  .after ((roundsTree Z.pins.gRound 2 2 (Z.pins.n + 6) 0).bind fun s =>
    send (Read K 2 2) fun fu => ret (itemsQ wd Z.l Z.pins.n Z.pins.t rows t₀ d.2
      (queryList Z.pins.t Z.pins.capLog d.1) s fu)) (tailQ wd e4 Z p v s₂)

theorem innerQ_eq (Z : Statement) : innerQ wd e4 Z =
    .after (draw (Fin (Z.pins.n + 13) → E4) fun p₁ => send E4 fun v₁ =>
      Z.parts.frontA.map fun t₀ => (Inner.point p₁, v₁, t₀)) fun a => midQ wd e4 Z a.1 a.2.1 a.2.2 := rfl

omit [Inhabited Row] in
theorem itemsQ_eq {l l' : InnerStmt} {n t : ℕ} {rows : Fin t → Row} {qs : List (ℕ × ℕ)}
    (h : ∀ q π w, half wd n π (rows q) w = leafItem pinned β l n π (qs.getD q 0) w) (t₀ : Items K)
    (mu : Fin 9 → K) (s : Inner.Rounds K) (fu : Read K 2 2) :
    itemsQ wd l' n t rows t₀ mu qs s fu = packB pinned β l n t t₀ mu qs s fu := by
  funext π i
  unfold itemsQ packB
  by_cases hi : 5 * n + 278 ≤ i ∧ i - (5 * n + 278) < t
  · rw [dif_pos hi, if_pos ⟨hi.1, by omega⟩]
    exact funext (h _ π)
  · have hi' : ¬ (5 * n + 278 ≤ i ∧ i < 5 * n + 278 + t) := fun c => hi ⟨c.1, by omega⟩
    rw [dif_neg hi, if_neg hi', if_neg hi']
    unfold Inner.packB itemsA
    by_cases h1 : i < 5 * n + 277
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : i = 5 * n + 277
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
      · have h3 : ¬ i < 5 * n + 278 + t := by omega
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3]

variable {h : Head} {ρ : MsgList} {R : ℕ → ℕ → ℕ → ℕ → ℤ} {ws : ℕ → ℕ → Row}
  {out : List (Leaving E4) → Prop}

theorem ids_sub (hZ : (h.on ρ R).Fits) : h.M.ids₂ ∪ h.M.ids₃ ⊆ range 128 := by
  have := Base.union_sub hZ
  rw [(pin_facts hZ.1).2.1] at this
  exact this

theorem parts_eq : (h.on ρ 0).parts.machine = (h.on ρ R).parts.machine ∧
    (h.on ρ 0).parts.link1 = (h.on ρ R).parts.link1 ∧
    (h.on ρ 0).parts.boolean = (h.on ρ R).parts.boolean ∧
    (h.on ρ 0).parts.frontA = (h.on ρ R).parts.frontA := ⟨rfl, rfl, rfl, rfl⟩

theorem opening_eq : (h.on ρ R).parts.opening =
    opening β cm (h.pins.toOpen h.ids₁ (h.M.ids₂ ∪ h.M.ids₃)) := rfl

theorem rel_tail (hZ : (h.on ρ R).Fits) (p : ℕ → E4) (v : E4) (s₂ : Claim E4) (items : Items K) :
    InnerGame.TreeProof.Rel (Onto wd e4) κ out ((h.on ρ R).parts.tail3 (fun x => column wd h.ids₁ (ws 1 x))
      (fun x => column wd h.M.ids₂ (ws 2 x)) p v s₂ items)
      ((tailQ wd e4 (h.on ρ 0) p v s₂ items).tree ws) := by
  rw [Parts.tail3, tailQ]
  refine Rel.commit (fun b x => column wd h.M.ids₃ (b x)) (fun b₃ => ?_) fun ho f₃ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₃ => Rel.send fun v₃ => Rel.of_eq rfl (ret_bind _ _) ?_
    rw [Parts.tailM, Local.tree_after, InnerGame.TreeProof.bind_assoc, (parts_eq (R := R)).1,
      (parts_eq (R := R)).2.1, (parts_eq (R := R)).2.2.1]
    refine Rel.bind (fun m => ?_) _
    rw [InnerGame.TreeProof.bind_assoc]
    refine Rel.bind (fun l₁ => ?_) _
    rw [InnerGame.TreeProof.map_bind, Parts.tailB, opening_eq]
    refine Rel.bind (fun o => ?_) _
    have := rel_opening (wd := wd) (e4 := e4) (κ := κ) (good := out)
      (h.pins.toOpen h.ids₁ (h.M.ids₂ ∪ h.M.ids₃)) h.M.ids₂ h.M.ids₃ o.1
      (Parts.nine s₂ (sample h.pins.g₁ 1 (Inner.point p₃) v₃) m) (o.2 :: List.ofFn m.wires)
      (Function.update ws 3 b₃) fun lv hl => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        exact (pin_facts hZ.1).2.2 x hx
    rw [Function.update_self, Function.update_of_ne (by norm_num : 2 ≠ 3),
      Function.update_of_ne (by norm_num : 1 ≠ 3)] at this
    exact this
  · choose b hb using fun x => exists_columns ho (subset_union_right.trans (ids_sub hZ)) (f₃ x)
    refine ⟨b, ?_⟩
    have e : ∀ f₀ f₂, (h.on ρ R).parts.opening f₀
        (joinWords (h.on ρ R).parts.ids₂ f₂ fun x => column wd h.M.ids₃ (b x)) =
        (h.on ρ R).parts.opening f₀ (joinWords (h.on ρ R).parts.ids₂ f₂ f₃) := fun f₀ f₂ =>
      opening_congr _ f₀ fun x c hc => by
        unfold joinWords
        split
        · rfl
        · exact hb x c ((mem_union.1 hc).resolve_left ‹_›)
    unfold Parts.tailM Parts.tailB
    simp only [e]

theorem rel_mid (hZ : (h.on ρ R).Fits) (h0 : IsC0 wd (h.on ρ R) (ws 0)) (p : ℕ → E4) (v : E4)
    (t₀ : Items K) :
    InnerGame.TreeProof.Rel (Onto wd e4) κ out ((h.on ρ R).parts.tail2 (fun x => column wd h.ids₁ (ws 1 x)) p v t₀)
      ((midQ wd e4 (h.on ρ 0) p v t₀).tree ws) := by
  rw [Parts.tail2, midQ]
  refine Rel.commit (fun b x => column wd h.M.ids₂ (b x)) (fun b₂ => ?_) fun ho f₂ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₂ => Rel.send fun v₂ => Rel.of_eq (front_eq _ t₀ _) (ret_bind _ _) ?_
    rw [frontB, ground_bind, Local.tree_after, Local.ground_bind]
    refine Rel.ground fun d => ?_
    rw [Iop.tree, Local.tree_after, InnerGame.TreeProof.bind_assoc, InnerGame.TreeProof.bind_assoc]
    refine Rel.bind (fun s => Rel.send fun fu => Rel.of_eq (ret_bind _ _) (ret_bind _ _) ?_) _
    have hq := fun q : ℕ => h0 _ (query_mem (t := h.pins.t) (pin_facts hZ.1).1 d.1 q)
    rw [Function.update_of_ne (by norm_num : 0 ≠ 2),
      itemsQ_eq (l := (h.on ρ R).l)]
    swap
    · exact fun q => hq q
    have := fun items => rel_tail (wd := wd) (e4 := e4) (κ := κ) (out := out)
      (ws := Function.update ws 2 b₂) hZ p v (sample h.pins.g₁ 0 (Inner.point p₂) v₂) items
    rw [Function.update_self, Function.update_of_ne (by norm_num : 1 ≠ 2)] at this
    exact this _
  · choose b hb using fun x => exists_columns ho (subset_union_left.trans (ids_sub hZ)) (f₂ x)
    refine ⟨b, ?_⟩
    have e : joinWords (h.on ρ R).parts.ids₂ (fun x => column wd h.M.ids₂ (b x)) =
        joinWords (h.on ρ R).parts.ids₂ f₂ := by
      funext f₃ x c
      unfold joinWords
      split
      · exact hb x c ‹_›
      · rfl
    unfold Parts.tail3
    simp only [e]

theorem rel_leaf (hZ : (h.on ρ R).Fits) (h0 : IsC0 wd (h.on ρ R) (ws 0)) :
    InnerGame.TreeProof.Rel (Onto wd e4) κ out ((h.on ρ R).parts.tree fun x => column wd h.ids₁ (ws 1 x))
      ((innerQ wd e4 (h.on ρ 0)).tree ws) := by
  rw [Parts.tree_eq, innerQ_eq, Local.tree_after, (parts_eq (R := R)).2.2.2]
  refine Rel.chal fun p₁ => Rel.send fun v₁ => Rel.of_eq rfl (InnerGame.TreeProof.map_bind _ _ _) ?_
  exact Rel.bind (fun t₀ => rel_mid hZ h0 _ v₁ t₀) _

end TreeProof

theorem inner_tree : TreeStmt := fun _ _ _ _ _ ρ R _ _ _ ok h0 =>
  ⟨(TreeProof.rel_leaf (ok.tables ρ R).1 h0).1,
    fun h1 h2 => (TreeProof.rel_leaf (ok.tables ρ R).1 h0).2 ⟨h1, h2⟩⟩

end Aggregate.Iop.Mod.InnerGame
