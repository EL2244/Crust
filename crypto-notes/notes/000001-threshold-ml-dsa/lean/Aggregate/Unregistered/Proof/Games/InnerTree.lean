import Aggregate.Inner.Proof.GameBase.Tree
import Aggregate.Unregistered.Proof.Inner.Top
import Aggregate.Unregistered.Statement.Games.Inner
open Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Any Aggregate.Iop.Inner.Open Aggregate.Iop.InnerGame.TreeProof

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.InnerGame.Any

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner hiding Parts Rm leafItem packB
open Aggregate.Iop.Inner.Any (Parts Rm leafItem packB pinnedClasses cols₁ any6 any8 any10)
open Aggregate.Iop.FoldGame.Any (Pair caps foldGame Rooms)
open Aggregate.Iop.Fields (K E4)

theorem openingQ_eq {Row S : Type} [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (P : Open.Pins)
    (ids₂ ids₃ : Finset ℕ) (c : PointClaim E4) (cs : Fin 7 → Claim E4) (out : S) :
    openingQ wd e4 P ids₂ ids₃ c cs out = InnerGame.openingQ wd e4 P ids₂ ids₃ c (Any.Open.pad cs) out := by
  have h1 : ∀ u : E4, ∑ t : Fin 9, u ^ (t : ℕ) * (Any.Open.pad cs t).val =
      ∑ t : Fin 7, u ^ (t : ℕ) * (cs t).val :=
    fun u => Any.Open.sum_pad cs (fun t x => u ^ t * x.val) fun _ => by simp
  have h2 : ∀ (u : E4) (pr pc pt : ℕ → E4), ∑ t : Fin 9, u ^ (t : ℕ) *
      eqPt P.g₁.logMsg (Any.Open.pad cs t).prow pr * Open.ext P.g₁.kappa (Any.Open.pad cs t).wcol pc *
      Open.ext 6 (Any.Open.pad cs t).wbit pt =
      ∑ t : Fin 7, u ^ (t : ℕ) * eqPt P.g₁.logMsg (cs t).prow pr * Open.ext P.g₁.kappa (cs t).wcol pc *
        Open.ext 6 (cs t).wbit pt := fun u pr pc pt =>
    Any.Open.sum_pad cs (fun t x => u ^ t * eqPt P.g₁.logMsg x.prow pr * Open.ext P.g₁.kappa x.wcol pc *
      Open.ext 6 x.wbit pt) fun _ => by simp [Open.ext]
  unfold openingQ InnerGame.openingQ
  simp only [h1, h2]

namespace TreePf

open Aggregate.Iop.InnerGame.TreeProof (Rel Onto bind_assoc ret_bind map_bind ground_bind exists_columns rel_opening opening_congr query_mem)

variable {Row : Type} [Inhabited Row] {wd : Row → ℕ → K} {e4 : (Fin 4 → K) → E4} {κ : ENNReal}

attribute [local irreducible] positions

theorem pin_facts {P : Inner.Pins} (h : P ∈ [any6, any8, any10]) :
    P.capLog ≤ 13 ∧ P.g₁.kappa = 7 ∧ ∀ lv ∈ P.levels, lv.fold ≤ 5 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [any6, any8, any10]

theorem front_eq {T : Type} (Z : Digested) (t₀ : Items K) (q : Items K → Prot T) :
    (Z.parts.frontB t₀).bind q = (Any.frontB β Z.front Z.l t₀).bind q := rfl

noncomputable def tailQ (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (Z : Digested) (p : ℕ → E4)
    (v : E4) (s₂ : Claim E4) (items : Items K) : Iop Row (List (Leaving E4)) :=
  .commit 3 Unit fun _ => .after (sampled Z.pins.g₁ 1) fun s₃ =>
  .after ((Z.parts.machine items).bind fun m =>
    (Z.parts.boolean (Z.parts.links m) p v).map fun o => (m, o)) fun o =>
  openingQ wd e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ o.2.1
    (Parts.seven s₂ s₃ o.1) (o.2.2.1 :: o.2.2.2 :: List.ofFn o.1.wires)

noncomputable def itemsQ (wd : Row → ℕ → K) (l : KInner) (n t : ℕ) (rows : Fin t → Row)
    (t₀ : Items K) (mu : Fin 9 → K) (qs : List (ℕ × ℕ)) (s : Inner.Rounds K) (fu : Read K 2 2) :
    Items K := fun π i =>
  if h : 5 * n + 271 ≤ i ∧ i - (5 * n + 271) < t then half wd n π (rows ⟨_, h.2⟩)
  else Any.packB β l n t t₀ mu qs s fu π i

noncomputable def midQ (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (Z : Digested) (p : ℕ → E4)
    (v : E4) (t₀ : Items K) : Iop Row (List (Leaving E4)) :=
  .commit 2 Unit fun _ => .after (sampled Z.pins.g₁ 0) fun s₂ =>
  .after (ground Z.pins.gReg
    ((Query Z.pins.t Z.pins.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret) fun d =>
  .read 0 Z.pins.t
    (fun q => index Z.pins.capLog ((queryList Z.pins.t Z.pins.capLog d.1).getD q 0)) fun rows =>
  .after ((roundsTree Z.pins.gRound 2 2 (Z.pins.n + 6) 0).bind fun s =>
    send (Read K 2 2) fun fu => ret (itemsQ wd Z.l Z.pins.n Z.pins.t rows t₀ d.2
      (queryList Z.pins.t Z.pins.capLog d.1) s fu)) (tailQ wd e4 Z p v s₂)

theorem innerQ_eq (Z : Digested) : innerQ wd e4 Z =
    .after (draw (Fin (Z.pins.n + 17) → E4) fun p₁ => send E4 fun v₁ =>
      Z.parts.frontA.map fun t₀ => (point p₁, v₁, t₀)) fun a => midQ wd e4 Z a.1 a.2.1 a.2.2 := rfl

omit [Inhabited Row] in
theorem itemsQ_eq {l l' : KInner} {n t : ℕ} {rows : Fin t → Row} {qs : List (ℕ × ℕ)}
    (h : ∀ q π w, half wd n π (rows q) w = Any.leafItem β l n π (qs.getD q 0) w) (t₀ : Items K)
    (mu : Fin 9 → K) (s : Inner.Rounds K) (fu : Read K 2 2) :
    itemsQ wd l' n t rows t₀ mu qs s fu = Any.packB β l n t t₀ mu qs s fu := by
  funext π i
  unfold itemsQ Any.packB Any.itemsA
  by_cases hi : 5 * n + 271 ≤ i ∧ i - (5 * n + 271) < t
  · rw [dif_pos hi, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact funext (h _ π)
  · rw [dif_neg hi]
    by_cases h1 : i < 5 * n + 270
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : i = 5 * n + 270
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
      · have h3 : ¬ i < 5 * n + 271 + t := by omega
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3]

variable {h : Head} {ρ : List FoldGame.Any.Pair} {pa pb : ℕ → ℕ → ℤ} {ws : ℕ → ℕ → Row}
  {out : List (Leaving E4) → Prop}

theorem ids_sub (hZ : (h.on ρ pa pb).Fits) : h.M.ids₂ ∪ h.M.ids₃ ⊆ range 128 := by
  have := Any.Top.union_sub hZ
  rw [(pin_facts hZ.pin).2.1] at this
  exact this

theorem parts_eq : (h.on ρ 0 0).parts.machine = (h.on ρ pa pb).parts.machine ∧
    (h.on ρ 0 0).parts.links = (h.on ρ pa pb).parts.links ∧
    (h.on ρ 0 0).parts.boolean = (h.on ρ pa pb).parts.boolean ∧
    (h.on ρ 0 0).parts.frontA = (h.on ρ pa pb).parts.frontA := by
  have e : ∀ u : E4, linkAt β (h.on ρ 0 0).l.view u = linkAt β (h.on ρ pa pb).l.view u := fun u => rfl
  have e1 : (h.on ρ 0 0).parts.link1 = (h.on ρ pa pb).parts.link1 := funext fun u => by
    show Any.link1 β (h.on ρ 0 0).l u = Any.link1 β (h.on ρ pa pb).l u
    unfold Any.link1
    rw [e]
  have e3 : (h.on ρ 0 0).parts.link3 = (h.on ρ pa pb).parts.link3 := rfl
  have eb : (h.on ρ 0 0).bool8 = (h.on ρ pa pb).bool8 := rfl
  refine ⟨rfl, funext fun m => ?_, congrArg (fun B => Any.boolean B h.pins.n h.pins.lr0) eb, rfl⟩
  unfold Any.Parts.links
  rw [e1, e3]

theorem opening_eq : (h.on ρ pa pb).parts.opening =
    fun f₀ f₁ c cs => Inner.Open.opening β cm (h.pins.toOpen h.ids₁ (h.M.ids₂ ∪ h.M.ids₃)) f₀ f₁ c
      (Any.Open.pad cs) := by
  funext f₀ f₁ c cs
  exact Any.Open.opening_eq _ _ _ _ _ _ _

theorem rel_tail (hZ : (h.on ρ pa pb).Fits) (p : ℕ → E4) (v : E4) (s₂ : Claim E4) (items : Items K) :
    TreeProof.Rel (Onto wd e4) κ out ((h.on ρ pa pb).parts.tail3 (fun x => column wd h.ids₁ (ws 1 x))
      (fun x => column wd h.M.ids₂ (ws 2 x)) p v s₂ items)
      ((tailQ wd e4 (h.on ρ 0 0) p v s₂ items).tree ws) := by
  rw [Any.Parts.tail3, tailQ]
  refine Rel.commit (fun b x => column wd h.M.ids₃ (b x)) (fun b₃ => ?_) fun ho f₃ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₃ => Rel.send fun v₃ => Rel.of_eq rfl (ret_bind _ _) ?_
    rw [Any.Parts.tailM, Local.tree_after, TreeProof.bind_assoc, (parts_eq (pa := pa) (pb := pb)).1,
      (parts_eq (pa := pa) (pb := pb)).2.1, (parts_eq (pa := pa) (pb := pb)).2.2.1]
    refine Rel.bind (fun m => ?_) _
    rw [TreeProof.map_bind, Any.Parts.tailB, opening_eq]
    refine Rel.bind (fun o => ?_) _
    rw [openingQ_eq]
    have := rel_opening (wd := wd) (e4 := e4) (κ := κ) (good := out)
      (h.pins.toOpen h.ids₁ (h.M.ids₂ ∪ h.M.ids₃)) h.M.ids₂ h.M.ids₃ o.1
      (Any.Open.pad (Parts.seven s₂ (sample h.pins.g₁ 1 (point p₃) v₃) m))
      (o.2.1 :: o.2.2 :: List.ofFn m.wires)
      (Function.update ws 3 b₃) fun lv hl => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        exact (pin_facts hZ.pin).2.2 x hx
    rw [Function.update_self, Function.update_of_ne (by norm_num : 2 ≠ 3),
      Function.update_of_ne (by norm_num : 1 ≠ 3)] at this
    exact this
  · choose b hb using fun x => exists_columns ho (subset_union_right.trans (ids_sub hZ)) (f₃ x)
    refine ⟨b, ?_⟩
    have e : ∀ f₀ f₂, (h.on ρ pa pb).parts.opening f₀
        (joinWords (h.on ρ pa pb).parts.ids₂ f₂ fun x => column wd h.M.ids₃ (b x)) =
        (h.on ρ pa pb).parts.opening f₀ (joinWords (h.on ρ pa pb).parts.ids₂ f₂ f₃) := fun f₀ f₂ => by
      rw [opening_eq]
      funext c₀ cs
      refine congrFun (congrFun (opening_congr _ f₀ fun x c hc => ?_) c₀) _
      unfold joinWords
      split
      · rfl
      · exact hb x c ((mem_union.1 hc).resolve_left ‹_›)
    unfold Any.Parts.tailM Any.Parts.tailB
    simp only [e]

theorem rel_mid (hZ : (h.on ρ pa pb).Fits) (h0 : IsC0 wd (h.on ρ pa pb) (ws 0)) (p : ℕ → E4) (v : E4)
    (t₀ : Items K) :
    TreeProof.Rel (Onto wd e4) κ out ((h.on ρ pa pb).parts.tail2 (fun x => column wd h.ids₁ (ws 1 x)) p v t₀)
      ((midQ wd e4 (h.on ρ 0 0) p v t₀).tree ws) := by
  rw [Any.Parts.tail2, midQ]
  refine Rel.commit (fun b x => column wd h.M.ids₂ (b x)) (fun b₂ => ?_) fun ho f₂ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₂ => Rel.send fun v₂ => Rel.of_eq (front_eq _ t₀ _) (ret_bind _ _) ?_
    rw [Any.frontB, ground_bind, Local.tree_after, Local.ground_bind]
    refine Rel.ground fun d => ?_
    rw [Iop.tree, Local.tree_after, TreeProof.bind_assoc, TreeProof.bind_assoc]
    refine Rel.bind (fun s => Rel.send fun fu => Rel.of_eq (ret_bind _ _) (ret_bind _ _) ?_) _
    have hq := fun q : ℕ => h0 _ (query_mem (t := h.pins.t) (pin_facts hZ.pin).1 d.1 q)
    rw [Function.update_of_ne (by norm_num : 0 ≠ 2),
      itemsQ_eq (l := (h.on ρ pa pb).l)]
    swap
    · exact fun q => hq q
    have := fun items => rel_tail (wd := wd) (e4 := e4) (κ := κ) (out := out)
      (ws := Function.update ws 2 b₂) hZ p v (sample h.pins.g₁ 0 (point p₂) v₂) items
    rw [Function.update_self, Function.update_of_ne (by norm_num : 1 ≠ 2)] at this
    exact this _
  · choose b hb using fun x => exists_columns ho (subset_union_left.trans (ids_sub hZ)) (f₂ x)
    refine ⟨b, ?_⟩
    have e : joinWords (h.on ρ pa pb).parts.ids₂ (fun x => column wd h.M.ids₂ (b x)) =
        joinWords (h.on ρ pa pb).parts.ids₂ f₂ := by
      funext f₃ x c
      unfold joinWords
      split
      · exact hb x c ‹_›
      · rfl
    unfold Any.Parts.tail3
    simp only [e]

theorem rel_leaf (hZ : (h.on ρ pa pb).Fits) (h0 : IsC0 wd (h.on ρ pa pb) (ws 0)) :
    TreeProof.Rel (Onto wd e4) κ out ((h.on ρ pa pb).parts.tree fun x => column wd h.ids₁ (ws 1 x))
      ((innerQ wd e4 (h.on ρ 0 0)).tree ws) := by
  rw [Any.Parts.tree_eq, innerQ_eq, Local.tree_after, (parts_eq (pa := pa) (pb := pb)).2.2.2]
  refine Rel.chal fun p₁ => Rel.send fun v₁ => Rel.of_eq rfl (TreeProof.map_bind _ _ _) ?_
  exact Rel.bind (fun t₀ => rel_mid hZ h0 _ v₁ t₀) _

end TreePf

theorem inner_tree : InnerTreeStmt := fun _ _ _ _ _ _ _ _ _ _ _ hZ h0 =>
  ⟨(TreePf.rel_leaf hZ.1 h0).1, fun h1 h2 => (TreePf.rel_leaf hZ.1 h0).2 ⟨h1, h2⟩⟩

end Aggregate.Iop.InnerGame.Any
