import Aggregate.Inner.Proof.GameBase.Main
import Aggregate.Inner.Proof.GameBase.Shape
import Aggregate.Inner.Proof.GameBase.Tree
import Aggregate.Inner.Proof.OneMessageWalk.Top
import Aggregate.Inner.Statement.OneMessageGame
open Aggregate.Iop.Fields Aggregate.Iop.InnerGame.TreeProof Aggregate.Iop.MessageClaim

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.OneMessageInner

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

namespace TreePf

open Aggregate.Iop.Inner.Open
open Aggregate.Iop.InnerGame.TreeProof hiding ids_sub parts_eq opening_eq rel_tail rel_mid rel_leaf

variable {Row : Type} [Inhabited Row] {wd : Row → ℕ → K} {e4 : (Fin 4 → K) → E4} {κ : ENNReal}
  {h : Head} {ρ : List Octet} {R : ℕ → ℕ → ℕ → ℕ → ℤ} {ws : ℕ → ℕ → Row}
  {out : List (Leaving E4) → Prop}

attribute [local irreducible] positions

theorem ids_sub (hZ : (wide h ρ R).Fits) : h.M.ids₂ ∪ h.M.ids₃ ⊆ range 128 := by
  have := Top.union_sub hZ
  rw [(pin_facts hZ.1).2.1] at this
  exact this

theorem parts_eq : (wide h ρ 0).parts.machine = (wide h ρ R).parts.machine ∧
    (wide h ρ 0).parts.link1 = (wide h ρ R).parts.link1 ∧
    (wide h ρ 0).parts.boolean = (wide h ρ R).parts.boolean ∧
    (wide h ρ 0).parts.frontA = (wide h ρ R).parts.frontA := ⟨rfl, rfl, rfl, rfl⟩

theorem opening_eq : (wide h ρ R).parts.opening =
    opening β cm (h.pins.toOpen h.ids₁ (h.M.ids₂ ∪ h.M.ids₃)) := rfl

theorem rel_tail (hZ : (wide h ρ R).Fits) (p : ℕ → E4) (v : E4) (s₂ : Claim E4) (items : Items K) :
    TreeProof.Rel (Onto wd e4) κ out ((wide h ρ R).parts.tail3 (fun x => column wd h.ids₁ (ws 1 x))
      (fun x => column wd h.M.ids₂ (ws 2 x)) p v s₂ items)
      ((tailQ wd e4 (wide h ρ 0) p v s₂ items).tree ws) := by
  rw [Parts.tail3, tailQ]
  refine Rel.commit (fun b x => column wd h.M.ids₃ (b x)) (fun b₃ => ?_) fun ho f₃ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₃ => Rel.send fun v₃ => Rel.of_eq rfl (ret_bind _ _) ?_
    rw [Parts.tailM, Local.tree_after, TreeProof.bind_assoc, (parts_eq (R := R)).1,
      (parts_eq (R := R)).2.1, (parts_eq (R := R)).2.2.1]
    refine Rel.bind (fun m => ?_) _
    rw [TreeProof.bind_assoc]
    refine Rel.bind (fun l₁ => ?_) _
    rw [TreeProof.map_bind, Parts.tailB, opening_eq]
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
    have e : ∀ f₀ f₂, (wide h ρ R).parts.opening f₀
        (joinWords (wide h ρ R).parts.ids₂ f₂ fun x => column wd h.M.ids₃ (b x)) =
        (wide h ρ R).parts.opening f₀ (joinWords (wide h ρ R).parts.ids₂ f₂ f₃) := fun f₀ f₂ =>
      opening_congr _ f₀ fun x c hc => by
        unfold joinWords
        split
        · rfl
        · exact hb x c ((mem_union.1 hc).resolve_left ‹_›)
    unfold Parts.tailM Parts.tailB
    simp only [e]

theorem rel_mid (hZ : (wide h ρ R).Fits) (h0 : IsC0 wd (wide h ρ R) (ws 0)) (p : ℕ → E4) (v : E4)
    (t₀ : Items K) :
    TreeProof.Rel (Onto wd e4) κ out ((wide h ρ R).parts.tail2 (fun x => column wd h.ids₁ (ws 1 x)) p v t₀)
      ((midQ wd e4 (wide h ρ 0) p v t₀).tree ws) := by
  rw [Parts.tail2, midQ]
  refine Rel.commit (fun b x => column wd h.M.ids₂ (b x)) (fun b₂ => ?_) fun ho f₂ => ?_
  · rw [Local.tree_after]
    refine Rel.chal fun p₂ => Rel.send fun v₂ => Rel.of_eq (front_eq _ t₀ _) (ret_bind _ _) ?_
    rw [frontB, ground_bind, Local.tree_after, Local.ground_bind]
    refine Rel.ground fun d => ?_
    rw [Iop.tree, Local.tree_after, TreeProof.bind_assoc, TreeProof.bind_assoc]
    refine Rel.bind (fun s => Rel.send fun fu => Rel.of_eq (ret_bind _ _) (ret_bind _ _) ?_) _
    have hq := fun q : ℕ => h0 _ (query_mem (t := h.pins.t) (pin_facts hZ.1).1 d.1 q)
    rw [Function.update_of_ne (by norm_num : 0 ≠ 2),
      itemsQ_eq (l := (wide h ρ R).l)]
    swap
    · exact fun q => hq q
    have := fun items => rel_tail (wd := wd) (e4 := e4) (κ := κ) (out := out)
      (ws := Function.update ws 2 b₂) hZ p v (sample h.pins.g₁ 0 (Inner.point p₂) v₂) items
    rw [Function.update_self, Function.update_of_ne (by norm_num : 1 ≠ 2)] at this
    exact this _
  · choose b hb using fun x => exists_columns ho (subset_union_left.trans (ids_sub hZ)) (f₂ x)
    refine ⟨b, ?_⟩
    have e : joinWords (wide h ρ R).parts.ids₂ (fun x => column wd h.M.ids₂ (b x)) =
        joinWords (wide h ρ R).parts.ids₂ f₂ := by
      funext f₃ x c
      unfold joinWords
      split
      · exact hb x c ‹_›
      · rfl
    unfold Parts.tail3
    simp only [e]

theorem rel_leaf (hZ : (wide h ρ R).Fits) (h0 : IsC0 wd (wide h ρ R) (ws 0)) :
    TreeProof.Rel (Onto wd e4) κ out ((wide h ρ R).parts.tree fun x => column wd h.ids₁ (ws 1 x))
      ((innerQ wd e4 (wide h ρ 0)).tree ws) := by
  rw [Parts.tree_eq, innerQ_eq, Local.tree_after, (parts_eq (R := R)).2.2.2]
  refine Rel.chal fun p₁ => Rel.send fun v₁ => Rel.of_eq rfl (TreeProof.map_bind _ _ _) ?_
  exact Rel.bind (fun t₀ => rel_mid hZ h0 _ v₁ t₀) _

end TreePf

theorem wide_tree : WideTreeStmt := fun _ _ _ _ _ _ _ _ _ _ hZ h0 =>
  ⟨(TreePf.rel_leaf hZ.1 h0).1, fun h1 h2 => (TreePf.rel_leaf hZ.1 h0).2 ⟨h1, h2⟩⟩

theorem messages (h : Head) (m : List Octet) (R : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hc : (wide h m R).Counted) : (wide h m R).Messages := by
  intro i hi k _
  have hlt : #{j ∈ h.M.bm | j < i} < h.M.bm.card :=
    card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)
  have hs : h.M.s = 16 + h.M.bm.card := hc.1
  show (if 16 + #{j ∈ h.M.bm | j < i} < h.M.s then sw m k else 0) = _
  rw [if_pos (by omega), sw_eq]
  rfl

theorem wide_inner_rules : WideInnerRulesStmt := by
  intro T U Y _ _ _ _ L G hU hL
  have hs := inner_shape
  refine OneMessageWalk.wide_rules T U Y _ (reading L) G nums (by norm_num [nums, FoldGame.tableOne]) hU ?_
  intro st hst
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hst
  obtain ⟨hreg, hleaf, hnode, hall⟩ := hL
  obtain ⟨hP, hM, hq⟩ := hall st h hh
  have etrees : (reading L).trees st = trees L.labels (wide h [] 0) := by simp [reading, hh]
  have erounds : (reading L).rounds st = innerRounds (wide h [] 0) := by simp [reading, hh]
  have eroom : (reading L).room st = 0 := rfl
  obtain ⟨-, -, -, -, hnum, hlater⟩ :=
    hs.1 T T.Ws L.wd L.e4 L.labels (wide h [] 0) hP
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnum
  rw [etrees, erounds, eroom]
  refine ⟨fun j hj => ?_, ?_, ?_, fun r => ?_, fun t ht' => ?_, fun ρ ρ' h1 h2 _ => ?_,
    hq.1, ?_, ?_, fun c₀ c₁ hf => ?_, fun ws hd hnf => ?_⟩
  · interval_cases j <;> exact ⟨_, rfl, rfl⟩
  · show _ ≤ 911
    omega
  · show _ ≤ 41243424
    omega
  · show _ ≤ 160
    by_cases hr : r = 0
    · subst hr; omega
    · have := hlater r hr; omega
  · simp only [trees, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at ht'
    rcases ht' with (rfl | rfl | rfl | rfl) | ⟨x, -, rfl⟩
    · exact hreg _
    all_goals exact ⟨hleaf, hnode⟩
  · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h1), List.length_eq_zero_iff.1 (Nat.le_zero.1 h2)]
  · show (L.q st).iop.Ordered 2
    rw [hq.2]
    exact (hs.1 T T.Ws L.wd L.e4 L.labels (wide h (L.msg st) 0) hP).1
  · show Timed _ (L.q st).iop 0
    rw [hq.2]
    exact (hs.1 T T.Ws L.wd L.e4 L.labels (wide h (L.msg st) 0) hP).2.1
  · intro h' hh' R Z hc
    obtain ⟨a, ha, hg⟩ := hf h' hh' R hc
    exact ⟨a, ha.1, hg⟩
  · have hnf' : ∃ R, IsC0 L.wd (wide h (L.msg st) R) (ws 0) ∧
        ∀ a ∈ (wide h (L.msg st) R).list fun x => column L.wd h.ids₁ (ws 1 x),
          ¬ (wide h (L.msg st) R).l.Good ((wide h (L.msg st) R).slotsOf a) := by
      by_contra hc
      refine hnf fun h' hh' R hc0 => ?_
      obtain rfl : h = h' := Option.some.inj (hh.symm.trans hh')
      by_contra hno
      exact hc ⟨R, hc0, fun a ha hg => hno ⟨a, ha, hg⟩⟩
    obtain ⟨R, hc0, hbad⟩ := hnf'
    have hb := base_sound (wide h (L.msg st) R) _ hP.1
      (fun hc => ⟨hM R hc, messages h _ R hc⟩) hbad
    have := (wide_tree T.Ws L.wd L.e4 h (L.msg st) R ws _ _ hP hc0).1 hb
    show Doomed _ _ ((L.q st).iop.tree ws)
    rw [hq.2]
    exact this.mono le_rfl fun out ho => ho h hh

end Aggregate.Iop.OneMessageInner
