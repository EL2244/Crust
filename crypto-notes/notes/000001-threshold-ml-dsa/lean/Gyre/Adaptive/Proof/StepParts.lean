import Gyre.Adaptive.Proof.StepEven
/-! # Parts get twin answers -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {F : Finset (Party p)}

section
variable (sh e : PadIn p → Fq)
theorem twin_pad (x : PadIn p) : Twin (fun y y' => y = y' + (sh x - e x))
    ((padOf x : Act p Empty (fun _ => Unit) Fq).via (adding sh)) ((padOf x : Act p Empty (fun _ => Unit) Fq).via (adding e)) :=
  .ask (x := Sum.inr (Sum.inr x)) fun r => .ret (by show r + sh x = r + e x + (sh x - e x); ring)
theorem twin_fold (ix : Party p → PadIn p) (j : Party p) (l : List (Party p)) (a a' : Fq) :
    Twin (fun y y' => y - y' = a - a' + (l.map fun i => signed j i (sh (ix i) - e (ix i))).sum)
      ((l.foldlM (fun a i => (fun y => if j < i then a + y else a - y) <$> (padOf (ix i) : Act p Empty (fun _ => Unit) Fq)) a).via
        (adding sh))
      ((l.foldlM (fun a i => (fun y => if j < i then a + y else a - y) <$> (padOf (ix i) : Act p Empty (fun _ => Unit) Fq)) a').via
        (adding e)) := by
  induction l generalizing a a' with
  | nil => exact .ret (by simp)
  | cons i l ih =>
    simp only [List.foldlM_cons, via_bind, via_map]
    refine Twin.bind (P := fun y y' => y - y' = a - a' + signed j i (sh (ix i) - e (ix i))) ((twin_pad sh e _).map fun y y' h => ?_)
      fun y y' h => ?_
    · subst h; unfold signed; split_ifs <;> ring
    · have := ih y y'
      rw [h] at this
      simpa only [List.map_cons, List.sum_cons, add_assoc] using this
theorem twin_part (sid : Sid p) (W : View p) (G : Finset (Party p)) (j : Party p) (v : ℕ) (x x' : Fq)
    (h : weight G j * (x' - x) =
      ∑ i ∈ G.erase j, signed j i (sh (sid, W, G, v, min i j, max i j) - e (sid, W, G, v, min i j, max i j))) :
    Twin Eq ((part sid W G j v x : Act p Empty (fun _ => Unit) Fq).via (adding sh))
      ((part sid W G j v x' : Act p Empty (fun _ => Unit) Fq).via (adding e)) := by
  have := twin_fold sh e (fun i => (sid, W, G, v, min i j, max i j)) j (G.erase j).toList (weight G j * x) (weight G j * x')
  rw [Finset.sum_map_toList, ← h] at this
  have r : ∀ c c' : Act p Empty (fun _ => Unit) Fq,
      Twin (fun y y' => y - y' = weight G j * x - weight G j * x' + weight G j * (x' - x)) c c' → Twin Eq c c' := fun c c' t => by
    induction t with
    | ret h => exact .ret (by linear_combination h)
    | ask _ ih => exact .ask ih
  exact r _ _ this
variable {sh e}
theorem twin_mapM {ι : Type} (f f' : ι → Act p Empty (fun _ => Unit) Fq) (l : List ι)
    (h : ∀ i ∈ l, Twin Eq ((f i).via (adding sh)) ((f' i).via (adding e))) :
    Twin Eq ((l.mapM f).via (adding sh)) ((l.mapM f').via (adding e)) := by
  induction l with
  | nil => exact .ret rfl
  | cons i l ih =>
    simp only [List.mapM_cons, via_bind]
    refine (h i (by simp)).bind fun a a' ha => (ih fun i hi => h i (by simp [hi])).bind fun b b' hb => .ret ?_
    rw [ha, hb]
end

variable {σ : Type} {z : σ} {Good : State p → Prop} {ω₁ : Coins p} {s : State p} {g N : ℕ} {π : Record p} {sh : PadIn p → Fq}
  {u : Inner p}
theorem parts_even (G : Γ.Good) (hp : Bound F) (hs : Hopeful Γ H E g N F π ω₁ s) (hn : Near Γ H E g ω₁ sh u s)
    (hook : Hook p Empty (fun _ => Unit) σ) {n x} (hx : s.procs[n]? = some x) (hf : x.party ∉ u.fallen) (gr) :
    Twin (Even Γ H E Good u.coins s z)
      ((Engine.answer (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω₁ (.parts n gr) (s, ())).via (adding sh))
      ((Engine.answer Γ H E hook u.coins (.parts n gr) (Engine.mirror Γ H E u.coins s, z)).via (adding u.extra)) := by
  have hN := Engine.natural
  have B := hs.basic G hp
  have idle : Twin (Even Γ H E Good u.coins s z)
      ((pure ([], s, ()) : Act p Empty (fun _ => Unit) (List Fq × State p × Unit)).via (adding sh))
      ((pure ([], Engine.mirror Γ H E u.coins s, z) : Act p Empty (fun _ => Unit) _).via (adding u.extra)) :=
    even_pure (fun _ => rfl) rfl
  have hprocs : (Engine.mirror Γ H E u.coins s).procs = s.procs := rfl
  rw [answer_parts, answer_parts, hprocs]
  rw [hx]
  · dsimp only
    cases hM : x.members with
    | none => exact idle
    | some M =>
      simp only [Option.elim]
      have hmem := ((B.honest n x hx).2.2 M hM).1
      have k1 := congrArg (fun c => c.1.front.1) (skeleton_node G H E ω₁ s (x.task, M) x.party x.view)
      have k2 := congrArg (fun c => c.1.front.1) (skeleton_node G H E u.coins (Engine.mirror Γ H E u.coins s) (x.task, M) x.party x.view)
      simp only [Plan.front_map] at k1 k2
      by_cases hgo : x.halted = false ∧ (skeleton Γ H E (x.task, M) x.view).1.front.1 = 0
      swap
      · have : x.halted = true ∨ (skeleton Γ H E (x.task, M) x.view).1.front.1 ≠ 0 := by
          by_contra a; push Not at a; exact hgo ⟨by simpa using a.1, a.2⟩
        rw [step_parts_idle _ _ _ _ _ _ _ _ _ _ _ _ (k1 ▸ this), step_parts_idle _ _ _ _ _ _ _ _ _ _ _ _ (k2 ▸ this)]
        exact idle
      obtain ⟨hh, hk⟩ := hgo
      obtain ⟨D, h, W, hV⟩ := ne_nil_of_kind (sid := (x.task, M)) (V := x.view) (by rw [hk]; omega)
      have n1 := (B.onPoly hN G hp hs.not_lucky hmem (V := x.view) (by simp [hV]) rfl).1
      obtain ⟨n2, -⟩ := mid_poly G hp B hs.not_lucky u.coins hmem (V := x.view) (by simp [hV]) rfl
      have hk1 := (kind_eq hN G ω₁ _ _).symm.trans hk
      have hk2 := (kind_eq hN G u.coins _ _).symm.trans hk
      have key := hn.gap _ _ _ D h W hmem hf hV hk
      unfold polys at key
      have len : (sharing Γ H E ω₁ (x.task, M) x.view).1.front.2.1.length = (sharing Γ H E u.coins (x.task, M) x.view).1.front.2.1.length := by
        have := (congrArg (fun c => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) hN G ω₁ (x.task, M) x.view)).symm.trans
          (congrArg (fun c => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) hN G u.coins (x.task, M) x.view))
        simpa [Plan.front_map] using this
      revert n1 n2 hk1 hk2 key len
      generalize sharing Γ H E ω₁ (x.task, M) x.view = c₁, sharing Γ H E u.coins (x.task, M) x.view = c₂
      obtain ⟨c₁, l₁⟩ := c₁; obtain ⟨c₂, l₂⟩ := c₂
      intro n1 n2 hk1 hk2 key len
      cases c₁ <;> try cases hk1
      cases c₂ <;> try cases hk2
      rename_i v₁ k₁ v₂ k₂
      rw [step_parts _ _ _ _ _ _ _ _ _ _ _ _ hh (congrArg Prod.fst n1) hV, step_parts _ _ _ _ _ _ _ _ _ _ _ _ hh (congrArg Prod.fst n2) hV]
      have len' : v₁.length = v₂.length := len
      simp only [List.length_map, len']
      split_ifs with hg
      swap
      · exact idle
      rw [via_map, via_map]
      refine Twin.map (P := Eq) ?_ fun y y' e _ => ⟨e, rfl, rfl, rfl⟩
      simp only [partsOf, List.length_map, len']
      refine twin_mapM _ _ _ fun i hi => ?_
      replace hg := hg i (List.mem_range.1 hi)
      cases hgi : gr i with
      | none => exact .ret rfl
      | some G' =>
        dsimp only
        split_ifs with hj
        · refine twin_part _ _ _ _ _ _ _ _ _ ?_
          have ev : ∀ l : List Fq[X], (l.map (eval (point x.party))).getD i 0 = (l.getD i 0).eval (point x.party) := fun l => by
            rw [← List.getD_map (f := eval (point x.party)), eval_zero]
          rw [ev, ev]
          exact key G' (hg G' hgi).1 (hg G' hgi).2 hj i
        · exact .ret rfl
end Gyre.Adaptive
