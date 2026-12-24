import Gyre.Adaptive.Proof.StepRelease
/-! # Each move but a fall gets twin answers -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {F : Finset (Party p)} {ω₁ : Coins p} {s : State p}
  {g N : ℕ} {π : Record p} {sh : PadIn p → Fq} {u : Inner p}

theorem test_same (hn : Near Γ H E g ω₁ sh u s) {sid : Sid p}
    {hd : Party p → Option (Header p)} {i j : Party p} {o : Header p} (ho : hd i = some o)
    (ha : o.points.isSome = true ∨ ∃ m ∈ sid.2 i, ∃ y ∈ s.procs[m]?, y.members = some sid.2 ∧ y.own = some o)
    (own : ∀ m y M, Acts s m y M → ∀ k ∈ y.own, k = header (rowsOf (y.task, M)) (ω₁.of m) k.gamma) :
    ∑ e, point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω₁ sid.2 hd i j) ↔
      ∑ e, point j ^ e.val • o.sigma e = total o.gamma (pointsOf u.coins sid.2 hd i j) := by
  rcases ha with ha | ⟨m, hm, y, hy, y1, y2⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha
    simp only [pointsOf, ho, Option.bind_some, hv]
  · have hm' : sid.2 i = some m := hm
    have e1 := own m y _ ⟨hy, y1⟩ o y2
    have e2 := e1.trans (hn.own m y _ o ⟨hy, y1⟩ y2)
    have one : ∀ ω : Coins p, o = header (rowsOf (y.task, sid.2)) (ω.of m) o.gamma →
        ∑ e, point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω sid.2 hd i j) := by
      intro ω e
      have a : o.points = none := by rw [e]; rfl
      have b : o.rows = rowsOf (y.task, sid.2) := by rw [e]; rfl
      have c := header_passes (rowsOf (y.task, sid.2)) (ω.of m) o.gamma j
      rw [← e] at c
      simp only [pointsOf, ho, Option.bind_some, a, hm', Option.getD_some, Option.elim, b]
      exact c
    exact iff_of_true (one _ e1) (one _ e2)

theorem stepOld : StepOld := by
  intro p Γ G H E g N F π ω₁ ω₂ k δ hp L sh u hF Good hG mv hmv s s' z hs hb
  obtain rfl : s' = Engine.mirror Γ H E u.coins s := hb.state
  obtain ⟨h, hn⟩ := hG s hs
  let Mid (y : List Fq × (State p × Inner p) × Unit) (y' : List Fq × (State p × Inner p) × Side p) : Prop :=
    Good y.2.1.1 → y.1 = y'.1 ∧ y.2.1.2.fallen = u.fallen ∧ y'.2.1.2 = u ∧ (Beside (Γ := Γ) H E g ω₁ u.coins y.2.1.1 y'.2.1.1 y'.2.2 ∨
      y'.2.1.1 = Engine.mirror Γ H E u.coins y.2.1.1 ∧ y'.2.2 = z ∧ y.2.1.1.first = s.first)
  refine Twin.with_leaves (P := Mid) ?_ (leaves_self _) ?_
  swap
  · rintro ⟨r, ⟨t, u₁⟩, ⟨⟩⟩ ⟨r', ⟨t', u'⟩, z'⟩ hr hm ho
    obtain ⟨e1, e2, e3, e4⟩ := hm ho
    refine ⟨e1, e3, e4.elim id ?_⟩
    rintro ⟨e5, e6, e7⟩
    dsimp only at e2 e5 e6 e7 ho ⊢
    subst e5 e6
    exact beside_stays G hp hb ((host_change hr).2.2.2.2 F (e2 ▸ hF)).extends e7 ((hG _ ho).1.basic G hp) (hG _ ho).1.not_lucky
  have skip : Twin Mid (pure ([], (s, ⟨u.fallen, ω₁, sh⟩), ()) : Act p Empty (fun _ => Unit) _)
      (pure ([], (Engine.mirror Γ H E u.coins s, u), z)) := .ret fun _ => ⟨rfl, rfl, rfl, .inl hb⟩
  have lift : ∀ {a : Act p Empty (fun _ => Unit) (List Fq × State p × Unit)} {b : Act p Empty (fun _ => Unit) (List Fq × State p × Side p)},
      Twin (Even Γ H E Good u.coins s z) (a.via (adding sh)) (b.via (adding u.extra)) →
      Twin Mid ((fun y => (y.1, (y.2.1, (⟨u.fallen, ω₁, sh⟩ : Inner p)), y.2.2)) <$> withExtra sh a)
        ((fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra b) := fun t => by
    rw [withExtra_eq, withExtra_eq]
    exact t.map fun y y' e o => ⟨(e o).1, rfl, rfl, .inr (e o).2⟩
  have same : Twin (Even Γ H E Good u.coins s z) ((pure ([], s, ()) : Act p Empty (fun _ => Unit) _).via (adding sh))
      ((pure ([], Engine.mirror Γ H E u.coins s, z) : Act p Empty (fun _ => Unit) _).via (adding u.extra)) :=
    even_pure (fun _ => rfl) rfl
  have ad : ∀ x, adding sh (.inr (.inl x)) = hashG x := fun _ => rfl
  have ad' : ∀ x, adding u.extra (.inr (.inl x)) = hashG x := fun _ => rfl
  unfold host hostMiddle
  cases mv with
  | fall j => exact absurd rfl (hmv j)
  | say j sid y =>
    refine .ret fun _ => ⟨rfl, rfl, rfl, .inr ⟨?_, rfl, first_ite rfl rfl⟩⟩
    exact ite_map_eq Iff.rfl (fun _ => rfl) rfl
  | old mv =>
    have rest : ∀ mv : Engine.Move p, (∀ a b, mv ≠ .parts a b) → (∀ a, mv ≠ .release a) → (∀ a b c, mv ≠ .test a b c) →
        ∀ hook : Hook p Empty (fun _ => Unit) (Side p), ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x →
        Twin (Even Γ H E Good u.coins s z) (Prog.via (adding sh) (x.members.elim (pure ([], s, ())) fun M =>
          step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω₁ n x (x.task, M) mv s ()))
          (Prog.via (adding u.extra) (x.members.elim (pure ([], Engine.mirror Γ H E u.coins s, z)) fun M =>
            step Γ H E hook u.coins n x (x.task, M) mv (Engine.mirror Γ H E u.coins s) z)) := by
      intro mv h1 h2 h3 hook n x hx
      rcases hm : x.members with _ | M
      · exact same
      · exact step_even G hp (fun t o => (hG t o).2) h ad ad' hook ⟨hx, hm⟩ mv h1 h2 h3
    have ep : (Engine.mirror Γ H E u.coins s).procs = s.procs := rfl
    cases mv
    case hash x => exact lift (twin_hash ad ad' _ fun r => .ret fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    case pad x =>
      simp only [answer]
      refine ite_rel (R := Twin Mid) Iff.rfl (fun hc => ?_) fun _ => lift ?_
      · exact .ask (x := Sum.inr (Sum.inr x)) fun r => .ret fun _ => ⟨by rw [hn.pad x (.inl hc)], rfl, rfl, .inl hb⟩
      · simp only [Engine.answer]
        refine ite_rel (R := fun a b => Twin (Even Γ H E Good u.coins s z) (Prog.via (adding sh) a) (Prog.via (adding u.extra) b))
          Iff.rfl (fun hc => ?_) fun _ => same
        rw [via_map, via_map]
        refine (twin_pad sh u.extra x).map fun y y' e _ => ⟨?_, rfl, rfl, rfl⟩
        rw [e, hn.pad x (.inr (by simpa [hp.none] using hc)), sub_self, add_zero]
    case start i task =>
      simp only [answer]
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => skip) fun _ => lift ?_
      refine even_pure (fun _ => ite_map_eq (and_congr_right fun _ => and_congr_right fun _ => ?_) (fun _ => rfl) rfl)
        (first_ite rfl rfl)
      rcases task with _ | ⟨name, w, B'⟩
      · rfl
      · have := congrArg Option.isSome (stored_map s (fun j name i => (keyPoly Γ H E u.coins name i).eval (point j)) i name)
        rw [Option.isSome_map] at this
        exact iff_of_eq (congrArg (· = true) this.symm)
    case deal m n =>
      simp only [answer, Engine.Move.proc, ep]
      split
      · exact skip
      rename_i x hx
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => skip) fun hf => ?_
      unfold deal
      rw [apply_ite (Functor.map _), apply_ite (Functor.map _)]
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => ?_) fun _ => skip
      refine .ask (x := Sum.inr (Sum.inl _)) fun γ => .ret fun o => ?_
      have e := (hG _ o).2.own m { x with members := some n, own := some (header (rowsOf (x.task, n)) (ω₁.of m) γ) } n _
        ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl⟩ rfl
      change header _ _ γ = header _ _ γ at e
      dsimp only at e
      refine ⟨?_, rfl, rfl, .inr ⟨by dsimp only; rw [← e]; rfl, rfl, rfl⟩⟩
      dsimp only
      rw [← e]
      congr 1
      refine List.flatMap_congr fun i hi => congrArg List.ofFn (funext fun t => ?_)
      unfold trim
      split
      · rfl
      · exact hn.points m t i (mem_toList.1 hi)
    case test m D _ =>
      simp only [answer, Engine.Move.proc, ep]
      split
      · exact skip
      rename_i x hx
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => skip) fun hf => ?_
      unfold test
      rcases hM : x.members with _ | M
      · exact skip
      simp only [Option.elim_some]
      rw [apply_ite (Functor.map _), apply_ite (Functor.map _)]
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => skip) fun _ => ?_
      refine Twin.map (P := fun t t' => t' = Engine.mirror Γ H E u.coins t ∧ t.first = s.first) ?_
        fun t t' e _ => ⟨rfl, rfl, rfl, .inr ⟨e.1, rfl, e.2⟩⟩
      refine (twin_each _ _).bind fun γ γ' e => .ret ⟨?_, rfl⟩
      subst e
      refine congrArg (fun y => ({ Engine.mirror Γ H E u.coins s with procs := s.procs.set m y } : State p)) (if_congr ?_ rfl rfl)
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
      by_cases hi : i ∈ D
      · rw [if_pos hi, if_pos hi]
        refine and_congr_right fun _ => exists_congr fun o => and_congr_right fun ho => and_congr_right fun ha => ?_
        refine (test_same hn (sid := (x.task, M)) ho (ha.imp (·.2.1) ?_)
          fun m y M hA => (h.1.procs.honest m y hA.proc).2.2.2.1 M hA.joined).symm
        rintro ⟨m, hm, y, hy, -, -, a, b⟩
        exact ⟨m, hm, y, hy, a, b⟩
      · rw [if_neg hi, if_neg hi]
    case parts m _ =>
      simp only [answer, Engine.Move.proc, ep]
      split
      · exact skip
      rename_i x hx
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => skip) fun hf => ?_
      exact lift (parts_even G hp h hn _ hx hf _)
    case release =>
      simp only [answer, Engine.Move.proc, ep]
      split
      · exact skip
      rename_i x hx
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => skip) fun hf => ?_
      rw [answer_release Γ H E (F := fun _ _ _ _ _ v z => (v, z)) fun _ _ _ _ _ _ _ => rfl, answer_release Γ H E (eager_eq G k _)]
      exact .ret fun o => let r := release_twin G hp L hG h hb hx hf o; ⟨r.1, rfl, rfl, .inl r.2⟩
    all_goals
      simp only [answer, Engine.Move.proc, ep]
      split
      · exact skip
      rename_i x hx
      refine ite_rel (R := Twin Mid) Iff.rfl (fun _ => skip) fun hf => ?_
      refine lift ?_
      unfold Engine.answer
      simp only [Engine.Move.proc, ep, hx]
      exact rest _ (by simp) (by simp) (by simp) _ _ _ hx
end Gyre.Adaptive
