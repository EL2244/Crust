import Common.Tools.Calls
import Common.Tools.StatDistBind
import PackedResponses.Proof.Locks
import PackedResponses.Proof.Class
import PackedResponses.Proof.Bayes
/-! # The joined host of the simulator, the reduction and the openings -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
open scoped ENNReal
variable {P α : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} (G : Setting L) (s : Vec 5 ℤ)
  (share : Finset P → P → Vec 5 ℤ) {m : ℕ} (st : Fin m ≃ G.St)

theorem pure_eq {β : Type} (a : β) : (pure a : PMF β) = PMF.pure a := rfl
theorem secrets_y (y : Fin m → Pair) (t : Fin m) : (secrets G s share st y).y (st t).1 = (y t).1 := by
  simp [secrets, (st t).2]
theorem onClass_iff (y : Fin m → Pair) (ω : Streams L) : OnClass G (secrets G s share st y) ω ↔
    (fun t => (G.mix ω).classOf (st t).1.1 (st t).1.2) = fun t => res _ (y t).1 := by
  refine ⟨fun h => funext fun t => ?_, fun h t ht => ?_⟩
  · rw [← h _ (st t).2, secrets_y]
  · obtain ⟨t', e⟩ := st.surjective ⟨t, ht⟩
    obtain rfl : (st t').1 = t := congrArg Subtype.val e
    rw [secrets_y]; exact (congrFun h t').symm
theorem classes_uniform (h : ρ.Fits) : (unif (Whole L)).map
    (fun w t => (G.mix (w.2.streams w.1)).classOf (st t).1.1 (st t).1.2) = unif _ := by
  have : (unif (Streams L)).map (fun ω t => (G.mix ω).classOf (st t).1.1 (st t).1.2) = unif (Fin m → ρ.Low) := by
    refine Aff.onto (fun a b c => funext fun t => ?_) fun k => ?_
    · simp only [mix_aff G a b c, Streams.classOf, Streams.piece, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply,
        sum_add_distrib, sum_sub_distrib]
    · obtain ⟨ω, hω⟩ := onClass_exists (G := G) (secrets G 0 0 st fun t => (fun ι => (k t ι).val, 0)) h
      exact ⟨ω, ((onClass_iff G 0 0 st _ ω).1 hω).trans (funext fun t => funext fun ι => by simp [res])⟩
  rw [← this]
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_map]
  refine (mean_unif_equiv swap_swap.toPerm fun w => φ fun t => (G.mix w.1).classOf (st t).1.1 (st t).1.2).trans ?_
  rw [mean_unif_prod (α := Streams L)]; simp only [mean_const]

theorem opened_calls (B : Opener L m α) (y : Fin m → Pair) {q : ℕ} (h : B.Calls (Sum.elim Sum.isRight fun _ => false) q) :
    (opened G st B y).Calls Sum.isRight q := by
  refine Prog.Calls.map (one_mul q ▸ Prog.Calls.serve (k := 1) (fun z O => ?_) h _)
  rw [one_mul]
  rcases z with ((_ | ⟨x, i⟩ | _) | z) | t
  · exact (Prog.Calls.call _).map
  · simp only [opening]
    split_ifs
    exacts [(Prog.Calls.call _).map, trivial]
  · exact (Prog.Calls.call _).map
  · exact (Prog.Calls.call _).map
  · trivial

/-- The simulator, the reduction's layer and the openings as one host. -/
def whole (φ : Fresh L) (r : Tables L) (y : Fin m → Pair) :=
  under (under (host (nx G) (wrap G fun log x => G.simulate φ x (leak G (secrets G s share st y) log x))) (G.layer r)) (opening G st y)
theorem simulation_eq (d : Fin m → Draw) (B : Opener L m α) (ν : Draw → PMF Pair) : simulation G s share st d B ν =
    (unif (Fresh L)).bind fun φ => (unif (Tables L)).bind fun r => ((each m fun t => kept (ν (d t)) (d t).g).bind fun y =>
      lawWith (whole G s share st φ r y) B (∅, fun _ => none, [])).map Prod.fst := ext_mean fun ψ => by
  simp only [simulation, ideal_eq, mean_bind, mean_map, mean_map', play_eq, Setting.unseeded, opened, mean_lawWith_sample_seq,
    mean_lawWith_map, mean_lawWith_serve, whole]
  rw [mean_comm]
  exact congrArg _ (funext fun φ => mean_comm ..)

theorem whole_step (φ : Fresh L) (r : Tables L) (z : Seeded L ⊕ Fin m) (u : Finset (Fin m) × (Spot L → Option ρ.Point) × Log L)
    (hu : ∀ x g, (x, g) ∈ u.2.2 → ∃ t ∈ u.1, (st t).1 = (g, L.cls x g)) : ∃ K : Fin m → Prop,
    (K = (· ∈ u.1) ∨ z.isRight = true ∧ ∃ t₀, K = fun t => t ∈ u.1 ∨ t = t₀) ∧
    (∀ y y', (∀ t, K t → y t = y' t) → whole G s share st φ r y z u = whole G s share st φ r y' z u) ∧
    ∀ y, ∀ w ∈ (whole G s share st φ r y z u).support,
      (∀ x g, (x, g) ∈ w.2.2.2 → ∃ t ∈ w.2.1, (st t).1 = (g, L.cls x g)) ∧ (· ∈ w.2.1) = K := by
  obtain ⟨O, kept, log⟩ := u
  rcases z with ((⟨ν, W, i⟩ | ⟨x, i⟩ | ⟨x, l⟩) | z | z) | t
  · refine ⟨_, .inl rfl, fun y y' _ => by
      simp only [whole, under, opening, Setting.layer, lawWith_map, lawWith_call, host, wrap, leak], fun y w hw => ?_⟩
    simp only [whole, under, opening, Setting.layer, lawWith_map, lawWith_call, host, nx, Setting.next, ite_self,
      pure_eq, PMF.pure_map, PMF.mem_support_pure_iff] at hw
    subst hw; exact ⟨hu, rfl⟩
  · refine ⟨_, .inl rfl, fun y y' e => ?_, fun y w hw => ?_⟩
    · by_cases o : ∃ t ∈ O, (st t).1 = (i, L.cls x i)
      · have : leak G (secrets G s share st y) log (.respond x i) = leak G (secrets G s share st y') log (.respond x i) := by
          simp only [leak]
          split_ifs with a
          · refine congrArg (fun v => some (res _ (v + scale (L.c x) s))) (sum_congr rfl fun g hg => ?_)
            obtain ⟨t, ht, b⟩ : ∃ t ∈ O, (st t).1 = (g, L.cls x g) := by
              by_cases c : g = i
              exacts [c ▸ o, hu x g (a g (mem_erase.2 ⟨c, hg⟩))]
            rw [← b, secrets_y, secrets_y, e t ht]
          · rfl
        simp only [whole, under, opening, if_pos o, Setting.layer, lawWith_map, lawWith_call, host, wrap, this]
      · simp only [whole, under, opening, if_neg o, lawWith_pure]
    · by_cases o : ∃ t ∈ O, (st t).1 = (i, L.cls x i)
      · simp only [whole, under, opening, if_pos o, Setting.layer, lawWith_map, lawWith_call, host,
          pure_eq, PMF.pure_map, PMF.mem_support_pure_iff] at hw
        subst hw
        refine ⟨fun x' g m => (mem_nx G m).elim (hu x' g) fun e => ?_, rfl⟩
        cases e.1; exact o
      · simp only [whole, under, opening, if_neg o, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hw
        subst hw; exact ⟨hu, rfl⟩
  · refine ⟨_, .inl rfl, fun y y' _ => by
      simp only [whole, under, opening, Setting.layer, lawWith_map, lawWith_call, host, wrap, leak], fun y w hw => ?_⟩
    simp only [whole, under, opening, Setting.layer, lawWith_map, lawWith_call, host, nx, Setting.next, ite_self,
      pure_eq, PMF.pure_map, PMF.mem_support_pure_iff] at hw
    subst hw; exact ⟨hu, rfl⟩
  iterate 2
    refine ⟨_, .inl rfl, fun y y' _ => by
      simp only [whole, under, opening, Setting.layer, lawWith_map, lawWith_call, lawWith_pure], fun y w hw => ?_⟩
    simp only [whole, under, opening, Setting.layer, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hw
    subst hw; exact ⟨hu, rfl⟩
  · refine ⟨_, .inr ⟨rfl, t, rfl⟩, fun y y' e => ?_, fun y w hw => ?_⟩
    · simp only [whole, under, opening, lawWith_pure, e t (.inr rfl)]
    · simp only [whole, under, opening, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hw
      subst hw
      exact ⟨fun x g m => (hu x g m).imp fun _ a => ⟨mem_insert_of_mem a.1, a.2⟩, funext fun t' => by simp [or_comm]⟩

end PackedResponses.Proof
