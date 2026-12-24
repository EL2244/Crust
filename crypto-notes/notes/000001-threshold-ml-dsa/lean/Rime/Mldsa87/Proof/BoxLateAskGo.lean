import Rime.Mldsa87.Proof.BoxLateAskBase
noncomputable section
set_option linter.unusedSectionVars false
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Common
open Rime.Core.Late (mean_each_two)
open Rime.Core (each_pmf_map)
open Rime.Lemmas.GadgetBinding (piPMF)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn}
  {G : (z : Deep ρ W) → z.Ans}
def answered (m : Mid ρ W) (n : Fin W.qC) (a : Slot ρ W) (c : Fin W.qC × Dig) (pts : Fin ρ.K → Bytes) (o : Outs ρ) : Mid ρ W :=
  { m with
    book := m.book.give n a (.inl c) (fun k => (o k).1) pts
    x := ({ m.x.1 with bares := update m.x.1.bares n fun k => (o k).2 }, m.x.2) }
variable {b : Book ρ W} {a : Slot ρ W} {n : Fin W.qC} {i : Fin ρ.n} {c : Fin W.qC × Dig}
theorem known_other {said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))} (hn : said n = none) {c' : Content ρ W}
    (hc : c' ≠ .inl c) (f) (z : Fin W.qC → Fin ρ.K → Vec 7 Fq) (z') (hz : ∀ n', n' ≠ n → z' n' = z n') (a' : Slot ρ W) :
    known (update said n (some (.inl c, f))) z' a' c' = known said z a' c' := by
  funext j; unfold known
  cases a'.mates j with
  | none => rfl
  | some n' =>
    by_cases e : n' = n
    · subst e
      simp only [Option.bind_some, update_self, hn, Option.filter_none, Option.map_none]
      rw [Option.filter_eq_none_iff.2 fun x e' => by cases e'; simpa using hc.symm]
      rfl
    · simp only [Option.bind_some, update_of_ne e, hz n' e]
theorem begun_other {said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))} (hn : said n = none) {c' : Content ρ W}
    (hc : c' ≠ .inl c) (f) :
    Begun (update said n (some (.inl c, f))) c' ↔ Begun said c' := by
  refine ⟨fun ⟨n', f', e⟩ => ⟨n', f', ?_⟩, fun ⟨n', f', e⟩ => ⟨n', f', ?_⟩⟩
  · by_cases k : n' = n
    · subst k; rw [update_self] at e; cases e; exact (hc rfl).elim
    · rwa [update_of_ne k] at e
  · by_cases k : n' = n
    · subst k; rw [hn] at e; cases e
    · rwa [update_of_ne k]
theorem planOn_other {A x z sh} (hn : b.said n = none) (o : Outs ρ) {c' : Fin W.qC × Dig} (e : c' ≠ c) :
    planOn O A G b.slots (update b.said n (some (.inl c, fun k => (o k).1))) x (update z n fun k => (o k).2) sh c' =
      planOn O A G b.slots b.said x z sh c' := by
  have e' : (Sum.inl c' : Content ρ W) ≠ .inl c := fun k => e (Sum.inl.inj k)
  unfold planOn
  cases b.slots c'.1 with
  | none => rw [Option.elim_none, Option.elim_none]
  | some a' =>
    rw [Option.elim_some, Option.elim_some]
    have hb := begun_other (n := n) hn e' (fun k => (o k).1)
    have hk := known_other hn e' (fun k => (o k).1) z (update z n fun k => (o k).2) (fun n' k => update_of_ne k ..) a'
    unfold rest; rw [hk]
    by_cases h : (a'.full x c'.1).isSome ∧ Begun b.said (.inl c')
    · rw [if_pos (by rwa [hb]), if_pos h]
    · rw [if_neg (by rwa [hb]), if_neg h]
theorem planOn_full {A x z sh} (hs : b.slots c.1 = some a) (hfull : (a.full x c.1).isSome) (hn : b.said n = none) (o : Outs ρ) :
    planOn O A G b.slots (update b.said n (some (.inl c, fun k => (o k).1))) x (update z n fun k => (o k).2) sh =
      update (planOn O A G b.slots b.said x z sh) c
        ((rest O A G sh x (update b.said n (some (.inl c, fun k => (o k).1))) (update z n fun k => (o k).2) a c).map some) := by
  funext c'
  by_cases e : c' = c
  · subst e; rw [update_self]; unfold planOn; rw [hs, Option.elim_some, if_pos ⟨hfull, n, _, update_self ..⟩]
  · rw [update_of_ne e]; exact planOn_other hn o e
theorem planOn_part {A x z sh} (hs : b.slots c.1 = some a) (hfull : ¬ (a.full x c.1).isSome) (hn : b.said n = none) (o : Outs ρ) :
    planOn O A G b.slots (update b.said n (some (.inl c, fun k => (o k).1))) x (update z n fun k => (o k).2) sh =
      planOn O A G b.slots b.said x z sh := by
  funext c'
  by_cases e : c' = c
  · subst e; unfold planOn; rw [hs, Option.elim_some, Option.elim_some, if_neg fun k => hfull k.1, if_neg fun k => hfull k.1]
  · exact planOn_other hn o e

theorem may_facts {m : Mid ρ W} (ok : Inv O m) {tk mu} (h : m.book.may n tk mu = some (i, a)) :
    m.book.slots tk = some a ∧ a.mates i = some n ∧ i ∈ honest a.S ∧ m.book.said n = none ∧
      ∀ j n', a.mates j = some n' → n' = n → j = i := by
  obtain ⟨-, hs, hm, hn, -⟩ := Book.may_iff.1 h
  obtain ⟨ht, hi, -⟩ := ok.ok.may_seat h
  refine ⟨hs, hm, hi, ok.ok.said_none hn, fun j n' e k => ?_⟩
  subst k
  have := ok.ok.mate tk a j n' hs e
  rw [ht] at this; exact (Prod.mk.inj (Option.some.inj this)).1.symm
theorem go_full {m : Mid ρ W} (ok : Inv O m) {tk mu} (h : m.book.may n tk mu = some (i, a))
    (hfull : (a.full m.x.2 tk).isSome) (F' : Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq))) × Front ρ W (Staged ρ W) → ℝ≥0∞) :
    mean (each ρ.K fun k => out O m.k.A (m.share i a.S) (m.x.2 n) k (digitsAt G (tk, mu) k) ((pickedAt m.k.A G a (tk, mu)).2 k))
      (fun o => mean (piPMF (planAt O G (answered m n a (tk, mu) (pickedAt m.k.A G a (tk, mu)).1 o))) fun V =>
        F' (some (some fun k => ((o k).1, if (m.book.give n a (.inl (tk, mu)) (fun k => (o k).1)
            (pickedAt m.k.A G a (tk, mu)).1).Released a (.inl (tk, mu)) k then
            some (a.sum fun n' => update m.x.1.bares n (fun k => (o k).2) n' k) else none)),
          fillR (answered m n a (tk, mu) (pickedAt m.k.A G a (tk, mu)).1 o) V)) =
    mean (piPMF (planAt O G m)) fun V => mean (reply O .real (fillR m V) n tk mu i a (digitsAt G (tk, mu))
      (pickedAt m.k.A G a (tk, mu)).1 (pickedAt m.k.A G a (tk, mu)).2) F' := by
  obtain ⟨hs, hm, hi, hn, hu⟩ := may_facts ok h
  set c : Fin W.qC × Dig := (tk, mu)
  set x := (pickedAt m.k.A G a c).1
  set p := (pickedAt m.k.A G a c).2
  set u := digitsAt G c
  have hr (V : Fin W.qC × Dig → Option (Plan ρ)) : reply O .real (fillR m V) n tk mu i a u x p =
      ((V c).elim (planned O .real (fillR m V) a u p) pure).map fun q =>
        (some (some fun k => ((q k).1 i, if (m.book.give n a (.inl c) (fun k => (q k).1 i) x).Released a (.inl c) k
          then (q k).2 else none)), fillR { m with book := m.book.give n a (.inl c) (fun k => (q k).1 i) x } (update V c (some q))) := by
    have hf : (a.full (fillR m V).x.img tk).isSome := hfull
    unfold reply; rw [if_pos hf]; rfl
  have fr : fresh O m.k.A G m.shares m.x.2 a c i = each ρ.K fun k => out O m.k.A (m.share i a.S) (m.x.2 n) k (u k) (p k) := by
    unfold fresh draws; simp only [if_pos hi, hm, Option.elim]; rfl
  have hl (o : Outs ρ) : planAt O G (answered m n a c x o) = update (planAt O G m) c ((rest O m.k.A G m.shares m.x.2
      (update m.book.said n (some (.inl c, fun k => (o k).1))) (update m.x.1.bares n fun k => (o k).2) a c).map some) :=
    planOn_full hs hfull hn o
  have right : mean (piPMF (planAt O G m)) (fun V => mean (reply O .real (fillR m V) n tk mu i a u x p) F') =
      mean (rest O m.k.A G m.shares m.x.2 m.book.said m.x.1.bares a c) fun q => mean (piPMF (planAt O G m)) fun V =>
        F' (some (some fun k => ((q k).1 i, if (m.book.give n a (.inl c) (fun k => (q k).1 i) x).Released a (.inl c) k
          then (q k).2 else none)), fillR { m with book := m.book.give n a (.inl c) (fun k => (q k).1 i) x } (update V c (some q))) := by
    simp only [hr, mean_map]
    rw [mean_pi_redraw _ c]
    by_cases hb : Begun m.book.said (.inl c)
    · have e : planAt O G m c = (rest O m.k.A G m.shares m.x.2 m.book.said m.x.1.bares a c).map some := by
        unfold planAt planOn; rw [hs, Option.elim_some, if_pos ⟨hfull, hb⟩]
      rw [e, mean_map]
      refine mean_congr _ fun q _ => mean_congr _ fun V _ => ?_
      rw [update_self, Option.elim_some, mean_pure', update_idem]
    · have e : planAt O G m c = pure none := by
        unfold planAt planOn; rw [hs, Option.elim_some, if_neg fun k => hb k.2]
      have kn (j) : known m.book.said m.x.1.bares a (.inl c) j = none := by
        unfold known
        cases hj : a.mates j with
        | none => rfl
        | some n' =>
          rw [Option.bind_some, Option.map_eq_none_iff, Option.filter_eq_none_iff]
          intro y hy e'; exact hb ⟨n', y.2, by rw [hy]; exact congrArg some (Prod.ext (of_decide_eq_true e') rfl)⟩
      rw [e, mean_pure']
      simp only [update_self, Option.elim_none, update_idem]
      rw [mean_comm]
      refine mean_congr _ fun V _ => ?_
      rw [planned_eq O _ ⟨i, hi⟩, rest]
      simp only [kn, Option.getD_none]; rfl
  rw [right, mean_rest m.shares m.x.2 hm hn hu, fr]
  refine mean_congr _ fun o _ => ?_
  rw [hl, mean_pi_put, mean_map]
  refine mean_congr _ fun q hq => mean_congr _ fun V _ => ?_
  obtain ⟨o', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
  have ki : known (update m.book.said n (some (.inl c, fun k => (o k).1))) (update m.x.1.bares n fun k => (o k).2) a (.inl c) i =
      some o := by
    simp only [known, hm, Option.bind_some, update_self, filter_self, Option.map_some]
  have fi : (fun k => (planOf (honest a.S) (fun j => (known (update m.book.said n (some (.inl c, fun k => (o k).1)))
      (update m.x.1.bares n fun k => (o k).2) a (.inl c) j).getD (o' j)) k).1 i) = fun k => (o k).1 := by
    funext k; simp only [planOf, ki, Option.getD_some]
  rw [fi]
  congr 2
  refine congrArg some (congrArg some (funext fun k => Prod.ext (congrFun fi k).symm ?_))
  dsimp only
  split_ifs with hR
  · exact (plan_released (b := m.book.give n a (.inl c) (fun k => (o k).1) x) o' k hR).symm
  · rfl

theorem part_quiet {m : Mid ρ W} (ok : Inv O m) {tk mu} (h : m.book.may n tk mu = some (i, a)) (hfull : ¬ (a.full m.x.2 tk).isSome)
    (hy : m.x.2 n ≠ .mute) (f : Fin ρ.K → Bool) (k : Fin ρ.K) : ¬ (m.book.note n (.inl (tk, mu)) f).Released a (.inl (tk, mu)) k := by
  obtain ⟨hs, -, -, -, -⟩ := may_facts ok h
  obtain ⟨i₀, ht, hl, hm₀⟩ := ok.ok.slot tk a hs
  intro hR
  unfold Slot.full at hfull
  cases hc : (m.x.2 tk).cells with
  | none =>
    have mute : m.x.2 tk = .mute := by
      rcases ok.lead tk i₀ a.S ht hl with ⟨e, -⟩ | ⟨R, d, e, -⟩
      · exact e
      · rw [e] at hc; cases hc
    have ne : n ≠ tk := fun e => hy (e ▸ mute)
    obtain ⟨n₀, hn₀, f₀, e₀, -⟩ := hR i₀ hl.1
    have e1 : n₀ = tk := Option.some.inj (hn₀.symm.trans hm₀)
    have : (m.book.note n (.inl (tk, mu)) f).said tk = m.book.said tk := update_of_ne ne.symm ..
    rw [e1, this, ok.quiet tk mute] at e₀; cases e₀
  | some d =>
    rw [hc] at hfull
    refine hfull ?_
    have all : ∀ j ∈ honest a.S, (a.mates j).isSome := fun j hj => by
      obtain ⟨n', hn', -⟩ := hR j hj; exact Option.isSome_iff_exists.2 ⟨n', hn'⟩
    rw [Option.filter_some, if_pos (decide_eq_true all)]; rfl
theorem go_part {m : Mid ρ W} (ok : Inv O m) {tk mu} (h : m.book.may n tk mu = some (i, a))
    (hfull : ¬ (a.full m.x.2 tk).isSome) (hy : m.x.2 n ≠ .mute)
    (F' : Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq))) × Front ρ W (Staged ρ W) → ℝ≥0∞) :
    mean (each ρ.K fun k => out O m.k.A (m.share i a.S) (m.x.2 n) k (digitsAt G (tk, mu) k) ((pickedAt m.k.A G a (tk, mu)).2 k))
      (fun o => mean (piPMF (planAt O G (answered m n a (tk, mu) (pickedAt m.k.A G a (tk, mu)).1 o))) fun V =>
        F' (some (some fun k => ((o k).1, if (m.book.give n a (.inl (tk, mu)) (fun k => (o k).1)
            (pickedAt m.k.A G a (tk, mu)).1).Released a (.inl (tk, mu)) k then
            some (a.sum fun n' => update m.x.1.bares n (fun k => (o k).2) n' k) else none)),
          fillR (answered m n a (tk, mu) (pickedAt m.k.A G a (tk, mu)).1 o) V)) =
    mean (piPMF (planAt O G m)) fun V => mean (reply O .real (fillR m V) n tk mu i a (digitsAt G (tk, mu))
      (pickedAt m.k.A G a (tk, mu)).1 (pickedAt m.k.A G a (tk, mu)).2) F' := by
  obtain ⟨hs, hm, hi, hn, hu⟩ := may_facts ok h
  set c : Fin W.qC × Dig := (tk, mu)
  set x := (pickedAt m.k.A G a c).1
  set p := (pickedAt m.k.A G a c).2
  set u := digitsAt G c
  have hr (V : Fin W.qC × Dig → Option (Plan ρ)) : reply O .real (fillR m V) n tk mu i a u x p =
      (each ρ.K fun k => (p k).elim (pure false) fun y => flag ρ .real m.k.A y.c (m.share i a.S) ((m.x.2 n).cell O m.k.A k (u k))).map
        fun f => (some (some fun k => (f k, none)), fillR { m with book := m.book.note n (.inl c) f } V) := by
    have hf : ¬ (a.full (fillR m V).x.img tk).isSome := hfull
    unfold reply; rw [if_neg hf]; rfl
  have hl (o : Outs ρ) : planAt O G (answered m n a c x o) = planAt O G m := planOn_part hs hfull hn o
  have hq (o : Outs ρ) : m.book.give n a (.inl c) (fun k => (o k).1) x = m.book.note n (.inl c) (fun k => (o k).1) :=
    give_quiet (part_quiet ok h hfull hy _)
  have law : (each ρ.K fun k => out O m.k.A (m.share i a.S) (m.x.2 n) k (u k) (p k)).map (fun o k => (o k).1) =
      each ρ.K fun k => (p k).elim (pure false) fun y => flag ρ .real m.k.A y.c (m.share i a.S) ((m.x.2 n).cell O m.k.A k (u k)) := by
    rw [← each_pmf_map]
    refine congrArg (each ρ.K) (funext fun k => ?_)
    unfold out toss
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    cases p k with
    | none =>
      simp only [Option.map_none, Option.elim_none]
      refine (congrArg _ (funext fun z => ?_)).trans (PMF.bind_const _ _)
      exact PMF.pure_map _ _
    | some y =>
      simp only [Option.map_some, Option.elim_some]
      show _ = (member ρ .real m.k.A _ 0).bind fun z => Constants.flagLaw ρ.Z ρ.L ρ.lnMZ y.c (m.share i a.S) z.1
      exact congrArg _ (funext fun z => PMF.map_id _)
  simp only [hr, mean_map, hl]
  rw [mean_comm, ← law]
  simp only [mean_map]
  refine mean_congr _ fun V _ => mean_congr _ fun o _ => ?_
  have e1 : (fun k => ((o k).1, if (m.book.give n a (.inl c) (fun k => (o k).1) x).Released a (.inl c) k then
      some (a.sum fun n' => update m.x.1.bares n (fun k => (o k).2) n' k) else none)) = fun k => ((o k).1, none) :=
    funext fun k => by rw [if_neg (by rw [hq]; exact part_quiet ok h hfull hy _ k)]
  have e2 : fillR (answered m n a c x o) V = fillR { m with book := m.book.note n (.inl c) (fun k => (o k).1) } V := by
    simp only [fillR, answered, put, hq]
  rw [e1, e2]
end Rime.Mldsa87.Box.Late
