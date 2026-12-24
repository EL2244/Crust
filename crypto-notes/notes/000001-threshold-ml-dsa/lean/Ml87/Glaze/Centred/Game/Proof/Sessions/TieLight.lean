import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsTie
import Ml87.Glaze.Centred.Game.Proof.Sessions.SaneLight
-- A copy of `Glaze.Centred.Game.Proof.Sessions.TieLight` at the constants of ML-DSA-87.
/-! # Sessions: oracle calls, commands, Ready and calls of the check keep the tie -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {L : LeftSt Γ} {R : NowSt U Z} {id : B32}
  {p q : Pool Γ} {i : Party Γ.ρ}

theorem left_tag (L : LeftSt Γ) : leftOp U j g d a i (.tag id) L = .pure ((L.1.1.1.pools id).bind (·.tag), L) := by
  rw [left_op U j g d a i (.tag id) nofun]
  simp only [operate, lawWith_map]
  rw [link_ask g i (.tag id)]
  cases e : L.1.1.1.pools id <;> simp only [check, poolFor, Ask.pool, e, Option.elim, Pool.serve, map_pure, lawWith_pure, PMF.pure_map,
    update_eq_self]
  · rfl
  · rw [← e, update_eq_self, e]; rfl
theorem Tie.tag (T : Tie U Z d a K K' L R) (id) : (L.1.1.1.pools id).bind (·.tag) = (R.1.1.pools id).bind (·.tag) := by
  cases hp : L.1.1.1.pools id
  · rw [(T.pools id).1.1 hp]
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by rw [(T.pools id).1.2 e] at hp; cases hp
  rw [hq]; exact ((T.pools id).2 _ hp q hq).same.2.2.2.1
theorem tieAt0 : TieAt 0 := by
  intro Γ hρ U Z j g N d a K K' x hx
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rintro t L ⟨⟨s, m⟩, ⟨c, tr⟩, st⟩ H T
    refine Coupled.map ?_
    simp only [ruling, lawWith_map, lawWith_call, leftHost, nowHost, under, reading, watched, real, mid, midBare, low, tabled,
      bind_pure_comp, celled, lawWith_pure, PMF.pure_map]
    rw [show (pure (g x, L.2) : PMF _) = PMF.pure (g x, L.2) from rfl]
    simp only [PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, rfl, T⟩)
  · intro t L R H T
    refine Coupled.map ?_
    simp only [ruling, lawWith_map, lawWith_call]
    exact Coupled.map ((tie_ora (j := j) T z).mono (fun r r' e => e.imp_right fun e => ⟨e.1, rfl, e.2⟩) le_rfl le_rfl)
  · refine keepsTie_step U Z j g N d a K K' i run x fun t L R hi al H T => ?_
    rcases x with x | x
    · cases x <;> exact Coupled.pure (.inr ⟨rfl, T⟩)
    cases x <;> try cases hx
    rename_i id
    simp only [control]
    split
    · rw [op, lawWith_call_seq, lawWith_call_seq, left_tag, now_tag, PMF.pure_bind, PMF.pure_bind, T.tag]
      exact Coupled.pure (.inr ⟨rfl, T⟩)
    · exact Coupled.pure (.inr ⟨rfl, T⟩)
  · exact fun t L R H T => Coupled.map (Coupled.pure (.inr ⟨rfl, rfl, T⟩))
  · cases hx

/-! ## The check -/
theorem low_deal {c : Core U Z} {tr st n S} (ne : (S \ U.1).Nonempty) : lowHost U Z g N d a (.deal id n S B) ((c, tr), st) =
    (shareLaw S B fun _ => none).bind fun x => (Common.unif (Party Γ.ρ → Score)).map fun junk =>
      let u l := if l ∈ S ∩ U.1 then x.vector l else junk l; let known l := if l ∈ S ∩ U.1 then some (u l) else none
      (u, (c, ⟨update tr.law (.coin id n) (some (shareLaw S B known)), update tr.read (id, n) known⟩), update st (.coin id n) (some x)) := by
  simp only [under, celled, if_pos ne, cellOp, lawWith_call_seq, now, PMF.bind_map, PMF.map_bind, comp_def, update_self, Option.elim_some,
    lawWith_pure, PMF.pure_map, update_idem]
  rfl
theorem sharing_sum {S : Finset (Party Γ.ρ)} (ne : S.Nonempty) (E : Score) :
    ∀ u ∈ (given (Common.unif (Party Γ.ρ → Score)) fun u => ∑ l ∈ S, u l = E).support, ∑ l ∈ S, u l = E := fun u hu =>
  let ⟨i, hi⟩ := ne
  given_passes (event_ne_zero_iff.2 ⟨Pi.single i E, by simp [hi], PMF.mem_support_uniformOfFintype _⟩) hu
section
variable (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (hp : p ∈ L.1.1.1.pools id)
  (hq : q ∈ R.1.1.pools id)
include T H hT hp hq
theorem Tie.twistCell {n} (ht : q.tag ≠ none) (hn : n < q.order.size) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = L.2 ∧
        Tie U Z d a K K' (L.put id { p with twists := r.1.2 }) (R.put id { q with twists := r'.1.2 } r'.2)) 1 0
      (lawWith (tabled g) (cell p.twists n (sample (tossed Γ.ρ Γ.R))) L.2)
      (lawWith (lowHost U Z g N d a) (cell q.twists n (tossNow U Z j R.1.1 id q n)) R.2) := by
  have h := (T.pools id).2 p hp q hq
  rw [law_cell, law_cell, h.same.2.2.2.2]
  cases e : q.twists n <;> simp only [Option.elim]
  · have free := H.free hT hq ht hn e
    rw [show R.2 = ((R.2.1.1, R.2.1.2), R.2.2) from rfl, law_toss ((H.pools id q hq).team hT ht) free, lawWith_sample]
    refine Coupled.map (Coupled.map ((Coupled.refl _).mono (fun ω _ e' => e' ▸ ⟨rfl, rfl, ?_⟩) le_rfl le_rfl))
    exact T.plain hp hq (Grown.update _ _ fun z hz => by rw [free.1] at hz; cases hz) ⟨h.same.1, h.same.2.1, h.same.2.2.1, h.same.2.2.2.1, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ h.entries h.proved (fun _ _ => ⟨fun h => h, rfl⟩)
      (fun m w hm => (update_off fun c => by rw [c, e] at hm; cases hm).trans hm) fun _ _ _ _ _ _ h => h
  · refine Coupled.pure ⟨rfl, rfl, ?_⟩
    dsimp only
    rw [← h.same.2.2.2.2, left_put_same hp, h.same.2.2.2.2, NowSt.put, put_same hq]; exact T
theorem Tie.shareCell {n} (hn : n < q.order.size) :
    Coupled (fun r r' => (∀ l ∈ p.set ∩ U.1, r'.1.1 l = r.1.1 l) ∧ r.2 = L.2 ∧
        Tie U Z d a K K' (L.put id { p with shares := r.1.2 }) (R.put id { q with shares := r'.1.2 } r'.2)) 1 0
      (lawWith (tabled g) (cell p.shares n (sample (sharing p.set p.order.row))) L.2)
      (lawWith (lowHost U Z g N d a) (cell q.shares n (low (.deal id n q.set q.order))) R.2) := by
  have h := (T.pools id).2 p hp q hq
  have ok := H.pools id q hq
  rw [show (low (.deal id n q.set q.order) : OnLow U Z (Party Γ.ρ → Score)) = low (.deal id n p.set p.order) by
    rw [h.same.1, h.same.2.1], law_cell, law_cell]
  rcases e' : q.shares n with _ | u'
  swap
  · obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 fun c => by rw [(h.shares n).1.1 c] at e'; cases e'
    rw [e]
    refine Coupled.pure ⟨((h.shares n).2 u e u' e').1, rfl, ?_⟩
    dsimp only
    rw [left_put_same hp, NowSt.put, put_same hq]; exact T
  have e := (h.shares n).1.2 e'
  have ne : (p.set \ U.1).Nonempty := h.same.1 ▸ hidden_in (U := U) hT ok.size.1
  have unsent (l) : R.1.1.sent (id, n) l = none := by_contra fun c => by
    obtain ⟨q', hq', b, m, e₁, hv⟩ := H.sent id n l c
    obtain rfl := Option.mem_unique hq hq'
    obtain ⟨rfl, hm⟩ := e₁
    obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 ((H.made_tag (H.view_made hv) hq).2.2.2.2 m hm)
    obtain ⟨z, -, z'⟩ := ok.slots b m ω hm hω
    exact ((z'.scored l).2.2 ((z'.scored l).1.2 c)).2 e'
  rw [e, low, lawWith_call, lawWith_sample, show R.2 = ((R.2.1.1, R.2.1.2), R.2.2) from rfl, low_deal ne]
  simp only [Option.elim_none, shareLaw, sharing, PMF.bind_bind, PMF.bind_map, PMF.map_comp, reduceCtorEq, false_imp_iff, implies_true,
    and_true]
  refine Coupled.map (coupled_same _ fun E _ => ?_)
  rw [← PMF.bind_pure (given _ _)]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine coupled_same _ fun u hu => coupled_map_right (coupled_of_supports fun u₁ h₁ junk _ => ?_)
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₁
  refine ⟨fun l hl => if_pos hl, rfl, T.repool (fun i => ⟨_, rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (.refl _)
    (fun x hx _ => ⟨update_off (hx n), update_off (hx n)⟩) (fun id' c m => update_off fun e => c (by cases e; rfl))
    ⟨h.same, h.entries, h.proved, fun m => ?_, fun i hi hu b hb m hm => (h.draws i hi hu b hb m hm).frame rfl rfl rfl (fun _ h => h) rfl rfl
      rfl rfl rfl (.refl _) (update_off (i := Name.coin id n) (i' := .draw ..) nofun) (update_off (i := Name.coin id n) (i' := .draw ..) nofun)⟩
      (fun _ _ _ _ _ _ e => ⟨q, hq, rfl, e⟩) fun _ h₀ => (congrArg Pool.order (Option.mem_unique hq h₀) :)⟩
  by_cases c : m = n
  swap
  · have c' : Name.coin (Γ := Γ) id m ≠ .coin id n := fun e => c (by cases e; rfl)
    exact (h.shares m).frame rfl rfl (update_off c) (update_off c) rfl rfl (.refl _) (update_off c') (update_off c')
      (update_off fun e => c (Prod.mk.inj e).2)
  subst c
  refine ⟨by simp, fun v hv v' hv' => ?_⟩
  obtain rfl := Option.some.inj (update_on.symm.trans hv)
  obtain rfl := Option.some.inj (update_on.symm.trans hv')
  refine ⟨fun l hl => if_pos hl, fun l x e => by simp [unsent] at e, fun _ => ⟨E, by simp only [update_self],
    sharing_sum (ne.mono sdiff_subset) _ _ hu, by simp only [update_self]; rfl, fun l => ?_⟩⟩
  simp only [update_self, unsent, ne_eq, not_true, or_false]
  split_ifs <;> rfl
end
theorem Tie.serve {x : Ask Γ} (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T')
    (hp : p ∈ L.1.1.1.pools x.pool) (hq : q ∈ R.1.1.pools x.pool) {caller} (hc : ∀ i ∈ caller, i ∈ U.1) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.2 = L.2 ∧ Tie U Z d a K K' (L.put x.pool r.1.2) (R.put x.pool r'.1.2 r'.2)) 1 0
      (lawWith (tabled g) (p.serve (sample (Common.unif _)) (fun _ _ => sample (tossed Γ.ρ Γ.R)) (fun p => sample (sharing p.set p.order.row))
        caller x) L.2)
      (lawWith (lowHost U Z g N d a) (q.serve (sample (Common.unif _)) (tossNow U Z j R.1.1 x.pool) (dealNow U Z x) caller x) R.2) := by
  have h := (T.pools _).2 p hp q hq
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.same
  have T₀ : Tie U Z d a K K' (L.put x.pool p) (R.put x.pool q R.2) := by rw [left_put_same hp, NowSt.put, put_same hq]; exact T
  have same := Coupled.pure (Rel := fun (r : (x.Ans × Pool Γ) × Table Γ) (r' : (x.Ans × Pool Γ) × LowSt U Z) => r.1.1 = r'.1.1 ∧
    r.2 = L.2 ∧ Tie U Z d a K K' (L.put x.pool r.1.2) (R.put x.pool r'.1.2 r'.2)) (a := ((x.refuse, p), L.2)) (b := ((x.refuse, q), R.2))
    ⟨rfl, rfl, T₀⟩
  cases x with
  | tag id => cases caller <;> exact Coupled.pure ⟨s4, rfl, T₀⟩
  | check id y => cases caller <;> exact Coupled.pure ⟨by simp only [ne_eq, (h.proved y).2], rfl, T₀⟩
  | twist id n =>
    have e {M : Type → Type 1} [Monad M] (f tossing dealing) (p : Pool Γ) : p.serve (M := M) f tossing dealing caller (.twist id n) =
      if p.tag ≠ none ∧ n < p.order.size then (fun r => (some r.1, { p with twists := r.2 })) <$> cell p.twists n (tossing p n)
      else pure (none, p) := by cases caller <;> rfl
    rw [e, e]
    by_cases ok : q.tag ≠ none ∧ n < q.order.size
    · rw [if_pos ok, if_pos (by rwa [s4, s2]), lawWith_map, lawWith_map]
      exact Coupled.map ((T.twistCell H hT hp hq ok.1 ok.2).mono (fun r r' e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
    · rw [if_neg ok, if_neg (by rwa [s4, s2])]; exact same
  | share id n =>
    rcases caller with _ | i
    · exact same
    dsimp only [Pool.serve]
    by_cases ok : i ∈ q.joined ∧ n < q.order.size
    · rw [if_pos ok, if_pos (by rwa [s3, s2]), lawWith_map, lawWith_map]
      exact Coupled.map ((T.shareCell H hT hp hq ok.2).mono (fun r r' e => ⟨congrArg some (e.1 i
        (mem_inter.2 ⟨s1 ▸ (H.pools _ q hq).size.2.2 ok.1, hc i rfl⟩)).symm, e.2⟩) le_rfl le_rfl)
    · rw [if_neg ok, if_neg (by rwa [s3, s2])]; exact same
  | join id S B =>
    rcases caller with _ | i
    · exact same
    dsimp only [Pool.serve]
    by_cases ok : q.set = S ∧ q.order = B ∧ i ∈ S ∧ i ∉ q.joined
    · rw [if_pos ok, if_pos (by rwa [s1, s2, s3])]
      exact Coupled.pure ⟨rfl, rfl, T.plain hp hq (.refl _) ⟨s1, s2, congrArg (insert i) s3, s4, s5⟩ ⟨rfl, rfl, rfl, rfl⟩ h.entries h.proved
        (fun l hl => ⟨fun e => (mem_insert.1 e).resolve_left fun e => hl (e ▸ hc i rfl), rfl⟩) (fun _ _ h => h) fun _ _ _ _ _ _ h => h⟩
    · rw [if_neg ok, if_neg (by rwa [s1, s2, s3])]; exact same
  | enter id en =>
    rcases caller with _ | i
    · exact same
    dsimp only [Pool.serve]
    by_cases ok : i ∈ q.joined ∧ q.entries i = none
    · rw [if_pos ok, if_pos (by rwa [s3, (h.entries i).2])]
      refine Coupled.pure ⟨rfl, rfl, T.plain hp hq (.refl _) h.same ⟨rfl, rfl, rfl, rfl⟩ (fun l => ?_) h.proved
        (fun l hl => ⟨fun e => e, update_off fun (e : l = i) => hl (e ▸ hc i rfl)⟩) (fun _ _ h => h) fun _ _ _ _ _ _ h => h⟩
      by_cases e : l = i
      · simp [e]
      · simpa [e] using h.entries l
    · rw [if_neg ok, if_neg (by rwa [s3, (h.entries i).2])]; exact same
  | toss id =>
    rcases caller with _ | i
    swap
    · exact same
    dsimp only [Pool.serve]
    by_cases ok : q.tag = none ∧ ∀ l ∈ q.set, q.entries l ≠ none
    · rw [if_pos ok, if_pos (by simpa only [s4, s1, ne_eq, (h.entries _).2] using ok), lawWith_map, lawWith_map, lawWith_sample,
        lawWith_sample]
      exact Coupled.map (Coupled.map ((Coupled.refl _).mono (fun v _ e => e ▸ ⟨rfl, rfl, T.plain hp hq (.refl _) ⟨s1, s2, s3, rfl, s5⟩
        ⟨rfl, rfl, rfl, rfl⟩ h.entries h.proved (fun _ _ => ⟨fun e => e, rfl⟩) (fun _ _ h => h) fun _ _ _ _ _ _ h => h⟩) le_rfl le_rfl))
    · rw [if_neg ok, if_neg (by simpa only [s4, s1, ne_eq, (h.entries _).2] using ok)]; exact same
  | prove id n ct ch o ρ =>
    rcases caller with _ | i
    · exact same
    have hi := hc i rfl
    dsimp only [Pool.serve]
    by_cases ok : q.tag ≠ none ∧ i ∈ q.set ∧ n < q.order.size
    swap
    · rw [if_neg ok, if_neg (by rwa [s4, s1, s2])]; exact same
    rw [if_pos ok, if_pos (by rwa [s4, s1, s2]), lawWith_seq, lawWith_seq]
    refine coupled_bind (coupled_right (T.twistCell H hT hp hq ok.1 ok.2.2) (H.twistCell hT hq ok.1 ok.2.2))
      fun ⟨w, T₁⟩ ⟨w', u⟩ ⟨⟨e₁, e₂, T₁'⟩, _, _, _, H₁, _⟩ => ?_
    dsimp only at e₁ e₂ T₁' H₁; subst e₁ e₂
    rw [lawWith_seq, lawWith_seq]
    refine coupled_bind (T₁'.shareCell H₁ hT left_put_mem put_mem ok.2.2) fun ⟨E, T₂⟩ ⟨E', u'⟩ ⟨e₁, e₂, T₂'⟩ => ?_
    dsimp only at e₁ e₂ T₂'; subst e₂
    rw [left_put_put, now_put_put] at T₂'
    rw [← (h.entries i).1 hi, e₁ i (mem_inter.2 ⟨s1 ▸ ok.2.1, hi⟩), show Γ.row q.order.row = Γ.row p.order.row by rw [s2]]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    dsimp only
    split_ifs
    swap
    · exact T₂'
    have := T₂'.plain left_put_mem put_mem (p' := { p with twists := w.2, shares := E.2, proved := update p.proved (n, i, ct, ch, o) (some ρ) })
      (q' := { q with twists := w.2, shares := E'.2, proved := update q.proved (n, i, ct, ch, o) (some ρ) }) (.refl _) ⟨s1, s2, s3, s4, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ h.entries (fun y => ?_) (fun _ _ => ⟨fun e => e, rfl⟩) (fun _ _ h => h) fun m l ct' ch' o' e e' c =>
        e' ((update_off fun c => (H.bare _ _ _ e).1 (by cases c; exact hi)).trans c)
    · rwa [left_put_put, now_put_put] at this
    by_cases c : y = (n, i, ct, ch, o)
    · simp [c]
    · simpa [c] using h.proved y
theorem tieAt1 : TieAt 1 := by
  intro Γ hρ U Z j g N d a K K' x hx
  have hT := rows_T hρ
  rcases x with _ | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
  any_goals cases hx
  · cases x <;> cases hx
  intro t L R H T
  refine Coupled.map ?_
  simp only [ruling]
  split_ifs with e
  swap
  · exact Coupled.pure (.inr ⟨rfl, rfl, T⟩)
  simp only [lawWith_map, lawWith_call, leftHost, nowHost, under, reading, watched, real, mid, midBare, bind_pure_comp, PMF.map_comp,
    midCheck_eq, check]
  refine Coupled.map ?_
  rcases T.poolFor x with ⟨h1, h2⟩ | ⟨p, h1, q, h2, T₁⟩
  · rw [h1, h2]; exact Coupled.pure (.inr ⟨rfl, rfl, T⟩)
  rw [show poolFor _ _ = _ from h1, show poolFor _ _ = _ from h2, Option.elim_some, Option.elim_some, lawWith_map, lawWith_map]
  refine Coupled.map ((T₁.serve (H.poolFor hT h2) hT left_put_mem put_mem e).mono (fun r r' ⟨e₁, e₂, T₂⟩ => .inr ⟨congrArg some e₁, rfl, ?_⟩)
    le_rfl le_rfl)
  rw [left_put_put, now_put_put] at T₂
  simp only [comp_apply, e₂]; exact T₂

end Glaze.Game.Sess
