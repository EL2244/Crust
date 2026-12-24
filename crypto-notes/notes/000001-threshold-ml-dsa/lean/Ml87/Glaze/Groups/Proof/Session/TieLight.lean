import Ml87.Glaze.Groups.Proof.Session.StepsTie
import Ml87.Glaze.Groups.Proof.Session.SaneLight
-- A copy of `Ml87.Glaze.Joined.Proof.Session.TieLight` for keys on small groups.
/-! # Sessions: oracle calls, commands, Ready and calls of the check keep the tie -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {L : LeftSt Γ} {R : NowSt U Z} {id : Sid}
  {p q : Pool Γ} {i : Party Γ.ρ}

theorem left_tag (L : LeftSt Γ) : leftOp U j g d a i (.tag id) L = .pure ((L.1.1.1.pools id).bind (·.tossed.map (·.tag)), L) := by
  rw [left_op U j g d a i (.tag id) nofun, ← tag_map]
  simp only [operate, lawWith_map]
  rw [link_ask g i (.tag id)]
  cases e : L.1.1.1.pools id <;> simp only [check, poolFor, Ask.pool, e, Option.elim, Pool.serve, map_pure, lawWith_pure, PMF.pure_map,
    update_eq_self]
  · rfl
  · rw [← e, update_eq_self, e]; rfl
theorem Tie.tag (T : Tie U Z d a K K' L R) (id) :
    (L.1.1.1.pools id).bind (·.tossed.map (·.tag)) = (R.1.1.pools id).bind (·.tossed.map (·.tag)) := by
  cases hp : L.1.1.1.pools id
  · rw [(T.pools id).1.1 hp]
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by rw [(T.pools id).1.2 e] at hp; cases hp
  rw [hq]; exact congrArg (Option.map _) ((T.pools id).2 _ hp q hq).same.2.2.2.1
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
theorem low_deal {c : Core U Z} {tr st n J due} (ne : (J \ U.1).Nonempty) : lowHost U Z g N d a (.deal id n J due B) ((c, tr), st) =
    (shareLaw (J, due) B fun _ => none).bind fun x => (Common.unif (Party Γ.ρ → Score)).map fun junk =>
      let u l := if l ∈ J ∩ U.1 then x.vector l else junk l; let known l := if l ∈ J ∩ U.1 then some (u l) else none
      (u, (c, ⟨update tr.law (.coin id n) (some (shareLaw (J, due) B known)), update tr.dealt (id, n) (J, due), update tr.read (id, n) known⟩),
        update st (.coin id n) (some x)) := by
  simp only [under, celled, if_pos ne, cellOp, lawWith_call_seq, now, PMF.bind_map, PMF.map_bind, comp_def, update_self, Option.elim_some,
    lawWith_pure, PMF.pure_map, update_idem]
  rfl
theorem sharing_sum {S : Finset (Party Γ.ρ)} (ne : S.Nonempty) (E : Score) :
    ∀ u ∈ (given (Common.unif (Party Γ.ρ → Score)) fun u => ∑ l ∈ S, u l = E).support, ∑ l ∈ S, u l = E := fun u hu =>
  let ⟨i, hi⟩ := ne
  given_passes (event_ne_zero_iff.2 ⟨Pi.single i E, by simp [hi], PMF.mem_support_uniformOfFintype _⟩) hu
/-- The pool of the simulator differs from the real one in entries, shares and proofs alone. -/
theorem PoolTie.form {V s c tr st} (h : PoolTie U Z d a V s c tr st id p q) : ∃ en sh pr, q = { p with entries := en, shares := sh, proved := pr } :=
  ⟨q.entries, q.shares, q.proved, by obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.same; rw [s1, s2, s3, s4, s5, s6]⟩
section
variable (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (hp : p ∈ L.1.1.1.pools id)
  (hq : q ∈ R.1.1.pools id)
include T hp hq
/-- More tosses on both sides. -/
theorem Tie.spun {tw c'} (hc : Grown R.2.1.1 c') (ext : ∀ m w, p.spins m = some w → tw m = some w) :
    Tie U Z d a K K' (L.put id { p with spins := tw }) (R.put id { q with spins := tw } ((c', R.2.1.2), R.2.2)) :=
  have h := (T.pools id).2 p hp q hq
  T.plain hp hq hc ⟨h.same.1, h.same.2.1, h.same.2.2.1, h.same.2.2.2.1, rfl, h.same.2.2.2.2.2⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
    h.entries h.proved (fun _ _ => ⟨fun h => h, rfl⟩) (h.same.2.2.2.2.1 ▸ ext) fun _ h => h
theorem Tie.spinCell (b) : Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = L.2 ∧
        Tie U Z d a K K' (L.put id { p with spins := r.1.2 }) (R.put id { q with spins := r'.1.2 } r'.2)) 1 0
      (lawWith (tabled g) (cell p.spins b (sample (indep fun _ => spinning Γ.R p.order.K))) L.2)
      (lawWith (lowHost U Z g N d a) (cell q.spins b (tossing U Z j id q b)) R.2) := by
  have h := (T.pools id).2 p hp q hq
  rw [law_cell, law_cell, ← h.same.2.2.2.2.1]
  cases e : p.spins b <;> simp only [Option.elim]
  · obtain ⟨F, hF, toss⟩ := low_tossing U Z j g N d a R.2.1.1 R.2.1.2 R.2.2 id q b
    rw [show R.2 = ((R.2.1.1, R.2.1.2), R.2.2) from rfl, toss, lawWith_sample, show indep (fun _ => spinning Γ.R p.order.K) = Joined.spun _ Γ.R q.order.K by rw [h.same.2.1]; rfl]
    refine Coupled.map (Coupled.map ((Coupled.refl _).mono (fun ω _ e' => e' ▸ ⟨rfl, rfl, ?_⟩) le_rfl le_rfl))
    exact T.spun hp hq (tw := update p.spins b (some ω)) (hF ω) fun m w hm => (update_off fun c => by rw [c, e] at hm; cases hm).trans hm
  · exact Coupled.pure ⟨rfl, rfl, T.spun hp hq (.refl _) fun _ _ h => h⟩
include H hT
theorem Tie.shareCell {n τ} (ht : p.tossed = some τ) :
    Coupled (fun r r' => (∀ l ∈ p.joined ∩ U.1, r'.1.1 l = r.1.1 l) ∧ r.2 = L.2 ∧
        Tie U Z d a K K' (L.put id { p with shares := r.1.2 }) (R.put id { q with shares := r'.1.2 } r'.2)) 1 0
      (lawWith (tabled g) (cell p.shares n (sample (p.sharing τ n))) L.2)
      (lawWith (lowHost U Z g N d a) (cell q.shares n (dealNow U Z id q τ n)) R.2) := by
  have h := (T.pools id).2 p hp q hq
  have ok := H.pools id q hq
  rw [show dealNow U Z id q τ n = low (.deal id n p.joined (τ.due n) p.order) by rw [h.same.2.1, h.same.2.2.1]; rfl, law_cell, law_cell]
  rcases e' : q.shares n with _ | u'
  swap
  · obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 fun c => by rw [(h.shares n).1.1 c] at e'; cases e'
    rw [e]
    refine Coupled.pure ⟨((h.shares n).2 u e u' e' τ ht).1, rfl, ?_⟩
    dsimp only
    rw [left_put_same hp, NowSt.put, put_same hq]; exact T
  have e := (h.shares n).1.2 e'
  have ne : (p.joined \ U.1).Nonempty := let ⟨l, h1, h2⟩ := exists_hidden (U := U) hT ok.size.1
    ⟨l, mem_sdiff.2 ⟨h.same.2.2.1 ▸ ok.joinedOf (by rw [← h.same.2.2.2.1, ht]; nofun) h1 h2, h2⟩⟩
  have unsent (l) : R.1.1.sent (id, n) l = none := by_contra fun c => by
    obtain ⟨q', hq', b, m, e₁, hv⟩ := H.sent id n l c
    obtain rfl := Option.mem_unique hq hq'
    obtain ⟨rfl, hm⟩ := e₁
    obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 (H.made_tag (H.view_made hv) hq).2.2.2.2
    obtain ⟨z, -, z'⟩ := ok.blocks b ω hω
    exact (((z'.slots m hm).scored l).2.2 (((z'.slots m hm).scored l).1.2 c)).2 e'
  rw [e, low, lawWith_call, lawWith_sample, show R.2 = ((R.2.1.1, R.2.1.2), R.2.2) from rfl, low_deal ne]
  simp only [Option.elim_none, shareLaw, Pool.sharing, PMF.bind_bind, PMF.bind_map, PMF.map_comp, reduceCtorEq, false_imp_iff, implies_true,
    and_true]
  refine Coupled.map (coupled_same _ fun E _ => ?_)
  rw [← PMF.bind_pure (given _ _)]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine coupled_same _ fun u hu => coupled_map_right (coupled_of_supports fun u₁ h₁ junk _ => ?_)
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₁
  refine ⟨fun l hl => if_pos hl, rfl, T.repool (fun i => ⟨_, rfl, fun _ _ => rfl⟩) (.refl _)
    (fun x hx _ => ⟨update_off (hx n), update_off (hx n)⟩)
    (fun id' c m => ⟨update_off fun e => c (by cases e; rfl), update_off fun e => c (by cases e; rfl)⟩)
    ⟨h.same, h.entries, h.proved, fun m => ?_, fun i hi hu b hb m hm => (h.draws i hi hu b hb m hm).frame rfl rfl rfl (fun _ h => h) rfl rfl
      rfl rfl (.refl _) (update_off (i := Name.coin id n) (i' := .draw ..) nofun) (update_off (i := Name.coin id n) (i' := .draw ..) nofun)⟩
    fun _ h₀ => Option.mem_unique hq h₀ ▸ ⟨rfl, rfl, fun _ h => h⟩⟩
  by_cases c : m = n
  swap
  · have c' : Name.coin (Γ := Γ) id m ≠ .coin id n := fun e => c (by cases e; rfl)
    exact (h.shares m).frame rfl rfl rfl rfl (update_off c) (update_off c) rfl (.refl _) (update_off c') (update_off c')
      (update_off fun e => c (Prod.mk.inj e).2) (update_off fun e => c (Prod.mk.inj e).2)
  subst c
  refine ⟨by simp, fun v hv v' hv' τ' hτ => ?_⟩
  obtain rfl := Option.some.inj (update_on.symm.trans hv)
  obtain rfl := Option.some.inj (update_on.symm.trans hv')
  obtain rfl := Option.some.inj (ht.symm.trans hτ)
  refine ⟨fun l hl => if_pos hl, fun l x e => by simp [unsent] at e, fun _ => ⟨E, by simp only [update_self],
    sharing_sum (ne.mono sdiff_subset) _ _ hu, by simp only [update_self], by simp only [update_self]; rfl, fun l => ?_⟩⟩
  simp only [update_self, unsent, ne_eq, not_true, or_false]
  split_ifs <;> rfl
end
/-- Both sides see the same false totals. -/
theorem PoolTie.off {V s c tr st} (h : PoolTie U Z d a V s c tr st id p q) (hid : ∀ l ∉ U.1, l ∉ q.joined → q.entries l = none) (o : Off q) : Off p := by
  obtain ⟨en, sh, pr, rfl⟩ := h.form
  have e (τ n) : gap { p with entries := en, shares := sh, proved := pr } τ n = gap p τ n := by
    refine congrArg (· - _) (sum_congr rfl fun l hl => ?_)
    by_cases c : l ∈ U.1
    · rw [(h.entries l).1 c]
    · have := hid l c (mem_sdiff.1 hl).2
      rw [(h.entries l).2.2 this, this]
  simpa only [Off, e] using o
theorem Tie.serve {x : Ask Γ} (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T')
    (hp : p ∈ L.1.1.1.pools x.pool) (hq : q ∈ R.1.1.pools x.pool) {caller} (hc : ∀ i ∈ caller, i ∈ U.1) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.2 = L.2 ∧ Tie U Z d a K K' (L.put x.pool r.1.2) (R.put x.pool r'.1.2 r'.2) ∧
        (OffAfter (R.1.1.put x.pool r'.1.2) x → Off r.1.2)) 1 0
      (lawWith (tabled g) (p.serve sample (fun p _ => sample (indep fun _ => spinning Γ.R p.order.K)) (fun p τ n => sample (p.sharing τ n))
        caller x) L.2)
      (lawWith (lowHost U Z g N d a) (q.serve sample (tossing U Z j x.pool) (dealNow U Z x.pool) caller x) R.2) := by
  have h := (T.pools _).2 p hp q hq
  have Q := H.pools _ q hq
  obtain ⟨en, sh, pr, rfl⟩ := h.form
  have T₀ : Tie U Z d a K K' (L.put x.pool p) (R.put x.pool { p with entries := en, shares := sh, proved := pr } R.2) := by
    rw [left_put_same hp, NowSt.put, put_same hq]; exact T
  have same (v) := Coupled.pure (Rel := fun (r : (x.Ans × Pool Γ) × Table Γ) (r' : (x.Ans × Pool Γ) × LowSt U Z) => r.1.1 = r'.1.1 ∧
    r.2 = L.2 ∧ Tie U Z d a K K' (L.put x.pool r.1.2) (R.put x.pool r'.1.2 r'.2) ∧ (OffAfter (R.1.1.put x.pool r'.1.2) x → Off r.1.2))
    (a := ((v, p), L.2)) (b := ((v, { p with entries := en, shares := sh, proved := pr }), R.2))
    ⟨rfl, rfl, T₀, by cases x <;> first | exact False.elim | exact fun ⟨_, e, o⟩ => by cases Option.mem_unique e put_mem; exact absurd o Q.even⟩
  have unshared (ht : p.tossed = none) (n) (c : p.shares n ≠ none) : False := (Q.range.2 n (mt (h.shares n).1.2 c)).1 ht
  cases x with
  | tag id => cases caller <;> exact same _
  | link id y => cases caller <;> exact same _
  | check id y => cases caller <;> exact Coupled.pure ⟨by simp only [ne_eq, (h.proved y).2], rfl, T₀, False.elim⟩
  | spin id n =>
    have e {M : Type → Type 1} [Monad M] (f tossing dealing) (p : Pool Γ) : p.serve (M := M) f tossing dealing caller (.spin id n) =
      if p.tossed ≠ none ∧ n < p.order.blocks then (fun r => (some r.1, { p with spins := r.2 })) <$> cell p.spins n (tossing p n)
      else pure (none, p) := by cases caller <;> rfl
    rw [e, e]
    by_cases ok : p.tossed ≠ none ∧ n < p.order.blocks
    · rw [if_pos ok, if_pos ok, lawWith_map, lawWith_map]
      exact Coupled.map ((T.spinCell hp hq n).mono (fun r r' e => ⟨by rw [e.1], e.2.1, e.2.2, False.elim⟩) le_rfl le_rfl)
    · rw [if_neg ok, if_neg ok]; exact same _
  | share id n =>
    rcases caller with _ | i
    · exact same _
    by_cases ht : p.tossed = none
    · rw [serve_share_none ht, serve_share_none (by exact ht)]; exact same _
    obtain ⟨τ, ht⟩ := Option.ne_none_iff_exists'.1 ht
    rw [serve_share ht, serve_share (τ := τ) (by exact ht)]
    by_cases ok : i ∈ p.joined ∧ n < p.order.size
    · rw [if_pos ok, if_pos ok, lawWith_map, lawWith_map]
      exact Coupled.map ((T.shareCell H hT hp hq ht).mono (fun r r' e => ⟨congrArg some (e.1 i
        (mem_inter.2 ⟨ok.1, hc i rfl⟩)).symm, e.2.1, e.2.2, False.elim⟩) le_rfl le_rfl)
    · rw [if_neg ok, if_neg ok]; exact same _
  | join id S B =>
    rcases caller with _ | i
    · exact same _
    dsimp only [Pool.serve]
    by_cases ok : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined ∧ en i = none
    · rw [if_pos ok, if_pos (by rwa [(h.entries i).2])]
      exact Coupled.pure ⟨rfl, rfl, T.plain hp hq (.refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
        (fun n c => (unshared (by_contra fun c => Q.entries.2 c i (ok.1 ▸ ok.2.2.1) ok.2.2.2.2) n c).elim) h.entries h.proved
        (fun l hl => ⟨fun e => (mem_insert.1 e).resolve_left fun e => hl (e ▸ hc i rfl), rfl⟩) (fun _ _ h => h) fun _ h => h, False.elim⟩
    · rw [if_neg ok, if_neg (by rwa [(h.entries i).2])]; exact same _
  | enter id e =>
    rcases caller with _ | i
    · exact same _
    dsimp only [Pool.serve]
    by_cases ok : i ∈ p.set ∧ en i = none
    · rw [if_pos ok, if_pos (by rwa [(h.entries i).2])]
      refine Coupled.pure ⟨rfl, rfl, T.plain hp hq (.refl _) h.same ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) (fun l => ?_) h.proved
        (fun l hl => ⟨fun e => e, update_off fun (e : l = i) => hl (e ▸ hc i rfl)⟩) (fun _ _ h => h) fun _ h => h, False.elim⟩
      by_cases e : l = i
      · simp [e]
      · simpa [e] using h.entries l
    · rw [if_neg ok, if_neg (by rwa [(h.entries i).2])]; exact same _
  | toss id due due' =>
    rcases caller with _ | i
    swap
    · exact same _
    dsimp only [Pool.serve]
    by_cases ok : p.tossed = none ∧ ∀ l ∈ p.set, en l ≠ none
    · rw [if_pos ok, if_pos (by simpa only [ne_eq, (h.entries _).2] using ok), lawWith_map, lawWith_map, lawWith_sample, lawWith_sample]
      refine Coupled.map (Coupled.map ((Coupled.refl _).mono (fun v _ e => e ▸ ?_) le_rfl le_rfl))
      have := T.plain hp hq (p' := { p with tossed := some ⟨v.1, v.2, due, due'⟩ })
        (q' := { p with entries := en, shares := sh, proved := pr, tossed := some ⟨v.1, v.2, due, due'⟩ }) (.refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl⟩ (fun n c => (unshared ok.1 n c).elim) h.entries h.proved (fun _ _ => ⟨fun e => e, rfl⟩) (fun _ _ h => h) fun _ h => h
      refine ⟨rfl, rfl, this, fun ⟨_, e, o⟩ => ?_⟩
      cases Option.mem_unique e put_mem
      exact ((this.pools _).2 _ left_put_mem _ put_mem).off (fun l hl c => by_contra fun e => c ((Q.hidden l hl).1.2 e)) o
    · rw [if_neg ok, if_neg (by simpa only [ne_eq, (h.entries _).2] using ok)]; exact same _
  | name id u =>
    rcases caller with _ | i
    swap
    · exact same _
    dsimp only [Pool.serve]
    split_ifs
    · exact Coupled.pure ⟨rfl, rfl, T.plain hp hq (.refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) h.entries h.proved
        (fun _ _ => ⟨fun e => e, rfl⟩) (fun _ _ h => h) fun _ h => h, False.elim⟩
    · exact same _
  | prove id y ρ =>
    rcases caller with _ | i
    · exact same _
    have hi := hc i rfl
    by_cases no : p.tossed = none ∨ ¬ (y.who = i ∧ i ∈ p.set ∧ y.n < p.order.size)
    · rw [serve_prove_no y ρ no, serve_prove_no y ρ (by exact no)]; exact same _
    obtain ⟨ht, ok⟩ := not_or.1 no
    obtain ⟨rfl, ok⟩ := not_not.1 ok
    obtain ⟨τ, eτ⟩ := Option.ne_none_iff_exists'.1 ht
    rw [serve_prove eτ y ρ ok, serve_prove (τ := τ) (by exact eτ) y ρ (by exact ok), lawWith_seq, lawWith_seq]
    refine coupled_bind (coupled_right (T.spinCell hp hq _) (H.spinCell hT hq ht (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ ok.2))))
      fun ⟨w, T₁⟩ ⟨w', u⟩ ⟨⟨e₁, e₂, T₁'⟩, _, _, _, H₁, _⟩ => ?_
    dsimp only at e₁ e₂ T₁' H₁; subst e₁ e₂
    rw [lawWith_seq, lawWith_seq]
    refine coupled_bind (T₁'.shareCell H₁ hT left_put_mem put_mem eτ) fun ⟨E, T₂⟩ ⟨E', u'⟩ ⟨e₁, e₂, T₂'⟩ => ?_
    dsimp only at e₁ e₂ T₂'; subst e₂
    rw [left_put_put, now_put_put] at T₂'
    have tk : Takes { p with entries := en, shares := sh, proved := pr } τ y ρ w.1 E'.1 = Takes p τ y ρ w.1 E.1 := by
      simp only [Takes, (h.entries _).1 hi]
      by_cases c : y.who ∈ p.joined
      · simp only [if_pos c, e₁ _ (mem_inter.2 ⟨c, hi⟩)]
      · simp only [if_neg c]
    simp only [tk]
    refine Coupled.pure ⟨rfl, rfl, ?_, False.elim⟩
    dsimp only
    split_ifs
    swap
    · exact T₂'
    have := T₂'.plain left_put_mem put_mem (p' := { p with spins := w.2, shares := E.2, proved := update p.proved y (some ρ) })
      (q' := { p with entries := en, spins := w.2, shares := E'.2, proved := update pr y (some ρ) }) (.refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) h.entries (fun y' => ?_) (fun _ _ => ⟨fun e => e, rfl⟩) (fun _ _ h => h) fun _ h => update_ne_none _ h
    · rwa [left_put_put, now_put_put] at this
    by_cases c : y' = y
    · simp [c]
    · simpa [c] using h.proved y'
/-- The watch and the marks after a call of the check. -/
theorem after_ask (T : Tie U Z d a K K' L R) (V s c x v) (h : OffAfter R.1.1 x → ∃ p ∈ L.1.1.1.pools x.pool, Off p) : After U Z j d a K K'
    (v, ((L.1.1.1, L.1.1.2.note U V L.1.1.1 (.ask c x) v), L.1.2), L.2) (v, (R.1.1, R.1.2.note s R.1.1 (.ask c x) v), R.2) := by
  cases x
  case toss id _ _ =>
    by_cases o : ∃ p ∈ L.1.1.1.pools id, Off p
    · exact .inl ⟨.off, by simp only [Watch.note, Watch.halt, T.stop.1, if_pos o, Option.none_or], trivial⟩
    · exact .inr ⟨rfl, { T with stop := ⟨by simp only [Watch.note, Watch.halt, T.stop.1, if_neg o, Option.none_or],
        fun m => T.stop.2 (m.imp_right (.imp_right (·.resolve_right (o ∘ h))))⟩ }⟩
  all_goals exact .inr ⟨rfl, T⟩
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
  · rw [h1, h2]
    refine Coupled.pure ((after_ask (j := j) T L.1.1.1 R.1.1 c x x.refuse ?_).imp_right fun e => ⟨rfl, rfl, e.2⟩)
    cases x <;> first | exact False.elim | exact fun ⟨q, e, o⟩ => absurd o (H.pools _ q e).even
  rw [show poolFor _ _ = _ from h1, show poolFor _ _ = _ from h2, Option.elim_some, Option.elim_some, lawWith_map, lawWith_map]
  refine Coupled.map ((T₁.serve (H.poolFor hT h2) hT left_put_mem put_mem e).mono (fun ⟨⟨v, p'⟩, T'⟩ ⟨⟨v', q'⟩, u⟩ ⟨e₁, e₂, T₂, o⟩ => ?_) le_rfl le_rfl)
  dsimp only at e₁ e₂ T₂ o; subst e₁ e₂
  rw [left_put_put, now_put_put] at T₂
  rw [put_put] at o
  exact (after_ask (j := j) T₂ L.1.1.1 R.1.1 c x v fun h => ⟨_, left_put_mem, o h⟩).imp_right fun e => ⟨rfl, rfl, e.2⟩

end Glaze.Game.Joined.Sess
