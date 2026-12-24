import Ml87.Glaze.Joined.Proof.Pool.SimListLeft
-- A copy of `Glaze.Joined.Proof.Pool.SimListRight` at the constants of ML-DSA-87.
/-! # Toss in the simulator -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)

theorem move_hash (x) (G : Game₁ Γ) : lawWith (checkHost Qa Qs) (move (.oracle (.inl x))) G =
    (ro laws (.inl x) G.2).map fun r => (r.1, G.1, r.2) := by
  rw [move, lawWith_call]; simp only [checkHost, under, Model.answer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem lowR_hash (c x) (z : Stand Γ × Game₁ Γ) :
    lawWith (lowR ν C Qa Qs c) (call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl x))) z =
    (ro laws (.inl x) z.2.2).map fun r => (r.1, z.1, z.2.1, r.2) := by
  rw [lawWith_call]; simp only [lowR, under, below, lawWith_map]; erw [move_hash]; simp only [PMF.map_comp]; rfl
theorem lowR_accepts (c id S) (L : Party Γ.ρ → Listed) (z : Stand Γ × Game₁ Γ) : ∃ v,
    lawWith (lowR ν C Qa Qs c) (forMembers S () fun l => post₂ (.accept id l (L l))) z =
    .pure (v, { z.1 with ideal := (z.1.ideal.1, accepting z.1.ideal.2 id S L) }, z.2) := by
  obtain ⟨v, e⟩ := lawWith_members_walk (h := lowR ν C Qa Qs c) (S := S) (d := ()) (f := fun l => post₂ (.accept id l (L l)))
    (fun A => ({ z.1 with ideal := (z.1.ideal.1, accepting z.1.ideal.2 id A L) }, z.2)) fun j m A a => by
      refine ⟨(), (lowR_post₂ C Qa Qs c _ rfl).trans ((PMF.pure_map ..).trans
        (congrArg (fun b => PMF.pure ((), { z.1 with ideal := (z.1.ideal.1, b) }, z.2)) ?_))⟩
      simp only [accepting]
      congr 1 <;> funext r
      · by_cases c : r.2.1 = j <;> simp [c, a]
      · by_cases c : r = (id, j, (L j).key)
        · subst c; simp [a]
        · rw [update_of_ne c]
          refine if_congr (and_congr_right fun a => and_congr_left fun b => ?_) rfl rfl
          have : r.2.1 ≠ j := fun e => c (by obtain ⟨_, _, _⟩ := r; simp_all)
          simp [this]
  rw [show accepting z.1.ideal.2 id ∅ L = z.1.ideal.2 by simp [accepting]] at e
  exact ⟨v, e⟩
theorem right_list {i run id L c} (t : Right Γ ν) (g : Runs C Qa Qs t.log i run (.inr (.toss id L))) {p : Round Γ}
    (hp : (t.st i).2 id = some p) (hc : t.stand.ideal.1 id = some c) (hi : i ∈ c.taken) : right ν C Qa Qs k (.step i run (.inr (.toss id L))) t =
    (ro laws (.inl (t.st i).1.1.pk.encode) t.table).bind fun o =>
      if p.step = 1 ∧ L i = p.own ∧ ∀ l ∈ p.set, (L l).nodes.length = p.order.blocks then
        let st := update t.st i ((t.st i).1, update (t.st i).2 id (some { p with step := 2, lines := L }))
        (lawWith (checkHost Qa Qs) (complete C k st id { p with step := 2, lines := L } { t.stand with
          ideal := (update t.stand.ideal.1 id (some (sealedBy c i (onSet p.set L))), accepting t.stand.ideal.2 id p.set L) }) (t.cfg, o.2)).map fun r =>
          (some (.secret p.secret, []), (t.log.add (.step i run (.inr (.toss id L)) (.secret p.secret) []), st, r.1), r.2)
      else (lawWith (checkHost Qa Qs) (complete C k t.st id p t.stand) (t.cfg, o.2)).map fun r =>
          (some (.inner .refused, []), (t.log.add (.step i run (.inr (.toss id L)) (.inner .refused) []), t.st, r.1), r.2) := by
  simp only [right, under, standing]
  rw [if_pos g]
  simp only [outer, serve_via, serve_call, hp, Option.elim_some, lawWith_seq, lawWith_under, lawWith_map]
  erw [lowR_hash]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun o => ?_)
  simp only [Function.comp_apply, Round.next]
  split_ifs with h
  · obtain ⟨v, e⟩ := lowR_accepts (ν := ν) C Qa Qs (some i) id p.set L (t.stand, t.cfg, o.2)
    simp only [lawWith_map, lawWith_seq]
    erw [e, PMF.pure_bind, lowR_run₂, late_seal hc hi]
    simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, Option.elim_some, update_self, PMF.map_bind]
    rfl
  · simp only [lawWith_map, PMF.pure_bind, lawWith_pure, PMF.pure_map, Option.elim_none, hp, Option.elim_some, update_eq_self,
      PMF.map_bind]
    rfl
theorem right_list_none {i run id L} (t : Right Γ ν) (g : Runs C Qa Qs t.log i run (.inr (.toss id L)))
    (hp : (t.st i).2 id = none) : right ν C Qa Qs k (.step i run (.inr (.toss id L))) t =
    .pure (some (.inner .refused, []), (t.log.add (.step i run (.inr (.toss id L)) (.inner .refused) []), t.1.2), t.2) := by
  simp only [right, under, standing]
  rw [if_pos g]
  simp only [outer, hp, Option.elim_none, via_pure, serve_pure, pure_bind, lawWith_pure, PMF.pure_map, update_eq_self]
/-- The pool of the check once the members of `A` have entered the values `e`. -/
def filledBy (q : Pool Γ) (A : Finset (Party Γ.ρ)) (e : Party Γ.ρ → ℕ → Option Leaf) : Pool Γ :=
  { q with entries := fun l => if l ∈ A then some (e l) else q.entries l }
def Game₁.at (G : Game₁ Γ) (id : Sid) (q : Pool Γ) : Game₁ Γ := ({ G.1 with shared := update G.1.shared id (some q) }, G.2)
theorem check_at {c} (x : Ask Γ) (G : Game₁ Γ) (h : ∀ i ∈ c, G.1.log.Corrupt i) (q) {μ : PMF (x.Ans × Pool Γ)}
    (e : ∀ T, lawWith (envHost Γ) (q.serve sample (fun p _ => sample (indep fun _ => spinning Γ.R p.order.K)) (fun p τ n => sample (p.sharing τ n)) c x) T =
      μ.map (·, T)) : lawWith (checkHost Qa Qs) (move (.ideal c x)) (G.at x.pool q) = μ.map fun r => (some r.1, G.at x.pool r.2) := by
  have hq : (G.at x.pool q).1.shared x.pool = some q := update_self ..
  have : poolFor (G.at x.pool q).1.shared x = some q := by cases x <;> first | exact hq | (simp only [poolFor]; erw [hq]; rfl)
  rw [move, lawWith_call, check_ideal Qa Qs (g := G.at x.pool q) h, check, this, Option.elim_some, lawWith_map, e, PMF.map_comp, PMF.map_comp]
  simp only [Game₁.at, comp_def, update_idem]
/-- What the toss of the check fixes, for the part `due`. -/
def tossedWith (x : Dig × Columns) (due : ℕ → Quartet) : Tossed := ⟨x.1, x.2, fun n => (due (n / 4)).1 (Fin.ofNat _ n), fun g => (due g).2⟩
theorem complete_eq {st : Party Γ.ρ → State₂ Γ} {id} {p : Round Γ} {g : Stand Γ} {G : Game₁ Γ} {q o}
    (h : g.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ (st l).2 id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, g.table (.tossCommit id l (sd l)) = some (p.lines l).commit)
    (bad : ∀ l ∈ C, G.1.log.Corrupt l) (hq : G.1.shared id = some q) (set : q.set = p.set) (tag : q.tossed = none) (out : ∀ l ∈ C, q.entries l = none)
    (ins : ∀ l ∈ p.set \ C, q.entries l ≠ none) (ho : G.2 (.inl k.pk.encode) = some o) :
    lawWith (checkHost Qa Qs) (complete C k st id p g) G = (Common.unif (Dig × Columns)).map fun x => ({ g with
        table := update (update g.table (.toss (take 64 o) p.order.sn id (onSet p.set p.lines) (onSet p.set h.2.2.choose)) (some x.1)) (.link x.1) (some x.2)
        tossed := update g.tossed x.1 (some id), lists := update g.lists id (some p.lines) },
        G.at id { filledBy q (p.set ∩ C) (g.leaf id p.order p.lines) with
          tossed := some (tossedWith x (((g.ideal.1 id).bind (·.due)).getD 0 - ∑ l ∈ p.set \ C, padsOf st id l)) }) := by
  let E := g.leaf id p.order p.lines
  obtain ⟨v, e⟩ := lawWith_members_walk (h := checkHost Qa Qs) (S := p.set ∩ C) (d := none) (f := fun l => move (.ideal (some l) (.enter id (E l))))
    (fun A => G.at id (filledBy q A E)) fun l m A a => by
    have m := mem_inter.1 m
    have b : ∀ i ∈ some l, G.1.log.Corrupt i := fun i e => Option.some.inj e ▸ bad l m.2
    refine ⟨some (), ?_⟩
    erw [check_at Qa Qs (.enter id _) G b _ (μ := .pure ((), filledBy q (insert l A) E)) fun T => by
        simp only [Pool.serve, PMF.pure_map]
        rw [if_pos ⟨set ▸ m.1, by simp [filledBy, a, out l m.2]⟩]
        simp only [filledBy, lawWith_pure]
        congr 4
        funext j; by_cases e : j = l <;> simp [e],
      PMF.pure_map]
    rfl
  rw [show G.at id (filledBy q ∅ E) = G by simp [filledBy, Game₁.at, ← hq]] at e
  simp only [complete, dif_pos h, lawWith_seq]
  generalize ((g.ideal.1 id).bind (·.due)).getD 0 - ∑ l ∈ p.set \ C, padsOf st id l = due
  erw [e, PMF.pure_bind, check_at Qa Qs (c := none) (.toss id _ _) G (by simp) _
    (μ := (Common.unif (Dig × Columns)).map fun x => ((), { filledBy q (p.set ∩ C) E with tossed := some (tossedWith x due) })) fun T => by
      simp only [Pool.serve]
      rw [if_pos ⟨tag, fun l m => by
        by_cases b : l ∈ C
        · simp [filledBy, b, set ▸ m]
        · simpa [filledBy, b] using ins l (mem_sdiff.2 ⟨set ▸ m, b⟩)⟩]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl]
  simp only [PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_apply]
  erw [check_at Qa Qs (c := none) (.tag id) G (by simp) _ (μ := .pure (some x, { filledBy q (p.set ∩ C) E with tossed := some (tossedWith x due) }))
    fun T => by rw [PMF.pure_map]; rfl, PMF.pure_map, PMF.pure_bind, move_hash, ro_some _ ho, PMF.pure_map, PMF.pure_bind]
  rfl

end Glaze.Game.Joined.Hybrid
