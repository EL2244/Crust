import Glaze.Game.Quantum.Proof.Sessions.TiedCommitLoop
/-! # The step Commit keeps the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (coupled_same update_off update_on Widens)
variable {F : Ctx Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ} {i : Party Γ.ρ} {id : B32} {b : ℕ}

/-- The points under one seed. -/
def Under (id : B32) (i : Party Γ.ρ) (b : ℕ) (sd : B32) (y : Ora Γ) : Prop := y = .padCommit id i b sd ∨ ∃ n, y = .cellPad id i b sd n
theorem Seeds.seal {md op st tw sl sh listed seed cm view sn T T'} (S : Seeds F md op st tw sl sh listed seed cm view sn T) (hi : i ∉ F.U.1)
    {x : Sown Γ} (free : sl (id, b, i) = none) (new : ((id, b, i), x.2.1) ∉ listed) (meet : ¬ Sess.Meets sn cm view id i b x.2.1)
    (has : Has T' (id, b, i) x) (W : Widens (V := Ora.Ans) (Under id i b x.1) T T') {seed' : Party Γ.ρ → B32 × ℕ → B32}
    (hs : ∀ j y, seed' j y = if (y.1, y.2, j) = (id, b, i) then x.1 else seed j y) :
    Seeds F (update md (id, b, i) (some x.2.1)) op st tw (update sl (id, b, i) (some x)) sh listed seed' (update cm (id, b, i) (some x.2.1))
      view sn T' := by
  have shut : (id, b, i) ∉ sh := fun h => (S.shown _).1 h free
  refine ⟨?_, by rw [S.watch], fun a => ?_, fun a => ⟨fun h => ?_, (S.shown a).2⟩, fun a y e => ?_,
    fun z a e => (W.keep (by simp [S.seen z a e])).trans (S.seen z a e), fun a sd h => ?_, fun a c y e => ?_, S.apart⟩
  · funext a
    by_cases c : a = (id, b, i)
    · subst c; simp only [update_self]; rfl
    · simp only [update_of_ne c, S.made]
  · by_cases c : a = (id, b, i)
    · subst c; rw [S.opened, if_neg shut, if_neg shut]
    · rw [S.opened, update_of_ne c]
  · exact Sess.update_ne_none (β := fun _ => Sown Γ) x ((S.shown a).1 h)
  · by_cases c : a = (id, b, i)
    · subst c; rw [update_self] at e; cases e; exact ⟨hi, (hs ..).trans (if_pos rfl), has⟩
    · rw [update_of_ne c] at e
      exact ⟨(S.sealed a y e).1, ((hs ..).trans (if_neg c)).trans (S.sealed a y e).2.1, (S.sealed a y e).2.2.widen W⟩
  · by_cases c : a = (id, b, i) ∧ sd = x.1
    · obtain ⟨rfl, rfl⟩ := c; exact .inr ⟨x, update_self .., rfl⟩
    · have old : Sess.Touched T a.1 a.2.2 a.2.1 sd := by
        refine h.imp (fun k e => k ((W.off ?_).trans e)) (.imp fun n k e => k ((W.off ?_).trans e)) <;> rintro (k | ⟨_, k⟩) <;> cases k <;>
          exact c ⟨rfl, rfl⟩
      refine (S.table a sd old).imp_right (.imp fun y k => ⟨(update_of_ne ?_ ..).trans k.1, k.2⟩)
      rintro rfl; simp [free] at k
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := S.stand a c y e
    by_cases k : a = (id, b, i)
    · subst k
      refine ⟨h1.widen W, h2, fun j => new ?_, fun j => meet (.inl ⟨y.1, ?_⟩), fun j => ?_, h6⟩ <;> rw [update_self] at j
      · exact Option.some.inj j ▸ h5 free
      · exact Option.some.inj j ▸ h2
      · cases j
    · rw [update_of_ne k, update_of_ne k]; exact ⟨h1.widen W, h2, h3, h4, h5, h6⟩
theorem Good.sealed (H : Good F N led u v) (hi : i ∉ F.U.1) {x : Sown Γ} (dr) {z z' T} (free : u.2.sealed (id, b, i) = none)
    (new : ((id, b, i), x.2.1) ∉ u.2.listed) (meet : ¬ Sess.Meets v.1.2.seen v.1.2.cm v.1.2.view id i b x.2.1)
    (calm : Calm u.1.pools v.1.1.pools z z') (has : Has T (id, b, i) x) (W : Widens (V := Ora.Ans) (Under id i b x.1) v.2 T) (c) :
    Good F { N with made := update N.made (id, b, i) (some x.2.1) } led
      (⟨update u.1.vault i { u.1.vault i with drawn := dr }, z⟩, sealAt u.2 (id, b, i) x)
      ((⟨update v.1.1.vault i { v.1.1.vault i with seed := update (v.1.1.vault i).seed (id, b) x.1, drawn := dr }, z'⟩,
        { v.1.2.halt c with cm := update v.1.2.cm (id, b, i) (some x.2.1) }), T) := by
  have none : N.made (id, b, i) = none := by rw [H.seeds.made]; simp [free]
  have E : Ext N.made N.stand N.twin (update N.made (id, b, i) (some x.2.1)) N.stand N.twin :=
    ⟨fun a c e => (update_off fun k => by rw [k, none] at e; cases e).trans e, fun _ _ _ => rfl, fun _ _ h => h⟩
  refine ⟨H.key, H.pair, H.lone, fun j => ?_, fun j => ?_, fun j => E.ledger (fun _ _ h => h) (H.ledger j), fun j id' p e => ?_,
    H.proofs.calm calm, H.seeds.seal hi free new meet has W fun j y => ?_, E.contents H.contents, H.masks.widen (W.mono ?_)⟩
  · by_cases c : j = i
    · subst c; simpa only [update_self] using H.keys j
    · simpa only [update_of_ne c] using H.keys j
  · by_cases c : j = i
    · subst c; simp only [update_self]; rw [H.vault j]
    · simpa only [update_of_ne c] using H.vault j
  · obtain ⟨h1, h2, h3⟩ := H.backed.grow calm.grow j id' p e
    refine ⟨h1, h2, ?_⟩
    by_cases c : j = i
    · subst c; simpa only [update_self] using h3
    · simpa only [update_of_ne c] using h3
  · by_cases c : j = i
    · subst c; simp only [update_self]
      by_cases k : y = (id, b)
      · subst k; simp
      · rw [update_of_ne k, if_neg fun e => k (by cases y; cases e; rfl)]
    · simp only [update_of_ne c]; rw [if_neg fun e => c (by cases e; rfl)]
  · rintro _ (rfl | ⟨_, rfl⟩) <;> nofun

/-- The operation Commit gives one answer, and the new commitment is noted as made. -/
theorem commit_tied (H : Good F N led u v) {p} (hp : (N.ledger i).pools id = some p) (ht : p.tag ≠ none) (hb : b < p.blocks) (S) :
    Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ N.made (id, b, i) = none ∧
      Good F { N with made := update N.made (id, b, i) (some r.1.1) } led r.2 r'.2) 1 0
      (leftOp F i (.commit id S b) u) (rightOp F i (.commit id S b) v) := by
  obtain ⟨hi, ⟨q, hq, q1, q2⟩, listed⟩ := H.backed i id p hp
  rw [left_commit, right_commit]
  by_cases free : u.2.sealed (id, b, i) = none
  swap
  · refine Sess.coupled_of_supports fun r hr _ _ => ?_
    obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact .inl (.inl (.inr (.inl free)))
  rw [unif_prod, PMF.bind_bind]
  refine coupled_same _ fun sd _ => ?_
  by_cases touch : Sess.Touched v.1.2.seen id i b sd
  · refine Sess.coupled_of_supports fun _ _ r hr => ?_
    obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact .inl (.inr (by simp [Sess.Watch.halt, touch]))
  have fresh : ¬ Sess.Touched v.2 id i b sd := fun h => by
    rcases H.seeds.table (id, b, i) sd h with ⟨c, x, e, rfl⟩ | ⟨y, e, -⟩
    · exact touch (.inl ((H.seeds.stand _ c x e).2.1.trans_ne (Option.some_ne_none _)))
    · simp [free] at e
  simp only [Sess.Touched, not_or, not_exists, not_not] at fresh
  rw [ro_none _ fresh.1, PMF.bind_map, PMF.bind_map, unif_prod, PMF.bind_bind]
  refine coupled_same _ fun cm _ => ?_
  rw [PMF.bind_map, H.vault i]
  have c := midst_all (F := F) (i := i) (S := S) (sd := sd) (T₀ := update v.2 (.padCommit id i b sd) (some cm)) H.proofs.level hq (q2 ht)
    (q1 ▸ hb) (q1 ▸ listed) fun n => (update_off fun e => by cases e).trans (fresh.2 n)
  have c' := Coupled.map (Rel := fun (r : (Dig × Block Γ (Pad 10)) × LSt Γ) (r' : (Dig × Block Γ (Pad 10)) × RSt Γ) => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ N.made (id, b, i) = none ∧
      Good F { N with made := update N.made (id, b, i) (some r.1.1) } led r.2 r'.2)
    (f := fun r : Block Γ (Option Sess.Drawn × Pad 10) × Sess.Pools Γ => ((cm, fun n => padded F (r.1 n).1 (r.1 n).2), (⟨update u.1.vault i { u.1.vault i with
      drawn := redrawn id b (u.1.vault i) fun n => (r.1 n).1 }, r.2⟩, sealAt u.2 (id, b, i) (sd, cm, fun n => (r.1 n).2))))
    (g := fun r : Block Γ (Option Sess.Drawn × Pad 10) × Sess.Pools Γ × Sess.Table Γ => ((cm, fun n => (r.1 n).2), (⟨update v.1.1.vault i { v.1.1.vault i with
        seed := update (v.1.1.vault i).seed (id, b) sd, drawn := redrawn id b (v.1.1.vault i) fun n => (r.1 n).1 }, r.2.1⟩,
      { v.1.2.halt (if Sess.Touched v.1.2.seen id i b sd then some .hit
        else if Sess.Meets v.1.2.seen v.1.2.cm v.1.2.view id i b cm then some .coll else none) with
        cm := update v.1.2.cm (id, b, i) (some cm) }), r.2.2)) (c.mono (fun r r' ⟨h1, h2, h3⟩ => ?_) le_rfl le_rfl)
  · rw [PMF.map_bind, H.vault i] at c'; simp only [PMF.map_comp] at c'; exact c'
  by_cases new : ((id, b, i), cm) ∈ u.2.listed
  · exact .inl (.inl (.inr (.inr (.inr new))))
  by_cases meet : Sess.Meets v.1.2.seen v.1.2.cm v.1.2.view id i b cm
  · exact .inl (.inr (by simp [Sess.Watch.halt, touch, meet]))
  have e (n) := (h3 n _ rfl).1
  dsimp only at e
  have e' : redrawn id b (u.1.vault i) (fun n => (r.1 n).1) = redrawn id b (v.1.1.vault i) fun n => (r'.1 n).1 := by
    rw [H.vault i]; simp only [e]; rfl
  refine .inr ⟨by simp only [e], by rw [H.seeds.made]; simp [free], ?_⟩
  dsimp only
  rw [e']
  refine H.sealed hi (x := (sd, cm, fun n => (r.1 n).2)) _ free new meet h1 ⟨(h2 _ fun _ _ e => by cases e).trans update_on, fun n => (h3 n _ rfl).2⟩
    (fun y => ?_) _
  by_cases k : Under id i b sd y
  · refine .inr ⟨?_, k⟩
    rcases k with rfl | ⟨n, rfl⟩
    exacts [fresh.1, fresh.2 n]
  · exact .inl ((h2 y fun n _ j => k (.inr ⟨n, j⟩)).trans (update_off fun j => k (.inl j)))

theorem stepOk_commit (F : Ctx Γ) (id b) : StepOk F (.commit id b) := by
  intro N led u v i run H r hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine .inr ⟨fun _ => H, fun hi => ?_⟩
  show Ties F i _ _ u _ v
  have refused (e : control F.k i run (.inr (.commit id b)) (N.ledger i) = pure (.refused, N.ledger i))
      (e' : control F.k i run (.inr (.commit id b)) (led i) = pure (.refused, led i)) :
      Ties F i (Closes F led N i run (.commit id b) (.commit id b)) (control F.k i run (.inr (.commit id b)) (N.ledger i)) u
        (control F.k i run (.inr (.commit id b)) (led i)) v := by
    rw [e']; nth_rewrite 1 [e]
    refine .pure (.inr fun y hy => ?_)
    obtain rfl := mem_lawWith_pure.1 hy
    refine .inr ⟨rfl, fun x hx => ?_, H.same i⟩
    rw [e, fixed_pure, PMF.mem_support_pure_iff] at hx; rw [hx]
  rcases hp : (N.ledger i).pools id with _ | p
  · exact refused (by simp only [control, hp]) (by simp only [control, ((H.ledger i).absent id hp).1])
  obtain ⟨stage, hp', rel⟩ := (H.ledger i).held id p hp
  have same : p.stage b = .fresh ↔ stage b = .fresh := by
    have := rel b
    generalize p.stage b = s at this; generalize stage b = s' at this
    cases this <;> simp
  by_cases g : p.tag ≠ none ∧ b < p.blocks ∧ p.stage b = .fresh
  swap
  · exact refused (by simp only [control, hp, if_neg g]) (by simp only [control, hp', ← same, if_neg g])
  have e : control F.k i run (.inr (.commit id b)) (N.ledger i) = op (.commit id p.set b) >>= fun r =>
      pure (.commit r.1 r.2, (N.ledger i).staged id p b (.committed r.1)) := by simp only [control, hp, if_pos g]
  have e' : control F.k i run (.inr (.commit id b)) (led i) = op (.commit id p.set b) >>= fun r =>
      pure (.commit r.1 r.2, (led i).staged id { p with stage := stage } b (.committed r.1)) := by simp only [control, hp', ← same, if_pos g]
  rw [e']; nth_rewrite 1 [e]
  refine (Ties.op (x := .commit id p.set b) (x' := .commit id p.set b) (commit_tied H hp g.1 g.2.1 p.set)).seq ?_
  rintro ⟨⟨cm, pad⟩, u'⟩ ⟨_, v'⟩ - ⟨rfl, free, G⟩
  refine .pure (.inr fun y hy => ?_)
  obtain rfl := mem_lawWith_pure.1 hy
  refine .inr ⟨rfl, fun x hx => ?_, ?_⟩
  · rw [e, fixed_bind, op, fixed_call, PMF.pure_bind, fixed_pure, PMF.mem_support_pure_iff] at hx; rw [hx]; rfl
  · have tw : N.twin (id, b, i) = none := by
      have := rel b
      rw [g.2.2, same.1 g.2.2] at this
      cases this; assumption
    exact G.restage hp hp' (.committed cm update_on tw)

end Glaze.Game.Quantum.Sessions.Pairing
