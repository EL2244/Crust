import Glaze.Finer.Game.Proof.Pool.SimListLeft
import Glaze.Finer.Game.Proof.Pool.SimFrameTill
-- A copy of `Glaze.Game.Proof.Pool.SimListRight` for cells of 11 bits and more signers.
/-! # Step 2 of a pool in the simulator -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (k : Public)

/-- A loop that draws nothing and walks along known states. -/
theorem lawWith_each_walk {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α} (S : ℕ → σ)
    (step : ∀ j : Fin n, ∃ a, lawWith h (f j) (S j) = .pure (a, S (j + 1))) : ∃ v, lawWith h (each n f) (S 0) = .pure (v, S n) := by
  induction n generalizing S with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨a, e⟩ := step 0
    obtain ⟨v, e'⟩ := ih (fun j => S (j + 1)) fun j => step j.succ
    exact ⟨Fin.cons a v, by simp only [each_succ, lawWith_seq]; erw [e, PMF.pure_bind, e', PMF.pure_bind]; rfl⟩
theorem lawWith_members_walk {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {S : Finset (Party Γ.ρ)} {d : α}
    {f : Party Γ.ρ → Prog Q R α} (F : Finset (Party Γ.ρ) → σ)
    (step : ∀ l ∈ S, ∀ A, l ∉ A → ∃ a, lawWith h (f l) (F A) = .pure (a, F (insert l A))) :
    ∃ v, lawWith h (forMembers S d f) (F ∅) = .pure (v, F S) := by
  obtain ⟨v, e⟩ := lawWith_each_walk (h := h) (f := fun l => if l ∈ S then f l else pure d) (fun j => F (S.filter (·.1 < j))) fun j => by
    split_ifs with m
    · rw [show S.filter (·.1 < j.1 + 1) = insert j (S.filter (·.1 < j.1)) by
        ext l; simp only [mem_filter, mem_insert, Fin.ext_iff]
        exact ⟨fun a => by by_cases l.1 = j.1 <;> simp_all; omega, fun a => a.elim (fun e => ⟨Fin.ext e ▸ m, by omega⟩) fun a => ⟨a.1, by omega⟩⟩]
      exact step j m _ (by simp)
    · rw [show S.filter (·.1 < j.1 + 1) = S.filter (·.1 < j.1) from filter_congr fun l a =>
        have : l.1 ≠ j.1 := fun e => m (Fin.ext e ▸ a); by omega]
      exact ⟨d, rfl⟩
  rw [filter_true_of_mem (s := S) (p := (·.1 < Γ.ρ.N)) fun l _ => l.2, filter_false_of_mem fun l _ => Nat.not_lt_zero _] at e
  exact ⟨v, e⟩
theorem serve_under {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (p.serve h s) t = (lawWith (under g h) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
theorem move_hash (x) (G : Game₁ Γ) : lawWith (checkHost Qa Qs) (move (.oracle (.inl x))) G =
    (ro laws (.inl x) G.2).map fun r => (r.1, G.1, r.2) := by
  rw [move, lawWith_call]; simp only [checkHost, under, Model.answer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem move_ideal {c} (x : Ask Γ) (G : Game₁ Γ) (h : ∀ i ∈ c, G.1.log.Corrupt i) : lawWith (checkHost Qa Qs) (move (.ideal c x)) G =
    (lawWith (envHost Γ) (check c x G.1.shared) G.2).map fun r => (some r.1.1, { G.1 with shared := r.1.2 }, r.2) := by
  rw [move, lawWith_call]; simp only [checkHost, under, Model.answer, if_pos h, lawWith_map, PMF.map_comp]; rfl
theorem lowR_hash (c x) (z : Stand Γ × Game₁ Γ) :
    lawWith (lowR C Qa Qs c) (call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl x))) z =
    (ro laws (.inl x) z.2.2).map fun r => (r.1, z.1, z.2.1, r.2) := by
  rw [lawWith_call]; simp only [lowR, under, below, lawWith_map]; erw [move_hash]; simp only [PMF.map_comp]; rfl
abbrev _root_.Glaze.Game.Stand.rebound (g : Stand Γ) (b : Root Γ → Option (Option (Option (Party Γ.ρ) × (ℕ → Option Leaf)))) :
    Stand Γ := { g with ideal := { g.ideal with bound := b } }
theorem lowR_accept (c r) (z : Stand Γ × Game₁ Γ) : lawWith (lowR C Qa Qs c) (ask₂ (.accept r)) z =
    .pure ((), z.1.rebound (update z.1.ideal.bound r ((z.1.ideal.bound r).or (some none))), z.2) := by
  rw [ask₂, lawWith_call]; simp only [lowR, under, below, lawWith_map, lawWith_sample, ideal₂, PMF.map_comp]; exact PMF.pure_map ..
theorem lowR_accepts (c id S) (L : Party Γ.ρ → Line) (z : Stand Γ × Game₁ Γ) : ∃ v,
    lawWith (lowR C Qa Qs c) (forMembers S () fun l => ask₂ (.accept (id, l, (L l).1))) z =
    .pure (v, z.1.rebound (accepted z.1.ideal.bound id S L), z.2) := by
  obtain ⟨v, e⟩ := lawWith_members_walk (h := lowR C Qa Qs c) (S := S) (d := ()) (f := fun l => ask₂ (.accept (id, l, (L l).1)))
    (fun A => (z.1.rebound (accepted z.1.ideal.bound id A L), z.2)) fun j m A a => by
      refine ⟨(), (lowR_accept ..).trans (congrArg (fun b => PMF.pure ((), z.1.rebound b, z.2)) (funext fun r => ?_))⟩
      by_cases c : r = (id, j, (L j).1)
      · subst c; simp [accepted, a]
      · rw [update_of_ne c]
        refine if_congr (and_congr_right fun a => and_congr_left fun b => ?_) rfl rfl
        have : r.2.1 ≠ j := fun e => c (by obtain ⟨_, _, _⟩ := r; simp_all)
        simp [this]
  rw [show accepted z.1.ideal.bound id ∅ L = z.1.ideal.bound from funext fun r => if_neg (by simp)] at e
  exact ⟨v, e⟩
theorem right_list {i run id L} (t : Right Γ) (g : i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows t.log i run (.inr (.pool2 id L))) {p : Round Γ}
    (hp : (t.st i).2 id = some p) : right C Qa Qs Qr k (.step i run (.inr (.pool2 id L))) t =
    (ro laws (.inl (t.st i).1.1.pk.encode) t.table).bind fun o =>
      if p.step = 1 ∧ L i = p.own then
        let st := update t.st i ((t.st i).1, update (t.st i).2 id (some { p with step := 2, lines := L }))
        (lawWith (checkHost Qa Qs) (complete C k st id { p with step := 2, lines := L }
          (t.stand.rebound (accepted t.stand.ideal.bound id p.set L))) (t.cfg, o.2)).map fun r =>
          (some (.secret p.secret, []), (t.log.add (.step i run (.inr (.pool2 id L)) (.secret p.secret) []), st, r.1), r.2)
      else (lawWith (checkHost Qa Qs) (complete C k t.st id p t.stand) (t.cfg, o.2)).map fun r =>
          (some (.inner .refused, []), (t.log.add (.step i run (.inr (.pool2 id L)) (.inner .refused) []), t.st, r.1), r.2) := by
  simp only [right, under, standing]
  rw [if_pos ⟨g.1, g.2, by simp⟩]
  simp only [outer, serve_via, serve_call, hp, Option.elim_some, lawWith_seq, serve_under, lawWith_map]
  erw [lowR_hash]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun o => ?_)
  simp only [comp_apply, Round.next]
  split_ifs with h
  · obtain ⟨v, e⟩ := lowR_accepts C Qa Qs (some i) id p.set L (t.stand, t.cfg, o.2)
    simp only [lawWith_map, lawWith_seq]
    erw [e]
    simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, Option.elim_some, update_self, PMF.map_bind]
    rfl
  · simp only [lawWith_map, PMF.pure_bind, lawWith_pure, PMF.pure_map, Option.elim_none, hp, Option.elim_some, update_eq_self,
      PMF.map_bind]
    rfl
theorem right_list_none {i run id L} (t : Right Γ) (g : i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows t.log i run (.inr (.pool2 id L)))
    (hp : (t.st i).2 id = none) : right C Qa Qs Qr k (.step i run (.inr (.pool2 id L))) t =
    .pure (some (.inner .refused, []), (t.log.add (.step i run (.inr (.pool2 id L)) (.inner .refused) []), t.1.2), t.2) := by
  simp only [right, under, standing]
  rw [if_pos ⟨g.1, g.2, by simp⟩]
  simp only [outer, hp, Option.elim_none, via_pure, serve_pure, pure_bind, lawWith_pure, PMF.pure_map, update_eq_self]
/-- The pool of the check once the members of `A` have joined with the entries `e`. -/
def _root_.Glaze.Game.Pool.filled (q : Pool Γ) (A : Finset (Party Γ.ρ)) (e : Party Γ.ρ → ℕ → Option Entry) : Pool Γ :=
  { q with joined := q.joined ∪ A, entries := fun l => if l ∈ A then some (e l) else q.entries l }
def Game₁.at (G : Game₁ Γ) (id : B32) (q : Pool Γ) : Game₁ Γ := ({ G.1 with shared := update G.1.shared id (some q) }, G.2)
theorem check_at {c} (x : Ask Γ) (G : Game₁ Γ) (h : ∀ i ∈ c, G.1.log.Corrupt i) (q) {μ : PMF (x.Ans × Pool Γ)}
    (e : ∀ T, lawWith (envHost Γ) (q.serve (sample (Common.unif _)) (fun _ _ => sample (indep fun _ => Γ.R.twist))
      (fun p => sample (sharing p.set)) c x) T = μ.map (·, T)) :
    lawWith (checkHost Qa Qs) (move (.ideal c x)) (G.at x.pool q) = μ.map fun r => (some r.1, G.at x.pool r.2) := by
  have hq : (G.at x.pool q).1.shared x.pool = some q := update_self ..
  have : poolFor (G.at x.pool q).1.shared x = some q := by cases x <;> first | exact hq | (simp only [poolFor]; erw [hq]; rfl)
  rw [move_ideal Qa Qs x (G.at x.pool q) h, check, this, Option.elim_some, lawWith_map, e, PMF.map_comp, PMF.map_comp]
  simp only [Game₁.at, comp_def, update_idem]
theorem complete_eq {st : Party Γ.ρ → State₂ Γ} {id} {p : Round Γ} {g : Stand Γ} {G : Game₁ Γ} {q c o}
    (h : g.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ (st l).2 id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, g.table (.tossCommit id l (sd l)) = some (p.lines l).2.1)
    (bad : ∀ l ∈ C, G.1.log.Corrupt l) (hq : G.1.shared id = some q) (hc : g.ideal.coins id = some c) (set : q.set = p.set)
    (blocks : q.blocks = c.blocks) (tag : q.tag = none) (out : ∀ l ∈ C, l ∉ q.joined ∧ q.entries l = none)
    (ins : ∀ l ∈ p.set \ C, q.entries l ≠ none) (ho : G.2 (.inl k.pk.encode) = some o) :
    lawWith (checkHost Qa Qs) (complete C k st id p g) G =
      let g' := { g with lists := update g.lists id (some p.lines) }
      (Common.unif Dig).map fun tag => ({ g' with
        table := update g.table (.toss (take 64 o) id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, h.2.2.choose l))) (some tag)
        tossed := update g.tossed tag (some id) },
        G.at id { q.filled (p.set ∩ C) (fun l n => (g'.leaf id l n).map (·.1)) with tag := some tag }) := by
  let g' := { g with lists := update g.lists id (some p.lines) }
  let E (l n) := (g'.leaf id l n).map (·.1)
  obtain ⟨v, e⟩ := lawWith_members_walk (h := checkHost Qa Qs) (S := p.set ∩ C) (d := none) (f := fun l => do
      let _ ← move (.ideal (some l) (.join id p.set ((g'.ideal.coins id).elim 0 (·.blocks))))
      move (.ideal (some l) (.enter id (E l)))) (fun A => G.at id (q.filled A E)) fun l m A a => by
    have m := mem_inter.1 m
    have b : ∀ i ∈ some l, G.1.log.Corrupt i := fun i e => Option.some.inj e ▸ bad l m.2
    refine ⟨some (), ?_⟩
    erw [lawWith_seq, check_at Qa Qs (.join id ..) G b _ (μ := .pure (true, { q.filled A E with joined := insert l (q.joined ∪ A) })) fun T => by
        simp only [Pool.serve, PMF.pure_map]
        rw [if_pos ⟨set, by simp [g', hc, Pool.filled, blocks], m.1, by simp [Pool.filled, a, (out l m.2).1]⟩]; rfl,
      PMF.pure_map, PMF.pure_bind, check_at Qa Qs (.enter id _) G b _ (μ := .pure ((), q.filled (insert l A) E)) fun T => by
        simp only [Pool.serve, PMF.pure_map]
        rw [if_pos ⟨mem_insert_self .., by simp [Pool.filled, a, (out l m.2).2]⟩]
        simp only [Pool.filled, lawWith_pure]
        congr 4
        · ext; simp
        · funext j; by_cases e : j = l <;> simp [e],
      PMF.pure_map]
    rfl
  rw [show G.at id (q.filled ∅ E) = G by simp [Pool.filled, Game₁.at, ← hq]] at e
  simp only [complete, dif_pos h, lawWith_seq]
  erw [e, PMF.pure_bind, check_at Qa Qs (c := none) (.toss id) G (by simp) _
    (μ := (Common.unif Dig).map fun t => ((), { q.filled (p.set ∩ C) E with tag := some t })) fun T => by
      simp only [Pool.serve]
      rw [if_pos ⟨tag, fun l m => by
        by_cases b : l ∈ C
        · simp [Pool.filled, b, set ▸ m]
        · simpa [Pool.filled, b] using ins l (mem_sdiff.2 ⟨set ▸ m, b⟩)⟩]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl]
  simp only [PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun tag => ?_)
  simp only [comp_apply]
  erw [check_at Qa Qs (c := none) (.tag id) G (by simp) _ (μ := .pure (some tag, { q.filled (p.set ∩ C) E with tag := some tag }))
    fun T => by rw [PMF.pure_map]; rfl, PMF.pure_map, PMF.pure_bind, move_hash, ro_some _ ho, PMF.pure_map, PMF.pure_bind]
  rfl

end Glaze.Game.Hybrid
