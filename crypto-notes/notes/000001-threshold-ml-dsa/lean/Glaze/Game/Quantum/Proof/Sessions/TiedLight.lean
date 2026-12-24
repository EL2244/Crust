import Glaze.Game.Quantum.Proof.Sessions.TiedPools
import Glaze.Game.Quantum.Proof.Sessions.TiedSeq
/-! # Ready, Join and Prove keep the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_on update_off update_ne_none coupled_bind coupled_right coupled_same)
variable {F : Ctx Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ} {i : Party Γ.ρ} {run : ℕ}

/-- An input that the translator passes on as it is. -/
theorem stepOk_plain {x : In Γ} (hb : ∀ (N : Notes Γ) i run, N.before F.U.1 i run x = pure (some x, N))
    (h : ∀ N led u v i run, Good F N led u v → i ∉ F.U.1 →
      Ties F i (Closes F led N i run x x) (control F.k i run (.inr x) (N.ledger i)) u (control F.k i run (.inr x) (led i)) v) : StepOk F x := by
  intro N led u v i run H r hr
  rw [hb] at hr
  obtain rfl := mem_lawWith_pure.1 hr
  exact .inr ⟨fun _ => H, h N led u v i run H⟩
theorem closes_pure {x x' y y' l l'} (e : N.after F.U.1 i run x x' y' = pure (y, N))
    (f : ∃ y₀, fixed (echoed F N v.1.1.pools y) (control F.k i run (.inr x) (N.ledger i)) = .pure (y₀, l))
    (H : Good F { N with ledger := update N.ledger i l } (update led i l') u v) : Closes F led N i run x x' ((y, l), u) ((y', l'), v) := by
  intro r hr
  rw [e] at hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨y₀, f⟩ := f
  refine .inr ⟨rfl, fun a ha => ?_, H⟩
  rw [f] at ha; rw [(PMF.mem_support_pure_iff ..).1 ha]
theorem LedgerRel.absent_iff {md st tw l l'} (h : LedgerRel F md st tw i l l') (id) : l'.pools id = none ↔ l.pools id = none := by
  refine ⟨fun e => ?_, fun e => (h.absent id e).1⟩
  rcases a : l.pools id with _ | p
  · rfl
  · obtain ⟨_, b, -⟩ := h.held id p a; cases b.symm.trans e
/-- A new value for one pool in the two ledgers of a party. -/
theorem Good.put (H : Good F N led u v) {id p stage} (rel : ∀ b, StageRel F N.made N.stand N.twin id b i p.set (p.stage b) (stage b))
    (back : i ∉ F.U.1 ∧ (∃ q ∈ v.1.1.pools id, q.blocks = p.blocks ∧ (p.tag ≠ none → q.tag ≠ none)) ∧
      ∀ n < p.blocks * Γ.ρ.K, (v.1.1.vault i).listed (id, n) ≠ none) :
    Good F { N with ledger := update N.ledger i { N.ledger i with pools := update (N.ledger i).pools id (some p) } }
      (update led i { led i with pools := update (led i).pools id (some { p with stage := stage }) }) u v := by
  have h := H.ledger i
  refine H.reled ⟨h.approved, fun id' e => ?_, fun id' q e => ?_⟩ fun id' q e => ?_ <;> by_cases c : id' = id
  · subst c; cases update_on.symm.trans e
  · have := h.absent id' ((update_off c).symm.trans e); exact ⟨(update_off c).trans this.1, this.2⟩
  · subst c; cases update_on.symm.trans e; exact ⟨stage, update_on, rel⟩
  · obtain ⟨s, a, b⟩ := h.held id' q ((update_off c).symm.trans e); exact ⟨s, (update_off c).trans a, b⟩
  · subst c; cases update_on.symm.trans e; exact back
  · exact H.backed i id' q ((update_off c).symm.trans e)
theorem Good.halt (H : Good F N led u v) (c) : Good F N led u ((v.1.1, v.1.2.halt c), v.2) :=
  ⟨H.key, H.pair, H.lone, H.keys, H.vault, H.ledger, H.backed, H.proofs, H.seeds, H.contents, H.masks⟩

/-! ## Ready -/
theorem ready_ok (id) : StepOk F (.ready id) := by
  refine stepOk_plain (fun _ _ _ => rfl) fun N led u v i run H hi => ?_
  rcases a : (N.ledger i).pools id with _ | p
  · simp only [control, a, ((H.ledger i).absent id a).1]
    exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, a]; rfl⟩ (H.same i)))
  obtain ⟨stage, b, rel⟩ := (H.ledger i).held id p a
  have f (y) : fixed (echoed F N v.1.1.pools y) (control F.k i run (.inr (.ready id)) (N.ledger i)) =
      .pure (if p.tag = none ∧ (v.1.1.pools id).bind (·.tag) ≠ none then (.done, { N.ledger i with
        pools := update (N.ledger i).pools id (some { p with tag := (v.1.1.pools id).bind (·.tag) }) }) else (.refused, N.ledger i)) := by
    simp only [control, a]; rfl
  simp only [Ties, control, a, b, op, lawWith_call_seq, left_tag, right_tag, PMF.pure_bind, lawWith_pure, H.proofs.level.tag id]
  refine Coupled.pure (.inr ?_)
  split_ifs with c
  · obtain ⟨-, ⟨q, hq, k, -⟩, e⟩ := H.backed i id p a
    refine closes_pure rfl ⟨_, (f _).trans (by rw [if_pos c])⟩ (H.put (p := { p with tag := _ }) rel ⟨hi, ⟨q, hq, k, fun _ => ?_⟩, e⟩)
    simpa only [show v.1.1.pools id = some q from hq, Option.bind_some] using c.2
  · exact closes_pure rfl ⟨_, (f _).trans (by rw [if_neg c])⟩ (H.same i)

/-! ## Join -/
/-- New entries in the vault of a party, for a pool that its ledger does not hold. -/
theorem Good.relist (H : Good F N led u v) {id} (a : (N.ledger i).pools id = none) {t} (ht : ∀ x : B32 × ℕ, x.1 ≠ id → t x = (v.1.1.vault i).listed x) :
    Good F N led (⟨update u.1.vault i { v.1.1.vault i with listed := t, seed := 0 }, u.1.pools⟩, u.2)
      ((⟨update v.1.1.vault i { v.1.1.vault i with listed := t }, v.1.1.pools⟩, v.1.2), v.2) := by
  have seed : (fun j => (update v.1.1.vault i { v.1.1.vault i with listed := t } j).seed) = fun j => (v.1.1.vault j).seed := by
    funext j; by_cases c : j = i
    · subst c; rw [update_self]
    · rw [update_of_ne c]
  refine ⟨H.key, H.pair, H.lone, fun j => ?_, fun j => ?_, H.ledger, fun j id' p e => ?_, H.proofs, seed ▸ H.seeds, H.contents, H.masks⟩
  all_goals dsimp only; by_cases c : j = i
  · subst c; rw [update_self]; exact H.keys j
  · rw [update_of_ne c]; exact H.keys j
  · subst c; rw [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c]; exact H.vault j
  · subst c; rw [update_self]
    have k := H.backed j id' p e
    exact ⟨k.1, k.2.1, fun n hn => (ht (id', n) fun c => by cases c; cases a.symm.trans e).trans_ne (k.2.2 n hn)⟩
  · rw [update_of_ne c]; exact H.backed j id' p e
theorem join_tied (H : Good F N led u v) {id} (a : (N.ledger i).pools id = none) (S B) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Good F N led r.2 r'.2 ∧ (r.1 = true → (∃ q ∈ r'.2.1.1.pools id, q.blocks = B) ∧
      ∀ n < B * Γ.ρ.K, (r'.2.1.1.vault i).listed (id, n) ≠ none)) 1 0 (leftOp F i (.join id S B) u) (rightOp F i (.join id S B) v) := by
  rw [left_asks F i (x := .join id S B) trivial, right_asks F i (x := .join id S B) trivial, H.vault i]
  refine Coupled.map (Coupled.mono (Rel := fun r r' => r.1.1 = r'.1.1 ∧ Calm u.1.pools v.1.1.pools r.2 r'.2 ∧ ∃ t,
    r.1.2 = { v.1.1.vault i with listed := t, seed := 0 } ∧ r'.1.2 = { v.1.1.vault i with listed := t } ∧ (∀ x : B32 × ℕ, x.1 ≠ id → t x = (v.1.1.vault i).listed x) ∧
    (r.1.1 = true → (∃ q ∈ r'.2 id, q.blocks = B) ∧ ∀ n < B * Γ.ρ.K, t (id, n) ≠ none)) ?_ ?_ le_rfl le_rfl)
  · have no {z z'} (k : Calm u.1.pools v.1.1.pools z z') : (false = false) ∧ Calm u.1.pools v.1.1.pools z z' ∧ ∃ t,
        ({ v.1.1.vault i with seed := 0 } : Vault Γ) = { v.1.1.vault i with listed := t, seed := 0 } ∧ v.1.1.vault i = { v.1.1.vault i with listed := t } ∧
        (∀ x : B32 × ℕ, x.1 ≠ id → t x = (v.1.1.vault i).listed x) ∧ (false = true → (∃ q ∈ z' id, q.blocks = B) ∧ ∀ n < B * Γ.ρ.K, t (id, n) ≠ none) :=
      ⟨rfl, k, (v.1.1.vault i).listed, rfl, rfl, fun _ _ => rfl, nofun⟩
    simp only [operate, ask, lawWith_call_seq, askHost]
    refine coupled_bind (coupled_right (chk_calm H.proofs.level (x := .join id S B) trivial) (chk_join i id S B _)) ?_
    rintro ⟨_ | _, z₁⟩ ⟨_, z₁'⟩ ⟨⟨rfl, k⟩, j⟩
    · exact Coupled.pure (no k)
    obtain ⟨q, hq, hB⟩ := j rfl
    simp only [if_true, lawWith_sample_seq]
    refine coupled_same _ fun d _ => ?_
    split_ifs
    · simp only [lawWith_call_seq, askHost]
      refine coupled_bind (chk_calm k.level (x := .enter id _) trivial) fun r r' k' => Coupled.pure ⟨rfl, k.trans k'.2, _, rfl, rfl,
        fun x hx => if_neg hx, fun _ => ⟨?_, fun n hn => by simp [hn]⟩⟩
      obtain ⟨q', hq', g⟩ := k'.2.grow id q hq
      exact ⟨q', hq', g.blocks.trans hB⟩
    · exact Coupled.pure (no k)
  · rintro ⟨⟨ok, _⟩, z⟩ ⟨⟨_, _⟩, z'⟩ ⟨rfl, k, t, rfl, rfl, h1, h2⟩
    exact ⟨rfl, ((H.calm k).relist a h1).halt _, fun c => ⟨(h2 c).1, by simpa only [update_self] using (h2 c).2⟩⟩
theorem join_ok (id S B) : StepOk F (.join id S B) := by
  refine stepOk_plain (fun _ _ _ => rfl) fun N led u v i run H hi => ?_
  simp only [control, (H.ledger i).absent_iff id]
  split_ifs with c
  · refine (Ties.op ((join_tied H c.1 S B).mono (fun _ _ => .inr) le_rfl le_rfl)).seq ?_
    rintro ⟨_ | _, u'⟩ ⟨_, v'⟩ - ⟨rfl, G, k⟩
    · exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, if_pos c]; rfl⟩ (G.same i)))
    · obtain ⟨⟨q, hq, hB⟩, k⟩ := k rfl
      exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, if_pos c]; rfl⟩ (G.put (p := { set := S, blocks := B })
        (fun b => .fresh (((H.ledger i).absent id c.1).2 b)) ⟨hi, ⟨q, hq, hB, fun e => absurd rfl e⟩, k⟩)))
  · exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, if_neg c]; rfl⟩ (H.same i)))

/-! ## Prove -/
theorem number_div (b : ℕ) (n : Fin Γ.ρ.K) : number b n / Γ.ρ.K = b := by
  simp [number, Nat.add_comm, Nat.add_mul_div_right _ _ n.pos, Nat.div_eq_of_lt n.2]
/-- A hidden party proves a statement, on each side under its own content. -/
theorem Proofs.honest {tw spare pr z z' z₁ z₁'} (H : Proofs F tw spare pr z z') {id n ct ct' c o r} (hi : i ∉ F.U.1)
    (ht : tw (id, n / Γ.ρ.K, i) = some (ct, ct')) (level : Level z₁ z₁') (grow : Grow z' z₁')
    (e : pv z₁ = update (pv z) (id, n, i, ct, c, o) (some r)) (e' : pv z₁' = update (pv z') (id, n, i, ct', c, o) (some r)) :
    Proofs F tw spare pr z₁ z₁' := by
  have off {t : B32 × Claimed Γ → Option ℤ} {d id' n' l' d' c' o'} (h : l' ∈ F.U.1) :
      update t (id, n, i, d, c, o) (some r) (id', n', l', d', c', o') = t (id', n', l', d', c', o') := update_off fun k => hi (by cases k; exact h)
  refine ⟨level, fun id' n' l' d c' o' h => ?_, fun id' n' l' d c' o' r' h => (H.holds _ _ _ _ _ _ _ h).grow grow,
    fun id' n' l' d c' o' h k => ?_, fun id' n' l' d c' o' h k => ?_, fun id' n' l' d c' o' h k => ?_⟩
  · rw [e, off h]; exact H.noted _ _ _ _ _ _ h
  · rw [e', off h] at k; exact H.corrupt _ _ _ _ _ _ h k
  · by_cases j : (id', n', l', d, c', o') = (id, n, i, ct, c, o)
    · cases j; exact ⟨ct', ht, by rw [e', update_on]; nofun⟩
    · rw [e, update_off j] at k
      exact (H.left _ _ _ _ _ _ h k).imp fun _ a => ⟨a.1, e' ▸ update_ne_none _ a.2⟩
  · by_cases j : (id', n', l', d, c', o') = (id, n, i, ct', c, o)
    · cases j; exact ⟨ct, ht, by rw [e, update_on]; nofun⟩
    · rw [e', update_off j] at k
      exact (H.right _ _ _ _ _ _ h k).imp fun _ a => ⟨a.1, e ▸ update_ne_none _ a.2⟩
theorem prove_tied (H : Good F N led u v) (hi : i ∉ F.U.1) {id b ct ct'} (ht : N.twin (id, b, i) = some (ct, ct')) (n : Fin Γ.ρ.K) (c o) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Good F N led r.2 r'.2) 1 0
      (leftOp F i (.prove id (number b n) ct c o) u) (rightOp F i (.prove id (number b n) ct' c o) v) := by
  rw [left_prove, right_prove, show (u.1.vault i).drawn = (v.1.1.vault i).drawn by rw [H.vault i]]
  refine Coupled.map ((chk_prove H.proofs.level i id _ ct ct' c o _).mono ?_ le_rfl le_rfl)
  rintro ⟨_ | _, z₁⟩ ⟨_, z₁'⟩ ⟨rfl, k1, k2, k3, k4, -⟩
  · exact ⟨rfl, (H.calm ⟨k1, k2, k3, k4⟩).halt _⟩
  · exact ⟨rfl, (H.repool k2 (H.proofs.honest hi (by rwa [number_div]) k1 k2 k3 k4)).halt _⟩
theorem prove_ok (id b n os) : StepOk F (.prove id b n os) := by
  refine stepOk_plain (fun _ _ _ => rfl) fun N led u v i run H hi => ?_
  rcases a : (N.ledger i).pools id with _ | p
  · simp only [control, a, ((H.ledger i).absent id a).1]
    exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, a]; rfl⟩ (H.same i)))
  obtain ⟨stage, a', rel⟩ := (H.ledger i).held id p a
  have rel := rel b
  generalize e : p.stage b = s, e' : stage b = s' at rel
  cases rel with
  | scored ct ct' picks o ht =>
    rcases h : picks n with _ | c
    · simp only [control, a, a', e, e', h]
      exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, a, e, h]; rfl⟩ (H.restage a a' .used)))
    simp only [control, a, a', e, e', h]
    split_ifs with k
    · refine (Ties.op ((prove_tied H hi ht n c (o n)).mono (fun _ _ => .inr) le_rfl le_rfl)).seq ?_
      rintro ⟨_ | _, u'⟩ ⟨_, v'⟩ - ⟨rfl, G⟩
      · exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, a, e, h, if_pos k]; rfl⟩ (G.restage a a' .used)))
      · exact .pure (.inr (closes_pure (by simp only [Notes.after, ht]; rfl) ⟨_, by simp only [control, a, e, h, if_pos k]; rfl⟩
          (G.restage a a' (.proved ct ct' n c os ht))))
    · exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, a, e, h, if_neg k]; rfl⟩ (H.restage a a' .used)))
  | _ =>
    simp only [control, a, a', e, e']
    exact .pure (.inr (closes_pure rfl ⟨_, by simp only [control, a, e]; rfl⟩ (H.same i)))

end Glaze.Game.Quantum.Sessions.Pairing
