import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Join
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Answer` at the constants of ML-DSA-87.
/-! # Answer in the two worlds with the board -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {C : Finset (Party Γ.ρ)} {k : Public} {i : Party Γ.ρ} {run Qa Qs Qr : ℕ} {w log : Log (scheme₂ Γ)}
  {st state : Party Γ.ρ → State₂ Γ} {z b : Ideal Γ} {n : Noted Γ} {d : Desk Γ} {os : Party Γ.ρ → Option Opening} {id : B32} {j : ℕ}
  {s t : State₂ Γ}

abbrev Replies (Γ : Setting) := Party Γ.ρ → Option ((Dig × ℕ × Score) × Four)
theorem received_eq {x p ct m c xs} (e : s.1.2.1.pools id = some x) (e₁ : s.2 id = some p) (st : x.stage j = .proved ct m c xs)
    (r : Replies Γ) (l) : received i s id j r l = if (∀ a ∈ p.set.erase i, ∃ y ∈ r a, y.1 = (ct, m, xs a)) ∧
      (p.coins (p.order.number j m)).link p.lam + ∑ a ∈ p.set.erase i, (r a).elim 0 (·.2) = p.links (p.order.number j m) then (r l).map (·.2) else none := by
  simp only [received, e, e₁, Option.bind_eq_bind, Option.bind_some, st]
theorem received_none (m : ∀ x ct n c os, s.1.2.1.pools id = some x → x.stage j ≠ .proved ct n c os) (r : Replies Γ) (l) :
    received i s id j r l = none := by
  cases e₁ : s.2 id <;> cases e : s.1.2.1.pools id <;> simp only [received, e, e₁, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
  split
  · exact (m _ _ _ _ _ e ‹_›).elim
  · rfl
/-- The share of the link and the opening that the reduction checks for member `l`. -/
def picked (i : Party Γ.ρ) (s : State₂ Γ) (os : Party Γ.ρ → Option Opening) (id : B32) (j : ℕ) (r : Replies Γ) (l : Party Γ.ρ) :
    Option (Four × Opening) := do pure (← if l ∈ (← s.2 id).set.erase i then received i s id j r l else none, ← os l)
def body (i : Party Γ.ρ) (s : State₂ Γ) (os : Party Γ.ρ → Option Opening) (id : B32) (j : ℕ) (replies : Replies Γ) (u : Replies Γ × Desk Γ)
    (l : Party Γ.ρ) : OnBoard Γ (Replies Γ × Desk Γ) := do
  let some (ℓ, o) := picked i s os id j replies l | pure (update u.1 l none, u.2)
  let some (p, c) ← claimOf s id j l ℓ | pure (update u.1 l none, u.2)
  let r := (id, l, (p.lines l).1); let (ok, g) ← u.2.pen (reading (o.check r p.order.shape c.shown))
  if ok then
    let _ ← move₂ (.ideal none (.prove r c (radiusFor ((g.found r).getD fun _ => none) c))); pure (u.1, g)
  else pure (update u.1 l none, g)
theorem before_answer (r : Replies Γ) : before i s os d (.answer id j r) =
    (fun u => (.answer id j u.1, u.2)) <$> (List.finRange Γ.ρ.N).foldlM (body i s os id j r) (r, d) := rfl
theorem picked_eq {q} (e : s.2 id = some q) (r : Replies Γ) (l) : picked i s os id j r l =
    if l ∈ q.set.erase i then (received i s id j r l).bind fun ℓ => (os l).map (ℓ, ·) else none := by
  simp only [picked, e, Option.bind_eq_bind, Option.bind_some]
  split
  · cases os l <;> rfl
  · rfl
theorem body_none {r u l} (e : picked i s os id j r l = none) : body i s os id j r u l = pure (update u.1 l none, u.2) := by
  simp only [body, e]

theorem Begins.answer {r} (h : Begins C k i run Qa Qs Qr log st state (.answer id j r) z n d) :
    Claim g C k i run Qa Qs Qr w log st state os (.answer id j r) z d b := by
  by_cases a : ∃ x ct m c xs, (state i).1.2.1.pools id = some x ∧ x.stage j = .proved ct m c xs
  swap
  · have a' := fun x ct m c xs e st => a ⟨x, ct, m, c, xs, e, st⟩
    have (l : List (Party Γ.ρ)) (r') : ∃ r'', l.foldlM (body i (st i) os id j r) (r', d) = pure (r'', d) := by
      induction l generalizing r' with
      | nil => exact ⟨r', rfl⟩
      | cons y l ih =>
        rw [List.foldlM_cons, body_none, pure_bind]; · exact ih _
        cases e : (st i).2 id
        · simp only [picked, e]; rfl
        · rw [picked_eq e, received_none (h.shadow.ledger ▸ a')]; split <;> rfl
    obtain ⟨r', e⟩ := this (List.finRange _) r
    exact h.quiet (x' := .answer id j r') (.inr (.inl ⟨id, j, r, r', rfl, rfl⟩)) (by rw [before_answer, e]; rfl) (fun _ => rfl)
      (by rw [answer_still a', answer_still a']) (by rw [answer_still a']; exact .inr rfl)
  obtain ⟨x, ct, m, c, xs, e, stage⟩ := a
  obtain ⟨p, e₁, e₂, e₃, e₄, -⟩ := h.sound.held id x e
  obtain ⟨q, e', f⟩ := h.shadow.of e₁ e₄
  obtain ⟨y, hy⟩ := answer_form (g := g) (i := i) (run := run) e e₁ e₃ stage
  have et : (st i).1.2.1.pools id = some x := h.shadow.ledger ▸ e
  have size : orderAt z id = p.order := (h.sound.round id p e₁).2.1.symm
  have pick (l) : picked i (st i) os id j r l =
      if l ∈ x.set.erase i then (received i (state i) id j r l).bind fun ℓ => (os l).map (ℓ, ·) else none := by
    rw [picked_eq e', received_eq et e' stage, received_eq e e₁ stage, h.shadow.link id x j ct m c xs p q e stage e₁ e', (face_eq f).1,
      (face_eq f).2.2.2.2.2.2.1, (face_eq f).2.1, e₂]
  let V (b : Ideal Γ) (l ℓ) := decide (b.proved ((id, l, (p.lines l).1), (claimAt g p l (p.order.number j m) ct c (xs l) ℓ).shown) ≠ none)
  let I (L : List (Party Γ.ρ)) (u : (Party Γ.ρ → Bool) × Near Γ) (u' : (Replies Γ × Desk Γ) × Config (scheme₂ Γ)) : Prop :=
    L.Nodup ∧ u.2.1 = (z, none) ∧ ∃ r', u' = ((r', u.2.2.1), ⟨log, state, merge z u.2.2.2⟩) ∧ u.2.2.1.faked = d.faked ∧ (∀ l ∈ L, r' l = r l) ∧
    ∀ l ∉ L, if l ∈ x.set.erase i then r' l = none ∧ u.1 l = false ∨
      r' l = r l ∧ ∃ ℓ, received i (state i) id j r l = some ℓ ∧ u.1 l = V u.2.2.2 l ℓ else u.1 l = true
  rw [Claim, hy, lawWith_map, forMembers, each_eq_fold _ fun _ => true, before_answer, bind_map_left, lawWith_seq]
  refine Tied.seq (Tied.fold (u := (_, _)) (u' := (_, _)) (I := I) ?_ _
    ⟨List.nodup_finRange _, rfl, r, rfl, rfl, fun _ _ => rfl, fun l c => (c (List.mem_finRange l)).elim⟩) ?_
  · rintro l L ⟨v, _, d', b'⟩ _ ⟨a₀, rfl, r', rfl, a₁, a₂, a₃⟩
    dsimp only at a₁ a₃ ⊢
    have close (a : Bool) (r'' : Replies Γ) (d'' : Desk Γ) (b'' : Ideal Γ) (c₁ : ∀ l', l' ≠ l → r'' l' = r' l') (c₂ : d''.faked = d.faked)
        (c₃ : ∀ l', l' ≠ l → V b'' l' = V b' l') (c₄ : if l ∈ x.set.erase i then r'' l = none ∧ a = false ∨
          r'' l = r l ∧ ∃ ℓ, received i (state i) id j r l = some ℓ ∧ a = V b'' l ℓ else a = true) :
        I L (update v l a, (z, none), d'', b'') ((r'', d''), ⟨log, state, merge z b''⟩) := by
      obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 a₀
      refine ⟨n₂, rfl, r'', rfl, c₂, fun l' c => (c₁ l' fun e => n₁ (e ▸ c)).trans (a₂ l' (.tail _ c)), fun l' c => ?_⟩
      by_cases e : l' = l
      · subst e; simpa only [update_self] using c₄
      · simpa only [update_of_ne e, c₁ l' e, c₃ l' e] using a₃ l' fun c' => (List.mem_cons.1 c').elim e c
    have off (a : Bool) (d'' : Desk Γ) (c₂ : d''.faked = d.faked) (c₄ : if l ∈ x.set.erase i then a = false else a = true) :=
      close a (update r' l none) d'' b' (fun _ e => update_of_ne e ..) c₂ (fun _ _ => rfl) (by
        split
        · rw [if_pos ‹_›] at c₄; exact .inl ⟨update_self .., c₄⟩
        · rwa [if_neg ‹_›] at c₄)
    by_cases hl : l ∈ x.set.erase i
    swap
    · rw [body_none (by rw [pick, if_neg hl]), if_neg hl]; exact Coupled.pure (off true _ a₁ (by rw [if_neg hl]))
    rw [if_pos hl, checking]
    cases q₁ : received i (state i) id j r l with
    | none => rw [body_none (by rw [pick, if_pos hl, q₁]; rfl)]; exact Coupled.pure (off false _ a₁ (by rw [if_pos hl]))
    | some ℓ =>
      simp only [Option.elim_some, lawWith_map, lawWith_call, loose]
      cases q₂ : os l with
      | none =>
        rw [body_none (by rw [pick, if_pos hl, q₁, q₂]; rfl), Option.elim_none, PMF.pure_map]
        exact Coupled.pure (off false _ a₁ (by rw [if_pos hl]))
      | some o =>
        rw [Option.elim_some, board_verify]
        simp only [body, pick, if_pos hl, q₁, q₂, Option.bind_some, Option.map_some, lawWith_seq, law_only g Qa Qs Qr (only_claim ..),
          eval_claim e' et stage, PMF.pure_bind, law_pen, PMF.bind_map, PMF.map_comp, (face_eq f).2.2.2.1, size, Option.getD_some, (face_eq f).2.1,
          claimAt_congr (face_eq f).2.2.2.2.1 (face_eq f).2.2.2.2.2.1 (face_eq f).2.1]
        refine Tied.both _ fun u hu => ?_
        by_cases ok : u.1
        · simp only [Function.comp, ok, if_true, lawWith_seq, law_ideal g Qa Qs Qr h.bad, Option.not_mem_none, false_imp_iff, implies_true,
            ideal_prove, prove_merge, PMF.pure_map, PMF.pure_bind, lawWith_pure, (face_eq f).2.2.2.1]
          refine Coupled.pure (close _ r' _ _ (fun _ _ => rfl) ((pen_faked hu).trans a₁) (fun l' e => ?_) ?_)
          · funext ℓ'; simp only [V]; rw [prove_other]; simp [e]
          · rw [if_pos hl]; exact .inr ⟨a₂ l (.head _), ℓ, q₁, rfl⟩
        · simp only [Function.comp, ok, if_false, lawWith_pure]
          exact Coupled.pure (off false _ ((pen_faked hu).trans a₁) (by rw [if_pos hl]))
  · rintro ⟨v, _, d', b'⟩ _ ⟨-, rfl, r', rfl, a₁, -, a₃⟩
    dsimp only at a₁ a₃ ⊢
    have like : Like (.answer id j r) (.answer id j r') := .inr (.inl ⟨id, j, r, r', rfl, rfl⟩)
    have := Only.law (H := asked C i) (e := reads (merge z b')) (s := merge z b') (only_among (A := fun x => ∃ r s, x = .verify r s)
      (S := x.set.erase i) (d := true) (f := checking g id p (p.order.number j m) ct c xs (received i (state i) id j r')) fun l _ => by
        unfold checking; cases received i (state i) id j r' l; exacts [trivial, .call ⟨_, _, rfl⟩]) (by rintro _ ⟨_, _, rfl⟩; rfl)
    rw [law_rest h.bad h.honest (h.allows _ like), hy, lawWith_map, this]
    have ev (l) : Hop.eval (reads (merge z b')) (forMembers (x.set.erase i) true (checking g id p (p.order.number j m) ct c xs
        (received i (state i) id j r'))) l = if l ∈ x.set.erase i then (received i (state i) id j r' l).elim false (V b' l) else true := by
      simp only [forMembers, eval_each, checking]; split
      · cases received i (state i) id j r' l <;> rfl
      · rfl
    have same : (∀ l, v l = true) ↔ ∀ l, Hop.eval (reads (merge z b')) (forMembers (x.set.erase i) true (checking g id p (p.order.number j m) ct c xs
        (received i (state i) id j r'))) l = true := by
      simp only [ev]
      by_cases all : ∀ l ∈ x.set.erase i, r' l = r l ∧ ∃ ℓ, received i (state i) id j r l = some ℓ ∧ v l = V b' l ℓ
      · refine forall_congr' fun l => ?_
        split
        · obtain ⟨c₁, ℓ, c₂, c₃⟩ := all l ‹_›
          have : received i (state i) id j r' l = received i (state i) id j r l := by
            rw [received_eq e e₁ stage, received_eq e e₁ stage, ← e₂, c₁, sum_congr rfl fun a ha => by rw [(all a ha).1]]
            exact if_congr (and_congr_left' (forall₂_congr fun a ha => by rw [(all a ha).1])) rfl rfl
          rw [this, c₂, c₃]; rfl
        · have := a₃ l nofun
          rw [if_neg ‹_›] at this; simp only [this]
      · obtain ⟨l, hl, no⟩ := not_forall₂.1 all
        obtain ⟨c₁, c₂⟩ : r' l = none ∧ v l = false := by simpa only [if_pos hl, no, or_false] using a₃ l nofun
        refine iff_of_false (fun c => by simp [c l] at c₂) fun c => ?_
        have := c l
        rw [if_pos hl, received_eq e e₁ stage, c₁] at this
        split at this <;> cases this
    simp only [PMF.pure_map, PMF.pure_bind, afterLaw, Function.comp, ← same]
    exact Coupled.pure ⟨_, like, rfl, rfl, h.faces.keep a₁ nofun, fun _ _ _ => by rw [a₁]⟩

end Glaze.Game.Argument.Host
