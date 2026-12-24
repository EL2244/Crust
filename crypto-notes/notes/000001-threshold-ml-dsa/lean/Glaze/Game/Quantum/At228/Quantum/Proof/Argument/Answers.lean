import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Joins
/-! # Answer in the two worlds with the board -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Like Only Replies Tied answer_form answer_still asked blocks checking claimAt claimAt_congr each_eq_fold eval_claim face_eq ideal_prove merge only_among only_claim prove_merge prove_other reads received_eq received_none)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Only
export Glaze.Game.Argument.Host.Only (law)
end Glaze.Game.At228.Argument.Host.Only
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (both fold seq)
end Glaze.Game.At228.Argument.Host.Tied
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument At228.Argument.Host
open _root_.Quantum.Extract (Call lift)
open _root_.Quantum.Extract renaming beside → besides
open Finset hiding image
variable {Γ : Setting} {τ Z : Type} {V : Z → Type} {H : Depth Γ τ} {g : Host.Fixed Γ} {gz : (z : Z) → V z} {C : Finset (Party Γ.ρ)} {k : Public}
  {i : Party Γ.ρ} {run Qa Qs Qr : ℕ}
  {w log : Log (scheme₂ Γ)} {st state : Party Γ.ρ → State₂ Γ} {z b : Ideal Γ} {n : Noted Γ} {d : Bench Γ} {u : τ}
  {os : Party Γ.ρ → Option Opening} {id : B32}
  {j : ℕ} {s : State₂ Γ}

/-- The check of the opening of member `l`. -/
def vetting (i : Party Γ.ρ) (s : State₂ Γ) (os : Party Γ.ρ → Option Opening) (d : Bench Γ) (id : B32) (j : ℕ) (replies replies' : Replies Γ)
    (l : Party Γ.ρ) : OnBench V Γ (Replies Γ) := do
  let some (ℓ, o) := picked i s os id j replies l | pure (update replies' l none)
  let some (p, c) ← boarded (claimOf s id j l ℓ) | pure (update replies' l none)
  let r := (id, l, (p.lines l).1)
  if ← bench (d.reads (o.check r (p.size / Γ.ρ.K) c.shown)) then
    let _ ← boarded (move₂ (.ideal none (.prove r c (radiusFor ((d.found r).getD fun _ => none) c)))); pure replies'
  else pure (update replies' l none)
theorem ahead_answer (r : Replies Γ) : ahead (V := V) C i s os d (.answer id j r) =
    (fun r => (.answer id j r, d)) <$> (List.finRange Γ.ρ.N).foldlM (vetting i s os d id j r) r := rfl
theorem vetting_none {r r' l} (e : picked i s os id j r l = none) : vetting (V := V) i s os d id j r r' l = pure (update r' l none) := by
  simp only [vetting, e]

theorem paired_answer {r} (h : Begins C k i run Qa Qs Qr log st state (.answer id j r) z n (deskOf d)) :
    Paired H g gz C k i run Qa Qs Qr w log st state os (.answer id j r) z d u b := by
  by_cases a : ∃ x ct m c xs, (state i).1.2.1.pools id = some x ∧ x.stage j = .proved ct m c xs
  swap
  · have a' := fun x ct m c xs e st => a ⟨x, ct, m, c, xs, e, st⟩
    have (l : List (Party Γ.ρ)) (r') : ∃ r'', l.foldlM (vetting (V := V) i (st i) os d id j r) r' = pure r'' := by
      induction l generalizing r' with
      | nil => exact ⟨r', rfl⟩
      | cons y l ih =>
        rw [List.foldlM_cons, vetting_none, pure_bind]; · exact ih _
        cases e : (st i).2 id
        · simp only [picked, e]; rfl
        · rw [picked_eq e, received_none (h.shadow.ledger ▸ a')]; split <;> rfl
    obtain ⟨r', e⟩ := this (List.finRange _) r
    exact paired_quiet h (x' := .answer id j r') (.inr (.inl ⟨id, j, r, r', rfl, rfl⟩)) (by rw [ahead_answer, e]; rfl) (fun _ => rfl)
      (by rw [answer_still a', answer_still a']) (by rw [answer_still a']; exact .inr rfl)
  obtain ⟨x, ct, m, c, xs, e, stage⟩ := a
  obtain ⟨p, e₁, e₂, -, e₄, -⟩ := h.sound.held id x e
  obtain ⟨q, e', f⟩ := h.shadow.of e₁ e₄
  obtain ⟨y, hy⟩ := answer_form (g := g) (i := i) (run := run) e e₁ stage
  have et : (st i).1.2.1.pools id = some x := h.shadow.ledger ▸ e
  have size : q.size / Γ.ρ.K = blocks z id := by rw [(face_eq f).2.1, (h.sound.round id p e₁).2.1, Nat.mul_div_cancel _ m.pos]
  have pick (l) : picked i (st i) os id j r l =
      if l ∈ x.set.erase i then (received i (state i) id j r l).bind fun ℓ => (os l).map (ℓ, ·) else none := by
    rw [picked_eq e', received_eq et e' stage, received_eq e e₁ stage, h.shadow.link id x j ct m c xs p q e stage e₁ e', (face_eq f).1,
      (face_eq f).2.2.2.2.2.2.1, e₂]
  let W (b : Ideal Γ) (l ℓ) := decide (b.proved ((id, l, (p.lines l).1), (claimAt g p l (number j m) ct c (xs l) ℓ).shown) ≠ none)
  let I (L : List (Party Γ.ρ)) (u : (Party Γ.ρ → Bool) × Side Γ τ) (u' : Replies Γ × Config (scheme₂ Γ) × τ) : Prop :=
    L.Nodup ∧ u.2.1 = (z, none) ∧ ∃ r', u' = (r', ⟨log, state, merge z u.2.2.2⟩, u.2.2.1.2) ∧ u.2.2.1.1 = d ∧ (∀ l ∈ L, r' l = r l) ∧
    ∀ l ∉ L, if l ∈ x.set.erase i then r' l = none ∧ u.1 l = false ∨
      r' l = r l ∧ ∃ ℓ, received i (state i) id j r l = some ℓ ∧ u.1 l = W u.2.2.2 l ℓ else u.1 l = true
  rw [Paired, hy, lawWith_map, forMembers, each_eq_fold _ fun _ => true, ahead_answer, bind_map_left, lawWith_seq]
  refine Tied.seq (Tied.fold (u := (_, _)) (u' := (_, _)) (I := I) ?_ _
    ⟨List.nodup_finRange _, rfl, r, rfl, rfl, fun _ _ => rfl, fun l c => (c (List.mem_finRange l)).elim⟩) ?_
  · rintro l L ⟨v, _, ⟨d', t⟩, b'⟩ _ ⟨a₀, rfl, r', rfl, rfl, a₂, a₃⟩
    dsimp only at a₃ ⊢
    have close (a : Bool) (r'' : Replies Γ) (t' : τ) (b'' : Ideal Γ) (c₁ : ∀ l', l' ≠ l → r'' l' = r' l')
        (c₃ : ∀ l', l' ≠ l → W b'' l' = W b' l') (c₄ : if l ∈ x.set.erase i then r'' l = none ∧ a = false ∨
          r'' l = r l ∧ ∃ ℓ, received i (state i) id j r l = some ℓ ∧ a = W b'' l ℓ else a = true) :
        I L (update v l a, (z, none), (d', t'), b'') (r'', ⟨log, state, merge z b''⟩, t') := by
      obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 a₀
      refine ⟨n₂, rfl, r'', rfl, rfl, fun l' c => (c₁ l' fun e => n₁ (e ▸ c)).trans (a₂ l' (.tail _ c)), fun l' c => ?_⟩
      by_cases e : l' = l
      · subst e; simpa only [update_self] using c₄
      · simpa only [update_of_ne e, c₁ l' e, c₃ l' e] using a₃ l' fun c' => (List.mem_cons.1 c').elim e c
    have off (a : Bool) (t' : τ) (c₄ : if l ∈ x.set.erase i then a = false else a = true) :=
      close a (update r' l none) t' b' (fun _ e => update_of_ne e ..) (fun _ _ => rfl) (by
        split
        · rw [if_pos ‹_›] at c₄; exact .inl ⟨update_self .., c₄⟩
        · rwa [if_neg ‹_›] at c₄)
    by_cases hl : l ∈ x.set.erase i
    swap
    · rw [vetting_none (by rw [pick, if_neg hl]), if_neg hl]; exact Coupled.pure (off true _ (by rw [if_neg hl]))
    rw [if_pos hl, checking]
    cases q₁ : received i (state i) id j r l with
    | none => rw [vetting_none (by rw [pick, if_pos hl, q₁]; rfl)]; exact Coupled.pure (off false _ (by rw [if_pos hl]))
    | some ℓ =>
      simp only [Option.elim_some, lawWith_map, lawWith_call, unbarred]
      cases q₂ : os l with
      | none =>
        rw [vetting_none (by rw [pick, if_pos hl, q₁, q₂]; rfl), Option.elim_none, PMF.pure_map]
        exact Coupled.pure (off false _ (by rw [if_pos hl]))
      | some o =>
        rw [Option.elim_some, use_verify]
        simp only [vetting, pick, if_pos hl, q₁, q₂, Option.bind_some, Option.map_some, lawWith_seq, deep_only (only_claim ..),
          eval_claim e' et stage, PMF.pure_bind, law_bench, checkLaw, PMF.bind_map, PMF.map_comp, (face_eq f).2.2.2.1, size, Option.getD_some,
          claimAt_congr (face_eq f).2.2.2.2.1 (face_eq f).2.2.2.2.2.1]
        refine Tied.both _ fun u hu => ?_
        by_cases ok : u.1
        · simp only [Function.comp, ok, if_true, lawWith_seq, deep_ideal h.bad,
            ideal_prove, prove_merge, PMF.pure_map, PMF.pure_bind, lawWith_pure, (face_eq f).2.2.2.1]
          refine Coupled.pure (close _ r' _ _ (fun _ _ => rfl) (fun l' e => ?_) ?_)
          · funext ℓ'; simp only [W]; rw [prove_other]; simp [e]
          · rw [if_pos hl]; exact .inr ⟨a₂ l (.head _), ℓ, q₁, rfl⟩
        · simp only [Function.comp, ok, if_false, lawWith_pure]
          exact Coupled.pure (off false _ (by rw [if_pos hl]))
  · rintro ⟨v, _, ⟨_, t⟩, b'⟩ _ ⟨-, rfl, r', rfl, rfl, -, a₃⟩
    dsimp only at a₃ ⊢
    have like : Like (.answer id j r) (.answer id j r') := .inr (.inl ⟨id, j, r, r', rfl, rfl⟩)
    have := Host.Only.law (H := asked C i) (e := Host.reads (merge z b')) (s := merge z b') (only_among (A := fun x => ∃ r s, x = .verify r s)
      (S := x.set.erase i) (d := true) (f := checking g id p (number j m) ct c xs (received i (state i) id j r')) fun l _ => by
        unfold checking; cases received i (state i) id j r' l; exacts [trivial, .call ⟨_, _, rfl⟩]) (by rintro _ ⟨_, _, rfl⟩; rfl)
    rw [law_remain h.bad h.honest (h.allows _ like), hy, lawWith_map, this]
    have ev (l) : Hop.eval (Host.reads (merge z b')) (forMembers (x.set.erase i) true (checking g id p (number j m) ct c xs
        (received i (state i) id j r'))) l = if l ∈ x.set.erase i then (received i (state i) id j r' l).elim false (W b' l) else true := by
      simp only [forMembers, Hop.eval_each, checking]; split
      · cases received i (state i) id j r' l <;> rfl
      · rfl
    have same : (∀ l, v l = true) ↔ ∀ l, Hop.eval (Host.reads (merge z b')) (forMembers (x.set.erase i) true (checking g id p (number j m) ct c xs
        (received i (state i) id j r'))) l = true := by
      simp only [ev]
      by_cases all : ∀ l ∈ x.set.erase i, r' l = r l ∧ ∃ ℓ, received i (state i) id j r l = some ℓ ∧ v l = W b' l ℓ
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
    simp only [PMF.pure_map, PMF.pure_bind, behindLaw, Function.comp, ← same]
    exact Coupled.pure ⟨_, like, rfl, rfl, h.faces.keep rfl nofun, fun _ _ _ => rfl⟩

end Glaze.Game.At228.Quantum.Argument.Reduce
