import Ml87.Glaze.Joined.Proof.Pool.LayeredAsk
-- A copy of `Glaze.Joined.Proof.Pool.LayeredPool` at the constants of ML-DSA-87.
/-! # Toss, Link, Check and the pass -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {k : Public} {J : List (Sid × Order Γ)} {rs : Party Γ.ρ → Rounds Γ}
  {s : Shared Γ × Table Γ} {H : Bytes → Option Out} {u : Up Γ} {t : CoinSt Γ × BaseSt Γ} {i : Party Γ.ρ}

def accepted (z : Board Γ) (id : Sid) (X : Party Γ.ρ → Prop) (L : Party Γ.ρ → Listed) : Board Γ := { z with
  bound := fun r => if r.1 = id ∧ X r.2.1 ∧ (L r.2.1).nodes[r.2.2.1]? = some r.2.2.2 then (z.bound r).or (some none) else z.bound r
  keyed := fun r => if r.1 = id ∧ X r.2.1 ∧ r.2.2 = (L r.2.1).key then (z.keyed r).or (some none) else z.keyed r }
theorem accept_each {n : ℕ} (f : Fin n → Option (Party Γ.ρ)) (id L) (c) (z : Board Γ) (T : Table Γ) (w) :
    lawWith (bot ν C w) (each n fun j => (f j).elim (pure ()) fun l => post₂ (.accept id l (L l))) ((c, z), T) =
      .pure (fun _ => (), (c, accepted z id (fun l => ∃ j, f j = some l) L), T) := by
  induction n generalizing z with
  | zero => simp only [accepted, IsEmpty.exists_iff, false_and, and_false, if_false]; rfl
  | succ n ih =>
    have : lawWith (bot ν C w) ((f 0).elim (pure ()) fun l => post₂ (.accept id l (L l))) ((c, z), T) = .pure ((), (c, accepted z id (f 0 = some ·) L), T) := by
      cases f 0 with
      | none => simp only [accepted, reduceCtorEq, false_and, and_false, if_false]; rfl
      | some l =>
        refine (bot_post ..).trans ((PMF.pure_map ..).trans ?_)
        simp only [accepted]; congr 5 <;> funext ⟨a, l', y⟩
        · by_cases e : l' = l
          · subst e; simp
          · simp [e, Ne.symm e]
        · rw [update_or]
          by_cases e : l' = l
          · subst e; simp
          · simp [e, Ne.symm e]
    rw [each_succ, lawWith_seq, this, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind, lawWith_pure]
    simp only [accepted, Fin.exists_fin_succ]
    congr 5 <;> funext y <;> by_cases a : f 0 = some y.2.1 <;> by_cases b : ∃ j : Fin n, f j.succ = some y.2.1 <;> simp only [a, b, true_and, false_and, and_false, if_false,
      true_or, false_or] <;> split_ifs <;> simp
theorem bot_accept (S : Finset (Party Γ.ρ)) (id : Sid) (L : Party Γ.ρ → Listed) (s : Shared Γ × Table Γ) (w) :
    lawWith (bot ν C w) (forMembers S () fun l => post₂ (.accept id l (L l))) s = .pure (fun _ => (), (s.1.1, accepting s.1.2 id S L), s.2) := by
  have := accept_each (ν := ν) (C := C) (fun l => if l ∈ S then some l else none) id L s.1.1 s.1.2 s.2 w
  convert this using 5
  · rw [forMembers]; congr 1; funext l; split_ifs <;> rfl
  · simp [accepted, accepting]
/-- The input names the pool. -/
def About (id : Sid) : In₂ Γ → Prop
  | .toss a _ | .link a _ | .check a .. | .ready a => a = id
  | _ => True
theorem sim_next (h : Rel C K k J rs s H u t) (hi : i ∉ C) (tr) {id r v} (er : rs i id = some r) (f : u.seats i id = some (seat r v)) (x : In₂ Γ) (hx : About id x) :
    Sim (bot ν C (some i)) (low C) (r.next tr i x) s (pooling C i tr id (seat r v) u x) t
      fun a s' b t' => b.1 = a.map (·.1) ∧ Rel C K k J (a.elim rs fun y => update rs i (update (rs i) id (some y.2))) s' H b.2 t' ∧
        ∀ y ∈ a, r.step ≠ 5 ∧ y.2.order = r.order := by
  have fin {y : Said₂ Γ × Round Γ} (a : r.step ≠ 5) (b : y.2.order = r.order := by rfl) : ∀ y' ∈ some y, r.step ≠ 5 ∧ y'.2.order = r.order := fun _ e => by cases e; exact ⟨a, b⟩
  cases x <;> try exact Sim.pure ⟨rfl, h, nofun⟩
  all_goals cases hx; simp only [Round.next, pooling]
  case toss lines =>
    refine Sim.ite Iff.rfl (fun m => ?_) fun _ => ?_
    swap
    · obtain ⟨L, b⟩ := low_completing (C := C) (id := id) t tr (seat r v) u
      exact .map_right (.both_pure b ⟨rfl, h.lists L, nofun⟩)
    have st : r.step = 1 := m.1
    obtain ⟨t₁, a, e⟩ := low_accept (C := C) r.set id lines h.start
    refine .left_pure (bot_accept ..) (.right_pure a ?_)
    have h₁ : Rel C K k J rs ((s.1.1, accepting s.1.2 id r.set lines), s.2) H { u with board := accepting u.board id r.set lines } t₁ :=
      h.move e.tabs e.grow (e.coins ▸ h.coins) (Later.refl _) (by rw [e.coins]) ⟨fun y => ite_or_map (h.board.bound y) rfl, fun y => ite_or_map (h.board.keyed y) rfl,
        h.board.proved, h.board.tied⟩ (fun _ _ _ => ⟨fun _ _ _ _ => ite_or_old (by simp), fun _ _ _ => ite_or_old (by simp)⟩) rfl rfl rfl
    refine sim_run h₁ (by rfl) fun y hy h₂ => ?_
    obtain ⟨t₃, a, e⟩ := low_show (C := C) _ h₂.start ((h₂.sat hi er f).cells.trans (if_neg (by omega)))
    refine .right_pure a (.map_right ?_)
    obtain ⟨L, b⟩ := low_completing (C := C) (id := id) t₃ tr _ _
    have h₃ := h₂.still e
    have d := h₃.sat hi er f
    refine .both_pure b ⟨rfl, (h₃.next (r := { r with step := 2, lines }) (e := v) ⟨d.late, d.dealt, fun _ => d.early (by omega), by simp, fun _ => ?_, fun _ => d.unlinked (by omega), by simp, by simp,
      d.cells.trans (if_neg (by omega)), d.bound.keep (Kept.refl ..) (by simp)⟩).lists L, fin (by omega)⟩
    obtain ⟨P, -, c, -, -, tk, -⟩ := (h₁.sat hi er f).dealt
    cases (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨_, (update_self ..).trans (congrArg _ c), by simp [tk]⟩
  case link secrets =>
    refine Sim.seq (sim_oracles _ _ (fun l _ _ _ => sim_oracle _) h.start) ?_
    rintro cms s₁ _ t₁ ⟨rfl, e₁⟩
    refine Sim.ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, h.still e₁, nofun⟩
    have st : r.step = 2 := m.1
    refine Sim.seq (sim_oracle _ e₁) ?_
    rintro seed s₂ _ t₂ ⟨rfl, e₂⟩
    refine Sim.seq (sim_oracle _ e₂) ?_
    rintro lam s₃ _ t₃ ⟨rfl, e₃⟩
    refine Sim.seq (sim_read _ e₃) ?_
    rintro Υ s₄ _ t₄ ⟨e₄, -, rfl, tie⟩
    replace h := h.still e₄
    have d := h.sat hi er f
    by_cases y : ∃ x, u.board.keyed (id, i, r.own.key) = some (some (some i, x))
    swap
    · erw [if_neg y]
      rw [own (h.board.keyed _)] at y
      refine .left_pure (a := false) (s' := s₄) ((bot_post ..).trans ?_) (.pure ⟨rfl, h, nofun⟩)
      simp only [board, show ∀ x, s₄.1.2.keyed _ ≠ _ from not_exists.1 y, false_and, exists_false, reduceCtorEq, or_self, if_false, decide_false]
      exact PMF.pure_map ..
    erw [if_pos y]
    obtain ⟨x, y⟩ := (own (h.board.keyed _) _).1 y
    obtain ⟨-, rfl⟩ := d.bound.key _ _ _ y
    have ok : ∃ x, s₄.1.2.keyed (id, i, r.own.key) = some (some (some i, x)) ∧ KeyClaim.Holds ⟨seed, Υ, r.ν + Υ *ᵥ hat r.κ⟩ x := ⟨_, y, d.bound.short, rfl⟩
    refine .left_pure (a := true) (s' := ((s₄.1.1, { s₄.1.2 with tied := insert ((id, i, r.own.key), ⟨seed, Υ, r.ν + Υ *ᵥ hat r.κ⟩) s₄.1.2.tied }), s₄.2))
      ((bot_post ..).trans ?_) ?_
    · simp only [board, ok, true_or, if_true, decide_true]; exact PMF.pure_map ..
    have h₄ := h.move (s' := ((s₄.1.1, { s₄.1.2 with tied := insert ((id, i, r.own.key), ⟨seed, Υ, r.ν + Υ *ᵥ hat r.κ⟩) s₄.1.2.tied }), s₄.2))
      (u' := { u with board.tied := insert ((id, i, r.own.key), ⟨seed, Υ, r.ν + Υ *ᵥ hat r.κ⟩) u.board.tied }) h.tabs (Grow.refl _) h.coins (Later.refl _) rfl
      ⟨h.board.bound, h.board.keyed, h.board.proved, congrArg (insert _) h.board.tied⟩ (fun _ _ _ => Kept.refl ..) rfl rfl rfl
    refine sim_run h₄ (x := .open id _ lam) rfl fun y _ h₅ => ?_
    replace d := h₅.sat hi er f
    have cl := d.cells.trans (if_neg (by omega))
    refine .right_pure (low_tie cl (d.unlinked (by omega)).2 _) ?_
    obtain ⟨w, a, b⟩ := low_link (t := ({ t₄.1 with coins := y.2, tied := insert (id, i) t₄.1.tied }, t₄.2)) hi h₅.tabs d.dealt (d.unlinked (by omega)).1 lam
    refine .right_pure a (.pure ⟨?_, h₅.sit (r := { r with step := 3, secrets, seed, lam, tie := r.ν + Υ *ᵥ hat r.κ }) (e := { v with sent := fun g => w g + linkOf lam (v.known g).1 (v.known g).2 }) h₅.tabs (Grow.refl _) (fun _ _ => rfl) rfl (Later.refl _)
      (fun x ne => by simp [marks, ne]) h₅.board (fun _ _ _ _ => Kept.refl ..) rfl ⟨d.late, d.dealt, fun _ => d.early (by omega), by simp, fun _ => d.sealed (by omega), by simp,
        fun _ => ⟨update_self .., b, _, tie, rfl⟩, by simp, cl, d.bound.keep (Kept.refl ..) (by simp)⟩ rfl h.joins, fin (by omega)⟩)
    simp only [seat, b, ← d.early (by omega)]; rfl
  case check links ties marked =>
    refine Sim.ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, h, nofun⟩
    have st : r.step = 3 := m.1
    refine Sim.seq (sim_oracles _ _ (fun l _ _ _ e => .ite Iff.rfl (fun _ => .pure ⟨rfl, e⟩) fun _ => .seq (sim_oracle _ e) ?_) h.start) ?_
    · rintro Υ s₁ _ t₁ ⟨rfl, e₁⟩
      exact .of_laws (bot_post ..) rfl (Cp.map_left (Cp.pure ⟨decide_eq_decide.2 (by rw [h.board.tied, e₁.ideal]; rfl), e₁⟩))
    rintro ok s₁ _ t₁ ⟨rfl, e₁⟩
    replace h := h.still e₁
    refine Sim.ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, h, nofun⟩
    have d := h.sat hi er f
    refine sim_run h ?_ fun y _ h₂ => ?_
    · refine if_pos (.inr ⟨(d.linked st.ge).1, fun P hP => ?_⟩)
      obtain ⟨P', e, a⟩ := d.sealed (by omega)
      rw [h.coins] at e; cases e.symm.trans hP; exact a
    replace d := h₂.sat hi er f
    exact .pure ⟨rfl, h₂.next (r := { r with step := 4, links, ties }) (e := v) ⟨d.late, d.dealt, fun _ => d.early (by omega), by simp, fun _ => d.sealed (by omega), by simp, fun _ => d.linked st.ge, fun _ => m.2.1,
      d.cells.trans (if_neg (by omega)), d.bound.keep (Kept.refl ..) (by simp)⟩, fin (by omega)⟩
  case ready =>
    refine Sim.ite Iff.rfl (fun st => ?_) fun _ => .pure ⟨rfl, h, nofun⟩
    have d := h.sat hi er f
    obtain ⟨P, -, e, -⟩ := (h.sat hi er f).dealt
    obtain ⟨lam, sent, tie⟩ := d.linked (by omega)
    refine .map (.of_laws ((bot_run ..).trans (PMF.pure_map ..)) ((low_own ..).trans (PMF.pure_map ..)) (Cp.pure ?_))
    simp only [← h.coins, e, Option.bind_some]
    cases P.vouched i
    · exact ⟨rfl, h, nofun⟩
    rcases a : P.shares with _ | w
    · exact ⟨rfl, h, nofun⟩
    simp only [Option.bind_some, Option.map_some, Option.elim_some, if_neg hi, if_pos d.late, show t.1.lam (id, i) = _ from lam, Option.getD_some]
    exact ⟨trivial, h.next (r := { r with step := 5, coins := w i + r.pads }) (e := { v with mine := fun g => linkOf r.lam (w i g).1 (w i g).2 + v.sent g }) ⟨d.late, d.dealt, by simp,
      fun _ => ⟨⟨P, e, w, a, rfl⟩, fun g => by rw [Round.link]; simp only [sent, Pi.add_apply, linkOf_add]⟩, fun _ => d.sealed (by omega), by simp, fun _ => ⟨lam, sent, tie⟩,
      fun _ => d.ties st.ge, d.cells.trans (if_neg (by omega)), d.bound.keep (Kept.refl ..) (by simp)⟩, fin (by omega)⟩

end Glaze.Game.Joined.Hybrid.Lay
