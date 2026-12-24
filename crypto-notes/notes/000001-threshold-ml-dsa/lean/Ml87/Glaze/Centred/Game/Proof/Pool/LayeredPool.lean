import Ml87.Glaze.Centred.Game.Proof.Pool.LayeredAsk
-- A copy of `Glaze.Centred.Game.Proof.Pool.LayeredPool` at the constants of ML-DSA-87.
/-! # Steps 2 to 7 of a pool -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {k : Public} {J : List (B32 × Order Γ)} {rs : Party Γ.ρ → Rounds Γ}
  {s : Ideal Γ × Table Γ} {H : Bytes → Option Out} {u : Up Γ} {t : CoinSt Γ × BaseSt Γ} {i : Party Γ.ρ}

def accepted (z : Ideal Γ) (X : Root Γ → Prop) : Ideal Γ := { z with bound := fun r => if X r then (z.bound r).or (some none) else z.bound r }
theorem accept_each {n : ℕ} (f : Fin n → Option (Root Γ)) (z : Ideal Γ) (T : Table Γ) (w) :
    lawWith (bot C w) (each n fun j => (f j).elim (pure ()) fun r => ask₂ (.accept r)) (z, T) =
      .pure (fun _ => (), accepted z fun r => ∃ j, f j = some r, T) := by
  induction n generalizing z with
  | zero => simp only [accepted, IsEmpty.exists_iff, if_false]; rfl
  | succ n ih =>
    have : lawWith (bot C w) ((f 0).elim (pure ()) fun r => ask₂ (.accept r)) (z, T) = .pure ((), accepted z fun r => f 0 = some r, T) := by
      cases f 0 with
      | none => simp only [accepted, reduceCtorEq, if_false]; rfl
      | some r =>
        refine (bot_ask ..).trans ((PMF.pure_map ..).trans ?_)
        simp only [accepted]; congr 4; funext y
        by_cases e : y = r
        · subst e; simp
        · simp [e, Ne.symm e]
    rw [each_succ, lawWith_seq, this, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind, lawWith_pure]
    congr 2
    refine congrArg (fun f => (({ z with bound := f } : Ideal Γ), T)) (funext fun y => ?_)
    simp only [accepted, Fin.exists_fin_succ]
    by_cases a : f 0 = some y <;> by_cases b : ∃ j : Fin n, f j.succ = some y <;> simp [a, b]
theorem bot_accept (S : Finset (Party Γ.ρ)) (id : B32) (lines : Party Γ.ρ → Line) (s : Ideal Γ × Table Γ) (w) :
    lawWith (bot C w) (forMembers S () fun l => ask₂ (.accept (id, l, (lines l).1))) s =
      .pure (fun _ => (), accepted s.1 fun r => r.1 = id ∧ r.2.1 ∈ S ∧ r.2.2 = (lines r.2.1).1, s.2) := by
  have := accept_each (C := C) (fun l => if l ∈ S then some (id, l, (lines l).1) else none) s.1 s.2 w
  convert this using 3
  · rw [forMembers]; congr 1; funext l; split_ifs <;> rfl
  · refine congrArg (fun X => (accepted s.1 X, s.2)) (funext fun ⟨a, l, r⟩ => ?_); simp; tauto
/-- The input names the pool. -/
def About (id : B32) : In₂ Γ → Prop
  | .pool2 a _ | .pool3 a _ | .pool5 a _ | .pool7 a _ => a = id
  | _ => True
theorem sim_next (h : Rel C K k J rs s H u t) (hi : i ∉ C) (tr) {id r known trip entries} (er : rs i id = some r)
    (d : Sat C K i id s.2 s.1 (t.1.lam (id, i)) t.2.2.1.names r known trip entries) (x : In₂ Γ) (hx : About id x) :
    Sim (bot C (some i)) (low C) (r.next tr (fun l => K (min i l) (max i l)) i x) s (pooling C i tr id (seat r known trip entries) u x) t
      fun a s' b t' => b.1 = a.map (·.1) ∧ Rel C K k J (a.elim rs fun y => update rs i (update (rs i) id (some y.2))) s' H b.2 t' ∧
        (a ≠ none → r.step ≠ 7) := by
  cases x <;> try exact Sim.pure ⟨rfl, h, fun a => absurd rfl a⟩
  all_goals simp only [Round.next, pooling]
  case pool2 _ lines =>
    cases hx
    refine Sim.ite Iff.rfl (fun m => ?_) fun _ => ?_
    · have st : r.step = 1 := m.1
      have n := d.toss; rw [if_neg (by omega)] at n
      obtain ⟨t', a, e⟩ := low_show (C := C) _ h.start n
      refine .left_pure (bot_accept ..) (.right_pure a (.map_right ?_))
      obtain ⟨L, b⟩ := low_completing (C := C) (id := id) t' tr _ _
      refine .both_pure b ⟨rfl, Rel.lists (u := { u.sit i id _ with board := _ }) ?_ L, fun _ => by omega⟩
      have keep (y v) (f : (accepted s.1 fun x => x.1 = id ∧ x.2.1 ∈ r.set ∧ x.2.2 = (lines x.2.1).1).bound y = some (some v)) :
          s.1.bound y = some (some v) := by
        simp only [accepted] at f; split_ifs at f
        · rcases a : s.1.bound y with _ | v <;> rw [a] at f
          · cases f
          · exact f
        · exact f
      have tb := e.tabs; have g := e.grow
      refine h.sit (known := known) (trip := trip) (entries := entries) tb g (fun _ _ => rfl) (by rw [e.coins]; exact h.coins) (Later.refl _)
        (fun _ _ => by rw [e.coins]) ⟨fun y => ?_, h.board.proved⟩ (fun _ _ _ _ _ => keep _ _) rfl ⟨d.dealt, fun a => absurd a (by simp),
        fun _ => e.coins ▸ d.lam (by omega), n, d.check.trans (if_neg (by omega)), d.salt.trans (if_pos (by omega)),
        fun l y v f => ⟨by simp, (d.bound _ _ _ (keep _ _ f)).2⟩⟩ rfl h.joins
      simp only [accepted, seat, h.board.bound]
      split_ifs
      · cases s.1.bound y <;> rfl
      · rfl
    · obtain ⟨L, b⟩ := low_completing (C := C) (id := id) t tr (seat r known trip entries) u
      exact .map_right (.both_pure b ⟨rfl, h.lists L, fun a => absurd rfl a⟩)
  case pool3 _ secrets =>
    cases hx
    refine Sim.seq (sim_oracles _ _ (fun l _ _ _ => sim_oracle _) h.start) ?_
    rintro cms s₁ _ t₁ ⟨rfl, e₁⟩
    refine Sim.ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, h.still e₁, fun a => absurd rfl a⟩
    have st : r.step = 2 := m.1
    refine Sim.seq (sim_oracle _ e₁) ?_
    rintro seed s₂ _ t₂ ⟨rfl, e₂⟩
    refine Sim.seq (sim_oracle _ e₂) ?_
    rintro lam s₃ _ t₃ ⟨rfl, e₃⟩
    obtain ⟨v, a, b⟩ := low_link hi e₃ h.coins d.dealt (d.lam (by omega)) lam
    refine .right_pure a (.pure ⟨?_, h.next (known := known) (entries := entries) ⟨e₃.ideal, rfl, e₃.tabs, e₃.grow⟩ (fun _ _ => rfl) rfl
      (fun _ ne => update_of_ne ne ..) ⟨d.dealt.keep e₃.grow (Later.refl _), fun _ => b, fun a => absurd a (by simp), d.toss.trans (if_neg (by omega)),
        d.check.trans (if_neg (by omega)), d.salt.trans (if_pos (by omega)), fun l y v f => ⟨by simp, (d.bound _ _ _ f).2⟩⟩, fun _ => by omega⟩)
    simp only [seat, b]; rfl
  case pool4 _ links =>
    by_cases st : r.step = 3
    · rw [if_pos st, if_pos (show (seat r known trip entries).step = 3 from st)]
      have n := d.check; rw [if_neg (by omega)] at n
      obtain ⟨t', a, e⟩ := low_show (C := C) _ h.start n
      exact .right_pure a (.pure ⟨rfl, h.next (known := known) (trip := trip) (entries := entries) e (fun _ _ => rfl) rfl (fun _ _ => rfl)
        ⟨d.dealt, fun _ => d.trip st.ge, fun a => absurd a (by simp), d.toss.trans (if_neg (by omega)), n, d.salt.trans (if_pos (by omega)),
          fun l y v f => ⟨by simp, (d.bound _ _ _ f).2⟩⟩, fun _ => by omega⟩)
    · rw [if_neg st, if_neg (show ¬ (seat r known trip entries).step = 3 from st)]; exact .pure ⟨rfl, h, fun a => absurd rfl a⟩
  case pool5 _ secrets =>
    cases hx
    refine Sim.seq (sim_oracles _ _ (fun l _ _ _ => sim_oracle _) h.start) ?_
    rintro cms s₁ _ t₁ ⟨rfl, e₁⟩
    refine Sim.ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, h.still e₁, fun a => absurd rfl a⟩
    have st : r.step = 4 := m.1
    refine Sim.seq (sim_oracle _ e₁) ?_
    rintro seed s₂ _ t₂ ⟨rfl, e₂⟩
    refine Sim.seq (Sim.each_eq (fun _ _ _ => sim_oracle _) e₂) ?_
    rintro ws s₃ _ t₃ ⟨rfl, e₃⟩
    refine Sim.seq (sim_oracle _ e₃) ?_
    rintro v s₄ _ t₄ ⟨rfl, e₄⟩
    refine Sim.seq (sim_oracles _ _ (fun l m _ _ e => .congr_right (low_check (ne_of_mem_erase m).symm _ _ e.tabs.key) (sim_oracle _ e)) e₄) ?_
    rintro pads s₅ _ t₅ ⟨rfl, e₅⟩
    have tp : (seat r known trip entries).trip = fun n => triple r.lam (r.coins n) := funext (d.trip (by omega))
    rw [tp]
    refine sim_made (2, id, i) _ (d.salt.trans (if_pos (by omega))) (fun a t => sim_oracle (.shareCommit id i _ a)) e₅ fun a w s₆ t₆ e₆ => ?_
    refine .pure ⟨rfl, h.next (known := known) (entries := entries) e₆ (fun x ne => update_of_ne (by rintro rfl; exact ne rfl) ..) rfl (fun _ _ => rfl)
      ⟨d.dealt.keep e₆.grow (Later.refl _), fun _ _ => rfl, fun a => absurd a (by simp), ?_, ?_, by simp,
        fun l y v f => ⟨by simp, (d.bound _ _ _ f).2⟩⟩, fun _ => by omega⟩
    · rw [update_of_ne (by simp)]; exact d.toss.trans (if_neg (by omega))
    · rw [update_of_ne (by simp)]; exact d.check.trans (if_neg (by omega))
  case pool6 _ commits =>
    by_cases m : r.step = 5 ∧ commits i = r.commit
    · rw [if_pos m, if_pos (show (seat r known trip entries).step = 5 ∧ commits i = (seat r known trip entries).commit from m)]
      have st := m.1
      have n := d.salt; rw [if_neg (by omega)] at n
      obtain ⟨t', a, e⟩ := low_show (C := C) _ h.start n
      exact .right_pure a (.pure ⟨rfl, h.next (known := known) (trip := trip) (entries := entries) e (fun _ _ => rfl) rfl (fun _ _ => rfl)
        ⟨d.dealt, fun _ => d.trip (by omega), fun a => absurd a (by simp), d.toss.trans (if_neg (by omega)), d.check.trans (if_neg (by omega)), n,
          fun l y v f => ⟨by simp, (d.bound _ _ _ f).2⟩⟩, fun _ => by omega⟩)
    · rw [if_neg m, if_neg (show ¬ ((seat r known trip entries).step = 5 ∧ commits i = (seat r known trip entries).commit) from m)]
      exact .pure ⟨rfl, h, fun a => absurd rfl a⟩
  case pool7 _ openings =>
    cases hx
    refine Sim.seq (sim_oracles _ _ (fun l _ _ _ => sim_oracle _) h.start) ?_
    rintro cms s₁ _ t₁ ⟨rfl, e₁⟩
    rw [apply_ite pure]
    refine Sim.ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, h.still e₁, fun a => absurd rfl a⟩
    have st : r.step = 6 := m.1
    have fin (n : ℕ) (hn : 7 ≤ n) := h.next (r := { r with step := n }) (known := known) (trip := trip) (entries := entries) e₁ (fun _ _ => rfl) rfl
      (fun _ _ => rfl) ⟨d.dealt.keep e₁.grow (Later.refl _), fun _ => d.trip (by omega), fun a => absurd a (by simp; omega),
        by rw [d.toss, if_neg (by omega), if_neg (by simp; omega)], by rw [d.check, if_neg (by omega), if_neg (by simp; omega)],
        by rw [d.salt, if_neg (by omega), if_neg (by simp; omega)], fun l y v f => ⟨by simp; omega, (d.bound _ _ _ f).2⟩⟩
    by_cases z : ∑ l ∈ r.set, (openings l).1 = 0
    · rw [if_pos z, if_pos (show ∑ l ∈ (seat r known trip entries).set, (openings l).1 = 0 from z)]
      obtain ⟨v, a⟩ := low_named (C := C) (id := id) t₁
      exact .right_pure a (.right_pure (low_ready ..) (.pure ⟨rfl, fin 7 le_rfl, fun _ => by omega⟩))
    · rw [if_neg z, if_neg (show ¬ ∑ l ∈ (seat r known trip entries).set, (openings l).1 = 0 from z)]
      exact .pure ⟨rfl, fin 8 (by omega), fun _ => by omega⟩

end Glaze.Game.Hybrid.Lay
