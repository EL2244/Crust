import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsDefs
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsLater` for cells of 11 bits and more signers.
/-! # Steps 4 to 8, and messages for a run that has ended -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Follow
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ) {α : Type}

namespace Later
variable {C z i run} {st : Party Γ.ρ → Inner₆ π test} {g : Register π} {b b' : List (Party Γ.ρ × Bytes)} {d d' : Desk π test}
/-- The relation after a step that leaves seeds, coins and first messages as they are. -/
theorem tied_end (h : Tied C z st g b d) (hi : i ∉ C) {o : Option (Run Γ.ρ)} {c : Secrets Γ.ρ} {w : Wire π}
    (state : d'.game.state = update d.game.state i (update (st i).1.1 run (o, c), (st i).1.2)) (count : d'.count = d.count)
    (keys : d'.register.keys = d.register.keys) (fixed : d'.register.fixed = True) (live : d'.register.live = d.register.live)
    (coins : d'.board.coins = d.board.coins) (mail : d'.board.mail = d.board.mail) (first : d'.first = d.first)
    (signed : ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b' ↔ x ∈ d'.board.signed l) (sent : w.sent = ((st i).2.1 run).sent) (got : w.got = ((st i).2.1 run).got)
    (own : ∀ r' ∈ o, ∃ r ∈ d.runOf i run, r.trail ≠ [] ∧ 2 ≤ r'.trail.length ∧ r'.trail.step 1 = r.trail.step 1) :
    Tied C z (update st i ((update (st i).1.1 run (o, c), (st i).1.2), update (st i).2.1 run w, (st i).2.2)) { g with fixed := True } b' d' := by
  refine h.step (run := run) state (fun run' e => by simp [update_of_ne e]) hi (by rw [count, h.count i hi, update_eq_self]) (h.keys.trans keys.symm) fixed.symm
    (h.live.trans live.symm) (h.coins.trans coins.symm) signed (fun _ _ => by rw [first]) (fun _ _ _ _ _ _ _ _ _ => by rw [mail]) fun r' hr y hy => ?_
  simp only [update_self] at hr ⊢
  obtain ⟨r, a, ne, l, e⟩ := own r' hr
  have v := h.wires i hi run r a y (first ▸ hy)
  have ne' : r'.trail ≠ [] := fun x => by simp [x] at l
  exact ⟨sent ▸ v.mixed, sent ▸ v.sent, fun x => absurd x ne', fun _ => by rw [got, e]; exact v.got ne, fun x => by omega⟩
theorem signed_enter (h : ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b ↔ x ∈ d.board.signed l) (a) :
    ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b ↔ x ∈ (d.enter C a).board.signed l := fun l hl x => by
  show _ ↔ x ∈ (if l ∈ C then insert (a l) (d.board.signed l) else d.board.signed l)
  rw [if_neg hl]; exact h l hl x
theorem step_append {ρ : Row} {t : Trail ρ} (h : t ≠ []) (es) : Trail.step (t ++ [es]) 1 = t.step 1 := by
  cases t with
  | nil => exact absurd rfl h
  | cons a t => rfl
/-- The middle part makes the same calls on both sides. -/
theorem middle_sim (hi : i ∉ C) (u : Unique d) (nc : ¬ d.clash) {y r} {U : Under π} (f : d.first (i, run) = some y) (v : Wires C z i d r y U.1)
    (ne : r.trail ≠ []) (l : 2 ≤ r.trail.length) (e : r.trail.step 1 i = y.1) (keys es sigs own c T) :
    Sim laws₆ T (fun a b => a.1 = b.1 ∧ a.2 = U ∧ ∃ o, b.2 = { d with odd := o })
      ((middle test i run own (r.trail ++ [es]) es c).serve (below C z i keys es sigs) U)
      ((middle test i run own (r.trail ++ [es]) es c).serve (hosted C z i) d) := by
  refine Sim.serve (I := fun a b => a = U ∧ ∃ o, b = { d with odd := o }) (fun x s t T p ⟨q, o, q'⟩ => ?_) (middle_only test i run own _ es c) ⟨rfl, d.odd, rfl⟩
  subst q q'
  rcases x with x | x
  · rw [hosted_hash]; exact Sim.both_map _ fun _ => ⟨rfl, rfl, o, rfl⟩
  · cases x <;> first | exact p.elim | skip
    · have := p.1; simp at this; omega
    · rename_i V k
      obtain ⟨-, rfl, q⟩ := p
      rw [step_append ne]
      simp only [below, hosted, hosting]
      by_cases hk : k ∈ C
      · have m : Desk.mixed { d with odd := o } (r.trail.step 1) i k = some <$> ask (.key (named (r.trail.step 1) i k) (y.2 k)) :=
          Unique.mixed (d := { d with odd := o }) u nc (run := run) (by rw [e]; exact f) k
        rw [if_pos hk, m, bind_map_left, via_bind, via_ask, key_mixed C z i hi hk (v.mixed k hk) (v.got ne k q), map_bind]
        refine Sim.both _ fun κ _ _ => ?_
        rw [if_neg (by omega), Option.elim_some, via_map]
        exact Sim.both_map (maskAt κ _ _ _) fun _ => ⟨rfl, rfl, o, rfl⟩
      · rw [if_neg hk, if_neg (by omega), via_map, key_honest C z i hi hk q (by rw [e]; exact v.sent k hk q) (v.got ne k q)]
        have := (via_ask C z (.hid (named (r.trail.step 1) i k) none)).trans (tr_mask C z i hi hk)
        erw [this]
        exact Sim.both_map _ fun _ => ⟨rfl, rfl, _, rfl⟩
end Later
open Later

theorem stepLater : StepLater := by
  rintro Γ π R₀ C test n Qr z st g b d i run _ T ⟨es, sigs, rfl, long⟩ sane nc adm h
  have hi : i ∉ C := adm.1
  have stt := h.state i hi
  have vw := sane.view i hi run
  simp only [wiredOn, working, inner]
  rcases e : d.runOf i run with _ | r
  · have e' : ((st i).1.1 run).1 = none := by rw [stt]; exact e
    rw [e] at vw
    rw [vw, step_next, e']
    simp only [Option.elim_none, serve_pure, pure_bind, halted, ended, update_self]
    rw [if_neg (by simp), if_neg (by simp), map_pure]
    refine Sim.pure ⟨rfl, .inr (tied_end h hi ?_ rfl rfl rfl rfl rfl rfl rfl h.signed rfl rfl (by simp))⟩
    rw [← e', Prod.mk.eta, update_eq_self, Prod.mk.eta, stt, update_eq_self]
  · have e' : ((st i).1.1 run).1 = some r := by rw [stt]; exact e
    have e₀ : ((d.game.state i).1 run).1 = some r := e
    rw [e] at vw
    have l := long _ _ vw
    have ne : r.trail ≠ [] := fun x => by simp [x] at l
    have idle := sane.idle i hi run r e
    obtain ⟨y₁, y₂, f, -, own⟩ := sane.own i hi run r e
    have w := h.wires i hi run r e _ f
    have vd := verdict_iff h sane sigs fun l => .inl (r.trail, es l)
    rw [vw, step_next, e', if_neg (by simp [ne])]
    simp only [Option.map_some, Option.elim_some, serve_seq, below_checks, pure_bind, if_neg ne, if_neg (show ¬ r.trail.length = 0 by omega),
      if_neg (show ¬ r.trail.length = 1 by omega)]
    have halt (c : Secrets Γ.ρ) : ¬ ∃ y ∈ ((ended test run (st i).1 .quiet none (c, (st i).1.2)).2.1 run).1, y.dealt = true := by simp [ended]
    by_cases raw : ∀ l, ∃ s ∈ sigs l, π.checks (d.register.keys l).1 (π.text (l, .inl (r.trail, es l))) s
    · rw [if_pos raw, acting_via]
      set D : Desk π test := Desk.enter C { d with register.fixed := True } fun l => .inl (r.trail, es l) with hD
      have s₁ : D.game.state i = (st i).1 := stt.symm
      have sg : ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b ↔ x ∈ D.board.signed l := signed_enter (d := { d with register.fixed := True }) h.signed _
      have vd' : (∀ l, verdict C z g.keys sigs b l (.inl (r.trail, es l))) ↔ ∀ l, .inl (r.trail, es l) ∈ D.board.signed l := vd.trans (and_iff_right raw)
      rw [s₁, step_next, e']
      simp only [Option.elim_some, serve_seq, hosted_checks, pure_bind, if_neg ne, vd']
      by_cases ok : (∀ l, .inl (r.trail, es l) ∈ D.board.signed l) ∧ es i = r.own ∧ ¬ r.dealt = true
      · simp only [if_pos ok, serve_seq, bind_assoc]
        refine Sim.bind ((middle_sim (d := D) (run := run) (y := (y₁, y₂)) hi sane.unique nc f ⟨w.mixed, w.sent, fun x => absurd x ne, w.got, fun x => by omega⟩
          ne l (own ne).1 _ _ _ _ _ _).left (lv_serve (middle_leaves test i run _ _ _ _) _ _)) ?_
        rintro ⟨⟨o, c, L⟩, U⟩ ⟨m, D'⟩ T' ⟨⟨q, q', od, q''⟩, post, ld⟩
        dsimp only at q q' q'' post ld
        subst q q' q'' ld
        rcases o with _ | ⟨a, r'⟩
        · simp only [closing, Option.elim_none, serve_pure, pure_bind, if_neg (halt c), map_pure]
          exact Sim.pure ⟨rfl, .inr (tied_end h hi rfl rfl rfl rfl rfl rfl rfl rfl sg rfl rfl (by simp))⟩
        · obtain ⟨tr', dl, -⟩ := post _ rfl
          dsimp only at tr' dl
          rw [below_closing, hosted_closing, bind_map_left, pure_bind]
          have nd : ¬ ∃ y ∈ ((ended test run (st i).1 (.signed a) (some r') (c, (st i).1.2)).2.1 run).1, y.dealt = true := by simp [ended, dl]
          simp only [if_neg nd, map_pure, bind_pure_comp]
          refine Sim.both_map _ fun s => ⟨rfl, .inr (tied_end h hi rfl rfl rfl rfl rfl rfl rfl rfl (signed_cons (d := { D with odd := od }) sg a) rfl rfl ?_)⟩
          rintro _ ⟨⟩
          exact ⟨r, e, ne, by rw [tr']; simp; omega, by rw [tr', step_append ne]⟩
      · simp only [if_neg ok, serve_pure, pure_bind, halted, if_neg (halt _), map_pure]
        exact Sim.pure ⟨rfl, .inr (tied_end h hi rfl rfl rfl rfl rfl rfl rfl rfl sg rfl rfl (by simp))⟩
    · rw [if_neg raw, acting_via, if_neg fun x => raw (vd.1 x.1).1]
      set D : Desk π test := { d with register.fixed := True } with hD
      have s₁ : D.game.state i = (st i).1 := stt.symm
      rw [s₁, step_seal, e', Option.filter_some, if_neg (by simp [idle])]
      simp only [Option.elim_none, serve_pure, pure_bind, halted, if_neg (halt _), map_pure]
      exact Sim.pure ⟨rfl, .inr (tied_end h hi rfl rfl rfl rfl rfl rfl rfl rfl h.signed rfl rfl (by simp))⟩

end Glaze.Game.Generated.Seal.Follow
