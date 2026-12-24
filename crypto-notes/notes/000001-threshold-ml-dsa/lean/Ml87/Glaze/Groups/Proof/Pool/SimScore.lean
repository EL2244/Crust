import Ml87.Glaze.Groups.Proof.Pool.SimScoreRun
import Ml87.Glaze.Groups.Proof.Pool.SimCommitTools
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimScore` for keys on small groups.
/-! # The step Score keeps the relation of the last hop -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν} {i : Party Γ.ρ} {id : Sid} {b : ℕ}
  (Qa Qs run : ℕ) (picks : Block Γ Dig)

namespace Scoring
theorem same (h : Rel C k s t) (hi : i ∉ C) : Rel C k ((s.log, update s.1.2 i (s.ledger i, s.vault i)), s.2)
    ((t.log, update t.st i (((t.st i).1.1, s.ledger i, (t.st i).1.2.2), (t.st i).2), t.stand),
      { t.cfg with state := update t.cfg.state i ((t.cfg.state i).1, (t.cfg.state i).2.1, (t.cfg.state i).2.2) }, t.table) :=
  h.own hi (h.parties.key i hi).2 (h.parties.approved i hi) (h.parties.pools i hi) (h.seats.ledger i hi) (h.seats.entered i)
theorem both_logged (h : Rel C k s t) (y y₁) : Rel C k ((s.log.add (.step i run (.inr (.score id b picks)) y []), s.1.2), s.2)
    ((t.log.add (.step i run (.inr (.score id b picks)) y []), t.1.2),
      { t.cfg with log := t.cfg.log.add (.step i run (.inr (.score id b picks)) y₁ []) }, t.table) :=
  (h.logged₁ i run (.score id b picks) y₁ h.logs.joins h.logs.answers).logged i run (.score id b picks) y
/-- What the simulator keeps of the answer of the party over the check. -/
def cache (i : Party Γ.ρ) (id : Sid) (b : ℕ) (g : Stand Γ) : Said Γ → Stand Γ
  | .scores o => { g with scores := update g.scores (id, b, i) (some o) }
  | _ => g
theorem left_value (go : Runs C Qa Qs s.log i run (.inr (.score id b picks))) :
    left ν C Qa Qs k (.step i run (.inr (.score id b picks))) s =
      (lawWith (opL ν C Qa k i fun _ => true) (control k i run (.inr (.score id b picks)) (s.ledger i)) (s.vault i, s.2)).map fun r =>
        (some (.inner r.1.1, []), (s.log.add (.step i run (.inr (.score id b picks)) (.inner r.1.1) []), update s.1.2 i (r.1.2, r.2.1)),
          r.2.2) := by
  rw [left_step _ _ _ _ go]
  simp only [Hybrid.stepping, lawWith_map, lawWith_within, PMF.map_comp]
  rfl
theorem right_value (h : Rel C k s t) (go : Runs C Qa Qs s.log i run (.inr (.score id b picks))) :
    right ν C Qa Qs k (.step i run (.inr (.score id b picks))) t =
      (lawWith (opG k i) (control k i run (.inr (.score id b picks)) (t.cfg.state i).2.1)
        ((t.cfg.state i).2.2, t.cfg.shared, t.table)).bind fun y =>
      (lawWith (opR ν C Qa Qs i run (t.st i).1.2.2.pair (fun _ => true) (.inr (.score id b picks)))
        (control k i run (.inr (.score id b picks)) (s.ledger i)) (((t.st i).2, cache i id b t.stand y.1.1),
          ⟨t.cfg.log.add (.step i run (.inr (.score id b picks)) y.1.1 []), update t.cfg.state i ((t.cfg.state i).1, y.1.2, y.2.1),
            y.2.2.1⟩, y.2.2.2)).map fun r =>
        (some (.inner r.1.1, []), (t.log.add (.step i run (.inr (.score id b picks)) (.inner r.1.1) []),
          update t.st i (((t.st i).1.1, r.1.2, (t.st i).1.2.2), r.2.1.1), r.2.1.2), r.2.2) := by
  rw [right_inner (sent := fun _ => true) (y := .inr (.score id b picks)) (f := fun r => .inner r.1) _ _ _ _ (h.log ▸ go)
    (fun _ _ e => by cases e) rfl, h.ledger_eq go.1, ahead, lawWith_map, law_stepping _ _ (fun e => go.1 ((h.logs.corrupt i).1.1 e)) (by trivial),
    PMF.map_comp, PMF.bind_map]
  refine congrArg₂ PMF.bind (by rw [show (t.2.1.state i).1 = k from (h.parties.key i go.1).1]) (funext fun y => ?_)
  obtain ⟨⟨y, l⟩, w⟩ := y
  cases y <;> rfl
theorem idle (h : Rel C k s t) (go : Runs C Qa Qs s.log i run (.inr (.score id b picks)))
    (no : ∀ p ∈ (s.ledger i).pools id, ∀ v, p.stage b ≠ .bound v) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Rel C k r.2 r'.2) 1 0 (left ν C Qa Qs k (.step i run (.inr (.score id b picks))) s)
      (right ν C Qa Qs k (.step i run (.inr (.score id b picks))) t) := by
  have no₁ : ∀ p ∈ (t.cfg.state i).2.1.pools id, ∀ v, p.stage b ≠ .bound v := fun p₁ hp₁ v e => by
    have := h.parties.pools i go.1 id
    rw [Option.mem_def.1 hp₁] at this
    generalize hp : (s.ledger i).pools id = o at this
    cases this with | @some p _ r => exact (r.2.2.2 b).elim (fun c => no p hp v (c.symm.trans e)) fun c => c.2 v e
  rw [left_value Qa Qs run picks go, right_value Qa Qs run picks h go, control_idle k i run picks no, control_idle k i run picks no₁]
  simp only [lawWith_pure, PMF.pure_bind, PMF.pure_map]
  exact Coupled.pure (.inr ⟨rfl, both_logged run picks (same h go.1) _ _⟩)
theorem bound (h : Rel C k s t) (go : Runs C Qa Qs s.log i run (.inr (.score id b picks))) {g v}
    (hg : (s.ledger i).pools id = some g) (hb : g.stage b = .bound v) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Rel C k r.2 r'.2) 1 0 (left ν C Qa Qs k (.step i run (.inr (.score id b picks))) s)
      (right ν C Qa Qs k (.step i run (.inr (.score id b picks))) t) := by
  have hi := go.1
  obtain ⟨g₁, hg₁, set₁, order₁, -, st⟩ := h.parties.held₁ hi hg
  have hb₁ : g₁.stage b = .bound v := (hb ▸ st b : Stages (.bound v) _).eq nofun
  obtain ⟨tag, lt, spins, drawn, -⟩ := h.seats.begun hi hg (b := b) (by rw [hb]; nofun)
  obtain ⟨p, c, L, u, q, τ, w, a, set, order, -⟩ := h.live_of hi hg tag
  obtain ⟨-, -, -, -, -, -, -, listed, -⟩ := h.seats.ledger i hi id g hg
  have lt' : b < p.order.blocks := order ▸ lt
  have drawn' := drawn
  rw [order] at listed drawn'
  choose e he using fun n : Fin p.order.K => Option.ne_none_iff_exists'.1 (listed _ (num_lt _ lt' n.2))
  choose d hd using fun n : Fin p.order.K => Option.ne_none_iff_exists'.1 (drawn' n)
  have main := coupled_scoring (C := C) (S := p.set) (B := p.order) (id := id) (b := b) (picks := picks) (c := c) (h := opL ν C Qa k i fun _ => true)
    (h' := opG k i) (e := fun z => (s.vault i, fill s.2 z))
    (e' := fun z => ({ s.vault i with pair := s.key.pair i }, place t.cfg.shared id q (moved C s.up id p.set) z))
    (f := fun n u => u i + moved C s.up id p.set (p.order.number b n) i)
    (μ := fun n ch => scored p.order.line (Γ.Δ.rest (s.vault i).key p.set i) (e n).1.κ (d n).1.2 ch)
    ⟨fun p T u => left_reads ν C Qa k i p T _ _ _ u, fun n ch z => by
      rw [left_score ν Qa k _ ch z _ a.seat a.five a.ready.coins a.shares (a.ready.set ▸ a.mem) (by rw [a.ready.order]; exact num_lt p.order lt' n.2) (he n) (hd n)]
      simp only [moved, a.mem, if_true, Up.known, a.seat, Option.elim_some]⟩
    ⟨fun p T u => party_reads k i p T _ _, fun n ch z => party_score (v := { s.vault i with pair := s.key.pair i }) k _ ch z a.tossed (a.joined ▸ a.mem)
      (by rw [a.order]; exact num_lt p.order lt' n.2) (he n) (hd n) (a.law _)⟩ (t.table, s.coin.real)
  rw [h.fill_self, a.place_self, ← (h.parties.key i hi).2] at main
  rw [left_value Qa Qs run picks go, right_value Qa Qs run picks h go, control_bound k i run picks hg hb,
    control_bound k i run picks hg₁ hb₁, set₁, order₁, set, order, lawWith_map, lawWith_map, PMF.map_comp, PMF.bind_map]
  refine Coupled.bind' main ?_
  rintro ⟨x, _⟩ ⟨y, _⟩ ⟨z, rfl, rfl, le, out⟩
  obtain rfl : y = x := funext fun n => (out n).1
  have R := a.cells h lt' le
  simp only [Function.comp]
  rw [lawWith_map, replay_scoring out (fun p z fix => ?_) fun n ch => ?_, PMF.pure_map, PMF.pure_map]
  · refine Coupled.pure (.inr ⟨rfl, both_logged run picks ((R.staged hi hg hg₁ (x := .scored v (padWith none fun n => (y n).1) (padWith 0 fun n => (y n).2))
      (.inl rfl) (R.parties.key i hi).2 rfl (fun _ h => h) ⟨tag, lt, spins, drawn, ?_, by rintro _ _ _ _ _ ⟨⟩⟩).cached _) _ _⟩)
    rintro _ _ _ ⟨⟩ n hn
    have nK := lt_of_padWith_ne _ _ hn
    obtain ⟨-, ch, -, c⟩ := out ⟨n, nK⟩
    rw [padWith_lt _ _ nK] at hn
    rw [order]
    split_ifs at c
    exacts [⟨nK, c.2⟩, absurd (congrArg Prod.fst c) hn]
  · rw [relay_reads, fix (place ..).2 (.refl _), PMF.pure_map]
  · rw [relay_score]
    simp only [cache, closing, Option.elim_some, update_self, padWith_fin]
end Scoring

theorem onScore : OnScore := fun Γ ν C Qa Qs k x _ _ hx s t h => by
  rcases x with _ | ⟨i, run, _ | x⟩ | _ | _ <;> try cases hx
  cases x <;> try cases hx
  rename_i id b picks
  by_cases go : Runs C Qa Qs s.log i run (.inr (.score id b picks))
  · by_cases no : ∀ p ∈ (s.ledger i).pools id, ∀ v, p.stage b ≠ .bound v
    · exact Scoring.idle Qa Qs run picks h go no
    · simp only [not_forall, not_not] at no
      obtain ⟨g, hg, v, hb⟩ := no
      exact Scoring.bound Qa Qs run picks h go hg hb
  · rw [left_refused _ _ _ _ go, right_refused _ _ _ _ (h.log ▸ go)]
    exact Common.Coupled.pure (.inr ⟨rfl, h⟩)

end Glaze.Game.Joined.Hybrid
