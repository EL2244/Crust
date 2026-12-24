import MoulinUnaided.Proof.Box.NetDraw
import MoulinUnaided.Proof.Box.NetSame
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {r : ℕ} {j : Party G} {L : Seen G}

section
variable {s : State G} (u : Run G) {d : Auth Fp} {dw : Tn → Fin 768 → Fp} {a : Mv Fp} {y : Ln → Moulin.F} {yq : Listed G} {k : Then G}
theorem step_made {move tee} (hb : s.place r j = ⟨L, .made move tee⟩) : s.step r j u (.sums d dw a) =
    pure (some (.lines ((omegaLines move.ω).sent j u) none,
      s.put r j ⟨.sums d dw a :: L, .sums (omegaLines move.ω) 0 (.rho (shifted a.1 0) a.2 move.tie tee)⟩)) := by
  simp only [State.step, hb]
theorem step_entered {key pool} (hb : s.place r j = ⟨L, .entered key pool⟩) : s.step r j u (.sums d dw a) =
    pure (some (.quiet, s.echo r j ⟨.sums d dw a :: L, .coms 0 (key.sigma d) (.serve d dw pool)⟩)) := by
  simp only [State.step, hb]
theorem step_handing {key move} (hb : s.place r j = ⟨L, .resharing key move⟩) : s.step r j u (.sums d dw a) =
    pure (some (.lines ((omegaLines move.ω).sent j u) none, s.put r j ⟨.sums d dw a :: L,
      .sums (omegaLines move.ω) (key.sigma d) (.weights d (shifted a.1 d.v.s.1) a.2 move.tie)⟩)) := by
  simp only [State.step, hb]
theorem step_sums {ls σ} (hb : s.place r j = ⟨L, .sums ls σ k⟩) : s.step r j u (.opened y yq) =
    pure (some (.quiet, s.echo r j ⟨.opened y yq :: L, .coms y (σ + ls.sigma y) (k.took yq)⟩)) := by
  simp only [State.step, hb]
theorem step_coms {σ l} (hb : s.place r j = ⟨L, .coms y σ k⟩) : s.step r j u (.coms l) =
    pure (if s.Tagged u.parties r L then some (.opening σ, s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ) else none) := by
  simp only [State.step, hb]
theorem step_opens {c l} (hb : s.place r j = ⟨L, .opens y c k⟩) : s.step r j u (.opens l yq) =
    if s.Tagged u.parties r L (l ·) ∧ (∀ i ∈ u.parties ∩ G.C, l i = c i) ∧ ∑ i ∈ u.parties, l i = 0 then
      s.after r j u (.opens l yq :: L) y yq k else pure none := by
  simp only [State.step, hb]
theorem step_stored {key} (hb : s.place r j = ⟨L, .stored key⟩) : s.step r j u .echo =
    pure (if s.Tagged (G.on u.home) r L then
      some (.quiet, { s.put r j ⟨.echo :: L, .done⟩ with reports := (j, key) :: s.reports }) else none) := by
  simp only [State.step, hb]
theorem step_serving {pool ts m P key} (hb : s.place r j = ⟨L, .serving d dw pool⟩) :
    s.step r j (.batch P key) (.request ts m) = s.begin r j (.batch P key) key L d dw pool ts m := by
  simp only [State.step, hb]
theorem step_shift {key pool κ} (hb : s.place r j = ⟨L, .entered key pool⟩) : s.step r j u (.shift κ) =
    pure (some (.quiet, s.put r j ⟨L, .entered key { pool with ks := pool.ks + κ }⟩)) := by
  simp only [State.step, hb]
end
def Item.Meets : Item G → Stage G → Run G → Prop
  | .sums .., .made .., _ | .sums .., .entered .., _ | .sums .., .resharing .., _ | .opened .., .sums .., _
  | .coms _, .coms .., _ | .opens .., .opens .., _ | .echo, .stored _, _ | .request .., .serving .., .batch ..
  | .shift _, .entered .., _ => True
  | _, _, _ => False
variable {u : Run G}
theorem step_none {s : State G} {x : Item G} (h : ¬ x.Meets (s.place r j).stage u) : s.step r j u x = pure none := by
  simp only [State.step]; split <;> simp_all [Item.Meets]
theorem Known.member_meets (K : Known) (v) (b : PartyRun G) (x : Item G) :
    x.Meets (K.member v u b).stage u ↔ x.Meets b.stage u := by
  obtain ⟨_, st⟩ := b; cases st <;> cases x <;> first | rfl | (cases u <;> rfl)
theorem before_none {m : Sim G} {ok x} (hu : m.s.runs[r]? = some u) (h : ¬ x.Meets (m.s.place r j).stage u) :
    m.before ok r j x = pure m := by
  simp only [Sim.before, hu, Option.elim]
  split
  · split <;> simp_all [Item.Meets]
  · rfl
theorem before_other {m : Sim G} {ok x} (h : ¬ m.s.Leads r j) : m.before ok r j x = pure m := by
  unfold Sim.before
  cases hu : m.s.runs[r]? with
  | none => rfl
  | some u => exact if_neg fun e => h ⟨u, hu, e⟩
theorem Duo.plus_lead (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j) {b} (hb : D.1.s.place r j = b) (n) :
    (D.plus O n).place r j = (D.known O n r u).member (nth n r) u b := by
  rw [Duo.plus_member, Duo.onMember_lead O n hu hl, hb]
theorem net_play {x : Item G} (h : D.1.before D.Valid r j x = pure D.1)
    (e : ∀ n u, D.1.s.runs[r]? = some u → D.Same O n (D.1.s.step r j u x) ((D.plus O n).step r j u x)) :
    Couples O D (.net r j x) :=
  couples_play (by show (_ >>= _) = _; rw [h]; rfl) fun n => same_inRun (e n)
theorem net_pure (hu : D.1.s.runs[r]? = some u) {x : Item G} {o s'} (fd)
    (h : D.1.before D.Valid r j x = pure { D.1 with found := fd }) (hs : D.1.s.step r j u x = pure (some (o, s')))
    (S : Noises G → State G) (hr : ∀ n, (D.plus O n).step r j u x = pure (some (o, S n)))
    (hm : ∀ F : State G → ℝ≥0∞, (∀ s, F s ≤ 1) → avg (unif (Noises G)) (fun n => F (S n)) ≤
      avg (unif (Noises G)) (fun n => F ((D.set s').plus O n)) + D.1.s.lawCost (.net r j x) * unit) :
    Couples O D (.net r j x) :=
  couples_pure (D' := Duo.set ({ D.1 with found := fd }, D.2) s')
    (by rw [both_net, h, onBox_pure, PMF.pure_bind, fixed_net hu x hs, PMF.pure_map]) S
    (fun n => fixed_net (s := D.plus O n) hu x (hr n)) hm
end MoulinUnaided.Box
