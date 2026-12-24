import LargeTables.Proof.Engine.Move.Order
import LargeTables.Proof.Engine.Move.Spread
import LargeTables.Proof.Engine.Shift.Tool

/-! # Shifts of the wires of the check on one name -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests Program
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {rid : G.Dg} {Pr : G.Program} {l₁ : G.H} {fake : Bool}
  {d : G.Slotted} {t s : G.Table}

variable (C C' z rid Pr fake d l₁) in
/-- The shift of the table for the change d. -/
def nudge (t : G.Table) : G.Table := shiftOf C C' z rid Pr ((z.last rid Pr).points C C' fake t) (checkBase C' Pr d) 0 0 l₁
variable (C C' z rid Pr fake d) in
/-- The change of drafts. -/
abbrev drafts (t : G.Table) : G.H → G.Drafts := full C C' z rid Pr ((z.last rid Pr).points C C' fake t) (checkBase C' Pr d) 0
variable (C C' X η z τ rid Pr l₁ d) in
structure Ready : Prop where
  given : Given G C C' X η
  facts : Facts C X z τ
  kept : Kept C z τ
  named : ∃ j, ∃ p ∈ z.past rid j, p.L.prog = Pr
  honest : l₁ ∉ C
  blind : ∀ ρ t, ∃ a : G.V ρ, ∀ σ, d σ ρ (.blind t) = algebraMap _ _ a
  last : ∀ σ ρ t, d σ ρ (.last t) = 0
theorem moved_aside {D : G.Drafts} (h : ∀ ρ x, D.1 ρ (.prog x) = 0) (h' : ∀ ρ l, D.1 ρ (.seed l) = 0) : Aside (Pr.moved D 0) := by
  refine ⟨fun ρ x => ?_, h', fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [moved]; split
  any_goals first | rfl | exact h ..
  rename_i e _; cases e; simp [h']
theorem drafts_aside (j : G.H) : Aside (Pr.moved (drafts C C' z rid Pr fake d t j) 0) := moved_aside (fun _ _ => rfl) fun _ _ => rfl
theorem base_aside (j : G.H) : Aside (Pr.moved (checkBase C' Pr d j) 0) := moved_aside (fun _ _ => rfl) fun _ _ => rfl
theorem slid_aside (σ : G.σ) : Aside (slid Pr 0 (drafts C C' z rid Pr fake d t) σ) :=
  ⟨fun ρ x => by simp only [slid, through, Pi.zero_apply, (drafts_aside _).prog, Ring.extend_zero],
    fun ρ x => by simp only [slid, through, Pi.zero_apply, (drafts_aside _).seed, Ring.extend_zero],
    fun ρ x => by simp only [slid, through, Pi.zero_apply, (drafts_aside _).root, Ring.extend_zero],
    fun ρ x => by simp only [slid, through, Pi.zero_apply, (drafts_aside _).iota, Ring.extend_zero]⟩
theorem extend_fill (g : Given G C C' X η) (ρ : G.Rg) (m : G.σ → G.P ρ) (σ : G.σ) :
    (G.kind ρ).extend univ ((G.kind ρ).fill univ C' m 0) ((G.kind ρ).slots.a σ) = m σ := by
  obtain ⟨m', e, h⟩ := (G.kind ρ).has_fill univ C' m 0 univ
  have := g.ok.two_lt; have : G.f ≤ G.f' := f_le
  rw [h.extend subset_rfl (by rw [g.card, card_univ (α := G.σ)]; change G.f' < _; omega), e σ (mem_univ _)]
namespace Ready
variable (h : Ready C C' X z τ η rid Pr l₁ d)
include h
theorem good : Pr.Good := let ⟨_, _, a, e⟩ := h.named; e ▸ good_of h.given h.facts a
theorem prog {j p} (hp : z.past rid j = some p) : p.L.prog = Pr := let ⟨l, q, a, e⟩ := h.named; (h.facts.one rid j l p q hp a).trans e
theorem hidden : (nudge C C' z rid Pr l₁ fake d t).Hidden C C' := shiftOf_hidden h.given h.facts h.named (checkBase_base h.given h.good _ h.blind) h.honest
theorem shifted (hs : s.Hidden C C') (m : Meets z rid s (nudge C C' z rid Pr l₁ fake d t)) :
    Shifted C C' X η z τ rid Pr fake fake t s (checkBase C' Pr d) 0 0 l₁ :=
  ⟨h.given, h.facts, h.kept, h.named, h.honest, checkBase_base h.given h.good _ h.blind, modes_same fake, hs, m⟩
theorem self : Shifted C C' X η z τ rid Pr fake fake t (nudge C C' z rid Pr l₁ fake d t) (checkBase C' Pr d) 0 0 l₁ := h.shifted h.hidden shiftOf_meets
theorem slid_x (σ ρ u) : slid Pr 0 (drafts C C' z rid Pr fake d t) σ ρ (.x₀ u) = d σ ρ (.x₀ u) := extend_fill h.given ρ (d · ρ (.x₀ u)) σ
theorem slid_y (σ ρ u) : slid Pr 0 (drafts C C' z rid Pr fake d t) σ ρ (.y₀ u) = d σ ρ (.y₀ u) := extend_fill h.given ρ (d · ρ (.y₀ u)) σ
theorem slid_blind (σ ρ u) : slid Pr 0 (drafts C C' z rid Pr fake d t) σ ρ (.blind u) = d σ ρ (.blind u) := by
  have := extend_fill h.given ρ (d · ρ (.blind u)) σ
  rwa [← (h.given.ok.shapes ρ).2.1] at this
theorem base_last (j ρ u) : (checkBase C' Pr d j).1 ρ (.last u) = 0 := by
  simp only [checkBase, h.last]; exact Ring.fill_zero ..
theorem slid_last (σ ρ u) : slid Pr 0 (drafts C C' z rid Pr fake d t) σ ρ (.last u) = 0 := by
  have e (j) : Pr.moved (drafts C C' z rid Pr fake d t j) 0 ρ (.last u) = 0 := h.base_last j ρ u
  simp only [slid, through, Pi.zero_apply, e, Ring.extend_zero]
/-- Shifts that agree on the labels of the name and give one table are equal there. -/
theorem nudge_eq {t' s' : G.Table} (hs : s.Hidden C C') (m : Meets z rid s (nudge C C' z rid Pr l₁ fake d t)) (hs' : s'.Hidden C C')
    (m' : Meets z rid s' (nudge C C' z rid Pr l₁ fake d t')) (e : t + s = t' + s') : nudge C C' z rid Pr l₁ fake d t = nudge C C' z rid Pr l₁ fake d t' := by
  refine (shiftOf_congr h.good (fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩) fun l _ => ?_).2
  cases hp : z.past rid l with
  | none => left; simp only [Snap.points, Pub.last, hp, Option.map_none]
  | some p =>
    right
    have a := (h.shifted hs m).points hp p.L.taken
    have b := (h.shifted hs' m').points hp p.L.taken
    rw [← (le_self h.facts hp).2] at a b
    intro ρ x hx
    simp only [Snap.points, Pub.last, hp, Option.map_some, Option.getD_some]
    exact (a ρ x hx).symm.trans (e ▸ b ρ x hx)
theorem nudge_inj : Injective fun ω : Omega G => (ω.1 + nudge C C' z rid Pr l₁ fake d ω.1, ω.2) := fun ω ω' e => by
  obtain ⟨a, b⟩ := Prod.ext_iff.1 e
  have := h.nudge_eq h.hidden shiftOf_meets h.hidden shiftOf_meets a
  simp only [this] at a
  exact Prod.ext (add_right_cancel a) b
variable (hs : s.Hidden C C') (m : Meets z rid s (nudge C C' z rid Pr l₁ fake d t))
include hs m
omit hs m in
theorem table_last {S : Snap G} (B : S.Before z rid) {l q} (hq : S.runs l = some q) (t : G.Table) : S.table C C' t = (z.last rid Pr).table C C' t := by
  obtain ⟨p, hp, -, -, k⟩ := B l q hq
  simp only [Snap.table, k, Pub.snap, Pub.last, h.prog hp]
/-- Points on the wires of the program stay. -/
theorem snap_prog {S : Snap G} (B : S.Before z rid) (l ρ x) : S.points C C' fake (t + s) l ρ (.prog x) = S.points C C' fake t l ρ (.prog x) := by
  cases hq : S.runs l with
  | none => simp only [Snap.points, hq, Option.map_none]
  | some q =>
    obtain ⟨p, hp, -, e, -⟩ := B l q hq
    have a := (h.shifted hs m).points hp q.L.taken ρ (.prog x) trivial
    rw [← e, Pi.add_apply, Pi.add_apply, Pi.zero_apply, (drafts_aside _).prog, add_zero] at a
    simpa only [Snap.points, hq, Option.map_some, Option.getD_some, h.table_last B hq] using a
/-- **Answers stay** on the name, in the world with no move. -/
theorem answer_stay (due : ∀ j p S e b, ⟨.test j p S e, b⟩ ∈ τ → Due p.L j e) {x} (hx : x ∈ τ)
    (B : (snapOf x.1).Before z rid) (who : ∀ j p S, x.1.who = some (j, p, S) → S.runs j = some p)
    (ho : ∀ j p S, x.1 = .send j p S → p.L.taken = p.L.levels + 1 → ∀ σ ρ u, d σ ρ (.y₀ u) = 0)
    (hb : ∀ p S, x.1 = .send l₁ p S → p.L.taken ≠ p.L.levels + 2) (r r' : G.Dg → G.Ver) :
    answer C C' fake false (t + s, r') x.1 = answer C C' fake false (t, r) x.1 := by
  obtain ⟨q, a⟩ := x
  cases q with
  | send j p S =>
    replace B : S.Before z rid := B
    have o := who j p S rfl
    obtain ⟨p', hp', le, e, -⟩ := B j p o
    have lv : p.L.levels = p'.L.levels := by rw [e]; rfl
    have := (h.shifted hs m).message hp' le (fun c ρ _ => ?_) (fun c y => hb p S (by rw [y.2]) (lv ▸ c)) fun _ => h.base_last j
    · rw [← e] at this
      simp only [answer, message, Bool.false_eq_true, false_and, if_false, h.table_last B o, this]
    · have y0 (u) : Pr.moved (checkBase C' Pr d j) 0 ρ (.y₀ u) = 0 := by
        simp only [moved, checkBase, ho j p S rfl (lv ▸ c)]; exact Ring.fill_zero ..
      simp only [final, Pi.zero_apply, Pr.folded_Y_aside _ (base_aside j), y0, Kind.join_zero, smul_zero, add_zero]
  | test j p S e' =>
    replace B : S.Before z rid := B
    have o := who j p S rfl
    obtain ⟨p', hp', le, e, -⟩ := B j p o
    have := (h.shifted hs m).tests hp' le (e ▸ due j p S e' a hx) fun _ => h.base_last j
    rw [← e] at this
    simp only [answer, h.table_last B o, this]
  | first P S y =>
    replace B : S.Before z rid := B
    have v : S.vectors C C' fake (t + s) = S.vectors C C' fake t := by
      funext ρ x l; simp only [Snap.vectors, h.snap_prog hs m B]
    cases fake
    · simp only [answer, Bool.false_eq_true, if_false, v]
    · have sh : (S.shift C C' (t + s) P).1 = (S.shift C C' t P).1 := by funext ρ x; simp only [Snap.shift, h.snap_prog hs m B]
      have w : P.Within (S.shift C C' (t + s) P) ↔ P.Within (S.shift C C' t P) := by simp only [Within, sh]
      simp only [answer, if_true, v]
      by_cases c : P.Within (S.shift C C' t P)
      · rw [if_pos c, if_pos (w.2 c)]
        refine ext_mean fun φ => ?_
        simp only [mean_map', pieces, mean_bind', mean_pure', start, sh]
        refine congrArg _ (funext fun m => ?_)
        exact (mean_unif_equiv (Equiv.addRight (S.shift C C' (t + s) P).2) fun b => φ (some (P.outs C' (P.run (_, b) P.depth) _))).trans
          (mean_unif_equiv (Equiv.addRight (S.shift C C' t P).2) fun b => φ (some (P.outs C' (P.run (_, b) P.depth) _))).symm
      · rw [if_neg c, if_neg (mt w.1 c)]
  | result j p S made =>
    replace B : S.Before z rid := B
    have o := who j p S rfl
    cases fake
    · have e (ρ x) := h.snap_prog hs m B j ρ x
      simp only [Snap.points, snapOf, o, Option.map_some, Option.getD_some, Past.as, Bool.false_eq_true, if_false] at e
      simp only [answer, Bool.false_eq_true, if_false]
      exact congrArg _ (by funext ρ x; simp only [Live.outs, e])
    · rfl
end Ready
/-- The name of an entry. -/
theorem entry_name (F : Facts C X z τ) {x} (hx : x ∈ τ) : ∃ j p, (snapOf x.1).runs j = some p ∧ (snapOf x.1).Before z p.L.rid ∧
    ∀ j' p' S, x.1.who = some (j', p', S) → S.runs j' = some p' ∧ p'.L.rid = p.L.rid := by
  obtain ⟨q, a⟩ := x
  cases q with
  | first P S y => obtain ⟨j, p, a, -, -, b, -⟩ := F.firsts P S y a hx; exact ⟨j, p, a, b, nofun⟩
  | send j p S | test j p S | result j p S =>
    obtain ⟨a, b, -⟩ := F.peeks _ hx j p S rfl
    exact ⟨j, p, a, b, fun _ _ _ e => by cases e; exact ⟨a, rfl⟩⟩

end LargeTables.Engine.Move
