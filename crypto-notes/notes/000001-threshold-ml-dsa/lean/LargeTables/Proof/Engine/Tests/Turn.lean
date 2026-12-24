import LargeTables.Proof.Engine.Move.Hits
import LargeTables.Proof.Engine.Swap.Closer

/-! Shifts of the blind β and of μ_* on one name, and what they do to values. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting LargeTables.Engine.Move Program
open scoped TensorProduct
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {rid : G.Dg} {Pr : G.Program} {l₁ : G.H} {u v : G.Ver}
  {t : G.Table}

/-- The change of b by u and of μ_* by v. -/
def change (u v : G.Ver) : G.Slotted := fun _ ρ => fun
  | .blind t => algebraMap _ _ ((G.kind ρ).coords.repr (u ρ) t) | .last t => (G.kind ρ).whole.repr (v ρ) t | _ => 0
variable (C C' X η z τ rid Pr l₁) in
structure Named : Prop where
  given : Given G C C' X η
  facts : Facts C X z τ
  kept : Kept C z τ
  named : ∃ j, ∃ p ∈ z.past rid j, p.L.prog = Pr
  honest : l₁ ∉ C
variable (C C' z rid Pr u v t) in
/-- The change of values. -/
abbrev turned : G.Slotted := slid Pr 0 (drafts C C' z rid Pr false (change u v) t)
namespace Named
variable (h : Named C C' X z τ η rid Pr l₁)
include h
theorem good : Pr.Good := let ⟨_, _, a, e⟩ := h.named; e ▸ good_of h.given h.facts a
theorem prog {j p} (hp : z.past rid j = some p) : p.L.prog = Pr := let ⟨l, q, a, e⟩ := h.named; (h.facts.one rid j l p q hp a).trans e
theorem self (u v : G.Ver) (t : G.Table) :
    Shifted C C' X η z τ rid Pr false false t (nudge C C' z rid Pr l₁ false (change u v) t) (checkBase C' Pr (change u v)) 0 0 l₁ :=
  have b := checkBase_base (d := change u v) h.given h.good ((z.last rid Pr).points C C' false t) fun _ _ => ⟨_, fun _ => rfl⟩
  ⟨h.given, h.facts, h.kept, h.named, h.honest, b, modes_same false, shiftOf_hidden h.given h.facts h.named b h.honest, shiftOf_meets⟩
theorem turned_y (σ ρ a) : turned C C' z rid Pr u v t σ ρ (.y₀ a) = 0 := extend_fill h.given ρ (change u v · ρ (.y₀ a)) σ
theorem turned_blind (σ ρ a) : turned C C' z rid Pr u v t σ ρ (.blind a) = algebraMap _ _ ((G.kind ρ).coords.repr (u ρ) a) := by
  have := extend_fill h.given ρ (change u v · ρ (.blind a)) σ
  rwa [← (h.given.ok.shapes ρ).2.1] at this
theorem turned_last (ρ) : (G.kind ρ).glue (turned C C' z rid Pr u v t G.base ρ <| .last ·) = v ρ := by
  rw [← (G.kind ρ).glue_repr (v ρ)]
  refine congrArg _ (funext fun a => ?_)
  obtain ⟨m', e, f⟩ := (G.kind ρ).has_fill {G.base} C' (change u v · ρ (.last a)) 0 univ
  have := h.given.ok.two_lt; have : G.f ≤ G.f' := f_le
  exact (f.extend subset_rfl (by rw [h.given.card, card_singleton]; omega) G.base).trans (e _ (mem_singleton_self _))
theorem points {j p} (hp : z.past rid j = some p) : Pr.Same ((z.last rid Pr).points C C' false (t + nudge C C' z rid Pr l₁ false (change u v) t) j)
    ((z.last rid Pr).points C C' false t j + Pr.moved (drafts C C' z rid Pr false (change u v) t j) 0) := by
  have a := (h.self u v t).points hp p.L.taken
  rw [← (le_self h.facts hp).2] at a
  simp only [Snap.points, Pub.last, hp, Option.map_some, Option.getD_some]
  exact a
theorem inj (r : (G.Dg → G.Ver) → G.Dg → G.Ver) (hr : Injective r) :
    Injective fun ω : Omega G => (ω.1 + nudge C C' z rid Pr l₁ false (change u v) ω.1, r ω.2) := fun ω ω' e => by
  obtain ⟨a, b⟩ := Prod.ext_iff.1 e
  beta_reduce at a b
  dsimp only at a b
  have : nudge C C' z rid Pr l₁ false (change u v) ω.1 = nudge C C' z rid Pr l₁ false (change u v) ω'.1 := by
    refine (shiftOf_congr h.good (fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩) fun l _ => ?_).2
    cases hp : z.past rid l with
    | none => left; simp only [Snap.points, Pub.last, hp, Option.map_none]
    | some p => exact .inr fun ρ x hx => (h.points hp ρ x hx).symm.trans (a ▸ h.points hp ρ x hx)
  simp only [this] at a
  exact Prod.ext (add_right_cancel a) (hr b)
theorem table_last {S : Snap G} (B : S.Before z rid) {l q} (hq : S.runs l = some q) (t : G.Table) : S.table C C' t = (z.last rid Pr).table C C' t := by
  obtain ⟨p, hp, -, -, k⟩ := B l q hq
  simp only [Snap.table, k, Pub.snap, Pub.last, h.prog hp]
theorem snap_prog {S : Snap G} (B : S.Before z rid) (l ρ x) :
    S.points C C' false (t + nudge C C' z rid Pr l₁ false (change u v) t) l ρ (.prog x) = S.points C C' false t l ρ (.prog x) := by
  cases hq : S.runs l with
  | none => simp only [Snap.points, hq, Option.map_none]
  | some q =>
    obtain ⟨p, hp, -, e, -⟩ := B l q hq
    have a := (h.self u v t).points hp q.L.taken ρ (.prog x) trivial
    rw [← e, Pi.add_apply, Pi.add_apply, Pi.zero_apply, (drafts_aside _).prog, add_zero] at a
    simpa only [Snap.points, hq, Option.map_some, Option.getD_some, h.table_last B hq] using a
/-- If the new points fit, so do the old ones. -/
theorem fit_back (all : ∀ l ∉ C, (z.past rid l).isSome) (fit : ∀ ρ x, Pr.Checked ρ x →
      (G.kind ρ).Fits Cᶜ G.f' ((z.last rid Pr).points C C' false (t + nudge C C' z rid Pr l₁ false (change u v) t) · ρ x)) :
    Fit Pr.Checked Cᶜ ((z.last rid Pr).points C C' false t) ((z.last rid Pr).values C C' false t) := by
  refine Fit.through (fun ρ x hx => ?_) (honest_lt h.given)
  obtain ⟨m, a⟩ := Ring.fits_iff.1 (fit ρ x hx)
  refine ((a.sub (((h.self u v t).fit.1 ρ x hx.1).subset (subset_univ _))).congr (fun l hl => ?_) fun _ => rfl).fits
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (all l (mem_compl.1 hl))
  rw [h.points hp ρ x (used_of_stands hx.1)]
  exact add_sub_cancel_right ..

variable (w : G.Slotted)
theorem row_turned {ρ} (y : G.Row ρ) : Pr.rowValue (w + turned C C' z rid Pr u v t) y = Pr.rowValue w y := by
  by_cases c : ∃ a i, y = .guard (.blind a) i
  · obtain ⟨a, i, rfl⟩ := c
    by_cases s : Pr.slice (.blind a : G.Held ρ) = 0
    · simp only [Pr.rowValue_idle _ (z := .guard (.blind a) i) fun y => by simp [row, s]]
    have pl := (h.given.ok.shapes ρ).2
    have := ((pl.2 fun _ => algebraMap _ _ ((G.kind ρ).coords.repr (u ρ) a)).2 ⟨_, fun _ => rfl⟩).2 i
    simp only [Pr.rowValue_guard _ s, held, pl.1, mem_univ, if_true, Pi.add_apply, h.turned_blind, Ring.guarded, mul_add, map_add, sum_add_distrib] at this ⊢
    rw [this, add_zero]
  · simp only [rowValue, Pi.add_apply, Pr.row_aside (slid_aside _) _ y fun a i e => absurd ⟨a, i, e⟩ c]
theorem blind_turned (ρ) : blindValue (w + turned C C' z rid Pr u v t) ρ = blindValue w ρ + u ρ ∧ gamma (w + turned C C' z rid Pr u v t) ρ = gamma w ρ := by
  have b : blindValue (w + turned C C' z rid Pr u v t) ρ = blindValue w ρ + u ρ := by
    simp only [blindValue, dif_pos (exists_lane ρ), Pi.add_apply, h.turned_blind, map_add, Ring.out_algebraMap, add_smul, sum_add_distrib,
      (G.kind ρ).coords.sum_repr]
  refine ⟨b, funext fun s => ?_⟩
  simp only [gamma, b, blindAt, Pi.add_apply, Kind.join_add, h.turned_blind, join_value, TensorProduct.add_tmul]
  abel
theorem star_turned (s : G.Seen) (o) (ρ) : Pr.star (w + turned C C' z rid Pr u v t) s o ρ = Pr.star w s o ρ := by
  have : Pr.delta (w + turned C C' z rid Pr u v t) s o ρ = Pr.delta w s o ρ := funext fun a => by
    simp only [delta, final, Pr.folded_Y_keep _ _ slid_aside fun s a => h.turned_y s ρ a]
  simp only [Program.star, this, (h.blind_turned w ρ).2]
end Named

/-- Views that agree up to Open give one claim. -/
theorem folded_views {P : G.Program} {ρ} (hρ : ρ ∈ P.rings) {s s' : G.Seen} (e : s.take (P.height + 2) = s'.take (P.height + 2)) (y : G.Pts) {i}
    (hi : i ≤ (P.blocks ρ).length) : P.folded ρ y s i = P.folded ρ y s' i := by
  have := length_le_height hρ
  rw [← folded_take P ρ y s (n := P.height + 2) i (by omega), e, folded_take P ρ y s' i (by omega)]
theorem opened_views {L L' : G.Live} (one : L.prog = L'.prog) (e : L.seen.take (L.prog.height + 2) = L'.seen.take (L.prog.height + 2)) : L.opened = L'.opened := by
  have := congrArg (·[L.prog.height + 1]?) e
  simp only [List.getElem?_take, Nat.lt_add_one, if_true] at this
  simp only [Live.opened, ← one, this]
theorem full_down (F : Facts C X z τ) {P : G.Program} (one : ∀ l q, z.past rid l = some q → q.L.prog = P) {j} (hj : j ∉ C) {k i k' i'} (hk : k' ≤ k) (hi : i' ≤ i)
    (pb : i ≤ pubs P k) (full : z.Full C rid k i) : z.Full C rid k' i' := by
  obtain ⟨g, f⟩ := full
  obtain ⟨p, hp, a, b⟩ := f j hj
  refine ⟨p.digest i', fun l hl => ?_⟩
  obtain ⟨q, hq, a', b'⟩ := f l hl
  exact ⟨q, hq, hk.trans a', ((same_view F hp hq a a' (one j p hp ▸ pb) ((one j p hp).trans (one l q hq).symm) (b'.trans b.symm)).2 i' hi).symm⟩
theorem Named.error_turned (h : Named C C' X z τ η rid Pr l₁) {j p} (hp : z.past rid j = some p) (hk : p.L.levels ≤ p.L.taken)
    (full : z.Full C rid (p.L.levels + 2) (Pr.height + 2)) (fit : Fit Pr.Checked Cᶜ ((z.last rid Pr).points C C' false t) ((z.last rid Pr).values C C' false t))
    {ρ} (hρ : ρ ∈ Pr.rings) : Pr.error ((z.last rid Pr).values C C' false t + turned C C' z rid Pr u v t) p.L.seen ρ (Pr.blocks ρ).length =
      Pr.error ((z.last rid Pr).values C C' false t) p.L.seen ρ (Pr.blocks ρ).length := by
  obtain ⟨-, -, b, laid, -⟩ := h.good.checks ρ hρ
  have lv : p.L.levels = Pr.depth + 1 + Pr.height := by rw [Live.levels, h.prog hp]
  have := length_le_height hρ
  refine Pr.error_keep _ b (by simp only [error_zero laid, h.row_turned]) (fun i hi m hm => (h.self u v t).level hp (by omega) ?_ fit hρ hm) le_rfl
  exact full_down h.facts (fun _ _ => h.prog) h.honest (by omega) (by omega) (lv ▸ (pubs_two Pr).ge) full

end LargeTables.Engine.Tests
