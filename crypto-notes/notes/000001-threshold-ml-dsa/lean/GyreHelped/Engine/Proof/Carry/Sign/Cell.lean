import GyreHelped.Engine.Proof.Carry.Sign.Twin
import GyreHelped.Engine.Proof.Carry.Sign.Shift
import GyreHelped.Engine.Proof.OneKey
/-! # A signing batch that an honest helper passed, as the cell holds it

Once an honest helper has passed a signing batch on a view `V`, every honest helper has a process in the batch, under one key, whose
view is `V` or `V` less its last echo, and whose counts are the batch's two dealings (`Cell`). These facts read no table. -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

theorem same_map {κ : ℕ} {S S' α β : Type} (c : Plan κ S α) (f : S → S') (g : α → β) : Hide.Same c (c.map f g) := by
  cases c <;> simp [Hide.Same, Plan.map, Function.comp_def]

/-- The signing program of the batch `rid` under the seed `ρ`. -/
abbrev prog (E : Rho → Mat) (rid : Rid p) (ρ : Rho) : Hide.Program p.toGeometry.κ := signProg p.κ rid.task.val (E ρ)
/-- The dealing of the batch `rid`. -/
abbrev dealOf (rid : Rid p) : Dealing p := .inl (rid.task, rid.nonces)

section Member
variable {E : Rho → Mat} {s : State p L} {rid : Rid p} {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y) {ρ : Rho}
  (hρ : y.pk.1 = ρ) (ω : Table p L)
include hy hρ
/-- A member's plan stands where the program's skeleton stands. -/
theorem member_same (W : List (Input p.κ)) : Hide.Same (y.signAt E ω W) (((prog E rid ρ).skeleton p.toGeometry).run W) := by
  obtain ⟨-, h1, h2, -, h4⟩ := member_iff.1 hy
  obtain ⟨r, t, ns⟩ := rid
  dsimp only at h2 h4
  subst h4 hρ
  unfold Proc.signAt
  rw [signPlan_at E ω h1 h2, at_skeleton (signProg_natural _ _ _) b]
  exact same_map _ _ _
/-- What a member sends is what the program sends on its tapes. -/
theorem member_sends (W U : List (Input p.κ)) (cv : ℕ → ℕ → Fq) : Hide.sends (y.signPlan E ω W) cv U =
    Hide.sends ((prog E rid ρ).at p.toGeometry b (y.held ω (dealOf rid) W 0).1 (y.held ω (dealOf rid) W 1).1) cv U := by
  obtain ⟨-, h1, h2, -, h4⟩ := member_iff.1 hy
  obtain ⟨r, t, ns⟩ := rid
  dsimp only at h2 h4
  subst h4 hρ
  rw [signPlan_at E ω h1 h2]
  rfl
end Member

/-- **The batch `rid` passed on the view `V`**, under the seed `ρ`, with the check's dealing `c1`. -/
structure Cell (E : Rho → Mat) (π : State p L) (rid : Rid p) (ρ : Rho) (V : List (Input p.κ)) (c1 : Deal.Count) : Prop where
  mem : ∀ b, b ∉ p.Ch → ∃ y, π.member rid b = some y
  none : ∀ b ∈ p.Ch, π.member rid b = none
  pk : ∀ b y, π.member rid b = some y → y.pk.1 = ρ
  counted : ∀ b y, π.member rid b = some y → Counted y
  view : ∀ b y, π.member rid b = some y → y.view <+: V ∧ V.dropLast <+: y.view
  counts : ∀ b y, π.member rid b = some y →
    y.counts.getD 0 ⟨0, 0⟩ = ⟨(prog E rid ρ).n, (prog E rid ρ).nC⟩ ∧ y.counts.getD 1 ⟨0, 0⟩ = c1
  deals : Hide.dealings ((prog E rid ρ).skeleton p.toGeometry) V = [⟨(prog E rid ρ).n, (prog E rid ρ).nC⟩, c1]
  cap : (prog E rid ρ).n + (prog E rid ρ).nC ≤ 2 ^ 25
  small : c1.random + c1.cover ≤ 2 ^ 25
  passed : (((prog E rid ρ).skeleton p.toGeometry).run V).Passed
  last : ∃ o, ((prog E rid ρ).skeleton p.toGeometry).run V.dropLast = .echo (.pass o)
  takes : 2 ≤ takesIn V.dropLast

theorem Cell.takes_of {E : Rho → Mat} {π : State p L} {rid : Rid p} {ρ : Rho} {V : List (Input p.κ)} {c1 : Deal.Count}
    (h : Cell E π rid ρ V c1) {b : Fin p.M} {y : Proc p p.κ} (hy : π.member rid b = some y) : 2 ≤ takesIn y.view :=
  h.takes.trans (takesIn_mono (h.view b y hy).2)

/-- **A batch that an honest helper passed is a cell's batch.** -/
theorem cell_of_pass {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {π : State p L} (hp : p.Ok)
    (hr : Reached H E sl ω π) {rid : Rid p} {j : Fin p.M} {x : Proc p p.κ} (hx : π.member rid j = some x)
    (hpass : (x.signAt E ω x.view).Passed) : ∃ c1, Cell E π rid x.pk.1 x.view c1 := by
  have core := GyreHelped.Engine.Reached.core hr
  have basic := GyreHelped.Engine.Reached.basic hr
  have hpk : ∀ b y, π.member rid b = some y → y.pk.1 = x.pk.1 := fun b y hy => by rw [OneKey.member_pk_agree hp basic hx hy]
  obtain ⟨o, ho⟩ : ∃ o, ((prog E rid x.pk.1).skeleton p.toGeometry).run x.view = .pass o := by
    have := member_same (E := E) hx rfl ω x.view
    revert this hpass
    cases x.signAt E ω x.view <;> cases ((prog E rid x.pk.1).skeleton p.toGeometry).run x.view <;> simp [Hide.Same, Plan.Passed]
  obtain ⟨pairs, hd⟩ := batch_dealings _ _ _ _ _ _ _ ho
  obtain ⟨hcap, -⟩ := batch_follow _ _ _ _ _ _ _ ho
  obtain ⟨V', hV', he⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ ho
  obtain ⟨V₁, δ, ps, i, F, G, Hh, hV₁, ⟨k, hk⟩, -⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ ho
  have hdl : x.view.dropLast = V' := by rw [hV', List.dropLast_concat]
  have ht : 2 ≤ takesIn V' := by
    refine (Shape.batch_coin_takes _ _ _ _ _ _ _ hk).trans (takesIn_mono ?_)
    rw [← hdl, hV₁]
    exact ⟨[.coin δ, .listed ps], by simp [List.dropLast_append_of_ne_nil]⟩
  have hon : ∀ b y, π.member rid b = some y → b ∉ p.Ch := fun b y hy hb => by rw [core.member_none rid hb] at hy; cases hy
  have hecho : ∀ b, b ∉ p.Ch → ∃ y, π.member rid b = some y ∧ V' <+: y.view := fun b hb => by
    obtain ⟨y, hy, hV, -⟩ := (basic.said b _ (basic.echoed rid j x V' hx (hV' ▸ List.prefix_rfl) b hb)).2
    exact ⟨y, hy, hV⟩
  have hview : ∀ b y, π.member rid b = some y → y.view <+: x.view ∧ V' <+: y.view := fun b y hy => by
    obtain ⟨y', hy', hV⟩ := hecho b (hon b y hy)
    obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
    refine ⟨?_, hV⟩
    have fits := Reached.fits hr _ y' (member_iff.1 hy).1
    obtain ⟨U, hU⟩ := hV
    rw [hV']
    rcases U with _ | ⟨i, U⟩
    · rw [← hU, List.append_nil]; exact List.prefix_append _ _
    have f1 := fits V' i (by rw [← hU]; exact ⟨U, by simp⟩)
    have s1 := member_same (E := E) hy (hpk b y' hy) ω V'
    replace he : ((prog E rid x.pk.1).skeleton p.toGeometry).run V' = .echo (.pass o) := he
    rw [he] at s1
    obtain rfl : i = .echoed := by
      revert f1 s1
      cases y'.signAt E ω V' <;> cases i <;> simp [Hide.Same, Fit]
    rcases U with _ | ⟨i, U⟩
    · rw [← hU]
    have f2 := fits (V' ++ [.echoed]) i (by rw [← hU]; exact ⟨U, by simp⟩)
    have s2 := member_same (E := E) hy (hpk b y' hy) ω (V' ++ [.echoed])
    rw [← hV', ho] at s2
    rw [← hV'] at f2
    revert f2 s2
    cases y'.signAt E ω x.view <;> cases i <;> simp [Hide.Same, Fit]
  refine ⟨⟨(checkCounts p.κ pairs).1, (checkCounts p.κ pairs).2⟩, fun b hb => (hecho b hb).imp fun _ h => h.1,
    fun b hb => core.member_none rid hb, hpk, fun b y hy => (core.member hy).counted, fun b y hy => hdl ▸ hview b y hy, fun b y hy => ?_, hd,
    hcap.trans (by norm_num), checkCounts_le _ _, by rw [ho]; trivial, ⟨o, hdl ▸ he⟩, hdl ▸ ht⟩
  have hc := (core.member hy).counted
  have hl : y.party.isLeft := by rw [(member_iff.1 hy).2.1]; rfl
  have key : ∀ k < 2, y.counts[k]? = (Hide.dealings ((prog E rid x.pk.1).skeleton p.toGeometry) x.view)[k]? := fun k hk => by
    have h2 := ht.trans (takesIn_mono (hview b y hy).2)
    obtain ⟨W, hW, rfl⟩ := exists_dealt (V := y.view) (k := k) (by have := hc.counts; have := (hc.deals hl).2; omega)
    obtain ⟨r, k', c', h1, h2⟩ := Reached.dealt hr _ y (member_iff.1 hy).1 W hW
    have s1 := member_same (E := E) hy (hpk b y hy) ω W
    rw [h1] at s1
    cases e : ((prog E rid x.pk.1).skeleton p.toGeometry).run W <;> rw [e] at s1 <;> simp only [Hide.Same] at s1
    obtain ⟨rfl, rfl⟩ := s1
    rw [h2, dealings_at _ (((List.prefix_append _ _).trans hW).trans (hview b y hy).1) e]
  replace hd : Hide.dealings ((prog E rid x.pk.1).skeleton p.toGeometry) x.view = _ := hd
  simp only [List.getD_eq_getElem?_getD, key 0 (by omega), key 1 (by omega), hd]
  exact ⟨rfl, rfl⟩
end GyreHelped.Engine.SignLift
