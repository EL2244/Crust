import Gyre.Records.Proof.GiversCarry
import Gyre.Records.Proof.GiversStep
import Gyre.Reshare.Proof.Givers
/-! # The claims on honest givers -/
noncomputable section
namespace Gyre.Records.Givers
open Common Classical Finset Function
open Gyre.Circuit (nth)
open Gyre.Engine (Setup Party Suite Coins gyre)
open Gyre.Reshare (Name)
open Gyre.Keyed (Nil)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {𝒜 : Adversary p π} {NG N : ℕ}

theorem allBut : AllBut := by
  rintro p c got fit mem ⟨P, hP⟩
  refine ⟨(univ.filter fun i => (got i).isSome) \ p.C, sdiff_subset, ?_, P, fun k => ⟨(hP k).1, fun i hi => ?_⟩⟩
  · rw [← card_sdiff_add_card_inter _ p.C]
    exact Nat.add_le_add_left ((card_le_card fun i hi => mem_inter.2 ⟨(mem_inter.1 hi).2, mem i (mem_filter.1 (mem_inter.1 hi).1).2⟩).trans fit) _
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_sdiff.1 hi).1).2
    rw [(hP k).2 i (mem_sdiff.1 hi).2 v hv, hv]; rfl
/-- Givers that disagree in game 4 disagree in the ideal game. -/
theorem disagree_tied [Countable π.kem.EK] {g z ω gf s s' t} (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (Nt : Noted Γ H E s.state gf)
    (nb : ¬ s.Bad) (h : s.state.Disagree Γ H E) : t.Disagree Γ H E ω := by
  obtain ⟨old, R, r, M, V, j, fit, no⟩ := h
  have short : s.entries.length < q ^ 16 := not_le.1 fun c => nb (.inl c)
  have across (x) (hx : x ∈ s.state.procs) (hj : x.job = .reshare old R r) (hM : x.members.map (·.1) = some M) (said : .shares V [] ∈ x.said) :
      ∃ a W, trName s old = some a ∧ trView s (.reshare old R r, M) V = some W ∧
        (x.party, (⟨.reshare a R.com, Nat.pair r R.number⟩, M), .shares W []) ∈ t.said ∧
        Reshare.node Γ H E ω t (⟨.reshare a R.com, Nat.pair r R.number⟩, M) x.party W = place Γ H E s.state { x with script := some V } := by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    obtain ⟨M', hM', rfl⟩ := Option.map_eq_some_iff.1 hM
    obtain ⟨A, W₀, m⟩ := T.procs n x hn
    obtain ⟨y, hy, ys⟩ := m.said M' hM' _ said
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨⟨U, hU, past⟩, -⟩ := Nt n x hn old R r hj V said
    have nd := node_at T short m hM' hU past hW
    obtain ⟨a, ha, rfl⟩ := trTask_reshare.1 (hj ▸ m.task)
    exact ⟨a, W, ha, hj ▸ hW, ys, nd⟩
  by_cases ex : ∃ x ∈ s.state.procs, x.job = .reshare old R r ∧ x.members.map (·.1) = some M ∧ .shares V [] ∈ x.said
  swap; · exact (no ⟨0, fun k => ⟨Reshare.Committee.cut_zero _, fun x a b c d => (ex ⟨x, a, b, c, d⟩).elim⟩⟩).elim
  obtain ⟨x₀, a₁, a₂, a₃, a₄⟩ := ex
  obtain ⟨a, W, ha, hW, -⟩ := across x₀ a₁ a₂ a₃ a₄
  refine ⟨a, R.com, Nat.pair r R.number, M, W, j, (trName_fit ha).2 fit, fun ⟨P, hP⟩ => no ⟨P, fun k => ?_⟩⟩
  rw [trName_com ha] at hP
  refine ⟨(hP k).1, fun x b₁ b₂ b₃ b₄ => ?_⟩
  obtain ⟨a', W', ha', hW', said, nd⟩ := across x b₁ b₂ b₃ b₄
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  obtain rfl : W = W' := Option.some.inj (hW.symm.trans hW')
  rw [(hP k).2 _ said, nd]
variable (Γ H E NG N) in
/-- A win, or givers that disagree. -/
def Ends (y : Label p π × Bytes × Sig) (s : State p π) : Prop := Wins H E NG N y s ∨ s.Disagree Γ H E
theorem ends_tied [Countable π.kem.EK] : EndTied enc Γ H E (Ends Γ H E NG N)
    fun ω y t => Reshare.Givers.Wins H E NG N y t ∨ t.Disagree Γ H E ω := fun g z ω gf s s' t y T Nt nb h b hb =>
  h.imp (fun w => by obtain ⟨a, ha, iw⟩ := tied_wins T nb w; rw [hb a ha]; exact iw) (disagree_tied T Nt nb)
theorem client_eq : client enc Γ H E NG N 𝒜 = fun keys => (fun r => Wins H E NG N r.1 r.2.1 ∨ r.2.1.Disagree Γ H E ∨ r.2.2) <$>
    aside In.law ((𝒜 keys).serve (marked enc Γ H E) (⟨[], [], [], []⟩, False)) := by
  funext keys
  rw [← bind_pure_comp]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  obtain ⟨P, hP⟩ := accepts_pure H (.of (r.1.1.bare.key.1, E r.1.1.bare.key.1) r.1.1.bare.key.2) r.1.2.1 r.1.2.2
  simp only [Wins, hP, Keyed.closed, via_pure, pure_bind, Env.Pr, Env.law_pure]
  congr 3
  by_cases h : P <;> simp [h]
theorem split (inj : Injective enc) : chance p.C True (client enc Γ H E NG N 𝒜) ≤
    (Shape.endIn enc Γ H E (Ends Γ H E NG N) 𝒜 0).toReal + π.slots ^ 2 * π.clash := by
  have e : chance p.C True (client enc Γ H E NG N 𝒜) = (mean (Env.closed.law (seeds π)) fun z => mean (Env.closed.law ((((𝒜 z.public).serve
      (marked enc Γ H E) (⟨[], [], [], []⟩, False)).serve (keeps In.law) fun _ => none).serve (service p.C True True z) .empty))
      fun r => ind (Wins H E NG N r.1.1.1 r.1.1.2.1 ∨ r.1.1.2.1.Disagree Γ H E ∨ r.1.1.2.2)).toReal := by
    have l {α : Type} (c : Prog Empty Keyed.Nil α) : Env.closed.law c = dist c := Env.law_fixed _ _
    simp only [l, chance, client_eq, aside, pr_closed, dist_bind, mean_bind, serve_map, Functor.map_map, dist_map, mean_map]
  rw [e]
  refine toReal_le_add_ofReal (Shape.endIn_ne_top _ _ _ _ _ _ _) (mul_nonneg (by positivity) (Env.pr_nonneg _ _)) ?_
  refine le_trans ?_ (add_le_add le_rfl (seeds_apart p π))
  rw [Shape.endIn, ← mean_add]
  refine mean_mono _ fun z _ => ?_
  by_cases hz : z.Apart
  swap; · exact le_add_left ((mean_ind_le_one _ _).trans (ind_pos hz).ge)
  refine le_add_right ?_
  rw [keeps_service z _ _ _ fun y : (Label p π × Bytes × Sig) × State p π × Prop => ind (Wins H E NG N y.1 y.2.1 ∨ y.2.1.Disagree Γ H E ∨ y.2.2),
    ← Shape.end_split hz]
  have (x : In p π) : Countable x.Out := by cases x <;> infer_instance
  have := lazy_le_of_fixed In.law _ _ _ _ fun g => marked_le (g := g) (Γ := Γ) (H := H) (E := E) inj hz (𝒜 z.public) (Wins H E NG N)
  rwa [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map] at this
theorem follows (G : Γ.Good) {Q a} (ok : Fair p π enc 𝒜 Q a) :
    deepChance enc Γ H E 𝒜 (fun y m => Ends Γ H E NG N y m.shadow.state ∧ ¬ m.Bad) ≤
      (World.plain H E).Pr (Reshare.Givers.game Γ H E NG N (simulator enc Γ H E 𝒜)) := by
  have := ok.2.2.2.1
  refine le_trans ?_ (congrArg ENNReal.toReal (Reshare.Givers.game_mean NG N _)).ge
  rw [deepChance, pr_closed]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  have l {α : Type} (c : Prog Empty Keyed.Nil α) : Env.closed.law c = dist c := Env.law_fixed _ _
  simp only [l, Reshare.real, simulator_eq, dist_bind, dist_sample, dist_pure, mean_bind, mean_pure, serve_seq, closed_serve,
    serve_sample, bind_map_left, dist_aside_closed, dist_aside_sample]
  rw [mean_comm (unif (Coins p))]
  refine mean_mono _ fun z _ => ?_
  rw [mean_comm (unif (Coins p))]
  refine mean_mono _ fun keys _ => mean_mono _ fun ω _ => ?_
  refine le_trans ?_ (flat_run Γ H E ω z (nth keys) enc 𝒜 fun y => ind (Reshare.Givers.Wins H E NG N y.1 y.2 ∨ y.2.Disagree Γ H E ω)).ge
  rw [Env.law_random, Env.law_random]
  have (x : Index p π) : Countable x.Out := by
    rcases x with (x | x) | x | x <;> first | infer_instance | (cases x <;> infer_instance)
  by_cases ap : z.Apart
  · simp only [ap, true_and]
    exact lazy_le_of_fixed _ _ _ _ _ fun g => end_tracks G ends_tied ok z (nth keys) ω g ap
  · exact mean_le _ fun y _ => by rw [ind_neg fun h => ap h.1]; exact zero_le
set_option exponentiation.threshold 600 in
theorem hides (G : Γ.Good) : Hides Γ := fun p π enc H E 𝒜 NG N Q a ok => by
  refine ⟨?_, counts Γ p π enc H E 𝒜 NG N Q a ok⟩
  have ⟨_, hr, _, hc, inj, c, _⟩ := ok
  let φ : _ → State p π → Prop := Ends Γ H E NG N
  have := split (Γ := Γ) (H := H) (E := E) (𝒜 := 𝒜) (NG := NG) (N := N) inj
  have := Shape.end_conceal (Γ := Γ) (H := H) (E := E) (φ := φ) inj fun k => (c k).1
  have := Shape.end_scrub (enc := enc) (Γ := Γ) (H := H) (E := E) (φ := φ) fun k => (c k).2
  have := Shape.end_redraw (Γ := Γ) (H := H) (E := E) (φ := φ) (𝒜 := 𝒜) hr inj
  have := Shape.end_relabel (Γ := Γ) (H := H) (E := E) (φ := φ) (𝒜 := 𝒜) hr inj
  have := deep_split (Γ := Γ) enc H E 𝒜 (fun y m => φ y m.shadow.state) fun _ m => m.Bad
  have := rare Γ p π enc H E 𝒜 0 0 Q a ok
  have := follows (H := H) (E := E) (NG := NG) (N := N) G ok
  rw [guesses, add_div]; dsimp only [φ] at *; linarith
/-- From the real service to the wider ideal game, with the terms of the primitives. -/
theorem toIdeal (h : Hides Γ) [Inhabited π.sig.Sig] {Q a} (ok : Fair p π enc 𝒜 Q a) : chance p.C False (client enc Γ H E NG N 𝒜) ≤
    (World.plain H E).Pr (Reshare.Givers.game Γ H E NG N (simulator enc Γ H E 𝒜)) + linkTerms (client enc Γ H E NG N 𝒜) + guesses p π Q a := by
  have h₁ := (h p π enc H E 𝒜 NG N Q a ok).1
  have h₂ := provides p.N π p.C (client enc Γ H E NG N 𝒜)
  rw [linkTerms]; linarith
theorem unforgeable_of (h : Hides gyre) (e : Reshare.Givers.Unforgeable) : Unforgeable := fun p π _ enc H E 𝒜 NG N Q a L ok hL => by
  have h₁ := toIdeal (H := H) (E := E) (NG := NG) (N := N) h ok
  have h₂ := e p H E _ NG N _ a L (h p π enc H E 𝒜 NG N Q a ok).2 hL
  dsimp only at *; rw [luck_eq] at h₂; rw [oracleTerms]; linarith
end Gyre.Records.Givers
