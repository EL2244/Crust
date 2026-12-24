import ExactSeeds.Robust.Witness.JoinGames
import ExactSeeds.Robust.Witness.JoinMet
import ExactSeeds.Robust.Proof.TopJoin
import ExactSeeds.Robust.Proof.Join.Approved
/-! # The game with simulated accounts and answers: a control, given pairs, and the premises at the design -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Join Setup
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open ExactSeeds.Witness (accepts_fixed pick pick_verifies mem_seq mem_pure pr_one)
variable {Γ : Profile} {G : Engine Γ}

theorem plays_pure {α : Type} (J : Setup Γ G) (H a s str) (x : α) :
    ∀ r ∈ (J.extra.real J.X (plays (J := J) H a s str (pure x))).support, r = (x, Setup.State.start J) := by
  intro r hr
  obtain ⟨t, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (P := fun r : α × J.State => r = (x, Setup.State.start J)) (by exact rfl) z y hy
theorem quiet_won (H : Bytes → Out) (e : Rho → Mat) (J : Mat → Setup Γ G) (cap : ℕ) (strong : Bool) (m : Bytes) :
    (World.plain H e).Pr (Join.quietGame J H e cap strong fun pk => pure (m, pick H pk m)) = 1 := by
  refine pr_one fun x h => ?_
  obtain ⟨a, -, h⟩ := mem_seq h
  obtain ⟨s, hs, h⟩ := mem_seq h
  obtain ⟨hid, -, h⟩ := mem_seq h
  obtain ⟨r, hr, h⟩ := mem_seq h
  obtain rfl := plays_pure (J a.2) H a s (reads hid) (m, pick H (a, image a.2 s) m) r
    ((congrArg (fun p => r ∈ PMF.support p) (Env.law_sample Env.closed _)).mp hr)
  obtain ⟨b, hb, h⟩ := mem_seq h
  replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
  have hs := Stock.key_short hs
  obtain rfl := mem_pure ((congrArg (fun p => b ∈ (law p).support) (accepts_fixed H _ m _)).mp hb)
  have c := join_start_clear (J a.2) H a s m (pick H (a, image a.2 s) m)
  exact (mem_pure h).to_iff.2 ⟨pick_verifies H a hs.1 hs.2 m, c.2.2.trans_le (Nat.zero_le _), by cases strong; exacts [c.1, c.2.1]⟩
/-- With real and with simulated answers, a forger with no bound on its work that asks nothing wins. -/
theorem either_won (quiet : Bool) (H : Bytes → Out) (e : Rho → Mat) (J : Mat → Setup Γ G) (cap : ℕ) (strong : Bool) (m : Bytes) :
    (World.plain H e).Pr (either quiet J H e cap strong fun pk => pure (m, pick H pk m)) = 1 := by
  cases quiet
  exacts [join_won H e J cap strong m, quiet_won H e J cap strong m]
theorem usual_runs (admits cap span κ A) : ((Nine.setup admits cap span κ A).runs usual).Usual := by
  have parts : SeedEngine.parts (Nine.setup admits cap span κ A).E.deep = 465 := (by decide : SeedEngine.parts 30 = 465)
  simp only [RobustTools.Extra.Counts.engine, Engine.Counts.Usual, Setup.runs, Setup.offers, usual, parts]
  norm_num
theorem nine_sized (admits cap span κ) : (Nine.engine admits cap span κ).Sized := (Nine.engine_shaped admits cap span κ).sized.1
/-- All premises of `Join.AtDesign` on sizes and counts hold together among 25 holders, with `ε ≤ 2^-119`. -/
theorem at_design_met (admits : Bytes → Prop) (cap span : ℕ) (κ : SlotBatch.Witness.Eight) :
    let Γ : Profile := ⟨25, 8, design, true, admits⟩
    ∃ (G : Engine Γ) (J : Mat → Setup Γ G) (_ : ∀ A, (J A).D.Sound) (ε ε' : ℝ), G.corrupt = κ.1 ∧ G.Sized ∧ Γ.σ = design ∧ Γ.f ≤ 12 ∧
      (∀ A, ((J A).runs usual).Usual) ∧ ε ≤ 1 / 2 ^ 119 ∧ ∀ B : Join.Forger J, (∀ pk, Keeps (B pk) usual) → Join.Fits J B usual ε ε' := by
  let ε' := (Nine.engine admits cap span κ).bound ((Nine.setup admits cap span κ 0).runs usual)
  have pos : 0 ≤ ε' := Robust.Proof.bound_nonneg _ _
  refine ⟨_, Nine.setup admits cap span κ, fun A => (Nine.setup_met admits cap span κ A).fits.2, 1 / 2 ^ 119 - ε', ε', rfl, nine_sized .., rfl, (by decide : 8 ≤ 12),
    usual_runs admits cap span κ, sub_le_self _ pos,
    fun B keeps => ⟨Nine.setup_fits admits cap span κ, Nine.engine_fits .., keeps, fun A => ⟨?_, le_rfl⟩⟩⟩
  exact le_sub_iff_add_le.2 (Nine.small admits cap span κ A).le

section Given
open Function Join.Proof Join.Proof.Approving
open Robust.Proof.Approval (leaves_any leaves_served leaves_aside)
open ExactSeeds.Proof (leaves_then leaves_map leaves_serve)
variable {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {streams : J.State → G.H → G.Streams}
theorem leaves_through {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_then fun b => ih b (h b)
theorem fair_quiet (x) (q : Quiet J) (h : AllFair q.st) : Leaves (fun y => AllFair y.2.st) (quiet H a s streams x q) := by
  have base (x) {f : J.Answers x × J.State → J.Answers x × Quiet J} (e : ∀ y, (f y).2.st = y.2) : Leaves (fun y => AllFair y.2.st)
      (f <$> (Setup.host H a s (Classical.arbitrary _) streams x q.st).via blind) :=
    leaves_map (leaves_through (fair_host x q.st h) _) fun y k => e y ▸ k
  rcases x with z | x
  · exact base _ fun _ => rfl
  cases x
  case account j l => exact leaves_through (leaves_any (fun _ => by exact h.put (h j)) _) _
  case answer l y =>
    simp only [quiet]
    split
    · split_ifs
      · refine leaves_then fun _ => ?_
        split_ifs
        · exact leaves_then fun _ => h
        · exact h
      · exact h
    · exact h
  all_goals exact base _ fun _ => rfl
theorem fair_plays {α : Type} (B : J.Caller α) : ∀ r ∈ (J.extra.real J.X (plays H a s streams B)).support, AllFair r.2 := by
  intro r hr
  obtain ⟨t, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine lawWith_leaves (P := fun r : α × J.State => AllFair r.2)
    (leaves_map (leaves_served (P := fun r : α × J.State => AllFair r.2) (leaves_aside _ ?_) _ _) fun _ => id) z y hy
  exact leaves_map (leaves_serve (I := fun q : Quiet J => AllFair q.st) fair_quiet B fun _ _ hx => absurd hx List.not_mem_nil) fun _ => id
/-- With simulated accounts and answers, a given pair has a signed message. -/
theorem quiet_given_signed {α : Type} (B : J.Caller α) (fits : G.Fits) :
    ∀ r ∈ (J.extra.real J.X (plays H a s streams B)).support, ∀ m σ, r.2.Given H a s m σ → r.2.Signed m := by
  intro r hr m σ ⟨i, _, u, hu, c, b, x, l, e, _, _, ran, _⟩
  have big := (fair_plays B r hr i u hu).2
  have few : #G.corrupt ≤ Γ.f := (card_le_card fits.corrupt).trans_eq G.plus.2
  obtain ⟨j, hj⟩ : (u.req.O \ G.corrupt).Nonempty := card_pos.1 (by have := le_card_sdiff G.corrupt u.req.O; omega)
  refine ⟨(mem (ρ := noRule) (r.2.party i).books Notes.start).naming u.req l, e, ?_, j, (mem_sdiff.1 hj).2, x j, ran j hj⟩
  refine big.trans (card_le_card fun j hj => mem_filter.2 ⟨hj, ?_⟩)
  by_cases k : j ∈ G.corrupt
  · exact .inl k
  · exact .inr ⟨x j, ran j (mem_sdiff.2 ⟨hj, k⟩)⟩
end Given
end ExactSeeds.Robust.Witness
