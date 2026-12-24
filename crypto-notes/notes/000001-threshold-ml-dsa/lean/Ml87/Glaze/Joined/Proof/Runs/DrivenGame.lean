import Ml87.Glaze.Joined.Proof.Runs.Direct
import Ml87.Glaze.Joined.Proof.Runs.DrivenRounds
import Ml87.Glaze.Joined.Proof.Runs.Named
import Ml87.Glaze.Joined.Statement.Driven
-- A copy of `Glaze.Joined.Proof.Runs.DrivenGame` at the constants of ML-DSA-87.
/-! # The game over a driven session is the run under its host -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map fixed_serve
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α : Type} {S : Session Γ} (G : Table₄ Γ) (bad : Party Γ.ρ → Prop) (D : S.Driver) (J : Job Γ)

abbrev Top₇ (S : Session Γ) := scheme₇ (argued Γ S)
/-- The acts and the calls of the network, with no game around them. -/
def steering : (x : Act (Top₇ S) ⊕ S.Net) → Whole (Top₇ S) → PMF (Two Act.Ans S.Reply x × Whole (Top₇ S))
  | .inl a, w => direct (withNames G) bad ((Top₇ S).step · 0) J.S a w
  | .inr y, w => (S.net bad y w.2).map fun r => (r.1, w.1, r.2)
/-- The session with its driver, as a host of the run. -/
def teller : Teller Γ S.State := ⟨S.own bad, fun _ => lawWith (S.net bad) (D.before J.id J.S J.B.bare)⟩
abbrev hosting := driven (teller bad D J) G.two (fixedRig G.three) (lawWith (S.net bad) (D.after J.id J.S J.B.bare)) J.S
variable {G bad D J}
theorem steering_net (p : Prog S.Net S.Reply α) (w) : lawWith (steering G bad J) (p.via fun y => call (R := Two Act.Ans S.Reply) (.inr y)) w =
    (lawWith (S.net bad) p w.2).map fun r => (r.1, w.1, r.2) := by
  simp only [lawWith_via, lawWith_call]
  exact (lawWith_abs (fun z => (w.1, z)) (fun _ _ => rfl) p w.2).symm
/-- The last proofs agree, and so do the states below the names. -/
def Alike (J : Job Γ) (u : Proofs Γ × Whole (Top₇ S)) (s : Stand Γ S.State Unit) : Prop := u.1 = s.1 ∧ Mirror J u.2 (s.2.1, s.2.2.1)
theorem hosting_cpl (x u s) (ok : ∀ y, x = .round y → Posted J y) (h : Alike J u s) : Cpl (fun r r' => r.1 = r'.1 ∧ Alike J r.2 r'.2)
    (under (fun x w => lawWith (steering G bad J) (onSession D J J.B.sn x) w) opened x u) (hosting G bad D J x s) := by
  obtain ⟨m, st, z⟩ := u
  obtain ⟨_, st', _, _⟩ := s
  obtain ⟨⟨⟩, same, ⟨⟩⟩ := h
  have round (x z) (ok : Posted J x) {f : Said₇ (argued Γ S) → Option (Said₃ Γ)} (hf : ∀ y, f (.inner y) = some y) :
      Cpl (fun r r' => (fun i => (r.1 i).map (·.1)) = r'.1 ∧ Alike J (fun i => (r.1 i).bind (·.2), r.2) r'.2)
        (lawWith (steering G bad J) ((fun y i => (y i).bind f) <$> acting (.round (named J.B.sn (x.map id (·, m))))) (st, z)) (upper (teller bad D J) J.S G.two (fixedRig G.three) (.round x) (m, st', z, ())) := by
    rw [lawWith_map, acting, lawWith_call, ← round_upper (bad := bad) rfl J.S x m (st', z)]
    refine Coupled.map ((named_round (x.map id (·, m)) (st, z) (st', z) (by cases x <;> exact ok) ⟨same, rfl⟩).imp fun r r' e => ?_)
    simp only [e.1, Option.bind_map, Function.comp_def, hf, Option.bind_fun_some]
    exact ⟨trivial, rfl, e.2⟩
  rcases x with (y | y) | (y | y) | x
  case round =>
    simp only [under, opened, lawWith_map, lawWith_call, PMF.map_comp]
    refine Cpl.map_left ?_
    rcases x with x | x
    · exact round (.inl x) z trivial fun _ => rfl
    cases x
    case ready id =>
      change Cpl _ (lawWith _ (Prog.via _ _ >>= _) _) (PMF.bind _ _)
      rw [lawWith_seq, steering_net, PMF.bind_map]
      exact Cpl.draw _ fun r _ => round (.inr (.ready id)) r.2 trivial fun _ => rfl
    all_goals exact round _ z (ok _ rfl) fun _ => rfl
  iterate 2 simp only [under, opened, onSession, acting, lawWith_map, lawWith_call, steering, direct, PMF.pure_map]; exact Coupled.pure ⟨rfl, rfl, same, rfl⟩
  · simp only [under, opened, lawWith_map, lawWith_call, PMF.map_comp, onSession, steering_net]
    exact cpl_same _ fun _ => ⟨trivial, rfl, same, rfl⟩
  · simp only [under, opened, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨trivial, rfl, same, rfl⟩
theorem only_posted (pub last) : Only (fun x => ∀ y, x = .round y → Posted J y) (J.lead₂ (τ := realTest) (step := step₂ false) pub last).run := by
  have later {α} (p : Prog (Acts Γ) Act.Ans α) (h : Only (Later (Posted J)) p) : Only (fun x => ∀ y, x = .round y → Posted J y) p :=
    via_self p ▸ only_via h fun x hx => ⟨fun _ e => by subst e; exact hx.1, fun _ => trivial⟩
  obtain h | ⟨x, k, e, hx, h⟩ := led_posted (J := J) (τ := realTest) (step := step₂ false) pub last
  exacts [later _ h, e ▸ ⟨fun _ e => by cases e; exact hx, fun y => later _ (h y)⟩]
variable {Qa Qs : ℕ} {pub : Public × Pair} {h : (x : Act (Top₇ S) ⊕ S.Net) → Captured (Top₇ S) → Prog (Move (Top₇ S)) Move.Reply (Two Act.Ans S.Reply x × Captured (Top₇ S))}
  (acts : ∀ a st, h (.inl a) st = carry ((Top₇ S).step · 0) J.S a st) (nets : ∀ y st, ∃ v, h (.inr y) st = (fun r => (r.getD v, st)) <$> call (Q := Move (Top₇ S)) (.ideal none (.inl y)))
include acts nets in
/-- After the installs, the network carries the run under the host. -/
theorem relay_driven {last u w w'} (fits : J.Fits Qa Qs) (tied : Tied (𝒮 := Top₇ S) bad pub (fun x => x.isRight ∧ Sent₇ J x) J.S u w) (mirror : Mirror J w w') :
    Cpl (fun r r' => (r.2.2.log.pub.1, r.1) = (pub.1, r'.1)) (lawWith (under (game (withNames G) (model₇ (argued Γ S) Qa Qs)) h) ((J.lead₃ last pub).via (onSession D J J.B.sn)) u)
      (lawWith (hosting G bad D J) (J.lead₂ pub last).run (fun _ => none, w'.1, w'.2, ())) := by
  have two := cpl_run (hosting_cpl (G := G) (bad := bad) (D := D)) _ (only_posted pub last) (s := (fun _ => none, w)) (t := (fun _ => none, w'.1, w'.2, ())) ⟨rfl, mirror⟩
  have one : Cpl (fun r r' => r.1 = r'.1 ∧ Tied bad pub (Sent₇ J) J.S r.2 r'.2) (lawWith (under (game (withNames G) (model₇ (argued Γ S) Qa Qs)) h) ((J.lead₃ last pub).via (onSession D J J.B.sn)) u)
      (lawWith (steering G bad J) ((J.lead₃ last pub).via (onSession D J J.B.sn)) w) := by
    have act (a u) : under (game (withNames G) (model₇ (argued Γ S) Qa Qs)) h (.inl a) u = under (game (withNames G) (model₇ (argued Γ S) Qa Qs)) (carry ((Top₇ S).step · 0) J.S) a u := by
      rw [under, acts]; rfl
    obtain ⟨k, e, rest⟩ := lead₃_eq (J := J) pub last
    rw [e]
    refine Cpl.bind (act .. ▸ relay_round (withNames G) (model₇ (argued Γ S) Qa Qs) (ok := Sent₇ J) (fun _ => (ite_self _).symm) (x := .inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) trivial
      (sent₇_allowed fits (.inl _) trivial) ⟨tied.state, tied.shared, tied.kept, tied.corrupt, tied.pub, fun _ _ _ _ _ m => let t := tied.trace _ _ _ _ _ m; ⟨t.1, t.2.1, t.2.2.2⟩⟩
      fun _ _ _ ⟨_, _, m⟩ => nomatch (tied.trace _ _ _ _ _ m).2.2.1) fun r r' e => ?_
    rw [← e.1]
    refine cpl_run (ok := Sum.elim (Later (Sent₇ J)) fun _ => True) ?_ _ (only_via (rest _) ?_) e.2
    · rintro (a | y) u w ok t
      · have := relay_run (withNames G) (model₇ (argued Γ S) Qa Qs) (fun _ => (ite_self _).symm) (sent₇_allowed fits) (call a) ⟨ok, fun _ => trivial⟩ t
        rwa [lawWith_call, lawWith_call, ← act] at this
      · obtain ⟨v, e⟩ := nets y u.1
        simp only [under, e, lawWith_map, lawWith_call, game, Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true, fixed_map, PMF.map_comp, steering, t.corrupt, t.shared]
        erw [show fixed (withNames G) ((Top₇ S).ideal bad none (.inl y) u.2.shared) = S.net bad y u.2.shared from PMF.bind_pure _]
        exact cpl_same _ fun _ => ⟨rfl, t.state, rfl, t.kept, t.corrupt, t.pub, t.trace⟩
    have net (p : Prog S.Net S.Reply Unit) : Only (Sum.elim (Later (𝒮 := Top₇ S) (Sent₇ J)) fun _ => True) (p.via fun y => call (R := Two Act.Ans S.Reply) (.inr y)) :=
      only_via (only_all p) fun _ _ => ⟨trivial, fun _ => trivial⟩
    rintro (x | x | (x | ⟨x, os⟩)) h
    · exact ⟨trivial, fun _ => trivial⟩
    · exact net _
    · cases h.2
    cases x
    case ready => exact only_bind (net _) fun _ => ⟨⟨nofun, rfl⟩, fun _ => trivial⟩
    all_goals refine ⟨⟨?_, rfl⟩, fun _ => trivial⟩
    case list => obtain ⟨rfl, rfl⟩ := h.1; rfl
    case answer => rintro _ ⟨⟩; exact h.1
    all_goals nofun
  refine (one.trans (Rel₂ := fun r r' => r.1 = r'.1) ?_).imp fun _ _ ⟨_, e, e'⟩ => by rw [e.2.pub, e.1, e']
  rw [lawWith_via, Job.lead₃, lawWith_map, lawWith_serve', PMF.map_comp]
  exact Cpl.map_left (two.imp fun _ _ e => e.1)
/-- **A result of the run under the host is a result of the game**, for the job under the name zero. -/
theorem play_mem {kept C last} (long : J.B.file.length = 619072) (fits : J.Fits Qa Qs) (hl : last ∈ J.S) {J' : Job Γ} (e : J' = { J with B := { J.B with name := 0 } })
    {a d K z σ s} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (hz : z ∈ S.start.support) : let k : Public := (a, image a.2 d.secret)
    (σ, s) ∈ (lawWith (hosting G (· ∈ C) D J') (J'.lead₂ (k, d.estimate ∅) last).run (fun _ => none, seats k d K, z, ())).support →
    (k, σ) ∈ (fixed (withNames G) ((fun r => (r.2.log.pub.1, r.1)) <$> (model₇ (argued Γ S) Qa Qs).play C (driving D J kept last))).support := by
  intro k m
  have fits' : J'.Fits Qa Qs := e ▸ fits
  rw [fixed_map, Model.play, fixed_bind, PMF.map_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨((k, d.estimate ∅), fun i => (seats k d K i, a, fun _ => none), z), ?_, ?_⟩
  · rw [show fixed (withNames G) (Top₇ S).setup = (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (Common.unif _).bind fun K => S.start.bind fun z =>
      .pure (((a, image a.2 d.secret), d.estimate ∅), fun i => (seats (a, image a.2 d.secret) d K i, a, fun _ => none), z) from rfl]
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨a, PMF.mem_support_uniformOfFintype _, d, hd, K, PMF.mem_support_uniformOfFintype _, z, hz, rfl⟩
  simp only [driving, fixed_serve]
  change _ ∈ (PMF.map _ (lawWith (game (withNames G) _) _ _)).support
  rw [lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp, acting, lawWith_call_seq]
  refine (PMF.mem_support_map_iff ..).2 (cpl_back (Rel := fun r r' => _ = (k, r'.1)) (Cpl.draw_left _ fun r hr => ?_) m)
  have round := install_round (G := G) (bad := (· ∈ C)) (J := J') (kept := kept) (w := (fun i => (seats k d K i, a, fun _ => none), z)) (w' := (seats k d K, z)) (by rw [e]) (by rw [e]; exact long)
    fits'.2.2.2.2 ⟨fun _ => rfl, rfl⟩
  subst e
  obtain ⟨r', ⟨said, tied⟩, mirror, each⟩ := ((relay_round (withNames G) (model₇ (argued Γ S) Qa Qs) (bad := (· ∈ C)) (pub := (k, d.estimate ∅)) (S := J.S)
    (ok := fun x => x.isRight ∧ Sent₇ { J with B := { J.B with name := 0 } } x) (code' := ((Top₇ S).step · 0)) (fun _ => (ite_self _).symm)
    (x := .inr (.install J.B.row J.B.file (some kept))) ⟨rfl, trivial⟩ (fun _ _ _ => trivial) ⟨fun i => by dsimp only; split_ifs <;> rfl, rfl, fun i => by simp,
      funext fun i => by simp [Log.Corrupt], rfl, fun i run x o n m => by simp at m⟩ nofun).right round).support hr
  rw [said, each last hl]
  dsimp only
  refine (relay_driven ?_ ?_ fits' tied mirror).imp fun _ _ e => e
  exacts [fun _ _ => rfl, fun _ _ => ⟨_, rfl⟩]

end Glaze.Game.Joined.Run
