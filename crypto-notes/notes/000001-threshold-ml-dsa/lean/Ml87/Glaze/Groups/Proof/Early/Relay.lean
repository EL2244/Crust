import Ml87.Glaze.Joined.Proof.Tools
import Ml87.Glaze.Common.Hops.Proof.Basic
import Ml87.Glaze.Groups.Proof.Early.Tools
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Relay` for keys on small groups.
/-! # A relay that keeps a tie between two sessions keeps the advantage, and the counts of the reductions -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open scoped ENNReal
variable {Γ : Setting} {τ : Testing} {S : Session Γ} {C : Finset (Party Γ.ρ)} (T : Relay S)

/-- The tie `K` holds at the start, and each call keeps it. -/
structure Keeps (C : Finset (Party Γ.ρ)) (K : T.State × (late Γ).State → PMF S.State → Prop) : Prop where
  flag : S.late = true
  start : Mix K (S.start.map ((), ·)) (T.start.map fun θ => ((), θ, fun _ => none))
  net : ∀ x y μ, K y μ → Mix K (μ.bind (S.net (· ∈ C) x)) ((lawWith ((Joined.late Γ).net (· ∈ C)) (T.net x y.1) y.2).map fun r => (r.1.1, r.1.2, r.2))
  bad : ∀ i ∈ C, ∀ x y μ, K y μ → Mix K (μ.bind (S.own (· ∈ C) i x)) (.pure ((T.own i x y.1).1, (T.own i x y.1).2, y.2))
  good : ∀ i ∉ C, ∀ x y μ, K y μ → Mix K (μ.bind (S.own (· ∈ C) i x)) (((Joined.late Γ).own (· ∈ C) i x y.2).map fun r => (r.1, y.1, r.2))
variable {T} {K : T.State × (late Γ).State → PMF S.State → Prop} {σ : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ))

/-- The tie inside a step. -/
def Inside (K : T.State × (late Γ).State → PMF S.State → Prop) (y : T.State × Ideal (late Γ) × σ) (μ : PMF (Ideal S × σ)) : Prop :=
  ∃ ν, K (y.1, y.2.1.1) ν ∧ μ = ν.map fun z => ((z, y.2.1.2), y.2.2)
theorem Keeps.below (h : Keeps T C K) {i} (hi : i ∉ C) (x y μ) (k : Inside K y μ) :
    Mix (Inside K) (μ.bind (below (C := C) E τ S i x)) ((below (C := C) E τ (Joined.late Γ) i x y.2).map fun r => (r.1, y.1, r.2)) := by
  obtain ⟨ν, k, rfl⟩ := k
  rw [PMF.bind_map]
  rcases x with x | x | x
  · exact .of_eq (PMF.bind_comm ν (E x y.2.2) fun z r => PMF.pure (r.1, (z, y.2.1.2), r.2)) (PMF.map_comp ..) (.draw _ fun r _ =>
      .of_eq (PMF.map_comp (fun z => ((z, y.2.1.2), r.2)) ν (Prod.mk r.1)).symm rfl (.pure ⟨ν, k, rfl⟩))
  · refine .of_eq ?_ ?_ ((h.good i hi x _ ν k).map id (fun _ z => ((z, y.2.1.2), y.2.2)) (fun _ z => (z.1, (z.2, y.2.1.2), y.2.2)) fun _ _ μ _ k => ⟨μ, k, rfl⟩)
    · rw [PMF.map_bind]; rfl
    · simp only [Delay.below, PMF.map_comp]; rfl
  · exact .of_eq (PMF.bind_comm ν (board τ (· ∈ C) (some i) x y.2.1.2) fun z r => PMF.pure (r.1, (z, r.2), y.2.2)) (PMF.map_comp ..) (.draw _ fun r _ =>
      .of_eq (PMF.map_comp (fun z => ((z, r.2), y.2.2)) ν (Prod.mk r.1)).symm rfl (.pure ⟨ν, k, rfl⟩))

/-- The tie between the two games. -/
def Outside (C : Finset (Party Γ.ρ)) (K : T.State × (late Γ).State → PMF S.State → Prop) (y : T.State × Config (scheme₂ Γ τ (late Γ)) × σ) (μ : PMF (Config (scheme₂ Γ τ S) × σ)) : Prop :=
  ∃ ν w, K (y.1, y.2.1.shared.1) ν ∧ Logs C w y.2.1.log ∧ μ = ν.map fun z => (⟨w, y.2.1.state, z, y.2.1.shared.2⟩, y.2.2)
abbrev onward (y : Move (scheme₂ Γ τ (late Γ))) : Prog (Move (scheme₂ Γ τ (late Γ))) Move.Reply y.Reply := call y
abbrev netting (T : Relay S) (y : S.Net) (s : T.State) : Prog (Move (scheme₂ Γ τ (late Γ))) Move.Reply (S.Reply y × T.State) :=
  (T.net y s).via fun z => (·.getD z.refuse) <$> onward (.ideal none (.inl z))
theorem law_netting {Qa Qs} {g : Config (scheme₂ Γ τ (late Γ))} (bad : g.log.Corrupt = (· ∈ C)) {α : Type} (p : Prog (Late.Net Γ) Late.Net.Reply α) (u : σ) :
    lawWith (under E (model₂ Γ τ (late Γ) Qa Qs).answer) (p.via fun z => (·.getD z.refuse) <$> onward (.ideal none (.inl z))) (g, u) =
      (lawWith ((late Γ).net (· ∈ C)) p g.shared.1).map fun r => (r.1, ⟨g.log, g.state, r.2, g.shared.2⟩, u) := by
  rw [lawWith_via]
  refine (lawWith_abs (h := (late Γ).net (· ∈ C)) (fun z => ((⟨g.log, g.state, z, g.shared.2⟩ : Config (scheme₂ Γ τ (late Γ))), u)) (fun x z => ?_) p g.shared.1).symm
  rw [lawWith_map, lawWith_call, host_ideal E (g := ⟨g.log, g.state, z, g.shared.2⟩) bad, if_pos nofun]
  simp only [ideal₂, PMF.map_comp]; rfl
theorem Keeps.move (h : Keeps T C K) {Qa Qs} (x y μ) (k : Outside C K y μ) : Mix (Outside C K) (μ.bind (under E (model₂ Γ τ S Qa Qs).answer x))
    (under (under E (model₂ Γ τ (Joined.late Γ) Qa Qs).answer) (relaying C onward (netting T) T.own) x y) := by
  obtain ⟨θ, g, u⟩ := y
  obtain ⟨ν, w, k, logs, rfl⟩ := k
  dsimp only at k logs
  have still {α : Type} (a : α) : Mix (Outside C K) (ν.bind fun z => PMF.pure (a, (⟨w, g.state, z, g.shared.2⟩ : Config (scheme₂ Γ τ S)), u)) (.pure (a, θ, g, u)) :=
    .of_eq (PMF.map_comp (fun z => ((⟨w, g.state, z, g.shared.2⟩ : Config (scheme₂ Γ τ S)), u)) ν (Prod.mk a)).symm rfl (.pure ⟨ν, w, k, logs, rfl⟩)
  rw [PMF.bind_map, under]
  rcases x with x | ⟨i, run, x⟩ | i | ⟨c, x | x | x⟩
  · simp only [relaying, lawWith_map, lawWith_call, host_oracle, PMF.map_comp, comp_def]
    exact .of_eq (PMF.bind_comm ν (E x u) fun z r => PMF.pure (r.1, (⟨w, g.state, z, g.shared.2⟩ : Config (scheme₂ Γ τ S)), r.2)) rfl (.draw _ fun r _ =>
      .of_eq (PMF.map_comp (fun z => ((⟨w, g.state, z, g.shared.2⟩ : Config (scheme₂ Γ τ S)), r.2)) ν (Prod.mk r.1)).symm rfl (.pure ⟨ν, w, k, logs, rfl⟩))
  · simp only [relaying, lawWith_map, lawWith_call, PMF.map_comp, comp_def, host_step E logs.bad', host_step E (g := ⟨w, g.state, _, g.shared.2⟩) logs.bad, logs.runs]
    split
    · next ok =>
      have := Mix.run (P := fun _ => True) (h₁ := Delay.below (C := C) E τ S i) (h₂ := fun x y => (Delay.below (C := C) E τ (Joined.late Γ) i x y.2).map fun r => (r.1, y.1, r.2))
        (fun x y μ _ => h.below E ok.1 x y μ) (only_all (fun _ => trivial) (step₂ true i run x (g.state i))) (y := (θ, g.shared, u)) ⟨ν, k, rfl⟩
      rw [← lawWith_abs (h := Delay.below (C := C) E τ (Joined.late Γ) i) (Prod.mk θ) (fun _ _ => rfl)] at this
      refine .of_eq ?_ ?_ (this.map (fun r => some (r.1, [])) (fun r z => (⟨w.add (.step i run x r.1 []), update g.state i r.2, z.1⟩, z.2))
        (fun r z => (z.1, ⟨g.log.add (.step i run x r.1 []), update g.state i r.2, z.2.1⟩, z.2.2)) fun r y μ _ ⟨ν, k, e⟩ =>
          ⟨ν, w.add (.step i run x r.1 []), k, logs.add _ _ _ (.inl rfl), by rw [e, PMF.map_comp]; rfl⟩)
      · rw [PMF.bind_map, PMF.map_bind, h.flag]; rfl
      · simp only [PMF.map_comp]; rfl
    · rw [PMF.pure_map]; exact still _
  · simp only [relaying, lawWith_pure, PMF.pure_map, comp_def, host_corrupt]; exact still _
  · simp only [relaying, comp_def, host_ideal E (g := ⟨w, g.state, _, g.shared.2⟩) logs.bad]
    split
    · rw [lawWith_map, law_netting E logs.bad']
      refine .of_eq ?_ ?_ ((h.net x _ ν k).map some (fun _ z => ((⟨w, g.state, z, g.shared.2⟩ : Config (scheme₂ Γ τ S)), u))
        (fun _ z => (z.1, ⟨g.log, g.state, z.2, g.shared.2⟩, u)) fun _ _ μ _ k => ⟨μ, w, k, logs, rfl⟩)
      · simp only [ideal₂, PMF.map_comp, PMF.map_bind]; rfl
      · simp only [PMF.map_comp]; rfl
    · rw [lawWith_pure, PMF.pure_map]; exact still _
  · simp only [relaying, comp_def, host_ideal E (g := ⟨w, g.state, _, g.shared.2⟩) logs.bad, lawWith_pure, PMF.pure_map]
    split
    · next ok =>
      cases c with
      | none => simp only [ideal₂, Option.elim_none, pure, PMF.pure_map]; exact still _
      | some i =>
        refine .of_eq ?_ ?_ ((h.bad i (ok i rfl) x _ ν k).map some (fun _ z => ((⟨w, g.state, z, g.shared.2⟩ : Config (scheme₂ Γ τ S)), u))
          (fun _ z => (z.1, ⟨g.log, g.state, z.2, g.shared.2⟩, u)) fun _ _ μ _ k => ⟨μ, w, k, logs, rfl⟩)
        · simp only [ideal₂, Option.elim_some, PMF.map_comp, PMF.map_bind]; rfl
        · rw [PMF.pure_map]; rfl
    · exact still _
  · simp only [relaying, lawWith_map, lawWith_call, comp_def, host_ideal E (g := ⟨w, g.state, _, g.shared.2⟩) logs.bad, host_ideal E logs.bad']
    split
    · simp only [ideal₂, PMF.map_comp, comp_def]
      exact .of_eq (PMF.bind_comm ν (board τ (· ∈ C) c x g.shared.2) fun z r => PMF.pure (some r.1, (⟨w, g.state, z, r.2⟩ : Config (scheme₂ Γ τ S)), u)) rfl (.draw _ fun r _ =>
        .of_eq (PMF.map_comp (fun z => ((⟨w, g.state, z, r.2⟩ : Config (scheme₂ Γ τ S)), u)) ν (Prod.mk (some r.1))).symm rfl (.pure ⟨ν, w, k, logs, rfl⟩))
    · simp only [PMF.pure_map]; exact still _
/-- **A relay that keeps a tie keeps the advantage.** -/
theorem relay_keeps (h : Keeps T C K) (n : Numbers) (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) : advantage₂ n C A = advantage₂ n C (T.run C A) := by
  refine advantage_eq fun σ E u => ?_
  rw [law_game, law_game]
  refine congrArg _ (funext fun d => ?_)
  simp only [pure, mean_pure, Relay.run, mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_serve]
  have := fun F F' e => (mean_map S.start _ F).symm.trans ((h.start F F' e).trans (mean_map T.start _ F'))
  let p := A (d.1.1, fun i => if i ∈ C then some (d.1.2 i, fun _ => none) else none)
  let last {S : Session Γ} (r : Forgery (types Γ) × Config (scheme₂ Γ τ S) × σ) := mean (lawWith E ((model₂ Γ τ S n.Qa n.Qs).unapproved 0 r.1 r.2.1) r.2.2) fun r => ind r.1
  refine this (fun z => mean (lawWith (under E (model₂ Γ τ S n.Qa n.Qs).answer) p (⟨⟨d.1.1, C.toList.map .corrupt⟩, fun i => (d.1.2 i, fun _ => none), z.2, {}⟩, d.2)) last)
    (fun y => mean (lawWith (under (under E (model₂ Γ τ (Joined.late Γ) n.Qa n.Qs).answer) (relaying C onward (netting T) T.own)) p
      (y.2.1, ⟨⟨d.1.1, C.toList.map .corrupt⟩, fun i => (d.1.2 i, fun _ => none), y.2.2, {}⟩, d.2)) fun r => last (r.1, r.2.2)) fun _ y ν _ k => ?_
  have run := Mix.run (P := fun _ => True) (fun x y μ _ => h.move E (Qa := n.Qa) (Qs := n.Qs) x y μ) (only_all (fun _ => trivial) p)
    (y := (y.1, (⟨⟨d.1.1, C.toList.map .corrupt⟩, fun i => (d.1.2 i, fun _ => none), y.2, {}⟩ : Config (scheme₂ Γ τ (Joined.late Γ))), d.2))
    (show Outside C K _ _ from ⟨ν, _, k, Logs.start _, rfl⟩)
  refine Eq.trans ?_ (run last _ fun a y μ _ ⟨ν, w, _, logs, e⟩ => ?_)
  · rw [mean_bind, mean_map]
  · rw [e, mean_map]
    exact (mean_congr _ fun z _ => by simp only [last]; rw [Logs.goal (g := ⟨w, _, _⟩) (g' := y.2.1) logs]).trans (mean_const ..)

/-! ## Counts -/
theorem calls_serve {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {k m : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c' (h x s) (k * (c x).toNat)) {p : Prog Q R β} (hp : Law.Calls c p m) (s : σ) : Law.Calls c' (p.serve h s) (k * m) := by
  induction p generalizing m s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact Hop.calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1])
theorem calls_map {Q α β : Type} {R : Q → Type} {c : Q → Bool} {m : ℕ} {p : Prog Q R α} (f : α → β) (h : Law.Calls c p m) : Law.Calls c (f <$> p) m :=
  Hop.calls_add (m := 0) h fun _ => trivial
theorem run_counted {n : Numbers} {k : ℕ} (hk : 1 ≤ k) (net : ∀ x s, Law.Calls (fun _ => true) (T.net x s) k) {α : Type} {A : Adversary (scheme₂ Γ τ S) α} (h : Counted₂ n A) :
    Counted₂ { n with qM := k * n.qM } (T.run C A) := fun x => by
  have one (c : Move (scheme₂ Γ τ (late Γ)) → Bool) (j : ℕ) (hc : ∀ z, (c (.ideal none (.inl z))).toNat ≤ j) (y s) : Law.Calls c (netting T y s) (j * k) :=
    Hop.calls_via (net y s) fun z => calls_map _ (Hop.calls_call _ ((hc z).trans (mul_one j).ge))
  refine ⟨fun θ _ => calls_map _ (one_mul n.q ▸ calls_serve (fun y s => ?_) (h x).1 θ), fun θ _ => calls_map _ (calls_serve (fun y s => ?_) (h x).2 θ)⟩
  · rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y | y⟩
    · exact calls_map _ (Hop.calls_call _ le_rfl)
    · exact calls_map _ (Hop.calls_call _ le_rfl)
    · trivial
    · exact Hop.calls_ite (calls_map _ (Law.calls_mono (one Move.isOracle 0 (fun _ => le_rfl) y s) ((zero_mul k).le.trans (Nat.zero_le _)))) trivial
    · trivial
    · exact calls_map _ (Hop.calls_call _ le_rfl)
  · rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y | y⟩
    · exact calls_map _ (Hop.calls_call _ (Nat.zero_le _))
    · exact calls_map _ (Hop.calls_call _ (hk.trans (mul_one k).ge))
    · trivial
    · exact Hop.calls_ite (calls_map _ (mul_comm k 1 ▸ one (!·.isOracle) 1 (fun _ => le_rfl) y s)) trivial
    · trivial
    · exact calls_map _ (Hop.calls_call _ (hk.trans (mul_one k).ge))
theorem defer_counted {n : Numbers} {α : Type} {A : Adversary (scheme₂ Γ τ S) α} (h : Counted₂ n A) : Counted₂ { n with qM := 2 * n.qM } (defer A) := fun x => by
  refine ⟨one_mul n.q ▸ Hop.calls_via (h x).1 fun y => ?_, Hop.calls_via (h x).2 fun y => ?_⟩
  · rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y⟩
    · exact Hop.calls_call _ le_rfl
    · refine Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ le_rfl) fun r => ?_
      cases y.getRight?.bind In₂.waits
      · trivial
      · exact Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ le_rfl) fun _ => trivial
    · trivial
    · exact Hop.calls_call _ le_rfl
    · exact Hop.calls_call _ le_rfl
  · rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y⟩
    · exact Hop.calls_call _ (Nat.zero_le _)
    · refine Hop.calls_add (n := 1) (m := 1) (Hop.calls_call _ le_rfl) fun r => ?_
      cases y.getRight?.bind In₂.waits
      · trivial
      · exact Hop.calls_add (n := 1) (m := 0) (Hop.calls_call _ le_rfl) fun _ => trivial
    · trivial
    · exact Hop.calls_call _ one_le_two
    · exact Hop.calls_call _ one_le_two

end Glaze.Game.Joined.Delay
