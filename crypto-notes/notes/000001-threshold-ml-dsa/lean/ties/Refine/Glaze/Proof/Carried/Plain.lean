import Refine.Glaze.Proof.Carried.Frame
/-! # Requests with no draw but the seed -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}

/-- The step of the text on a request that starts no pool and reads no tail. -/
def textStep (K : Calls Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ))
    (x : Request) (seed : B32) (σ : Signer) : Step Signer Bytes :=
  σ.step (programsFor (K.X g 0) (dealt i) i S fun _ => 0) (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) (x.call (str seed))
/-- The step of the game on an input, from the state s. -/
def gameStep (g : Y.Tables) (i : Party Y.ρ) (run : ℕ) (y : Y.S.In) (seed : B32) (s : Y.S.State) (z : Ideal Y.G) :=
  ev₂ g i (supplied g i seed (.inr y.1)) y.2 (Streams.step₂ (supplied g i seed (.inr y.1)) i run (.inr y.1) s.1.1 s.2) (s.1.2, none) z
def placed (s : Hosted Y) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (σ : Signer) : Hosted Y :=
  { s with signers := update s.signers i (update (s.signers i) S σ) }
def Request.Plain (x : Request) : Prop := x matches .echo _ | .toss _ | .link _ | .check _ | .settle _ | .ready _ | .score _ | .prove _

/-- The notes after a reply. -/
def noted (t : Notes Y) (i : Party Y.ρ) (id : B32) (x : Request) (y : Option Bytes) : Notes Y :=
  if (x matches .ready _) ∧ y.isSome then { t with ready := insert (i, id) t.ready } else t

theorem carried_kind {φ t i S id B} {x : Request} (hx : x.Plain) {y : Y.S.In} (e : carried φ t i S id B x = some y) :
    ¬ ((Sum.inr y : Command (types Y.G) ⊕ Y.S.In) matches .inr (.pool1 .., _) | .inr (.answer .., _)) ∧ ¬ Empty₃ (Γ := Y.G) (.inr y) := by
  have (P : In₂ Y.G → Prop) (c : Call) (hc : ¬ (c matches .start .. | .answer _)) (h : (anyOf fun y => Carries i id S y c ∧ P y).map (·, fun _ => none) = some y) :
      ¬ (y.1 matches .pool1 .. | .answer ..) := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold anyOf at hz
    split at hz
    · cases hz
      rename_i w
      have := w.choose_spec.1
      generalize w.choose = v at this
      cases v <;> cases c <;> first | exact this.elim | exact (hc rfl).elim | exact Bool.false_ne_true
    · cases hz
  have k : ¬ (y.1 matches .pool1 .. | .answer ..) := by
    cases x <;> first | (refine this _ _ ?_ e; exact Bool.false_ne_true) | cases hx
  obtain ⟨y, o⟩ := y
  cases y <;> first | exact (k rfl).elim | exact ⟨Bool.false_ne_true, Bool.false_ne_true⟩

theorem coupled_plain (K : Calls Y) {i S} (hi : HasSigner i S) {x : Request} (hx : x.Plain)
    (H : ∀ s t c, Sim g pub dealt s t c → ∀ id B, t.pool i S = some (id, B) → ∀ seed,
      (carried K.φ t i S id B x = none → ∃ e, textStep K g dealt i S x seed (s.signers i S) = some (.error e, s.signers i S)) ∧
      ∀ y, carried K.φ t i S id B x = some y → ∃ said o st u kept r σ',
        gameStep g i 0 y seed (c.state i) c.shared = .pure ((((said, st), u), kept, o), c.shared) ∧
        textStep K g dealt i S x seed (s.signers i S) = some (r, σ') ∧ r.toOption = spoken K.φ (said, o) ∧
        Sim g pub dealt (placed s i S σ') (noted t i id x r.toOption)
          (stepped c i 0 (.inr y) (said, o) ((st, kept), u) c.shared)) :
    Coupled K g pub dealt (.inr (.send i S x)) := fun s t c h => by
  have hh : host K g dealt (.inr (.send i S x)) s = (Common.unif B32).bind fun seed =>
      .pure (match textStep K g dealt i S x seed (s.signers i S) with
        | some (y, σ') => (y.toOption, placed s i S σ') | none => (none, { s with broke := true })) := by
    rw [host, if_neg (not_not.2 hi)]
    refine congrArg _ (funext fun seed => ?_)
    cases x <;> first | cases hx | skip
    all_goals
      refine (PMF.pure_map _ _).trans (congrArg _ ?_)
      unfold textStep
      beta_reduce
      generalize Signer.step _ _ _ _ _ = v
      rcases v with _ | ⟨_, _⟩ <;> rfl
  have refuse (e : ∀ seed, ∃ e, textStep K g dealt i S x seed (s.signers i S) = some (.error e, s.signers i S))
      (f : below g (front K.φ pub.1 (.inr (.send i S x)) t) c = .pure ((none, t), c)) :
      ∃ p : PMF (Replies Y (.inr (.send i S x)) × Hosted Y × Notes Y × Config Y.S), host K g dealt (.inr (.send i S x)) s = p.map (fun a => (a.1, a.2.1)) ∧
      below g (front K.φ pub.1 (.inr (.send i S x)) t) c = p.map (fun a => ((a.1, a.2.2.1), a.2.2.2)) ∧
      ∀ a ∈ p.support, Sim g pub dealt a.2.1 a.2.2.1 a.2.2.2 := by
    refine ⟨.pure (none, placed s i S (s.signers i S), t, c), ?_, by rw [f, PMF.pure_map], fun a ha => ?_⟩
    · rw [hh, PMF.pure_map]
      refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
      obtain ⟨_, e⟩ := e seed
      rw [e]; rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 ha]
      exact h.same i S []
  rcases ep : t.pool i S with _ | ⟨id, B⟩
  · have n := (h.signers i S hi).2
    rw [Pooled, ep] at n
    refine refuse (fun seed => ?_) ?_
    · unfold textStep
      cases x <;> first | cases hx | skip
      all_goals simp only [Request.call, Signer.step, Signer.onPool, Signer.ready, n]; exact ⟨_, rfl⟩
    · unfold front
      simp only [if_neg (not_not.2 hi), ep]
      cases x <;> first | cases hx | skip
      all_goals rfl
  have ff : below g (front K.φ pub.1 (.inr (.send i S x)) t) c = (carried K.φ t i S id B x).elim (.pure ((none, t), c)) fun y =>
      (below g (stepAt i 0 (.inr y)) c).map fun r => ((r.1.bind (spoken K.φ),
        noted t i id x (r.1.bind (spoken K.φ))), r.2) := by
    unfold front
    simp only [if_neg (not_not.2 hi), ep]
    cases x <;> first | cases hx | skip
    all_goals
      dsimp only
      cases carried K.φ t i S id B _
      · rfl
      · exact below_bind ..
  rcases ec : carried K.φ t i S id B x with _ | y
  · exact refuse (fun seed => (H s t c h id B ep seed).1 ec) (by rw [ff, ec]; rfl)
  choose said o st u kept r σ' e1 e2 e3 e4 using fun seed => (H s t c h id B ep seed).2 y ec
  refine ⟨(Common.unif B32).map fun seed => ((r seed).toOption, placed s i S (σ' seed),
    noted t i id x (r seed).toOption,
    stepped c i 0 (.inr y) (said seed, o seed) ((st seed, kept seed), u seed) c.shared), ?_, ?_, fun a ha => ?_⟩
  · rw [hh, PMF.map_comp]
    exact congrArg _ (funext fun seed => by rw [e2]; rfl)
  · have k := carried_kind hx ec
    rw [ff, ec, Option.elim_some, below_step g c h.corrupt i hi.1 0 _ (allows_other _ _ _ _ k.1) nofun k.2, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun seed => ?_)
    have := e1 seed
    unfold gameStep at this
    simp only [Sum.map_inr, Sum.elim_inr, this, PMF.pure_map, Option.bind_some, ← e3]
    rfl
  · obtain ⟨seed, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact e4 seed

/-- The relation after a step on the noted pool that neither approves nor answers. -/
theorem Sim.onPool {s : Hosted Y} {t t' : Notes Y} {c : Config Y.S} (h : Sim g pub dealt s t c) {i S id B σ'} (hi : HasSigner i S)
    (ep : t.pool i S = some (id, B)) {run} {x : Y.S.In} {y st} (h1 : ¬ (x.1 matches .pool1 ..))
    (h2 : ¬ (x.1 matches .answer ..) ∨ ¬ (y.1 matches .inner (.response _))) (beside : Beside id (c.state i) st) (notes : Renoted i S id t t')
    (last : σ'.last = (s.signers i S).last) (coins : σ'.coins = none) (here : Pooled g i S t' st σ') :
    Sim g pub dealt (placed s i S σ') t' (stepped c i run (.inr x) y st c.shared) := by
  obtain ⟨a, b, d, e, f⟩ := h.logged i run x y st c.shared
  exact h.frame hi (h.noted hi ep).1 rfl h.sound a b h.ideal (d h1) (e h2)
    (fun j r z w => (h.started j r z (f j r z w)).imp_left fun l => l.trans_le notes.run) (fun j hj => stepped_other c hj ..)
    (by rwa [stepped_self]) notes h.sizes (fun _ _ w => w) (h.noted hi ep).2 (.inl last) coins (by rwa [stepped_self])

end Refine.Glaze.Play
