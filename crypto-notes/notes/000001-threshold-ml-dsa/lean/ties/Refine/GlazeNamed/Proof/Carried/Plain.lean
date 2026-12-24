import Refine.GlazeNamed.Proof.Carried.Frame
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Named (Sn Shelf rowOf)
variable {Y : Setup} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}

/-- The step of the text under the order B, on a request that starts no pool and reads no tail. -/
def textStep (K : Funs Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ))
    (B : Order Y.G) (x : Request) (seed : B32) (σ : Signer) : Step Signer Bytes :=
  σ.step (programsFor (K.X g B) (dealt i) i S B fun _ => 0) (Y.numbers (K.X g B) (dealt i).1 B) (keyFor (K.X g B) (dealt i) i S B) (x.call (str seed))
/-- The step of the game below the shelf on an input, from the state s. -/
def gameStep (g : Y.Tables) (i : Party Y.ρ) (run : ℕ) (y : Y.Input) (seed : B32) (s : Y.S.State) (z : Ideal Y.G) :=
  innerStep g i run (.inr y) seed s.1 z
def placed (s : Hosted Y) (i : Party Y.ρ) (a : Seat Y) (σ : Signer) : Hosted Y :=
  { s with signers := update s.signers i (update (s.signers i) a σ) }
def Request.Plain (x : Request) : Prop := x matches .echo _ | .toss _ | .link _ | .check _ | .settle _ | .ready _ | .score _ | .prove _

/-- The notes after a reply. -/
def noted (t : Notes Y) (i : Party Y.ρ) (id : B32) (x : Request) (y : Option Bytes) : Notes Y :=
  if (x matches .ready _) ∧ y.isSome then { t with ready := insert (i, id) t.ready } else t

theorem carried_kind {φ t i S id B} {x : Request} (hx : x.Plain) {y : Y.Input} (e : carried φ t i S id B x = some y) :
    ¬ (y.1 matches .answer ..) ∧ ¬ Empty₃ (Γ := Y.G) (.inr y) ∧ ∀ sh : Shelf, sh.inward (.other y) = some y := by
  have (P : In₂ Y.G → Prop) (c : Call) (hc : ¬ (c matches .start .. | .answer _)) (h : (anyOf fun y => Carries id S B y c ∧ P y).map (·, fun _ => none) = some y) :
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
  cases y <;> first | exact (k rfl).elim | exact ⟨Bool.false_ne_true, Bool.false_ne_true, fun _ => rfl⟩

theorem coupled_plain (K : Calls Y) {i a} (hi : HasSigner i a) {x : Request} (hx : x.Plain)
    (H : ∀ s t c, Sim K g pub dealt s t c → ∀ id B, t.pool i a = some (id, B) → ∀ seed, let B₀ : Order Y.G := { B with blocks := 0 }
      (carried K.φ t i a.1 id B x = none → ∃ e, textStep K g dealt i a.1 B₀ x seed (s.signers i a) = some (.error e, s.signers i a)) ∧
      ∀ y, carried K.φ t i a.1 id B x = some y → ∃ said o st u kept out sh r σ',
        gameStep g i 0 y seed (c.state i) c.shared = .pure ((((said, st), u), kept, o), c.shared) ∧
        fixed (publicly g) ((c.state i).2.outward (.other y) (said, o)) = .pure (out, sh) ∧
        textStep K g dealt i a.1 B₀ x seed (s.signers i a) = some (r, σ') ∧ r.toOption = spoken K.φ B out ∧
        Sim K g pub dealt (placed s i a σ') (noted t i id x r.toOption)
          (stepped c i 0 (.inr (.other y)) (.inner out) (((st, kept), u), sh) c.shared)) :
    Coupled K g pub dealt (.inr (.send i a x)) := fun s t c h => by
  have hh : host K g dealt (.inr (.send i a x)) s = (Common.unif B32).bind fun seed =>
      .pure (match textStep K g dealt i a.1 (a.order 0 (s.file i a)) x seed (s.signers i a) with
        | some (y, σ') => (y.toOption, placed s i a σ') | none => (none, { s with broke := true })) := by
    rw [host, if_neg (not_not.2 hi)]
    refine congrArg _ (funext fun seed => ?_)
    cases x <;> first | cases hx | skip
    all_goals
      refine (PMF.pure_map _ _).trans (congrArg _ ?_)
      unfold textStep
      beta_reduce
      generalize Signer.step _ _ _ _ _ = v
      rcases v with _ | ⟨_, _⟩ <;> rfl
  have refuse (e : ∀ seed, ∃ e, textStep K g dealt i a.1 (a.order 0 (s.file i a)) x seed (s.signers i a) = some (.error e, s.signers i a))
      (f : below g (front K.φ pub.1 (.inr (.send i a x)) t) c = .pure ((none, t), c)) :
      ∃ p : PMF (Replies Y (.inr (.send i a x)) × Hosted Y × Notes Y × Config Y.S), host K g dealt (.inr (.send i a x)) s = p.map (fun a => (a.1, a.2.1)) ∧
      below g (front K.φ pub.1 (.inr (.send i a x)) t) c = p.map (fun a => ((a.1, a.2.2.1), a.2.2.2)) ∧
      ∀ a ∈ p.support, Sim K g pub dealt a.2.1 a.2.2.1 a.2.2.2 := by
    refine ⟨.pure (none, placed s i a (s.signers i a), t, c), ?_, by rw [f, PMF.pure_map], fun a ha => ?_⟩
    · rw [hh, PMF.pure_map]
      refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
      obtain ⟨_, e⟩ := e seed
      rw [e]; rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 ha]
      exact h.same i _ []
  rcases ep : t.pool i a with _ | ⟨id, B⟩
  · have n := (h.signers i a hi).2
    rw [Pooled, ep] at n
    refine refuse (fun seed => ?_) ?_
    · unfold textStep
      cases x <;> first | cases hx | skip
      all_goals simp only [Request.call, Signer.step, Signer.onPool, Signer.ready, n]; exact ⟨_, rfl⟩
    · unfold front
      simp only [if_neg (not_not.2 hi), ep]
      cases x <;> first | cases hx | skip
      all_goals rfl
  have ff : below g (front K.φ pub.1 (.inr (.send i a x)) t) c = (carried K.φ t i a.1 id B x).elim (.pure ((none, t), c)) fun y =>
      (below g (stepAt i 0 (.inr (.other y))) c).map fun r => ((said K.φ B r.1, noted t i id x (said K.φ B r.1)), r.2) := by
    unfold front
    simp only [if_neg (not_not.2 hi), ep]
    cases x <;> first | cases hx | skip
    all_goals
      dsimp only
      cases carried K.φ t i a.1 id B _
      · rfl
      · exact below_bind ..
  have eo := (h.order hi ep).1
  rw [eo] at hh refuse
  rcases ec : carried K.φ t i a.1 id B x with _ | y
  · exact refuse (fun seed => (H s t c h id B ep seed).1 ec) (by rw [ff, ec]; rfl)
  choose sd o st u kept out sh r σ' e1 e0 e2 e3 e4 using fun seed => (H s t c h id B ep seed).2 y ec
  refine ⟨(Common.unif B32).map fun seed => ((r seed).toOption, placed s i a (σ' seed),
    noted t i id x (r seed).toOption,
    stepped c i 0 (.inr (.other y)) (.inner (out seed)) (((st seed, kept seed), u seed), sh seed) c.shared), ?_, ?_, fun a ha => ?_⟩
  · rw [hh, PMF.map_comp]
    exact congrArg _ (funext fun seed => by rw [e2]; rfl)
  · have k := carried_kind hx ec
    rw [ff, ec, Option.elim_some, below_step g c h.corrupt i hi.1 0 (allows_other _ _ _ _ k.1) (k.2.2 _) k.2.1, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun seed => ?_)
    have := e1 seed
    unfold gameStep at this
    simp only [this, PMF.pure_bind, e0, PMF.pure_map, said, Option.bind_some, ← e3]
    rfl
  · obtain ⟨seed, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact e4 seed

/-- The reply of a step other than Prove passes the shelf as it is. -/
theorem outward_plain (sh : Shelf) (y : Y.Input) (h : ¬ (y.1 matches .prove ..)) (z) :
    fixed (publicly g) (sh.outward (Γ := Y.G) (.other y) z) = .pure (z, sh) := by
  obtain ⟨y, _⟩ := y
  cases y <;> first | exact (h rfl).elim | rfl
/-- The relation after a step on the noted pool that neither approves nor answers. -/
theorem Sim.onPool {K : Funs Y} {s : Hosted Y} {t t' : Notes Y} {c : Config Y.S} (h : Sim K g pub dealt s t c) {i a id B σ'} (hi : HasSigner i a)
    (ep : t.pool i a = some (id, B)) {run} {x : Y.Input} {y st}
    (h2 : ¬ (x.1 matches .answer ..) ∨ ¬ (y matches .inner (.inner (.response _), _))) (beside : Beside id (c.state i) st) (notes : Renoted i a id t t')
    (last : σ'.last = (s.signers i a).last) (coins : σ'.coins = none) (here : Pooled K g i a (s.file i a) t' st σ') :
    Sim K g pub dealt (placed s i a σ') t' (stepped c i run (.inr (.other x)) y st c.shared) := by
  obtain ⟨a', b, d, e, f⟩ := h.logged i run (.other x) y st c.shared
  exact h.frame hi (h.noted hi ep).1 rfl rfl (fun _ _ _ => rfl) h.sound a' b h.ideal (d Bool.false_ne_true)
    (e (h2.imp_left fun n w => n (by obtain ⟨x, _⟩ := x; cases x <;> first | rfl | cases w)))
    (fun j r z w => (h.started j r z (f j r z w)).imp_left fun l => l.trans_le notes.run) (fun j hj => stepped_other c hj ..)
    (by rwa [stepped_self]) notes h.sizes (fun _ _ w => w) (h.noted hi ep).2 (.inl last) coins (by rwa [stepped_self])

end Refine.Glaze.Play
