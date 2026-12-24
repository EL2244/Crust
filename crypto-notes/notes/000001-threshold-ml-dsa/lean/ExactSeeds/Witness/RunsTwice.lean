import ExactSeeds.Proof.Runs
import ExactSeeds.Witness.Runs
import ExactSeeds.Witness.RunsGames
/-! # Losses on a signed message, and two online sets on one nonce

The first part states the losses of the games with no hypothesis. The second part is a control on the whole protocol. Among five
holders with three online and one corrupt, two online sets share only the corrupt party. Both run one attempt to its end on two
messages, and the two responses differ by `(c - c') s₁`. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset ExactSeeds.Proof ExactSeeds.Proof.Runs ExactSeeds.Proof.Loop Protocol Completes
open Common hiding law
open LowerBounds.Exact (law fixedHash)

section Games
variable (H : Bytes → Out) (expandA : Rho → Mat) {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap k g : ℕ} {x : Session Γ ρ}
  (hx : Fits C 0 x) (hk : 0 < k) (hg : 0 < g) (hc : k ≤ cap)
include hx hk hg hc
/-- A forger that outputs the signature of an honest run loses both games, with one key and with many. -/
theorem replay_lost (strong : Bool) :
    let W : World := .plain H expandA
    W.Pr (Protocol.game W Γ ρ C cap strong (replayer H C x k g)) = 0 ∧
      W.Pr (Keys.game W Γ ρ C cap strong (oneKey W Γ ρ (replayer H C x k g))) = 0 :=
  replay_lost_of H expandA signs hx hk hg hc strong
/-- A forger that picks a valid signature on the message of an honest run loses the ordinary game, with one key and with many. -/
theorem signed_lost :
    let W : World := .plain H expandA
    W.Pr (Protocol.game W Γ ρ C cap false (repicker H C x k g x.msg)) = 0 ∧
      W.Pr (Keys.game W Γ ρ C cap false (oneKey W Γ ρ (repicker H C x k g x.msg))) = 0 :=
  signed_lost_of H expandA signs hx hk hg hc
/-- After an honest run, a valid signature on another message wins both games, with one key and with many. -/
theorem other_won (strong : Bool) {msg : Bytes} (hm : msg ≠ x.msg) :
    let W : World := .plain H expandA
    W.Pr (Protocol.game W Γ ρ C cap strong (repicker H C x k g msg)) = 1 ∧
      W.Pr (Keys.game W Γ ρ C cap strong (oneKey W Γ ρ (repicker H C x k g msg))) = 1 :=
  other_won_of H expandA signs hx hk hg hc strong hm
end Games

/-! ## Two online sets -/

section Twice
variable (H : Bytes → Out) {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N))
/-- One batch with one attempt and one gate, and two runs on them under two sessions. -/
def twoSets (pk : Online.Key) (x x' : Session Γ ρ) : Driver Γ ρ (Option Sig × Option Sig) := do
  let _ ← toAll Γ ρ C x.S (.approve · x.msg)
  let _ ← toAll Γ ρ C x'.S (.approve · x'.msg)
  batch Γ ρ C 0 (x.first 1 1) x.z x.named
  let o ← run H Γ ρ C pk (x.request 1 1) 0
  let o' ← run H Γ ρ C pk (x'.request 1 1) 0
  pure (o.1, o'.1)
/-- The outputs of the two runs. -/
def twoSetsLaw (a : Rho × Mat) (s : Pair) (x x' : Session Γ ρ) : PMF (Option Sig × Option Sig) :=
  law (Prod.fst <$> (twoSets H C (a, image a.2 s) x x').serve
    (host Γ ρ C 1 (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
      (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))
/-- Two sessions among the same preparers fit a profile that names no online set, and share no honest online party. -/
structure Apart (x x' : Session Γ ρ) : Prop where
  free : Γ.fixed = false
  small : Γ.f ≤ 127
  opens : ∀ O k, Γ.Opens O k O
  prep : #x.prep = Γ.M
  left : x.O ⊆ x.prep ∧ #x.O = Γ.T ∧ x.S ⊆ x.O ∧ #x.S = Γ.approvers ∧ (x.O \ C).Nonempty
  right : x'.O ⊆ x.prep ∧ #x'.O = Γ.T ∧ x'.S ⊆ x'.O ∧ #x'.S = Γ.approvers ∧ (x'.O \ C).Nonempty
  named : ∀ g p, 0 ≤ x.named g p ∧ x.named g p ≤ Γ.f * 1023
  apart : ∀ j ∈ x'.O \ C, j ∉ x.O \ C
end Twice

/-- Five holders and preparers, one of them corrupt, three online, two approvers, and no named online set. -/
def five : Profile := ⟨5, 1, 5, 3, 2, design, false, true, false, false, false, byAll 5⟩
/-- This profile meets all bounds but the one on `2 T - M`: it is not valid, and it becomes valid if batches name their online set. -/
theorem five_fails_meet : ¬ five.Valid ∧ Profile.Valid { five with fixed := true } :=
  ⟨fun h => absurd h.meet (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, byAll_well (by decide), by decide⟩
/-- Among these five, with party 2 corrupt, the online sets `{0, 1, 2}` and `{2, 3, 4}` are apart, on any two messages. -/
theorem five_apart {ρ : Rule} (z : ρ.Z) (msg msg' : Bytes) : ∃ (C : Finset (Fin five.N)) (x x' : Session five ρ),
    #C ≤ five.f ∧ x.msg = msg ∧ x'.msg = msg' ∧ Apart C x x' :=
  ⟨({2} : Finset (Fin 5)), ⟨univ, ({0, 1, 2} : Finset (Fin 5)), ({0, 1} : Finset (Fin 5)), msg, z, 0⟩,
    ⟨univ, ({2, 3, 4} : Finset (Fin 5)), ({3, 4} : Finset (Fin 5)), msg', z, 0⟩, by decide, rfl, rfl, rfl, by decide,
    fun _ _ => Subset.rfl, by dsimp only; decide,
    ⟨subset_univ _, by dsimp only; decide, show ({0, 1} : Finset (Fin 5)) ⊆ {0, 1, 2} by decide, by dsimp only; decide,
      show (({0, 1, 2} : Finset (Fin 5)) \ {2}).Nonempty by decide⟩,
    ⟨subset_univ _, by dsimp only; decide, show ({3, 4} : Finset (Fin 5)) ⊆ {2, 3, 4} by decide, by dsimp only; decide,
      show (({2, 3, 4} : Finset (Fin 5)) \ {2}).Nonempty by decide⟩,
    fun _ _ => ⟨le_rfl, by simp⟩, by dsimp only; decide⟩

theorem twoSets_same {E : Scene} {x x' : Session E.Γ E.ρ} (h : Apart E.C x x') (cap : 1 ≤ E.cap) (key : size E.s.2 ≤ 4) :
    (Prod.fst <$> (twoSets E.H E.C E.pk x x').serve E.host (State.start (Held.empty E.ρ))).Same (do
      let k ← several 1 (nonce 3) 0; let f ← several 1 (nonce 2) 0; let m ← several 1 (unif Gate) 0
      let one (msg : Bytes) := honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu msg)
        (join (k 0) (f 0)) fun p => (m 0 p).val + x.named 0 p
      pure (← one x.msg, ← one x'.msg)) := by
  obtain ⟨_, _, e, rfl⟩ := ends_approve (E := E) x.S x.msg (State.start (Held.empty E.ρ))
  obtain ⟨_, _, e', rfl⟩ := ends_approve x'.S x'.msg (approvedBy x.S x.msg (State.start (Held.empty E.ρ)))
  have blank := ((Blank.start (E := E)).approve x.S x.msg).approve x'.S x'.msg
  have online (O) : x.online = if E.Γ.fixed then some O else none := by simp [Session.online, h.free]
  rw [twoSets, serve_seq, e, pure_bind, serve_seq, e', pure_bind]
  refine law_batch (mayBatch_first (g := 1) blank h.prep ⟨h.left.1, h.left.2.1⟩ h.named cap) _ Prod.fst _ fun kp f m ω ζ p => ?_
  have ready := ready_first (x := x) (r := x.request 1 1) (p := p) (w := laid E (x.first 1 1) 0 x.named (Held.empty E.ρ) kp f m ω ζ)
    blank ⟨h.left.2.2.2.2, h.left.2.1, h.opens _⟩ one_pos one_pos ⟨rfl, rfl, rfl⟩
    ⟨h.left.1, h.left.2.2.1, h.left.2.2.2.1, online _⟩ fun j hj => by
      rw [approvedBy, putAll_out fun c => h.apart j (sdiff_subset_sdiff h.right.2.2.1 Subset.rfl c)
        (sdiff_subset_sdiff h.left.2.2.1 Subset.rfl hj)]
      exact approves_approvedBy hj
  have ready' := ready_first (x := x) (r := x'.request 1 1) (p := p) (w := laid E (x.first 1 1) 0 x.named (Held.empty E.ρ) kp f m ω ζ)
    blank ⟨h.right.2.2.2.2, h.right.2.1, h.opens _⟩ one_pos one_pos ⟨rfl, rfl, rfl⟩
    ⟨h.right.1, h.right.2.2.1, h.right.2.2.2.1, online _⟩ fun j hj => approves_approvedBy hj
  obtain ⟨o, s1, e1, R⟩ := ends_run ready
  obtain ⟨o', s2, e2, R'⟩ := ends_run (r := x'.request 1 1) (n := 0) (st := s1) ⟨ready'.online,
    fun j hj => mayStart_congr (ready'.may j hj) (R.others j (h.apart j hj)) R.same.2.1,
    fun j hj => by rw [R.others j (h.apart j hj)]; exact ready'.length j hj, by rw [R.same.2.2.2]; exact ready'.own, R.clean⟩
  have out := (inTurn_one _ _).symm.trans (output_first (r := x.request 1 1) marks key h.small h.named ⟨rfl, rfl⟩ kp f m ω ζ)
  have out' := (inTurn_one _ _).symm.trans (output_first (r := x'.request 1 1) marks key h.small h.named ⟨rfl, rfl⟩ kp f m ω ζ)
  have o2 := R'.out
  rw [R.same.1] at o2
  erw [← R.out] at out
  erw [← o2] at out'
  erw [serve_seq, e1, pure_bind, serve_seq, e2, pure_bind]
  dsimp only [Session.request] at out out' ⊢
  rw [out, out']
  rfl
theorem response_eq {H σ B A s mu y m} {τ : Sig} (h : some τ ∈ (law (honest (fixedHash H) σ B A s mu y m)).support) :
    τ.z = modq y + scale (sampleInBall (H τ.ct)) (modq s.1) := by
  have c : AllClear H σ A s mu y := not_not.1 fun c => by rw [honest_marked c] at h; cases mem_pure h
  rw [honest_clear c] at h
  have h := mem_pure h
  split_ifs at h
  obtain rfl := Option.some.inj h
  rfl
/-- Control: if two online sets share no honest party, they run one attempt on two messages. At the design's slots both sign with
positive chance, and whenever both sign, the responses differ by `(c - c') s₁`. -/
theorem two_sets_release (H : Bytes → Out) {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {x x' : Session Γ ρ} (h : Apart C x x')
    (hσ : Γ.σ = design) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    0 < (twoSetsLaw H C a s x x').toOuterMeasure {o | o.1 ≠ none ∧ o.2 ≠ none} ∧
    ∀ τ τ', (some τ, some τ') ∈ (twoSetsLaw H C a s x x').support →
      τ.z - τ'.z = scale (sampleInBall (H τ.ct) - sampleInBall (H τ'.ct)) (modq s.1) := by
  let E : Scene := ⟨H, Γ, ρ, C, 1, a, s⟩
  rw [show twoSetsLaw H C a s x x' = law _ from (twoSets_same (E := E) h le_rfl h2).env_law _, law_draws]
  refine ⟨?_, fun τ τ' h => ?_⟩
  · rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    obtain ⟨k, hk⟩ := exists_many (zero_mem_nonce 3) 0 0
    obtain ⟨f, hf⟩ := exists_many (zero_mem_nonce 2) 0 0
    obtain ⟨m, hm⟩ := (many 1 (unif Gate) 0).support_nonempty
    obtain ⟨τ, e⟩ := zero_signs_honest H a.2 h1 h2 (E.mu x.msg) (gate_range (h.named 0) (m 0))
    obtain ⟨τ', e'⟩ := zero_signs_honest H a.2 h1 h2 (E.mu x'.msg) (gate_range (h.named 0) (m 0))
    refine ⟨(some τ, some τ'), ?_, by simp⟩
    simp only [PMF.mem_support_bind_iff]
    refine ⟨_, hk, _, hf, m, hm, ?_⟩
    simp only [E] at e e' ⊢
    simp only [Loop.cons, join_zero, hσ, e, e', pure_bind, law_pure]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  · simp only [PMF.mem_support_bind_iff] at h
    obtain ⟨k, -, f, -, m, -, h⟩ := h
    obtain ⟨o, ho, h⟩ := mem_seq h
    obtain ⟨o', ho', h⟩ := mem_seq h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_pure h)
    rw [response_eq ho, response_eq ho', sub_scale]
    abel
end ExactSeeds.Witness
