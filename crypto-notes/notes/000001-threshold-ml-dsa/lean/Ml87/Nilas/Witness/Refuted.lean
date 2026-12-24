import Ml87.Nilas.Witness.Vouches
import Ml87.Nilas.Proof.AtRows
import Ml87.ShortLived.Witness.Refuted
-- A copy of `Nilas.Witness.Refuted` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bound of Nilas is false for two broken forms of the parties

Each control takes one rule out of the game's host. A written forger then wins for sure, under each identity scheme whose
signatures always come and verify (`Witness/Steady` has one on the keys of ML-DSA). The real rule refuses this forger, also inside each reduction, and it then outputs nothing. So every
term for an assumption is 0 at this forger, the right side of `Nilas.Bound` is its hash terms alone, and the claim with the
changed host in place of the real one is false.

* `OpenTwice`: a run that takes a second Open, as a copied or restored offer does.
* `SignsVouches`: an identity key that signs vouches for another use. -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Witness
open Common ShortLived ShortLived.Witness Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-! ## The claim for another host -/
abbrev Host := Rho × Mat → (x : Move P I) → State P I → Full P I (x.Reply × State P I)
/-- `Nilas.game` with the host `h`. -/
def gameWith (h : Host P I) (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (h a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  wins P I a r.1 r.2
def chanceWith (h : Host P I) (n : ℕ) (𝒜 : Adversary P I) : ℝ :=
  (lazy Point.law (gameWith P I h n 𝒜) (fun _ => none) True).toReal
/-- `Nilas.Bound` with the host `h` in the game. -/
def BoundWith (h : ∀ P I, Host P I) : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths)
  (eS μ : ℝ) (n q qS U w qI : ℕ) (𝒜 : Adversary P I), (signer P).Fit W eS μ → Bounded I qI → Counted P I 𝒜 q qS U w →
  chanceWith P I (h P I) n 𝒜 ≤ classicalSide P I W eS μ n q qS U w qI 𝒜
/-- Under each hash function, each key signs each string, and the signature verifies. ML-DSA with a cap on its passes is no instance. -/
def Sure : Prop := ∀ (H : Bytes → Out), ∀ k ∈ (fixed H I.keygen).support, ∀ m, ∀ x ∈ (fixed H (I.sign k.2 m)).support,
  ∃ σ, x = some σ ∧ fixed H (I.verify k.1 m σ) = .pure True
/-- The forger makes ten calls of the oracles and four other moves at most, among them one Offer, and outputs one signature at most. It
wins for sure under the host `h`, and each term for an assumption is 0 at it. -/
def Breaks [Inhabited I.Sig] (h : Host P I) (𝒜 : Adversary P I) : Prop :=
  Counted P I 𝒜 10 4 1 1 ∧ chanceWith P I h 1 𝒜 = 1 ∧ outside P I 1 1 𝒜 = 0 ∧ ∀ W eS u, latticeAt P I W eS 1 1 u 𝒜 = 0

/-! ## The two hosts and their forgers -/
/-- The host in which Open forgets an earlier Open of the run. -/
def hostTwice : Host P I := fun a x g => match x with
  | .open ℓ S ds salt sum terms => onRun P I ℓ g fun r => «open» P S ds salt sum terms { r with opened := none }
  | x => host P I a x g
/-- The host in which identity keys sign any string. -/
def hostSigns : Host P I := fun a x g => match x with
  | .other p ctx M => (·, g) <$> signBy P I p (formatted ctx M)
  | x => host P I a x g
variable {P I}
def noTerms : Terms := ⟨0, 0, []⟩
/-- A list of two places: the honest key and any other. -/
def pairOf (k k' : I.PK) : Committee I.PK := ⟨2, 2, 0, [k, k']⟩
/-- A certificate for the key vector 0. -/
def zeroClaim (L : Committee I.PK) (a : Rho × Mat) (vs : List I.Sig) (ss : List Sig) : Output I :=
  ⟨L, ⟨[1, 2], a.1, a.2, high 0, noTerms, vs⟩, 0, [], [], ss⟩
def move (x : Move P I) : Prog (Move P I) Move.Reply x.Reply := call x
/-- With a vouch for the key vector 0, sign under that key. With none, output nothing. -/
def lastStep (L : Committee I.PK) (a : Rho × Mat) : Option I.Sig → Prog (Move P I) Move.Reply (Output I)
  | some σ => do pure (zeroClaim L a [σ, σ] [← zeroSig (fun x => move (.point (.h x))) a (formatted [] [])])
  | none => pure (zeroClaim L a [] [])
/-- Go on after a reply, and give up after a refusal. -/
def onOk {α : Type} (k : α → Prog (Move P I) Move.Reply (Option I.Sig)) : Except Abort α → Prog (Move P I) Move.Reply (Option I.Sig)
  | .ok y => k y
  | .error _ => pure none
/-- It opens an offer, reads the pad, and opens the offer again with the sum of the pads, so that the key vector is 0. -/
def vouchByTwice (L : Committee I.PK) : Prog (Move P I) Move.Reply (Option I.Sig) :=
  move (.offer 0 L 1) >>= onOk fun y : Dig × Vec 8 Fq => do
    let h : Dig ← move (.point (.list L))
    let x₂ : Dig × Vec 8 Fq ← move (.point (.share h 2 0))
    move (.open 0 [1, 2] [y.1, x₂.1] 0 0 noTerms) >>= onOk fun op : Seed => do
      let x₁ : Dig × Vec 8 Fq ← move (.point (.share h 1 op))
      let kid : Dig ← move (.point (.key h [1, 2] [y.1, x₂.1] 0 noTerms))
      let g : Fin 128 → ZMod 512 ← move (.point (.turn kid))
      move (.open 0 [1, 2] [y.1, x₂.1] 0 (turned g [x₁.2, x₂.2]) noTerms) >>= onOk fun _ : Seed =>
        move (.finish 0 [op, 0]) >>= onOk fun σ : I.Sig => pure (some σ)
/-- It asks the identity key for the vouch as for any other string. -/
def vouchByAsking (L : Committee I.PK) (a : Rho × Mat) : Prog (Move P I) Move.Reply (Option I.Sig) := do
  let h ← move (.point (.list L))
  move (.other 0 vouchContext (Vouch.bytes ⟨h, [1, 2], PK.of a 0, noTerms⟩))
variable (P I)
/-- The forger that gets its vouch by `p`, on the list of the first party's key and `k'`. -/
def forging (k' : I.PK) (p : Committee I.PK → Rho × Mat → Prog (Move P I) Move.Reply (Option I.Sig)) : Adversary P I := fun i =>
  p (pairOf (i.2.headD k') k') i.1 >>= lastStep (pairOf (i.2.headD k') k') i.1
def twice (k' : I.PK) : Adversary P I := forging P I k' fun L _ => vouchByTwice L
def asking (k' : I.PK) : Adversary P I := forging P I k' vouchByAsking

/-- The premises on the identity scheme: its signatures verify, and its verifier refuses the default value. -/
def Usable [Inhabited I.Sig] : Prop := Sure I ∧ ∀ k m, Leaves (¬ ·) (I.verify k m default)
/-- **A second Open gives a forgery.** -/
def OpenTwice : Prop := (∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (k' : I.PK), P.T = 2 → Usable I →
  Breaks P I (hostTwice P I) (twice P I k')) ∧ ¬ BoundWith hostTwice
/-- **An identity key that signs vouches for another use gives a forgery.** -/
def SignsVouches : Prop := (∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (k' : I.PK), P.T = 2 → Usable I →
  Breaks P I (hostSigns P I) (asking P I k')) ∧ ¬ BoundWith hostSigns
/-- With the real host the claim is `Nilas.Bound`. -/
def SameClaim : Prop := BoundWith host ↔ Bound
theorem sameClaim : SameClaim := Iff.rfl

/-! ## The terms vanish -/
variable {P I}
section Zero
variable {σ Q' : Type} {R' : Q' → Type} (h : (x : Move P I) → σ → Prog Q' R' (x.Reply × σ))
theorem last_none {L : Committee I.PK} {a : Rho × Mat} {p : Prog (Move P I) Move.Reply (Option I.Sig)} {s : σ}
    (e : Leaves (·.1 = none) (p.serve h s)) :
    Leaves (fun r => r.1.sigs = [] ∧ r.1.c.vouches = []) ((p >>= lastStep L a).serve h s) := by
  rw [serve_seq]
  exact after e fun r e => by rw [e]; exact ⟨rfl, rfl⟩
/-- A host that refuses a second Open gives the forger no vouch. -/
theorem twice_none (L : Committee I.PK) (X : σ → Prop)
    (h1 : ∀ s S ds salt sum τ, Leaves (fun r => (r.1.isOk → X r.2) ∧ (X s → ¬ r.1.isOk)) (h (.open 0 S ds salt sum τ) s))
    (h2 : ∀ s x, X s → Leaves (fun r => X r.2) (h (.point x) s)) (s : σ) :
    Leaves (·.1 = none) ((vouchByTwice L).serve h s) := by
  simp only [vouchByTwice, move, serve_seq, serve_call]
  refine afterAny fun r => ?_
  rcases r with ⟨_ | y, s⟩
  · rfl
  simp only [onOk, serve_seq, serve_call]
  refine afterAny fun r => afterAny fun r => after (h1 _ _ _ _ _ _) fun r e => ?_
  rcases r with ⟨_ | op, s⟩
  · rfl
  simp only [onOk, serve_seq, serve_call]
  refine after (h2 s (.share _ _ _) (e.1 rfl)) fun r e => after (h2 r.2 (.key _ _ _ _ _) e) fun r e => after (h2 r.2 (.turn r.1) e) fun r e =>
    after (h1 _ _ _ _ _ _) fun r e' => ?_
  rcases r with ⟨_ | op, s⟩
  · rfl
  · exact absurd rfl (e'.2 e)
theorem asking_none (L : Committee I.PK) (a : Rho × Mat) (hT : P.T = 2)
    (h1 : ∀ s ctx M, Reserved P.T ctx M → Leaves (·.1 = none) (h (.other 0 ctx M) s)) (s : σ) :
    Leaves (·.1 = none) ((vouchByAsking L a).serve h s) := by
  simp only [vouchByAsking, move, serve_seq, serve_call]
  exact afterAny fun r => h1 _ _ _ ⟨rfl, ⟨r.1, [1, 2], PK.of a 0, noTerms⟩, hT.symm, rfl⟩
end Zero

theorem open_facts {IK : Type} (S ds salt sum τ) (r : Run IK P.b) :
    Leaves (fun y => (y.1.isOk → y.2.opened.isSome) ∧ (r.opened.isSome → ¬ y.1.isOk)) («open» P S ds salt sum τ r) := by
  unfold «open»
  split_ifs with h
  all_goals first | exact ⟨nofun, fun _ => nofun⟩ | exact fun _ _ => ⟨fun _ => rfl, fun e => absurd e h⟩
/-- Run 0 has passed Open. -/
def Begun (g : State P I) : Prop := ∃ r, g.runs 0 = some r ∧ r.opened.isSome
theorem host_open (a S ds salt sum τ) (g : State P I) :
    Leaves (fun r => (r.1.isOk → Begun r.2) ∧ (Begun g → ¬ r.1.isOk)) (host P I a (.open 0 S ds salt sum τ) g) := by
  simp only [host, onRun]
  split
  next r e =>
    split_ifs
    · exact ⟨nofun, fun _ => nofun⟩
    · refine after (passed (open_facts S ds salt sum τ r) _) fun y f => ⟨fun o => ⟨y.2, by simp, f.1 o⟩, ?_⟩
      rintro ⟨r', e', o⟩
      rw [e] at e'; cases e'; exact f.2 o
  · exact ⟨nofun, fun _ => nofun⟩
theorem host_point (a x) (g : State P I) : Leaves (·.2 = g) (host P I a (.point x) g) := fun _ => rfl
theorem host_other (a ctx M) (g : State P I) (e : Reserved P.T ctx M) : Leaves (·.1 = none) (host P I a (.other 0 ctx M) g) := by
  simp only [host]
  split
  · rw [if_neg fun c => c.2.2 e]; rfl
  · rfl
theorem core_open (U u a S ds salt sum τ) (d : Desk P I) :
    Leaves (fun r => (r.1.isOk → Begun r.2.g) ∧ (Begun d.g → ¬ r.1.isOk)) (coreHost P I U u a (.open 0 S ds salt sum τ) d) := by
  simp only [coreHost]
  split
  next r e =>
    split_ifs with c
    · exact ⟨nofun, fun _ => nofun⟩
    all_goals
      refine after (passed (open_facts S ds salt sum τ r) _) fun y f => ?_
      have no : Begun d.g → ¬ y.1.isOk := by
        rintro ⟨r', e', o⟩
        rw [e] at e'; cases e'; exact f.2 o
      split
      next op o e1 e2 =>
        have fin : ∀ t, Leaves (fun r : Except Abort Seed × Desk P I => (r.1.isOk → Begun r.2.g) ∧ (Begun d.g → ¬ r.1.isOk))
            ((fun x => (.ok x.1, x.2)) <$> showShare P I 0 y.2 t d) := fun t op =>
          ⟨fun _ => ⟨{ y.2 with op := op }, by simp [Desk.put], by simp [e2]⟩, fun b _ => no b (by rw [e1]; rfl)⟩
        first | exact fin _ | exact afterAny fun _ => fin _ | exact afterAny fun _ => afterAny fun _ => fin _
      · exact ⟨fun o => ⟨y.2, by simp [Desk.put], f.1 o⟩, no⟩
  · exact ⟨nofun, fun _ => nofun⟩
theorem mapped {Q α β : Type} {R : Q → Type} {X : α → Prop} {Y : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves X p)
    (hf : ∀ a, X a → Y (f a)) : Leaves Y (f <$> p) := after hp hf

/-- If the forger outputs nothing under the game's host and under the host of `toCore`, the terms are 0. -/
theorem zero_terms [Inhabited I.Sig] (hI : Usable I) (𝒜 : Adversary P I)
    (h1 : ∀ i a g (h' : (x : Move P I) → State P I → Full P I (x.Reply × State P I)),
      (∀ x g, (∀ q, x ≠ .corrupt q) → h' x g = host P I a x g) →
      Leaves (fun r => r.1.sigs = [] ∧ r.1.c.vouches = []) ((𝒜 i).serve h' g))
    (h2 : ∀ i a u d, Leaves (fun r => r.1.sigs = [] ∧ r.1.c.vouches = []) ((𝒜 i).serve (coreHost P I 1 u a) d)) :
    outside P I 1 1 𝒜 = 0 ∧ ∀ W eS u, latticeAt P I W eS 1 1 u 𝒜 = 0 := by
  refine ⟨?_, fun W eS u => ?_⟩
  · have e : ∀ pk, Leaves (·.2 = default) (toEuf P I 1 0 𝒜 pk) := fun pk =>
      mapped (served (X := (·.2 = default)) (afterAny fun a => afterAny fun _ =>
        after (passed (h1 _ a _ _ fun x g hx => by cases x <;> first | rfl | exact absurd rfl (hx _)) _) fun r e =>
          afterAny fun _ => by simp only [e.2, List.zip_nil_right, List.find?_nil]; rfl) _ _) fun _ e => e
    simp only [outside, Finset.sum_range_one, lt_self_iff_false, if_false, add_zero]
    refine never _ (afterAny fun k => after (served (e k.1) _ _) fun r e => ?_)
    rcases r with ⟨⟨m, s⟩, log⟩
    cases e
    exact after (hI.2 _ _) fun _ e c => e c.1
  · have e : ∀ a, Leaves (·.2 = []) (toCore P I 1 1 u 𝒜 a) := fun a =>
      mapped (ShortLived.Witness.served (X := fun r : Bytes × List Sig => r.2 = [])
        (afterAny fun _ => after (h2 _ a u _) fun r e => by exact e.1) _ _) fun _ e => e
    have z := silent W (toCore P I 1 1 u 𝒜) fun a p => served (e a) _ _
    rw [latticeAt, z.1, z.2, mul_zero, mul_zero, add_zero]

/-! ## The wins -/
theorem bind_sure {α : Type} {p : PMF α} {f : α → PMF Prop} (h : ∀ a ∈ p.support, f a = .pure True) : p.bind f = .pure True := by
  rw [← PMF.bind_const p (.pure True)]
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases c : a ∈ p.support
  · rw [h a c]
  · rw [not_not.1 (mt (PMF.mem_support_iff p a).2 c), zero_mul, zero_mul]
variable (g : (x : Point I.PK P.b) → x.Ans)
theorem fixed_onH {α : Type} (p : Prog Bytes (fun _ => Out) α) : fixed g (onH P I p) = fixed (fun x => g (.h x)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact ih _
theorem lift_via {α : Type} (keys) (c : Code I.PK P.b α) : (lift P I c).via (signing P I keys) = c := by
  rw [lift, via_via]; exact via_self c
/-- The test of a win passes on the key vector 0 with a vouch that verifies. -/
theorem zero_wins (hT : P.T = 2) (a : Rho × Mat) (k : I.PK × I.SK) (k' : I.PK) (σ : I.Sig) (runs next)
    (e : fixed (fun x => g (.h x)) (I.verify k.1 (formatted vouchContext
      (Vouch.bytes ⟨g (.list (pairOf k.1 k')), [1, 2], PK.of a 0, noTerms⟩)) σ) = .pure True) :
    fixed g (wins P I a (zeroClaim (pairOf k.1 k') a [σ, σ] [zeroAt (fun x => g (.h x)) a (formatted [] [])])
      ⟨[k], [], runs, next, []⟩) = .pure True := by
  have eH : ∀ x, fixed g (hashH x : Code I.PK P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have pk : ∀ vs ss, (zeroClaim (pairOf k.1 k') a vs ss).c.pk a = PK.of a 0 := fun _ _ => by
    simp [zeroClaim, Certificate.pk, PK.of]
  simp only [wins, tests, pk, hT]
  simp only [zeroClaim, List.zip_cons_cons, List.zip_nil_right, List.take, List.mapM_cons, List.mapM_nil, fixed_bind, fixed_map, G,
    fixed_call, fixed_pure, PMF.pure_bind, accepts_zero eH]
  have k1 : (pairOf k.1 k').key 1 = some k.1 := rfl
  have k2 : (pairOf k.1 k').key 2 = some k' := rfl
  simp only [k1, k2, List.map_cons, List.map_nil, List.mem_singleton, if_true, fixed_onH, e, PMF.pure_bind,
    PMF.bind_bind]
  refine bind_sure fun b _ => ?_
  congr 1
  refine eq_true ⟨by simp [pairOf, Committee.Ok, noTerms], by simp, 0, k, rfl, by simp, ⟨(1, True), by simp [k1], trivial⟩,
    by simp [State.approvals]⟩
/-- The run of a forger that first gets a vouch for the key vector 0. -/
theorem won (hT : P.T = 2) (h : Host P I) (hp : ∀ a x s, h a (.point x) s = host P I a (.point x) s) (k' : I.PK)
    (p : Committee I.PK → Rho × Mat → Prog (Move P I) Move.Reply (Option I.Sig))
    (hv : ∀ (g : (x : Point I.PK P.b) → x.Ans) a, ∀ k ∈ (fixed (fun x => g (.h x)) I.keygen).support,
      ∀ r ∈ (fixed g (((p (pairOf k.1 k') a).serve (h a) ⟨[k], [], fun _ => none, 0, []⟩).via (signing P I [k]))).support,
      ∃ σ runs next, r = (some σ, ⟨[k], [], runs, next, []⟩) ∧ fixed (fun x => g (.h x)) (I.verify k.1 (formatted vouchContext
        (Vouch.bytes ⟨g (.list (pairOf k.1 k')), [1, 2], PK.of a 0, noTerms⟩)) σ) = .pure True) :
    chanceWith P I h 1 (forging P I k' p) = 1 := by
  refine sure _ fun g => ?_
  simp only [gameWith, forging, each, fixed_bind, fixed_sample, fixed_pure, PMF.pure_bind, PMF.bind_bind, fixed_onH]
  refine bind_sure fun a _ => bind_sure fun k hk => ?_
  have : List.ofFn (Fin.cons k Fin.elim0 : Fin 1 → I.PK × I.SK) = [k] := by simp
  simp only [this, List.map_cons, List.map_nil, List.headD_cons, serve_seq, via_bind, fixed_bind, PMF.bind_bind]
  refine bind_sure fun r hr => ?_
  obtain ⟨σ, runs, next, rfl, e⟩ := hv g a k hk r hr
  simp only [lastStep, zeroSig, digest, move, serve_seq, serve_call, serve_pure, hp, host, via_bind, via_map, via_pure, lift_via,
    fixed_bind, fixed_map, fixed_call, fixed_pure, PMF.pure_bind]
  exact zero_wins g hT a k k' σ runs next e
theorem signed (hI : Sure I) (k : I.PK × I.SK) (hk : k ∈ (fixed (fun x => g (.h x)) I.keygen).support) (m : Bytes) :
    ∀ x ∈ (fixed g ((signBy P I 0 m).via (signing P I [k]))).support,
      ∃ σ, x = some σ ∧ fixed (fun x => g (.h x)) (I.verify k.1 m σ) = .pure True := fun x hx =>
  hI _ k hk m x (by rw [signBy, via_call] at hx; exact fixed_onH g _ ▸ hx)

/-- An identity scheme that meets the premises. It binds nothing, and serves only to refute a claim on all schemes. -/
abbrev flag : SigScheme Bytes fun _ => Out := ⟨Unit, Unit, Bool, pure ((), ()), fun _ _ => pure (some true), fun _ _ s => pure s⟩
theorem flag_usable : Usable flag :=
  ⟨fun _ _ _ _ x hx => ⟨true, (PMF.mem_support_pure_iff ..).1 hx, congrArg PMF.pure (by simp)⟩, fun _ _ => Bool.false_ne_true⟩
theorem refuted {h : ∀ P I, Host P I} {𝒜 : ∀ P I, I.PK → Adversary P I}
    (e : ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (k' : I.PK), P.T = 2 → Usable I →
      Breaks P I (h P I) (𝒜 P I k')) : ¬ BoundWith h := fun b => by
  obtain ⟨w, hw⟩ : ∃ w, w ∈ rows := ⟨_, List.mem_cons_self⟩
  obtain ⟨c, one, z, z'⟩ := e (rowParams w 2) flag () rfl flag_usable
  have b := b _ flag _ _ _ 1 10 4 1 1 0 _ (Rows.fit hw 2) ⟨trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩ c
  have cap := Rows.cap_row hw 2
  have n : calls (rowParams w 2) 1 10 4 1 0 = 270 := rfl
  simp only [one, classicalSide, z, z', n, handles, Finset.sum_range_one, Nat.cast_ofNat, Nat.cast_one, add_zero, zero_add,
    one_mul] at b
  have c0 : (0 : ℝ) ≤ (rowParams w 2).cap := Nat.cast_nonneg _
  generalize ((rowParams w 2).cap : ℝ) = x at *
  have e1 : 270 * (2 * 270 + (x + 1)) / 2 ^ 512 ≤ (270 * (2 * 270 + (3963 + 1)) / 2 ^ 512 : ℝ) := by gcongr
  have e2 : (x + 1) * (270 + (x + 1)) / 2 ^ 384 ≤ ((3963 + 1) * (270 + (3963 + 1)) / 2 ^ 384 : ℝ) := by gcongr
  have e3 : x * (270 + 4 * x + 8 * 1 + 4) * (16 / 2 ^ 1000) ≤ (3963 * (270 + 4 * 3963 + 8 * 1 + 4) * (16 / 2 ^ 1000) : ℝ) := by gcongr
  rw [mul_one] at e3
  linarith

theorem signsVouches : SignsVouches := by
  suffices e : _ from ⟨e, refuted (𝒜 := asking) e⟩
  intro P I _ k' hT hI
  refine ⟨fun i => ⟨?_, ?_, ?_, fun _ r => ?_⟩, won hT (hostSigns P I) (fun _ _ _ => by simp only [hostSigns]) k' vouchByAsking fun g a k hk r hr => ?_,
    zero_terms hI _ (fun i a g h' e => last_none _ (asking_none _ _ _ hT (fun s ctx M r => ?_) _))
      fun i a u d => last_none _ (asking_none _ _ _ hT (fun s ctx M r => ?_) _)⟩
  iterate 3
    refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun r => ?_⟩⟩
    cases r
    · trivial
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩
  · cases r
    · exact Nat.zero_le _
    · exact fun _ _ _ => le_rfl
  · simp only [vouchByAsking, move, serve_seq, serve_call, hostSigns, host, via_bind, via_map, lift_via, fixed_bind, fixed_map,
      fixed_call, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨σ, rfl, e⟩ := signed g hI.1 k hk _ x hx
    exact ⟨σ, _, _, rfl, e⟩
  · rw [e _ _ fun _ c => by cases c]; exact host_other a ctx M s r
  · exact mapped (passed (host_other a ctx M s.g r) _) fun _ e => e

theorem openTwice : OpenTwice := by
  suffices e : _ from ⟨e, refuted (𝒜 := twice) e⟩
  intro P I _ k' hT hI
  refine ⟨fun i => ⟨?_, ?_, ?_, afterAny fun r => ?_⟩,
    won hT (hostTwice P I) (fun _ _ _ => by simp only [hostTwice]) k' (fun L _ => vouchByTwice L) fun g a k hk r hr => ?_,
    zero_terms hI _ (fun i a g h' e => last_none _ (twice_none _ _ Begun (fun s _ _ _ _ _ => ?_) (fun s x b => ?_) _))
      fun i a u d => last_none _ (twice_none _ _ (fun d => Begun d.g) (fun s _ _ _ _ _ => core_open _ _ _ _ _ _ _ _ s)
        (fun s x b => mapped (passed (host_point a x s.g) _) fun _ e => by rw [e]; exact b) _)⟩
  iterate 3
    have ok : ∀ {m n : ℕ}, Nat.ble m n = true → m ≤ n := Nat.le_of_ble_eq_true
    refine ⟨ok rfl, fun r => ?_⟩
    rcases r with _ | y
    · trivial
    refine ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun r => ?_⟩⟩⟩
    rcases r with _ | y
    · trivial
    refine ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun r => ?_⟩⟩⟩⟩
    rcases r with _ | y
    · trivial
    refine ⟨ok rfl, fun r => ?_⟩
    rcases r with _ | y
    · trivial
    exact ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => trivial⟩⟩⟩
  · cases r
    · exact Nat.zero_le _
    · exact fun _ _ _ => le_rfl
  · have ok : (0 : ℕ) ∉ ([] : List ℕ) ∧ (pairOf k.1 k').Ok ∧ (pairOf k.1 k').t = P.T ∧ (pairOf k.1 k').key 1 = some k.1 :=
      ⟨nofun, by simp [pairOf, Committee.Ok], hT.symm, rfl⟩
    have set : SignerSet P.T (pairOf k.1 k') [1, 2] 1 := by simp [SignerSet, hT, pairOf]
    simp only [vouchByTwice, move, serve_seq, serve_call, hostTwice, host, List.getElem?_cons_zero, if_pos ok, via_bind, via_map,
      via_sample, via_pure, lift_via, offer, G, fixed_bind, fixed_map, fixed_call, fixed_sample, fixed_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.mem_support_bind_iff, onOk] at hr
    obtain ⟨s, -, op, -, hr⟩ := hr
    have len : ∀ {α : Type} (x y : α), ([x, y].length = P.T) = True := fun _ _ => eq_true hT.symm
    have tm : (noTerms.notBefore ≤ noTerms.notAfter ∧ noTerms.notAfter ≤ (pairOf k.1 k').last ∧ noTerms.free.length ≤ 255) = True :=
      eq_true ⟨le_rfl, le_rfl, Nat.zero_le _⟩
    have pl : List.idxOf 1 [1, 2] = 0 := rfl
    simp only [onRun, update_self, update_idem, List.not_mem_nil, if_false, «open», finish, Option.isSome_none, Bool.false_eq_true,
      set, len, tm, Run.place, pl, List.getElem?_cons_zero, ne_eq, not_true, and_self, serve_seq, serve_call, serve_pure, hostTwice,
      host, via_bind, via_map, via_pure, lift_via, G, fixed_bind, fixed_map, fixed_call, fixed_pure, PMF.pure_bind, PMF.bind_bind,
      PMF.mem_support_pure_iff, exists_eq_left, onOk, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil,
      List.map_cons, List.map_nil, sub_self, Option.elim_some, PMF.mem_support_bind_iff] at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨σ, rfl, e⟩ := signed g hI.1 k hk _ x hx
    exact ⟨σ, _, _, (PMF.mem_support_pure_iff ..).1 hr, e⟩
  · rw [e _ _ fun _ c => by cases c]; exact host_open a _ _ _ _ _ s
  · rw [e _ _ fun _ c => by cases c]; exact fun _ => b
end Nilas.Witness
