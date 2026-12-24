import Quantum.Lift.Proof.Lattices
import Common.KeyOnly.Witness.Echo
/-! # A witness and three controls for the endings in lattice problems -/
noncomputable section
namespace Quantum.LatticesWitness
open Classical Common Common.Ladder Common.KeyOnly Function
def rekey (F : Signer) (k : PMF Key) : Signer := { F with key := k }
theorem close_rekey (F : Signer) (k C good Φ) (h : Close F C good Φ) : Close (rekey F k) C good Φ := by cases F; exact h
theorem light_rekey (F : Signer) (k w) (h : Light F w) : Light (rekey F k) w := by cases F; exact ⟨h.step, h.sim⟩
theorem key_rekey (F : Signer) (k) : (rekey F k).key = k := by cases F; rfl
/-- The premises on the signer are met at a Gaussian key of width 6.2, by a signer that opens attempts. -/
def Met : Prop := ∀ (C : Caps) u, ∃ F : Signer, Light F 1 ∧ Close F C (fun _ => True) (KeyOnly.chain []) ∧
  RatioLe (.ofReal 1) F.key (ideal (gaussAt 6.2 6.2 u)) ∧ ∀ B, ∃ e, Ending B (gaussAt 6.2 6.2 u) e
theorem met : Met := fun C u =>
  have m := Witness.premises_met C
  ⟨rekey (Witness.echo C) (ideal (gaussAt 6.2 6.2 u)), light_rekey _ _ _ m.2.1, close_rekey _ _ _ _ _ m.1,
    fun x => by rw [key_rekey, ENNReal.ofReal_one, one_mul], fun B => ⟨_, .gaussian _ _ u (by norm_num) (by norm_num)⟩⟩
/-- A search for the secret. -/
def solve (k : Public) : Pair := epsilon fun s : Pair => s ∈ Stock.key.support ∧ image k.1.2 s = k.2
/-- A signer that hands out its secret key. Its simulator finds the key by search. -/
@[reducible] def leak : Signer where
  Call := Unit
  State := Unit
  Side := Unit
  Sim := Unit
  Reply _ := Key
  key := ideal Stock.key
  start := ()
  step k _ s := .ret (k, s)
  valid _ := True
  simStart := ()
  sim k _ s := .ret (((k.1, solve k), []), s)
theorem light : Light leak 0 := ⟨fun _ _ _ => trivial, fun _ _ _ => ⟨trivial, le_rfl⟩⟩
/-- The simulator's speed is needed: a signer that hands out its key meets each premise, with a simulator that searches. -/
def Leaks : Prop := ∀ C : Caps, Light leak 0 ∧ Close leak C (fun k => solve k.pub = k.2) (KeyOnly.chain []) ∧
  RatioLe (.ofReal 1) leak.key (ideal Stock.key)
theorem leaks : Leaks := fun C => by
  refine ⟨light, fun ball k D hk => le_of_eq ?_, fun _ => by simp [leak]⟩
  have e : ∀ (D : Prog leak.Call (fun x => leak.Reply x × Writes) Prop) n,
      (lawWith (detached leak C ball k) D ((), n)).map Prod.fst =
      (lawWith (fun x s => fixed ball (leak.sim k.pub x s)) D ()).map Prod.fst := by
    intro D n
    induction D with
    | ret a => simp [lawWith, PMF.pure_map]
    | draw p f ih => simp only [lawWith, PMF.map_bind, ih]
    | ask x f ih =>
      have h1 : detached leak C ball k x ((), n) = PMF.pure ((k, []), (), n) := PMF.pure_map ..
      have h2 : fixed ball (leak.sim k.pub x ()) = PMF.pure ((k, []), ()) := by
        show PMF.pure (((k.1, solve k.pub), []), ()) = _
        rw [hk]
      simp only [lawWith, h1, h2, PMF.pure_bind, ih]
  have := congrArg (fun m : PMF Prop => (m.toOuterMeasure {b | b}).toReal) (e D 0)
  simp only [PMF.toOuterMeasure_map_apply] at this
  simpa [KeyOnly.chain, leak] using this
/-- A further oracle whose value at (A, t) says whether t is the image of a stock key. -/
def tells (z : (Rho × Mat) × Vec 6 Fq) : PMF Prop := PMF.pure (∃ s ∈ Stock.key.support, image z.1.2 s = z.2)
abbrev told := World.romWith (V := fun _ => Prop) tells
def asks : told.Distinguisher (Vec 6 Fq) := fun a t => call (R := told.R) (.inr (a, t))
/-- One call of it decides MLWE as well as the unbounded test does. -/
def SideDecides : Prop := told.mlwe65 asks = World.rom.mlwe65 fun a t => pure (∃ s ∈ Stock.key.support, image a.2 s = t)
theorem sideDecides : SideDecides := by
  refine ((Ladder.Main.sideOracles _ _ tells).2.1 Stock.key asks).trans ?_
  have : ∀ (E : Env Bytes fun _ => Out) pub f χ (D D' : (Rho × Mat) → Vec 6 Fq → P Prop),
      (∀ a t, Quantum.Same (D a t) (D' a t)) → lwe E pub (S := Pair) f χ D = lwe E pub f χ D' := by
    intro E pub f χ D D' h
    have key : ∀ (g : (Rho × Mat) → P (Vec 6 Fq)), E.Pr (pub >>= fun a => g a >>= D a) = E.Pr (pub >>= fun a => g a >>= D' a) := by
      intro g
      have b : ∀ {α β : Type} (p : P α) (k k' : α → P β), (∀ a, Quantum.Same (k a) (k' a)) → Quantum.Same (p >>= k) (p >>= k') := by
        intro α β p k k' hk σ hh s
        induction p generalizing s with
        | ret a => exact hk a σ hh s
        | draw p f ih => exact congrArg _ (funext fun b => ih b s)
        | ask x f ih => exact congrArg (hh x s).bind (funext fun r => ih r.1 r.2)
      unfold Env.Pr Env.law
      simp only [b pub _ _ (fun a => b (g a) _ _ (h a)) E.σ E.answer]
    exact congrArg₂ (· - ·) (key fun a => f a <$> sample χ) (key fun _ => sample (unif _))
  refine this _ _ _ _ _ _ fun a t σ h s => ?_
  show (tells (a, t)).bind _ = _
  rw [tells, PMF.pure_bind]; rfl
theorem calls_of_live {Q β : Type} {R : Q → Type} {S : Regs} (c : Q → Bool) (ψ : S.Basis → ℂ) (p : Prog Q R β) (n : ℕ) :
    (after p (Tree.ret (S := S))).Live c ψ n → Law.Calls c p n := by
  induction p generalizing n with
  | ret a => exact fun _ => trivial
  | draw p f ih => exact fun h b hb => ih b n (h b hb)
  | ask x f ih => exact fun h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem live_two {Q α β : Type} {R : Q → Type} {S : Regs} (c : Q → Bool) (ψ : S.Basis → ℂ) (p : Prog Q R α)
    (g : α → Prog Q R β) (n : ℕ) : (after p fun y => after (g y) (Tree.ret (S := S))).Live c ψ n → Law.Calls c (p >>= g) n := by
  induction p generalizing n with
  | ret a => exact calls_of_live c ψ _ n
  | draw p f ih => exact fun h b hb => ih b n (h b hb)
  | ask x f ih => exact fun h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
/-- The four calls of the verifier count: for a forger that returns at once, the widened solver does not lift at three. -/
def NeedsFour : Prop := ∀ (F : Signer) (S : Regs) (ψ : S.Basis → ℂ) (r : Bytes × Sig) (ν : PMF Pair) ok q d,
  let A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig) := ⟨S, ψ, fun _ => .ret r⟩
  ¬ Lifts (fun p => uncurry (widenM ν (toMlwe .rom true 55 (toNma F (p ()))))) A (fun _ => true) ok q d 3
theorem needsFour : NeedsFour := by
  rintro F S ψ r ν ok q d A ⟨c, e, w, -⟩
  let j : (Rho × Mat) × Vec 6 Fq := ((fun _ => 0, fun _ _ _ => 0), fun _ => 0)
  have h := live_two (fun _ => true) ψ (c.first j) (fun y => c.last r y.2) 3 (w.2 j)
  have e' := e (fun _ => .ret r) j
  have : c.run (fun _ => .ret r) j = c.first j >>= fun y => c.last r y.2 := rfl
  rw [← this, ← e'] at h
  obtain ⟨s, hs⟩ := ν.support_nonempty
  have h := (((h s hs).2 fun _ => 0).2 fun _ => 0).2 (fun _ => 0)
  exact absurd (show 1 ≤ 3 - 1 - 1 - 1 from h.1) (by decide)
end Quantum.LatticesWitness
