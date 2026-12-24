import NilasRoot.Statement.Flurry
import Common.Tools.Calls
/-! # The calls of one step of Flurry's game -/
noncomputable section
namespace NilasRoot.FlurryLeaf
open Classical Function Finset Common Flurry Flurry.Setup Flurry.Strong
variable {Q σ α β : Type} {R : Q → Type} {o : Q → Bool} {a b n : ℕ} {G : Setting}

/-- From each state the act makes at most `n` marked calls. -/
structure Costs (o : Q → Bool) (p : Act σ R α) (n : ℕ) : Prop where (run : ∀ s, (p.run s : Prog Q R _).Calls o n)
namespace Costs
theorem mono {p : Act σ R α} (h : Costs o p a) (l : a ≤ b) : Costs o p b := ⟨fun s => (h.1 s).mono l⟩
theorem bind {p : Act σ R α} {f : α → Act σ R β} (h : Costs o p a) (g : ∀ x, Costs o (f x) b) : Costs o (p >>= f) (a + b) :=
  ⟨fun s => Prog.Calls.bind (h.1 s) fun | (some x, t) => (g x).1 t | (none, _) => trivial⟩
theorem pure (x : α) : Costs o (pure x : Act σ R α) 0 := ⟨fun _ => trivial⟩
theorem map {p : Act σ R α} {f : α → β} (h : Costs o p a) : Costs o (f <$> p) a := (h.bind fun _ => pure _ :)
theorem need (x : Option α) : Costs o (need x : Act σ R α) 0 := ⟨fun _ => trivial⟩
theorem test (p : Prop) : Costs o (test p : Act σ R Unit) 0 := ⟨fun _ => trivial⟩
theorem get : Costs o (get : Act σ R σ) 0 := ⟨fun _ => trivial⟩
theorem modify (f : σ → σ) : Costs o (modify f : Act σ R Unit) 0 := ⟨fun _ => trivial⟩
theorem mem : Costs o (mem : Act (Mem G × σ) R _) 0 := ⟨fun _ => trivial⟩
theorem put (m) : Costs o (put m : Act (Mem G × σ) R _) 0 := ⟨fun _ => trivial⟩
theorem sec {p : Act σ R α} (h : Costs o p a) : Costs o (sec (G := G) p) a := ⟨fun s => (h.1 s.2).map⟩
theorem up {p : Prog Q R α} (h : p.Calls o a) : Costs o (up p : Act σ R α) a := ⟨fun _ => h.map⟩
theorem draw (p : PMF α) : Costs o (Flurry.up (sample p) : Act σ R α) 0 := up (.sample _ _)
theorem ask (x : Q) : Costs o (Flurry.up (call x) : Act σ R _) 1 := up (.call_one _)
theorem ite {c : Prop} {_ : Decidable c} {p p' : Act σ R α} (h : Costs o p a) (h' : Costs o p' b) :
    Costs o (if c then p else p') (a + b) := by
  split
  exacts [h.mono (Nat.le_add_right ..), h'.mono (Nat.le_add_left ..)]
theorem elim {x : Option β} {p : Act σ R α} {f : β → Act σ R α} (h : Costs o p a) (h' : ∀ y, Costs o (f y) b) :
    Costs o (x.elim p f) (a + b) := by
  cases x
  exacts [h.mono (Nat.le_add_right ..), (h' _).mono (Nat.le_add_left ..)]
theorem each {f : Fin n → Act σ R α} (h : ∀ i, Costs o (f i) a) : Costs o (each n f) (n * a) := by
  induction n with
  | zero => exact ⟨fun _ => trivial⟩
  | succ n ih => exact mono ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _) (by ring_nf; rfl)
section
variable {A : Mat} {o : Bytes ⊕ GIn G → Bool}
theorem callG (x : GIn G) : Costs o ((real A).callG x) 1 := ⟨fun _ => (Prog.Calls.call_one _).map⟩
theorem callH (y : Bytes) : Costs o (liftM ((real (G := G) A).callH y) : Act (Secrets G) (Low G) Out) 1 :=
  ⟨fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩
theorem mu (k m : Bytes) : Costs o (liftM (muOf (real (G := G) A).callH k m) : Act (Secrets G) (Low G) Bytes) 2 := ⟨fun _ =>
  ⟨(Bool.toNat_le _).trans (by decide), fun _ => ⟨(Bool.toNat_le _).trans (by have := Bool.toNat_le (o (.inl k)); omega),
    fun _ => trivial⟩⟩⟩
theorem paired (m : Mem G) (i j x) : Costs o (paired m i j x) 1 := ⟨fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩
theorem close (m : Mem G) (st v) : Costs o (close m st v) 1 := ⟨fun _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩
theorem share (m : Mem G) (κ k r g sum) : Costs o (share m κ k r g sum) (G.N + 1) := by
  unfold Flurry.share
  exact mono (bind (each fun _ => ite (paired ..) (pure _)) fun _ => bind (modify _) fun _ => paired ..) (by simp)
theorem pads (S st sd d) : Costs o ((real (G := G) A).pads S st sd d) G.N :=
  mono (each fun _ => ((callG _).bind fun _ => (test _).bind fun _ => pure _).ite (pure _)) (by simp)
theorem take (m : Mem G) (k j x t) : Costs o ((real A).take m k j x t) 1 := mono ((paired ..).bind fun _ => pure _) le_rfl
theorem offer (m : Mem G) (g i) : Costs o ((real A).offer m g i) (G.N + 1) :=
  mono (bind (draw _) fun _ => bind (close ..) fun _ => bind (each fun _ => paired ..) fun _ => pure _) (by omega)
theorem opens (m : Mem G) (n k) : Costs o ((real A).open m n k) 0 := ⟨fun _ => trivial⟩
theorem keep (m : Mem G) (κ k r g sum) : Costs o ((real A).keep m κ k r g sum) (G.N + 1) := share ..
theorem enter (m : Mem G) (κ k r g sum v) : Costs o ((real A).enter m κ k r g sum v) (G.N + 1) :=
  mono (bind (share ..) fun _ => bind (test _) fun _ => draw _) le_rfl
theorem commit (m : Mem G) (k) : Costs o ((real A).commit m k) 1 :=
  mono (bind (draw _) fun _ => bind (modify _) fun _ => close ..) le_rfl
theorem reveal (m : Mem G) (n k a ct) : Costs o ((real A).reveal m n k a ct) 0 := ⟨fun _ => trivial⟩
theorem answer (m : Mem G) (n k a ct g c β) : Costs o ((real A).answer m n k a ct g c β) G.N :=
  mono (bind (each fun _ => ite (paired ..) (pure _)) fun _ => bind get fun _ => pure _) (by simp)
theorem give (m : Mem G) (k j x) : Costs o ((real A).give m k j x) 1 := paired ..
theorem turns (k : Key G) : Costs o ((real A).turns k) 1 := (callG _).map
theorem spins (ct : Request G) : Costs o ((real A).spins ct) 1 := (callG _).map
/-- One step of a party. -/
theorem step (rho) (x : Call G) : Costs o (step (real A) rho A x) (if x.isHash then 1 else 2 * G.N + 8) := by
  cases x
  case g x => exact ⟨fun _ => (Prog.Calls.call_one _).map⟩
  case h y => exact ⟨fun _ => (Prog.Calls.call_one _).map⟩
  all_goals
    dsimp only [Flurry.step]
    apply mono
    · repeat' first
        | intro _ | with_reducible first
          | apply pure | apply need | apply test | apply mem | apply put | apply bind | apply sec | apply elim | apply each
          | apply ite | apply callG | apply callH | apply mu | apply pads | apply take | apply offer | apply opens | apply keep
          | apply enter | apply commit | apply reveal | apply answer | apply give | apply turns | apply spins
    · simp only [Call.isHash, Bool.false_eq_true, if_false]; omega
end

variable {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {qI c d : ℕ} {o : Call G ⊕ Ext G K → Bool}
  (hI : Bounded I K qI) (ha : ∀ x, ¬ x.isHash → (o (.inl x)).toNat ≤ a) (hb : ∀ y, (o (.inl (.h y))).toNat ≤ b)
  (hc : ∀ i m, (o (.inr (.sign i m))).toNat ≤ c) (hd : ∀ h i j e, (o (.inr (.encaps h i j e))).toNat ≤ d)
  (hd' : ∀ h i j e, (o (.inr (.decaps h i j e))).toNat ≤ d)
include hI ha hb hc hd hd'
/-- One move of the set-up layer: requests to parties weigh `a`, calls of `H` weigh `b`, signatures `c`, and steps of the KEM `d`. -/
theorem host (S : Strings G K) (ek own) (x : Setup.Move G I K) (hx : ¬ x.isHash) :
    Costs o (host S False ek own x) (a * 2 + b * (G.N * qI) + c * (G.N ^ 2 + 1) + d * G.N ^ 2) := by
  have below (x : Call G) (hx : ¬ x.isHash) : Costs o (below (I := I) (K := K) x) a :=
    ((up ((Prog.Calls.call _).mono (ha x hx))).bind fun _ => need _ :)
  have enc (h i j e) : Costs o (ext (I := I) (.encaps h i j e)) d := up ((Prog.Calls.call _).mono (hd ..))
  have dec (h i j e) : Costs o (ext (I := I) (.decaps h i j e)) d := up ((Prog.Calls.call _).mono (hd' ..))
  have signs (i m) : Costs o (signs (I := I) (K := K) i m) c :=
    ((modify _).bind fun _ => up ((Prog.Calls.call _).mono (hc i m))).mono (by simp)
  have passes (i m s) : Costs o (passes (I := I) (K := K) i m s) (b * qI) := by
    unfold Setup.passes
    refine mono (bind get fun _ => bind (up (Prog.Calls.via (o := fun _ => true) (k := b) (fun y => ?_)
      (hI.2.2.1 ..).1)) fun _ => bind (test _) fun _ => modify _) (by simp)
    exact ⟨by simpa using hb y, fun _ => trivial⟩
  have e : G.N ≤ G.N ^ 2 := Nat.le_self_pow (by decide) _
  cases x
  all_goals
    dsimp only [Setup.host]
    apply mono
    · repeat' first
        | exact hx | exact Bool.false_ne_true | intro _ | with_reducible first
          | apply pure | apply need | apply test | apply get | apply modify | apply bind | apply each | apply ite
          | apply below | apply enc | apply dec | apply signs | apply passes
    · nlinarith [Nat.zero_le (b * (G.N * qI)), Nat.mul_le_mul_left d e, Nat.zero_le a, Nat.zero_le c, Nat.zero_le (c * G.N ^ 2),
        Nat.zero_le (d * G.N ^ 2)]
end Costs
end NilasRoot.FlurryLeaf
