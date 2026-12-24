import Gyre.Unfiltered.Statement
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

variable {α β : Type} {n : ℕ}

abbrev Table := Bytes → Option Out
def prob (p : Coin.P Bool) (T : Table) : ℝ≥0∞ := Coin.law p T true
def Eqv (p p' : Coin.P α) : Prop := ∀ (k : α → Coin.P Bool) (T : Table), Coin.law (p >>= k) T = Coin.law (p' >>= k) T

def whole (H : Bytes → Coin.P Out) : Circ Fq α → Coin.P (List (List Fq) × α)
  | .ret a => pure ([], a)
  | .coin n k => .coin n fun i => whole H (k i)
  | .ask (.fresh n) k => Coin.unif (Fin n → Fq) >>= fun v => whole H (k v)
  | .ask (.hash x) k => H x >>= fun o => whole H (k o)
  | .ask (.reveal _ v) k => (fun r => (List.ofFn v :: r.1, r.2)) <$> whole H (k v)
  | .ask (.multiply _ x y l) k => (fun r => (List.ofFn (x * y - l) :: r.1, r.2)) <$> whole H (k (x * y - l))

def setup (A : Mat) : Coin.P (List (List Fq) × Option (Vec 5 Fq × Vec 6 Fq)) := do
  let (squares, c) ← next Coin.call (keygen A); let (cubes, c) ← next Coin.call c; let (_, c) ← next Coin.call c
  pure ([squares, cubes], match c with | .ret key => key | _ => none)
def St.init (A : Mat) : St := ⟨fun _ => prepare A, [], fun _ => none⟩
def play (p : Coin.Prog Call Call.Reply Forgery) (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (fin : Finisher)
    (last : Forgery → St → Coin.P α) : Coin.P α := do
  let tr := take 64 (← Coin.call (pkEncode rho t))
  let (f, s) ← p.serve (respond tr fin) (St.init A)
  last f s
def isHash : Call → Bool := (· matches .hash _)
def isMessage : Call → Bool := (· matches .message ..)
def Caps (p : Coin.Prog Call Call.Reply Forgery) (qH N : ℕ) : Prop := p.Calls isHash qH ∧ p.Calls isMessage N

def masks : Coin.P (Vec 5 Fq × Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16)) := do
  let lam ← box 5 (-16) 31; let lam' ← box 6 (-64) 127; let xi ← Coin.unif (Vec 5 Fq); let u ← Coin.unif (Vec 6 (ZMod 16))
  pure (lam, lam', xi, u)
def yOf (xi : Vec 5 Fq) : Vec 5 Fq := fun i => ((xi i).val / 8 : ℕ) - 523776
def xOf (A : Mat) (xi : Vec 5 Fq) (U : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 Fq :=
  16 • (A.app (yOf xi) - U + const 253696) + fun k => ((u k).val : Fq)
def w1Of (d x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 (ZMod 16) := fun k => u k - lift (d k) (x k)
def digits (d : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k => ((w1 k + (d k).val - 1).val : Fq)
def hidden (A : Mat) (d : Vec 6 Fq) : Coin.P (Ready Fq) := do
  let (lam, lam', xi, u) ← masks
  let x := xOf A xi (A.app lam - lam') u
  pure ⟨xi, lam, x, digits d (w1Of d x u) + 1, d⟩
def shown (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) : Attempt := do
  discard (reveal (pack 308 5 16 (digits d v.1)))
  discard (reveal v.2.1); discard (reveal v.2.2)
  if ok then discard (reveal (pack 320 4 32 (lam + const 16)))
  pure none
def realFin (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Finisher := fun s r mu => pure (finish A t s1 r mu, s)
def unset (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Finisher := fun s r mu => do
  let (lam, lam', xi, u) ← masks
  let x := xOf A xi (A.app lam - lam') u
  let out ← s.hash (mu ++ w1Encode (w1Of r.d x u))
  let c := sampleInBall (← s.hash (take 48 out))
  let v : View := (w1Of r.d x u, xi + 8 • scale c s1, x - 16 • scale c (t - A.app s1))
  pure (shown r.d v lam (accepts r.d v.2.1 v.2.2), s)
def keyed (𝒜 : Attacker) (swap : ℕ → Prop) : Coin.P Bool := do
  let A ← Coin.unif Mat
  game 𝒜 A (fun s1 t => (t, draw A s1 (t - A.app s1) 0 (fun _ => none) swap)) false (wins A)

def AppScale : Prop := ∀ (A : Mat) (c : Fin 256 → Fq) (v : Vec 5 Fq), A.app (scale c v) = scale c (A.app v)
def ScaleShort : Prop := ∀ (n : ℕ) (o : Out) (s : Vec n Fq) (η : ℕ), infNorm s ≤ η →
  infNorm (scale (sampleInBall o) s) ≤ 49 * η
def Encodings : Prop := (∀ w1, (w1Encode w1).length = 768) ∧ Function.Injective w1Encode ∧
  ∀ rho t, (pkEncode rho t).length = 1952
def KernelMean : Prop := ∑' A : Mat, PMF.uniformOfFintype Mat A *
  (Nat.card {v : Vec 5 Fq // ∀ k : Fin (6 * 256), k.val < 1280 → A.app v k = 0} : ℝ≥0∞) ≤ 2 ^ 256

def bitOf (a : Fq) : Fq := 2⁻¹ * (1 + (root (a * a))⁻¹ * a)
def BitLaw : Prop := ∀ n m : ℕ,
  Eqv (do let a ← Coin.unif (Fin n → Fq)
          pure (a * a, (passing m fun i => (a * a) i ≠ 0).map fun place (i : Fin m) => bitOf (nth a (place i))))
      (do let a ← Coin.unif (Fin n → Fq); let β ← Coin.unif (Fin m → Fin 2)
          pure (a * a, (passing m fun i => (a * a) i ≠ 0).map fun _ (i : Fin m) => ((β i).val : Fq)))
def slotX (β : Fin 23 → Fin 2) : Fq :=
  let top : ℕ := ∑ i ∈ range 10, (nth β (13 + i)).val
  (296 + top : Fq) * (941781 + top + (13 - (∑ i ∈ range 13, (nth β i).val : ℕ)))
def SlotLaw : Prop :=
  Eqv (do let β ← Coin.unif (Fin 2830 → Fin 23 → Fin 2); let a ← Coin.unif (Fin 2830 → Fq)
          let test := fun s => a s ^ 2 * slotX (β s)
          pure (test, (passing 2816 fun s => ¬ IsSquare (test s)).map fun slot (c : Fin 2816) => nth β (slot c)))
      (do let β ← Coin.unif (Fin 2830 → Fin 23 → Fin 2); let a ← Coin.unif (Fin 2830 → Fq); let V ← Coin.unif (Fin 2816 → Fq)
          let test := fun s => a s ^ 2 * slotX (β s)
          pure (test, (passing 2816 fun s => ¬ IsSquare (test s)).map fun _ (c : Fin 2816) (i : Fin 23) =>
            Fin.ofNat 2 ((V c).val / 2 ^ i.val)))
def Carry : Prop := ∀ (d R : Vec 6 Fq) (u : Vec 6 (ZMod 16)),
  let b (i : ℕ) : Vec 6 Fq := fun c => ((R c).val / 2 ^ i % 2 : ℕ)
  let ub (i : ℕ) : Vec 6 Fq := fun c => ((u c).val / 2 ^ i % 2 : ℕ)
  let p (i : ℕ) := ub i + b i - 2 • (ub i * b i)
  let inner := two (fun c h => h = th (d c) / 2 % 4) (b 20) (b 19) (b 20 * b 19) *
    fun c => if th (d c) % 2 = 0 then 1 else b 18 c
  let outer := two (fun c h => h = th (d c) / 8) (b 22) (b 21) (b 22 * b 21) *
    (two (fun c h => th (d c) / 2 % 4 < h) (b 20) (b 19) (b 20 * b 19) + inner)
  let wrap := two (fun c h => th (d c) / 8 < h) (b 22) (b 21) (b 22 * b 21) + outer
  let B (i : ℕ) (last : Vec 6 Fq) := (2 : Fq)⁻¹ • (p i - ub i + b i) + (1 - p i) * last
  (fun c => ((u c).val : Fq)) - (fun c => (((R c).val % 16 : ℕ) : Fq)) + wrap + 16 • B 3 (B 2 (B 1 (B 0 (1 - wrap))))
    = digits d (w1Of d (d + R) u) + 1
def PrepareLaw : Prop := ∀ A : Mat, Eqv (whole Coin.call (prepare A))
  (whole Coin.call (prepare A) >>= fun r => r.2.elim (pure (r.1, none)) fun rd => (fun h => (r.1, some h)) <$> hidden A rd.d)
def KeyLaw : Prop := ∀ A : Mat, Eqv (setup A) (setup A >>= fun r => r.2.elim (pure (r.1, none)) fun _ => do
  let s1 ← box 5 (-4) 8; let s2 ← box 6 (-4) 8; pure (r.1, some (s1, A.app s1 + s2)))
def FinishLaw : Prop := ∀ (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (s : St) (r : Ready Fq) (mu : Bytes),
  Eqv (hidden A r.d >>= fun r' => whole s.hash (finish A t s1 r' mu)) (unset A t s1 s r mu >>= fun c => whole s.hash c.1)
def HopAhead : Prop := ∀ p A rho t s1,
  prob (play p A rho t (realFin A t s1) (wins A rho t)) (fun _ => none) =
  prob (play p A rho t (unset A t s1) (wins A rho t)) (fun _ => none)

def MassLe (A : Mat) (m : ℝ≥0∞) : Prop := ∀ (d : Vec 6 Fq) (w : Vec 6 (ZMod 16)),
  prob (masks >>= fun (lam, lam', xi, u) => pure (decide (w1Of d (xOf A xi (A.app lam - lam') u) u = w)))
    (fun _ => none) ≤ m
def Entropy : Prop := ∃ mass : Mat → ℝ≥0∞, (∀ A, MassLe A (mass A)) ∧
  ∑' A : Mat, PMF.uniformOfFintype Mat A * mass A ≤ 2⁻¹ ^ 1023
def HopMet : Prop := ∀ p A rho t s1 (qH N : ℕ) (m : ℝ≥0∞), Caps p qH N → MassLe A m →
  prob (play p A rho t (unset A t s1) (wins A rho t)) (fun _ => none) ≤
  prob (play p A rho t (draw A s1 (t - A.app s1) 0 (fun _ => none) fun _ => False) (wins A rho t)) (fun _ => none)
    + N * (qH + 3 * N + 4) * m

def UniformView : Prop := ∀ A s1 s2 (swap swap' : ℕ → Prop) s r mu,
  Eqv (Coin.unif (Vec 6 Fq) >>= fun b => draw A s1 s2 0 (fun _ => some b) swap s r mu)
      (Coin.unif (Vec 6 Fq) >>= fun b => draw A s1 s2 0 (fun _ => some b) swap' s r mu)
def HopMask : Prop := ∀ 𝒜 τ, Coin.Pr (keyed 𝒜 (· < τ)) ≤ Coin.Pr (keyed 𝒜 (· < τ + 1))
  + ∑ second, mlwe (box 5 (-16) 31) (box 6 (-64) 127) (toMasks 𝒜 τ second)
def HopAll : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ), (∀ rho A t v, Caps (𝒜 rho A t v) qH N) →
  Coin.Pr (keyed 𝒜 (· < N)) = Coin.Pr (keyed 𝒜 fun _ => True)
def Coupling : Prop := ∀ A s1 s2 s r mu, infNorm s1 ≤ 4 → infNorm s2 ≤ 4 →
  Eqv (draw A s1 s2 0 (fun _ => none) (fun _ => True) s r mu)
      (draw A 0 0 (A.app s1 + s2) (fun _ => none) (fun _ => True) s r mu)

def HopKey : Prop := ∀ 𝒜, Coin.Pr (keyed 𝒜 fun _ => True) =
  Coin.Pr (do let A ← Coin.unif Mat; toKey 𝒜 A (A.app (← box 5 (-4) 8) + (← box 6 (-4) 8)))
def Solves : Prop := ∀ (A : Mat) (t : Vec 6 Fq) (z : Vec 5 Fq) (h : Vec 6 Bool) (o : Out),
  let c := sampleInBall o
  let w1 := fun k => useHint (h k) ((A.app z - scale c fun i => (high (t i) * 2 ^ 13 : Fq)) k)
  infNorm ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t)) ≤ 724481
def HopEnd : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ), (∀ rho A t v, Caps (𝒜 rho A t v) qH N) →
  Coin.Pr (do toKey 𝒜 (← Coin.unif Mat) (← Coin.unif (Vec 6 Fq))) ≤ stmsis (toSis 𝒜) + (qH + 3 * N + 4) ^ 2 / 2 ^ 512
def SisCalls : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ), (∀ rho A t v, Caps (𝒜 rho A t v) qH N) →
  ∀ A t, (toSis 𝒜 A t).Calls (fun _ => true) (qH + 2 * N + 4)

end Gyre.Unfiltered
