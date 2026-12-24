import Cost.Proof.Flurry.Certify
import Cost.Proof.Leak.Plan
import Flurry.Proof.SampledGame
/-! # Flurry on the machine: the parts of the proof -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Circuit Shape
open Common.Ladder (Written)
open Cost.Range (onH bare)
variable (F : Form) [Fine F]

/-! ## The steps, for any code of the secret parts -/
def early : Call F.G → Prop | .commit _ | .reveal .. | .answer .. | .give .. | .take .. => False | _ => True
/-- On (the code of the call, the world, the public states, the secret state). -/
def StepCode (kinds : Call F.G → Prop) (z : ℕ) : Prop := ∀ k : Codes, Made (z + 32 * k.light + k.heavy) fun c =>
  ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ', Parts d J S k W η φ φ' →
  ∀ n (a : Rho × Mat) u m v s w x, n < 2 ^ 66 → kinds x → Tame x → (code x).size ≤ W → world a u → memory W n m v → S n m s w →
    Ex lib 0 J (pair (code x) (pair u (pair v w))) ((_root_.Flurry.step d a.1 a.2 x).run (m, s))
      (fun y z => sized (α := x.Reply) (2 ^ 23) y.1 z.fst ∧ memory W (n + 1) y.2.1 z.snd.fst ∧ S (n + 1) y.2.1 y.2.2 z.snd.snd) c (stepFee F.N W η φ φ' - 2 ^ 10)
/-- The guards cost a few reads of the public states. -/
def GuardCode : Prop := ∀ k : Codes, ∃ k' : Codes, k'.light ≤ k.light + 700 ∧ k'.heavy ≤ k.heavy + 2000 ∧
  ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ', Parts d J S k W η φ φ' →
    Parts (_root_.Flurry.guard d) J S k' W η (φ + 16 * big W) (φ' + 16 * big W)

/-! ## The parties' code -/
variable {F}
/-- The code `ask` makes the calls `lo` of `H` and of the further oracles. -/
def Asking {Q : Type} {R : Q → Type} (J : Port Q R) (lo : (x : Bytes ⊕ Own F.G) → Prog Q R (Plain F.G x)) (ask : Code) (γ : ℕ) : Prop :=
  ∀ x, Ex lib 0 J (code x) (lo x) (fun r w => w = code r ∧ w.size ≤ 2 ^ 17) ask (toll γ ((code x).size + 3) + long γ (code x) + (code x).size + 10)
def toLow {Q : Type} {R : Q → Type} (lo : (x : Bytes ⊕ Own F.G) → Prog Q R (Plain F.G x)) : (x : Bytes ⊕ GIn F.G) → Prog Q R (_root_.Flurry.Low F.G x)
  | .inl y => lo (.inl y) | .inr x => lo (.inr (.g x))
def hashFee (γ j : ℕ) : ℕ := 2 * toll γ (j + 2 ^ 10) + 140 * γ + 2 ^ 5 * j + 2 ^ 16
variable (F)
/-- With the named rows of keys (`p = none`), or with a table `p` of keys for honest pairs. The start runs on (the world, the code of `p`). -/
def RealCode (named : Bool) : Prop := ∀ ask : Code, ∃ (k : Codes) (start : Code) (S : Mat → Rep (Secrets F.G)),
  k.light ≤ 2 ^ 12 + 8 * ask.size ∧ k.heavy ≤ 2 ^ 20 + 32 * ask.size ∧ start.size ≤ 1000 ∧
  (∀ (a : Rho × Mat) u (p : Party F.G → Party F.G → PairKey), world a u →
    Ev lib (pair u (code p)) ⟨if named then Mem.named else (pairKey · p), 0, 0, 0⟩ (S a.2) start (2 ^ 22)) ∧
  ∀ (Q : Type) (R : Q → Type) (J : Port Q R) lo γ A W, Asking J lo ask γ →
    Parts ((real A).via (toLow lo)) J (fun _ _ => S A) k W (hashFee γ) (2 ^ 37 + (F.N + 1) * hashFee γ (2 * big W)) (hashFee γ (2 * big W))

/-! ## The simulator -/
variable {F}
def redrawAct {Q σ α : Type} {R : Q → Type} (f : Sampler) (p : Act σ R α) : Act σ R α := OptionT.mk fun s => redraw f (p.run s)
def redrawn {Q σ : Type} {R : Q → Type} (f : Sampler) (c : _root_.Flurry.Code F.G σ R) : _root_.Flurry.Code F.G σ R where
  g := c.g
  h := c.h
  note := c.note
  offer m grp i := redrawAct f (c.offer m grp i)
  «open» m o k := redrawAct f (c.open m o k)
  keep m κ k r g s := redrawAct f (c.keep m κ k r g s)
  enter m κ k r g s v := redrawAct f (c.enter m κ k r g s v)
  commit m k := redrawAct f (c.commit m k)
  reveal m τ k a ct := redrawAct f (c.reveal m τ k a ct)
  answer m τ k a ct g e β := redrawAct f (c.answer m τ k a ct g e β)
  give m k j x := redrawAct f (c.give m k j x)
  take m k j x tag := redrawAct f (c.take m k j x tag)
/-- The leak machine below the simulator. -/
def hinting : (x : Bytes ⊕ Ask) → Leak.Mem → P (Two (fun _ => Out) (fun _ => Option Pair) x × Leak.Mem)
  | .inl y, s => (·, s) <$> call y | .inr x, s => sample (Leak.hintBy x s)
def sisCode (f : Sampler) (τ : ℕ) (A : Mat) (t : Vec 6 Fq) : _root_.Flurry.Code F.G (Kept F.G) (Plain F.G) := redrawn f (_root_.Flurry.guard (sim A (solo (target A t τ))))
def keyCode (f : Sampler) (τ : ℕ) (A : Mat) (t : Vec 6 Fq) : _root_.Flurry.Code F.G (Kept F.G × Leak.Mem) (Plain F.G) :=
  (redrawn f (_root_.Flurry.guard (sim A (leaking A τ t)))).under (Nilas.beside Own.Ans hinting)
abbrev cellTable : Shape := Shape.table (num 0) (Range.padded 23)
abbrev twin : Shape := node form (node cellTable (known (num 0)))
/-- The number in a context. Cells are written only where it has at most 513 bits. -/
def Label.name {G : Setting} : Label G → Val | .piece h _ => code h | .token k _ => code k
/-- The two tables that queries read, after at most `n` writes to each. -/
def Tabled (n : ℕ) (K : Kept F.G) (w : Val) : Prop := ∃ tbl x t rest T, w = pair (pair tbl x) (pair t rest) ∧ Tbl n T tbl ∧
  (∀ y, K.set y = (T.lookup y).map (·.1)) ∧ table asCode K.cells t ∧ (∀ key : Val, (Range.padded 23).Holds (t.get key.path)) ∧
  (∀ y, K.cells y ≠ none → (Label.name y.1).nat < 2 ^ 513) ∧ cellTable.Writes keyBits (num 0) t (n * 2 ^ 18)
/-- Code for a simulator `c A t` whose state holds `kept`. `S A t w₀ n₀` also counts the writes since the value `w₀` at step `n₀`. The start runs on (the world,
the vector `t`, a value that holds the rest of the state), and the last three codes read what the solvers need at the end. -/
def Simulates {σ υ : Type} (c : Mat → Vec 6 Fq → _root_.Flurry.Code F.G σ (Plain F.G)) (kept : σ → Kept F.G) (first : υ → σ) (U : Rep υ) (φ : ℕ) : Prop :=
  (∀ A t s, (∀ y, (c A t).h y s = readH (fun y => call (R := Plain F.G) (.inl y)) y (kept s)) ∧ ∀ x, (c A t).g x s = readG x (kept s)) ∧
  ∃ (k : Codes) (start good plant : Code) (S : Mat → Vec 6 Fq → Val → ℕ → ℕ → Mem F.G → Rep σ),
  k.light ≤ 2 ^ 13 ∧ k.heavy ≤ 2 ^ 21 ∧ start.size ≤ 1000 ∧ good.size ≤ 100 ∧ plant.size ≤ 100 ∧
  (∀ (a : Rho × Mat) u t v e z, world a u → vec 6 t v → U e z → Ev lib (pair u (pair v z)) (first e) (S a.2 t (num 0) 0 0 .empty) start 1000) ∧
  (∀ A t w₀ n₀ n m s w, S A t w₀ n₀ n m s w → Tabled n (kept s) w ∧ n₀ ≤ n ∧ twin.Writes keyBits w₀ w ((n - n₀) * (2 ^ 20 - 2 ^ 10) + 8) ∧ S A t w n n m s w ∧
    Ev lib w (kept s).Good (sized 2) good 100 ∧ ∀ kid, Ev lib (pair (code kid) w) (((kept s).plant kid).map (·.1)) (sized 70) plant 2000) ∧
  ∀ g A t w₀ n₀ W, Parts (c A t) (wire (Plain F.G) g (long g)) (S A t w₀ n₀) k W (hashFee g)
    (φ + (2 * F.N + 4) * hashFee g (2 * big W) + 2 ^ 8 * (F.N + 1) * big W) (hashFee g (2 * big W) + 2 ^ 5 * big W)
variable (F)
def SimCode : Prop := ∃ f : Sampler, f.Near (1 / 2 ^ 512) ∧ (∀ (β : Type) [Finite β] (χ : PMF β), f β χ = χ) ∧ ∀ τ < F.U,
  Simulates (sisCode (F := F) f τ) id (fun _ : Unit => .empty) (fun _ _ => True) (2 ^ 41) ∧
  Simulates (keyCode (F := F) f τ) Prod.fst (fun e : Leak.Mem => (.empty, e)) Leak.mem (2 ^ 45)
/-- The redrawn steps are the steps of the redrawn code, and the simulator's calls for hints are small. -/
def SimLaws : Prop := (∀ (f : Sampler) (Z : Type) (V : Z → Type) A (core : Core F.G V), (∀ y, redraw f (core.h y) = core.h y) → ∀ rho x s,
    redraw f ((_root_.Flurry.step (_root_.Flurry.guard (sim A core)) rho A x).run s) = (_root_.Flurry.step (redrawn f (_root_.Flurry.guard (sim A core))) rho A x).run s) ∧
  ∀ E (𝒜 : Player F.G (Forgery F.G)) qS qD v τ, Sends 𝒜 qS qD v → Leak.Capped (toLeak E 𝒜 τ) v

/-! ## The set-up and the last checks -/
/-- On (the code of the move, the desk, the server's state). -/
def FrontCode (strict : Bool) : Prop := ∀ core look head extra : Code, Made (2 ^ 17 + 3 * (core.size + look.size + head.size) + 5 * extra.size) fun c =>
  ∀ (Q τ : Type) (R : Q → Type) (J : Port Q R) (X : Server F R τ) T W γ s σ κ, Serves X J T core look head extra W γ s σ κ → 2 ^ 16 ≤ W →
  ∀ n ek own d v t w (x : Step F), n + 1 < 2 ^ 66 → ¬ x.isHash → Neat x → Brief W x → Laid W n ek own d v → T n t w →
    Ex lib 0 J (pair (code x) (pair v w)) (((host (strings F.G F.kit) strict ek own x).run d).serve X.host t)
      (fun y z => sized (α := x.Reply) (wide F) y.1.1 z.fst ∧ Laid W (n + 2) ek own y.1.2 z.snd.fst ∧ T (n + 2) y.2 z.snd.snd) c
      (frontFee F.N W γ s σ κ + if isList x then F.N ^ 2 * (σ + κ + 2 ^ 23) else 0)
/-- The test of the certificate, on (the code of the output, the desk, the server's state). It leaves the server's state as it is. -/
def CertifiedCode : Prop := ∀ look : Code, Made (2 ^ 16 + 4 * look.size) fun c =>
  ∀ (Q τ : Type) (R : Q → Type) (J : Port Q R) (X : Server F R τ) T core head extra W γ s σ κ, Serves X J T core look head extra W γ s σ κ →
  ∀ n B ek own d v t w m (o : Output F.G (stock F.L) m), (code o).size ≤ B → Laid B n ek own d v → T n t w →
    Ex lib 0 J (pair (code o) (pair v w)) (((certified (strings F.G F.kit) o).run d).serve X.host t)
      (fun y z => sized 2 (y.1.1.isSome : Prop) z.fst ∧ Laid B (n + 1) ek own y.1.2 z.snd ∧ y.2 = t) c (frontFee F.N B γ 0 0 0)
abbrev seenRead : Rep Read := both (sized 514) (both w1vec ball)
def readFee (η : ℕ → ℕ) (B : ℕ) : ℕ := 2 ^ 31 + 16 * η (B + 2 ^ 15) + 2 ^ 6 * B
variable {F}
/-- The tests of `Strong.readingAll` before its event is read, with the hash `h`. -/
def checks {M : Type → Type 1} [Monad M] (h : Bytes → M Out) {m : ℕ} (f : Strong.Many F.G m) : M ((Fin f.m → Prop) × (Fin f.m → Read)) := do
  let ok ← each f.m fun i => verify h f.pk f.msg (f.sig i)
  let x ← each f.m fun i => recompute h f.pk f.msg (f.sig i)
  pure (ok, x)
variable (F)
/-- On (the code of the output, the secret state): the tests with the parties' calls of `H`, which are noted. -/
def ChecksCode : Prop := ∀ k : Codes, Made (2 ^ 17 + k.light) fun c =>
  ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ', Parts d J S k W η φ φ' →
  ∀ γ, (∀ j, η j + η (j + 600) + 2 ^ 15 ≤ toll γ j) → ∀ n mem s w m (o : Output F.G (stock F.L) m), S n mem s w →
    Ex lib 0 J (pair (code o) w) (checks d.callH o.f s) (both (both (table (sized 2)) (table seenRead)) (S n mem)) c ((o.f.m + 1) * readFee (toll γ) (code o).size + 1)
/-- The same on `H` alone. -/
def PlainChecks : Prop := Made (2 ^ 16) fun c => ∀ γ m (o : Output F.G (stock F.L) m),
  Ex lib 0 (bare γ).port (code o) (checks (bare γ).hash o.f) (both (table (sized 2)) (table seenRead)) c ((o.f.m + 1) * readFee (toll γ) (code o).size)
/-- The algorithms of the KEM on `H` alone. -/
def KitCode : Prop := ∀ γ t, F.kit.Within γ t → let up {α : Type} (p : P α) := p.via (bare γ).hash
  Ex lib 0 (bare γ).port (num 0) (up F.kit.kem.keygen) (fun y w => w = code y ∧ Small y.1 ∧ Small y.2) F.kit.gen t ∧
  (∀ e, Small e → Ex lib 0 (bare γ).port (code e) (up (F.kit.kem.encaps e)) (fun y w => w = code y ∧ Small y.1) F.kit.enc t) ∧
  ∀ dk c, Small dk → Small c → Ex lib 0 (bare γ).port (code (dk, c)) (up (F.kit.kem.decaps dk c)) asCode F.kit.dec t

/-! ## The programs -/
abbrev extent : ℕ := 2 ^ 25 + 8 * (F.kit.gen.size + F.kit.enc.size + F.kit.dec.size)
def Outer (β I' α' : Type) [Data β] [Data I'] [Data α'] [Nonempty α'] (M : Reduction) (g t : ℕ) {w : ℕ} (A : Rival F w) (x : Caps) (n b : ℕ) : Prop :=
  ∀ ζ, Monotone ζ → let E := library g (beside g ζ)
    Runs (Beyond F.G β) E M I' α' A (steps F w g t x + n * ζ b) Sum.isLeft 1 fun s =>
      Quickly F (Beyond F.G β) g E M s ∧ Passes g E M (known (num 0)) (List.range 7) (node (known (num 0))) s
def EufProgram : Prop := ∀ p : Party F.G, ∃ M : Reduction, M.size ≤ extent F ∧ ∀ g t w x (A : Rival F w), F.kit.Within (4 * g + 2 ^ 17) t → Capped A x →
  Outer F Sig Instance (Bytes × Sig) M g t A x (x.qS + x.l * F.N ^ 2) (2 * x.W + 2 ^ 20) ∧ (stock F.L).euf World.rom.env (toEuf (strings F.G F.kit) A p) ≤
    (realm F.G).euf65 false F.L ((around (Beyond F.G Sig) (library g (beside g 0)) M Instance (Bytes × Sig)).run A)
def KemProgram : Prop := ∀ y : Party F.G × Party F.G, ∃ M : Reduction, M.size ≤ extent F ∧ ∀ g t w x (A : Rival F w), F.kit.Within (4 * g + 2 ^ 17) t → Capped A x →
  Outer F PairKey Challenge Prop M g t A x (F.N * (x.qS + x.l * F.N)) (2 ^ 16) ∧ F.kit.kem.cca World.rom.env (toKem (strings F.G F.kit) A y) ≤
    (F.kit.among F.G).cca (realm F.G).env ((around (Beyond F.G PairKey) (library g (beside g 0)) M Challenge Prop).run A)
def MsisProgram : Prop := ∃ M : Reduction, M.size ≤ extent F ∧ ∀ g t w x (A : Rival F w), F.kit.Within (4 * g + 2 ^ 17) t → Capped A x → let E := library g (long g)
  (Runs (Plain F.G) E M (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A (steps F w g t x) (fun _ => true) 1 fun s =>
    Quickly F (Plain F.G) g E M s ∧ Passes g E M (known (num 0)) (List.range 7) id s) ∧
  World.rom.msis65 (Strong.toMsis (toIdeal (strings F.G F.kit) A)) ≤ (realm F.G).msis65 ((around (Plain F.G) E M (Rho × Mat) _).run A)
end Cost.Flurry
