import Cost.Statement.RangeKeys
import Cost.Proof.Nilas.Keys
import Cost.Proof.Nilas.Sampler
import Cost.Proof.Nilas.Laws
/-! # Range keys on the machine: codes, ports and the way values are held -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
variable {F : Form}

class Fine (F : Form) : Prop where out : F.Ok
/-! ## Settings that share the sizes of a form -/
/-- The ranges of `Form.Ok`, with up to `2^512` names of sessions. -/
class Roomy (F : Form) : Prop where
  out : F.r ∈ rows ∧ 1 ≤ F.N ∧ F.N ≤ 128 ∧ F.U ≤ 2 ^ 512 ∧ F.n ≤ F.r.cap ∧ F.Λ ≤ 2 ^ 13 ∧ F.ks ≤ 2 ^ 13 ∧ F.ny < 2 ^ 13 ∧ F.L < 2 ^ 16 ∧ F.pre.length ≤ 90
instance [h : Fine F] : Roomy F := ⟨let ⟨a, b, c, d, e⟩ := h.out; ⟨a, b, c, d.le.trans (Nat.pow_le_pow_right two_pos (by decide)), e⟩⟩
/-- A corrupt set, identity keys, and a string of vouches that ends in the terms or in fixed bytes. -/
structure View (F : Form) where
  (C : Finset (Fin F.N)) (Γ : SigScheme Bytes fun _ => Out) (str : PK → Bytes → Bytes) (suf : Option Bytes)
  (spec : ∀ pk terms, str pk terms = F.pre ++ pk.encode ++ suf.getD terms)
abbrev View.G (V : View F) : Setting := ⟨F.N, F.U, F.n, F.r.B, F.Λ, F.ks, F.ny, F.r.b, F.r.R, V.C, F.r.share, F.r.nonce, V.Γ, V.str⟩
abbrev Form.view (F : Form) : View F := ⟨F.C, stock F.L, fun pk terms => F.pre ++ pk.encode ++ terms, none, fun _ _ => rfl⟩
example : F.view.G = F.G := rfl
variable {G : Setting}
/-- `H` alone, with answers of 2,050 bits. -/
def bare (g : ℕ) : Oracles :=
  { Z := Empty, V := fun _ => Unit, query := ⟨nofun⟩, query_inj := nofun, answer_inj := nofun, ρ := 2050, g, hash_fits := le_rfl, fits := nofun }
theorem bare_toll (g n : ℕ) : (bare g).toll n = toll g n := by simp only [Oracles.toll, bare, toll]
theorem toll_mono (g : ℕ) {a b : ℕ} (h : a ≤ b) : toll g a ≤ toll g b := Nat.mul_le_mul_left _ (by have := Nat.div_le_div_right (c := 1088) h; omega)
theorem toll_ge (g n : ℕ) : (bare g).fix + (bare g).slope * n ≤ toll g (n + 1088) + n := by
  have := (bare g).slope_le n
  simp only [toll, bare, Oracles.fix] at *
  rw [show (n + 1088) / 1088 = n / 1088 + 1 by omega]; simp only [Nat.mul_add] at *; omega
theorem run_library (g more) (c : Code) : run (library g more) c = run lib c := by
  induction c with
  | pair f g ih ih' | comp f g ih ih' | serve f g ih ih' => funext v; simp only [run, ih, ih']
  | ite c t e ih ih' ih'' => funext v; simp only [run, ih, ih', ih'']
  | loop c ih => funext v; simp only [run, ih]
  | draw j | keep j => funext v; cases j <;> rfl
  | _ => rfl
/-- Calls go by their codes, replies have at most `2^17` bits, and a call is charged its toll. -/
def wire {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (g : ℕ) (more : Val → ℕ) : Port Q' R' where
  call x u := u = .inl (code x)
  reply x r w := w = code r ∧ w.size ≤ 2 ^ 17
  fee x := toll g (code x).size + more (code x)
/-- Programs on `H` alone, on a port whose calls of `H` have the same code. -/
def onH {Q' β : Type} {R' : Q' → Type} (h : Bytes → Prog Q' R' Out) {g : ℕ} (p : Prog (bare g).Q (bare g).R β) : Prog Q' R' β :=
  p.via fun | .inl y => h y | .inr e => e.elim
theorem onH_hash {Q' β : Type} {R' : Q' → Type} (h : Bytes → Prog Q' R' Out) (g : ℕ) (p : P β) : onH h (p.via (bare g).hash) = p.via h :=
  (Common.via_via ..).trans (congrArg (Prog.via · p) (funext fun y => Sim.bind_ret _))

/-! ## The needs of the steps -/
instance : Data (Request G) := ⟨fun r => code (r.msg, r.mu, r.sum)⟩
abbrev Asked (F : Form) := Need F.G ⊕ Party F.G × Bytes
/-- The code of a need. A call of `H` has the code that it has below. -/
def asked : Asked F → Val
  | .inl (.hash x) => code (0, x) | .inl (.commit e op) => code (1, e, op) | .inl (.test e op) => code (2, e, op) | .inl (.sealed e) => code (3, e)
  | .inl (.points e) => code (4, e) | .inl (.spare e l) => code (5, e, l) | .inl (.openings κ π w l) => code (6, κ, π, w, l)
  | .inl (.response κ π v l c) => code (7, κ, π, v, l, c) | .inr y => code (8, y)
instance : ∀ x : Need G, Data x.Ans := fun x => by cases x <;> infer_instance
instance : ∀ x : Asked F, Data (RangeKeys.Below F.G x) | .inl y => inferInstanceAs (Data y.Ans) | .inr _ => inferInstanceAs (Data (Option Sig))
def Brief (W : ℕ) (v : ℕ) (r : Request G) : Prop := v < 2 ^ 13 ∧ (code r.msg).size ≤ W ∧ r.mu.length = 64
/-- What the host makes sure of before it asks, and what it gets back. -/
def Sure (W : ℕ) : Asked F → Prop
  | .inl (.openings _ π w _) => Tidy π.deal ∧ ∀ x ∈ w, Brief W x.1 x.2
  | .inl (.response _ π v _ c) => Tidy π.deal ∧ v < 2 ^ 13 ∧ ∀ k, (code (c k)).size ≤ 5
  | .inr y => (code y.2).size ≤ W | _ => True
/-- The bits of a value for the adversary. -/
abbrev wide (F : Form) : ℕ := (F.N + 1) * (F.Λ + 2) * 2 ^ 18
theorem wide_min : 2 ^ 17 ≤ wide F := le_trans (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_left 1 F.N) (Nat.le_add_left 2 F.Λ)))
def Good : (x : Asked F) → RangeKeys.Below F.G x → Prop
  | .inl (.spare ..), r => Little 24 r.2.1 | .inr _, r => (code (α := Option Sig) r).size ≤ wide F | _, _ => True
/-- The prices of needs: `γ` for a permutation of `H`, `φ` for one lot, `φ'` for the points of a lot, `ψ` for the `D` lots of a key or nonce, and `σ` for a signature. -/
structure Fees where (γ φ φ' ψ σ : ℕ)
def needPort (F : Form) (W : ℕ) (y : Fees) : Port (Asked F) (RangeKeys.Below F.G) where
  call x u := u = .inl (asked x) ∧ Sure W x
  reply x r w := w = code r ∧ Good x r
  fee | .inl (.hash x) => toll y.γ (code (0, x)).size | .inl (.points _) => y.φ' | .inl (.openings ..) | .inl (.response ..) => y.ψ
      | .inl _ => y.φ | .inr _ => y.σ

/-- The corrupt set and the end of the string, as data. -/
def told (V : View F) (u : Val) : Prop := asSet V.C u.fst ∧ u.snd = code V.suf ∧ (code V.suf).size ≤ 2 ^ 12
def ctx (V : View F) (a : Rho × Mat) (u : Val) : Prop := world a u.fst ∧ told V u.snd
/-- The needs alone, in any setting. -/
def needed : Need G → Val
  | .hash x => code (0, x) | .commit e op => code (1, e, op) | .test e op => code (2, e, op) | .sealed e => code (3, e)
  | .points e => code (4, e) | .spare e l => code (5, e, l) | .openings κ π w l => code (6, κ, π, w, l) | .response κ π v l c => code (7, κ, π, v, l, c)
def Ready (W : ℕ) : Need G → Prop
  | .openings _ π w _ => Tidy π.deal ∧ ∀ x ∈ w, Brief W x.1 x.2 | .response _ π v _ c => Tidy π.deal ∧ v < 2 ^ 13 ∧ ∀ k, (code (c k)).size ≤ 5 | _ => True
def Met : (x : Need G) → x.Ans → Prop | .spare .., r => Little 24 r.2.1 | _, _ => True
def stepPort (G : Setting) (W : ℕ) (y : Fees) : Port (Need G) Need.Ans where
  call x u := u = .inl (needed x) ∧ Ready W x
  reply x r w := w = code r ∧ Met x r
  fee | .hash x => toll y.γ (code (0, x)).size | .points _ => y.φ' | .openings .. | .response .. => y.ψ | _ => y.φ

/-- A map from labels and openings to the keys of a table. -/
structure Keying (G : Setting) where
  (key : Label G × (Fin 17 → Fq) → Val) (inj : Injective key) (small : ∀ y, (key y).size ≤ 1000) (c : Code) (short : c.size ≤ 2 ^ 10)
  (ev : ∀ y, Ev lib (code y) () (fun _ w => w = key y) c (2 ^ 16))
instance (K : Keying G) : Sized K.c (2 ^ 10) := ⟨K.short⟩
def Keying.plain [h : Roomy F] (V : View F) : Keying V.G := ⟨code, fun _ _ => code_inj, fun y => by
  obtain ⟨-, -, hN, hU, -, hΛ, -⟩ := h.out
  have := Nat.size_le.2 (y.1.1.isLt.trans_le hU); have := Nat.size_le.2 (show y.1.2.1.val < 2 ^ 7 from y.1.2.1.isLt.trans_le hN); have := Nat.size_le.2 (y.1.2.2.isLt.trans_le hΛ)
  have : (code y.2).size ≤ 426 := (Small.out y.2).trans (by decide +kernel)
  change y.1.1.val.size + 1 + (y.1.2.1.val.size + 1 + (y.1.2.2.val.size + 1) + 1) + 1 + (code y.2).size + 1 ≤ _; omega,
  .id, by decide, fun _ => ⟨_, _, rfl, rfl, by decide⟩⟩

/-! ## The state of the game -/
/-- A challenge with its charges. -/
def charged : Rep (Fin 256 → ℤ) := fun c w => ball c w.fst ∧ Short.dues (ShortLived.charge c) w.snd
def process (W : ℕ) : Rep (Process G) := fun p w => table asCode p.got w.fst ∧ (w.snd.fst = code p.deal ∧ ∀ d ∈ p.deal, Tidy d) ∧
  (w.snd.snd.fst = code p.plan ∧ ∀ π ∈ p.plan, Tidy π.deal) ∧ w.snd.snd.snd.fst = code p.t ∧
  (table asCode p.req w.snd.snd.snd.snd.fst ∧ ∀ v, ∀ r ∈ p.req v, Brief W v r) ∧
  (table (maybe charged) p.known w.snd.snd.snd.snd.snd ∧ ∀ v, p.known v ≠ none → v < 2 ^ 13)
def state (W : ℕ) : Rep (State G) := fun s w => table asCode (fun e : Fin G.U × Party G => s.dealt e.1 e.2) w.fst ∧
  table (process W) (fun e : Fin G.U × Party G => s.proc e.1 e.2) w.snd.fst ∧ asSet s.vouched w.snd.snd
theorem state_empty (W : ℕ) : state W (State.empty : State G) (num 0) :=
  ⟨fun _ => by simp [get_zero, State.empty, asCode, code, Val.fst], fun _ => by
    rw [show (num 0).snd.fst = num 0 from rfl, get_zero]
    exact ⟨fun _ => get_zero _, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, ⟨fun _ => get_zero _, fun _ => nofun⟩, fun _ => get_zero _, fun _ h => absurd rfl h⟩,
    asSet_zero (by simp [State.empty])⟩
/-- The state, with the corrupt set and the end of the string in a cell of the set of vouches that no key reaches. -/
def full (V : View F) (W : ℕ) : Rep (State V.G) := fun s w => table asCode (fun e : Fin F.U × Fin F.N => s.dealt e.1 e.2) w.fst ∧
  table (process W) (fun e : Fin F.U × Fin F.N => s.proc e.1 e.2) w.snd.fst ∧ asSet s.vouched w.snd.snd ∧ told V w.snd.snd.fst
theorem full.state {V : View F} {W s w} (h : full V W s w) : state W s w := ⟨h.1, h.2.1, h.2.2.1⟩
theorem full_of {V : View F} {W s w u} (h : state W s w) (h' : told V u) : full V W s (pair w.fst (pair w.snd.fst (pair u w.snd.snd.snd))) :=
  ⟨h.1, h.2.1, fun x => h.2.2 x, h'⟩
/-- The steps of the host for a move, where moves have at most `W` bits. -/
def hostFee (F : Form) (W : ℕ) (y : Fees) : ℕ :=
  ((F.N + 2) * F.Λ + 2 ^ 6) * y.φ + F.Λ * y.φ' + y.ψ + y.σ + 4 * toll y.γ (W + 2 ^ 15) + (F.N + 2) * F.Λ * 2 ^ 24 + 2 ^ 41 + 2 ^ 12 * W
def signFee (g L W : ℕ) : ℕ := L * (2 ^ 30 + 4 * toll g (2 ^ 13)) + 2 ^ 29 + 4 * toll g (W + 2 ^ 15) + 2 ^ 4 * W
end Cost.Range
