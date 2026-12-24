import Rime.Estimates.Proof.HashBytes.Spec
import Rime.Estimates.Repair.Proof.HashBytes.Game
import Rime.Estimates.Repair.Proof.Statement
import Rime.Statement.LiftTrees
/-! # Suites 7 and 11: the claims on the inner game with SHAKE256 on bytes -/
open Rime.Estimates.Recorded Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Encoding Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G}
export Rime.Estimates.Whole (Wired weight)
/-- The wins on bytes are at most the right sides on typed oracles, at the program that toTyped makes of the adversary,
plus the price of inputs of FIPS 204's hash that begin like a prefix. The same price bounds the way back. -/
def Under (C : Coding T) (whole : Bool) (w : ℕ) (E : Notion G) (A : Attacker C) (v : Gains) (N : ℕ)
    (terms : Win → Repair.Attacker T → Gains → ℝ) (tag : Repair.Attacker T → Gains → ℝ) : Prop :=
  let B := (toTyped C whole).run A; let u := v.under (weight whole) 0; let e := heading B u (2 * calls G w N)
  (∀ c, (game C whole (Repair.game T c).last).chance A ≤ terms c B u + e ∧
    (Repair.game T c).chance B ≤ (game C whole (Repair.game T c).last).chance A + e) ∧
  (game C whole (Recorded.game T E).last).chance A ≤ tag B u + e
variable (p : Route)
/-- A claim on bytes, at each row and wire, for the adversaries and gains that meet P. -/
def Each (P : ∀ {G} {T : Signer G} {C : Coding T}, Attacker C → Gains → Prop) : Prop :=
  EachFlags fun ρ _ C' ld x => ∀ w whole A v N, Wired w "rime/flags-65/" → P (C := codeFlags w) A v → Sends Ask.isOra A N →
    Under (codeFlags w) whole (Rest.Share.work ρ) Released A v N (fun c B u => termsFlags p C' x c ld B u N)
      fun B u => termsFlags p C' x .released ld B u N + max 0 (u.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
/-- A quantum adversary on bytes. -/
abbrev Foe (C : Coding T) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Ask C) Ask.Reply (Forgery G)
def Bound : Prop := Each p fun A v => Pos v ∧ v.Bounds Ask.isOra A
def Counted : Prop := Each p fun A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls Ask.isOra (A i) q
def Quantum : Prop := Each p fun {_ _ C} A v => ∃ (F : Foe C) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps Ask.isOra 1 q d h
/-- The game answers a call by one call at the same string, with no draw and no change of state. A whole stream is shown
as it is. -/
def Host : Prop := ∀ G (T : Signer G) (C : Coding T) whole l z s, ∃ m : z.Ans C.L → z.Ans C.L,
  (game C whole l).host (.hash z) s = .ask (.inr z) (fun r => .ret (m r, s)) ∧ (whole → m = id)
/-- toTyped and toRec read no data at a call. -/
def Shape : Prop := ∀ G (T : Signer G), (∀ (C : Coding T) whole, ∃ ans,
    (toTyped C whole).Reads Ask.isOra Call.isOra (fun _ => ()) ans (weight whole)) ∧
  ∃ ans, (toRec T).Reads Call.isOra Call.isOra (fun _ => ()) ans id
/-- The row of the forger in the price of prefixes. -/
def Forger (T : Signer G) (w : ℕ) : Prop := ∀ i,
  Solver ((toRec T).comp (((Moves.moves 0 T).comp (toEufOpen T)).comp (toSigner G.W.identity i))) Call.isOra
  (fun _ => false) (fun A => (toSigner G.W.identity i).run ((toEufOpen T).run ((Moves.moves 0 T).run ((toRec T).run A))))
  (fun _ => ((), (), ())) (fun _ => True) 1 (2 * work G w) False
/-- That row at each row of parameters. -/
def Row : Prop := EachFlags fun ρ W _ _ _ => Forger (Masked.signer ρ W) (Rest.Share.work ρ)
/-- Each layer with a row on typed oracles has one behind toTyped, with no form in the usual model. -/
def Behind : Prop := ∀ G (T : Signer G) (C : Coding T) whole (I Q α D : Type) (R : Q → Type)
  (L : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) I R α) o (data : L.σ → D) ans c (fits : D → Prop) Inv w,
  L.Reads Call.isOra o data ans c → L.Steps Call.isOra (Sum.elim o fun _ => true) Inv w → (∀ s, Inv s → fits (data s)) →
  Solver ((toTyped C whole).comp L) Ask.isOra o (fun A => L.run ((toTyped C whole).run A)) (fun s => ((), data s.2)) (fits ·.2)
    (weight whole (c 1)) (2 * w) False
/-- For an adversary that reads only the bytes that the specification reads, toTyped renames each call x to pt x and reads
its answer back by m. It makes of a quantum adversary A the adversary of the inner game whose tree is A's tree with
its calls so renamed (movedTree), with A's registers, first vector, acts, layers and counts. If A writes each answer
by the code of its type, so does the new adversary. -/
def Lifts : Prop := ∀ G (T : Signer G) (C : Coding T), ∃ (pt : Ask C → Call T) (m : (x : Ask C) → (pt x).Reply → x.Reply),
  (∀ A i, (toTyped C false).run A i = _root_.Rime.Whole.moved pt m (A i)) ∧
  ∀ A : Foe C, let A' : Bound.Foe T := ⟨A.S, A.start, fun i => _root_.Rime.Whole.movedTree pt m (A.tree i)⟩
  A'.shadow = (toTyped C false).run A.shadow ∧ ∀ q d h, (A.Caps Ask.isOra 1 q d h → A'.Caps Call.isOra 1 q d h) ∧
    ∀ enc (code : (β : Type) → β → A.S.V), (∀ y a, enc (.hash (.o y)) (C.fill (C.sort y) a 0) = code _ a) →
      (∀ rho a, enc (.hash (.a rho)) a = code _ a) → A.Usual Ask.isOra enc q d h → A'.Usual Call.isOra (fun x => code x.Reply) q d h
/-- Each row has a world and a wire that meet the premises. -/
def Met : Prop :=
  ∀ ρ ∈ rows, ∃ W C' ld w, Bound.Fit (G := Masked.setting ρ W) C' ld ∧ Wired (G := Masked.setting ρ W) w "rime/flags-65/"
/-- A uniform stream gives each input's law, fill gives its answer back, and each of the 35 prefixes has an input. -/
def Laws : Prop := EachFlags fun ρ W _ _ _ => ∀ w : Wire (Masked.setting ρ W), Wired w "rime/flags-65/" → let C := codeFlags w
  (∀ z : Ora (Masked.signer ρ W), (∀ rho, z ≠ .a rho) → (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law) ∧
  (∀ (z : Ora (Masked.signer ρ W)) a r, (∀ rho, z ≠ .a rho) → C.reading (stream (C.fill z a r)) z = a) ∧
  ∀ k < 35, ∃ z l, C.Own z ∧ C.code z = frame (head k) l
/-- A typed input and a call of FIPS 204's hash at its string read one value of SHAKE256. -/
def Shared : Prop := ∀ G (T : Signer G) (C : Coding T),
  (∀ x : Point G, ∃ k k', C.text (.h x) = .ask (.o (input C.w x)) k ∧ C.text (.f (input C.w x)) = .ask (.o (input C.w x)) k') ∧
  ∀ x : T.P, ∃ k k', C.text (.s x) = .ask (.o (C.input x)) k ∧ C.text (.f (C.input x)) = .ask (.o (C.input x)) k'
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p ∧ Host ∧ Shape ∧ Row ∧ Behind ∧ Lifts ∧ Laws ∧ Met ∧ Shared ∧ OneToOne
def Claims : Prop := Through Bound.tested
end Rime.Estimates.Repair.Whole
