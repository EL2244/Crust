import Rime.Model.HashBytes
import Rime.Proof.Bound.Statement
import Rime.Statement.LiftTrees
open Common.Hop Rime.Bound Rime.Recorded
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Common Rime.Encoding Rime.Bound Rime.Keygen
variable {G : Setting} {T : Signer G}
def Wired (w : Wire G) (pre : String) : Prop := w.Fits ∧ (∀ x, (w.ct x).length = 1568) ∧ w.pre = pre
def WiredMasked (w : Wire G) : Prop := w.Fits ∧ (∀ x, (w.ct x).length = 1568) ∧ MaskedForm w.pre
def weight (whole : Bool) (k : ℕ) : ℕ := if whole then k + 1 else k
def Under (C : Coding T) (whole : Bool) (w : ℕ) (E : Notion G) (A : Attacker C) (v : Gains) (N : ℕ)
    (terms : Win → Rime.Attacker T → Gains → ℝ) (tag : Rime.Attacker T → Gains → ℝ) : Prop :=
  let B := (toTyped C whole).run A; let u := v.under (weight whole) 0; let e := heading B u (2 * calls G w N)
  (∀ c, (game C whole (Rime.game T c).last).chance A ≤ terms c B u + e ∧
    (Rime.game T c).chance B ≤ (game C whole (Rime.game T c).last).chance A + e) ∧
  (game C whole (Recorded.game T E).last).chance A ≤ tag B u + e
def Each (P : ∀ {G} {T : Signer G} {C : Coding T}, Attacker C → Gains → Prop) : Prop :=
  (EachOpen fun ℓ _ C' ld x => ∀ w whole A v N, Wired w "rime/open-65/" → P (C := codeOpen w) A v → Sends Ask.isOra A N →
    Under (codeOpen w) whole (Sess.work ℓ) Opened A v N (fun c B u => termsOpen solvers C' x c ld B u N)
      fun B u => termsOpen solvers C' x .released ld B u N) ∧
  EachMasked fun ρ _ C' ld x => ∀ w whole A v N, WiredMasked w → P (C := codeMasked w) A v → Sends Ask.isOra A N →
    Under (codeMasked w) whole (Share.work ρ) Released A v N (fun c B u => termsMasked solvers C' x c ld B u N)
      fun B u => termsMasked solvers C' x .released ld B u N + max 0 (u.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
abbrev Foe (C : Coding T) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Ask C) Ask.Reply (Forgery G)
def Bound : Prop := Each fun A v => Pos v ∧ v.Bounds Ask.isOra A
def Counted : Prop := Each fun A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls Ask.isOra (A i) q
def Quantum : Prop := Each fun {_ _ C} A v => ∃ (F : Foe C) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps Ask.isOra 1 q d h
def Host : Prop := ∀ G (T : Signer G) (C : Coding T) whole l z s, ∃ m : z.Ans C.L → z.Ans C.L,
  (game C whole l).host (.hash z) s = .ask (.inr z) (fun r => .ret (m r, s)) ∧ (whole → m = id)
def Shape : Prop := ∀ G (T : Signer G), (∀ (C : Coding T) whole, ∃ ans,
    (toTyped C whole).Reads Ask.isOra Call.isOra (fun _ => ()) ans (weight whole)) ∧
  ∃ ans, (toRec T).Reads Call.isOra Call.isOra (fun _ => ()) ans id
def Forger (T : Signer G) (w : ℕ) : Prop := ∀ i, Solver ((toRec T).comp ((Shell.toEuf T).comp (toSigner G.W.identity i))) Call.isOra
  (fun _ => false) (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run ((toRec T).run A))) (fun _ => ((), (), ())) (fun _ => True) 1
  (2 * work G w) False
def Row : Prop := (EachOpen fun ℓ W _ _ _ => Forger (Open.signer ℓ W) (Sess.work ℓ)) ∧
  EachMasked fun ρ W _ _ _ => Forger (Masked.signer ρ W) (Share.work ρ)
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
  (∀ A i, (toTyped C false).run A i = moved pt m (A i)) ∧
  ∀ A : Foe C, let A' : Bound.Foe T := ⟨A.S, A.start, fun i => movedTree pt m (A.tree i)⟩
  A'.shadow = (toTyped C false).run A.shadow ∧ ∀ q d h, (A.Caps Ask.isOra 1 q d h → A'.Caps Call.isOra 1 q d h) ∧
    ∀ enc (code : (β : Type) → β → A.S.V), (∀ y a, enc (.hash (.o y)) (C.fill (C.sort y) a 0) = code _ a) →
      (∀ rho a, enc (.hash (.a rho)) a = code _ a) → A.Usual Ask.isOra enc q d h → A'.Usual Call.isOra (fun x => code x.Reply) q d h
def Met : Prop := (∀ ℓ ∈ lines, ∃ W C' ld w, Bound.Fit (G := Open.setting ℓ W) C' ld ∧ Wired (G := Open.setting ℓ W) w "rime/open-65/") ∧
  ∀ ρ ∈ allowed, ∃ W C' ld w, Bound.Fit (G := Masked.setting ρ W) C' ld ∧ Wired (G := Masked.setting ρ W) w "rime/masked-65/"
def Read (C : Coding T) (ok : ℕ → Prop) : Prop :=
  (∀ z : Ora T, (∀ rho, z ≠ .a rho) → (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law) ∧
  ∀ k, ok k → ∃ z p, C.Own z ∧ C.code z = frame (head k) p
def Laws : Prop :=
  (EachOpen fun ℓ W _ _ _ => ∀ w : Wire (Open.setting ℓ W), Wired w "rime/open-65/" → Read (codeOpen w) fun k => k < 26 ∨ 36 ≤ k ∧ k < 45) ∧
  EachMasked fun ρ W _ _ _ => ∀ w : Wire (Masked.setting ρ W), WiredMasked w → Read (codeMasked w) fun k =>
    k < 16 ∨ role w.pre ≤ k ∧ k < role w.pre + 10 ∨ sess w.pre ≤ k ∧ k < sess w.pre + 8
def Shared : Prop := ∀ G (T : Signer G) (C : Coding T) (x : Point G), ∃ k k', C.text (.h x) = .ask (.o (input C.w x)) k ∧
  C.text (.f (input C.w x)) = .ask (.o (input C.w x)) k'
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Host ∧ Shape ∧ Row ∧ Behind ∧ Lifts ∧ Laws ∧ Met ∧ Shared
end Rime.Whole
