import Rime.Estimates.Proof.ExpandA.Spec
import Rime.Estimates.Repair.Proof.ExpandA.Game
import Rime.Estimates.Repair.Proof.HashBytes.Spec
/-! # Suites 7 and 11: the claims on the inner game with SHAKE128 under ExpandA

At 512 tries a lattice solver may make 2^37 to 2^57 calls of its own for each move here, by the loose count of the
rows (computed). -/
open Rime.Estimates.Bound Rime.Estimates.Recorded Rime.Estimates.Repair.Recorded
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [M : Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G} (p : Route)
export Rime.Estimates.Wide (Facts)
/-- The terms of Proof.Statement.Terms for an adversary that calls SHAKE128. -/
def whole (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G)
    (rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ)
    (c : Win) (A : Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  p.S.terms T c C' ld w ((toMat T).run A) (v.under (· + 1) 0) N fun r => let B := (planted p T C' ld r).run A
    rest (c = .weak) B (v.under (max · (p.width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0
export Rime.Estimates.Wide (hidden)
/-- The wins with SHAKE128 beside typed oracles. hidden pays for streams that run out. -/
def Under (w : ℕ) (E : Notion G) (terms : Win → Attacker T → Gains → ℕ → ℝ) (more : Gains → ℕ → ℝ)
    (A : Attacker T) (v : Gains) (N : ℕ) : Prop := let n := 30 * calls G w N
  (∀ c, (game (Repair.game T c).last).chance A ≤ hidden v n (terms c A v N)) ∧
  (game (Recorded.game T E).last).chance A ≤ hidden v n (terms .released A v N + more (v.under (· + 1) 0) N)
/-- The wins on both hashes, for an adversary that gets the bytes of SHAKE256 that the protocol reads. hidden pays for
streams of SHAKE128 that run out. -/
def UnderBoth (C : Whole.Coding T) (w : ℕ) (E : Notion G) (terms : Win → Attacker T → Gains → ℕ → ℝ)
    (more : Gains → ℕ → ℝ) (A : Both C) (v : Gains) (N : ℕ) : Prop :=
  let n := 30 * calls G w N; let B := (toWide C).run A; let u := v.under (· + 1) 0
  let e := Whole.heading ((toMat T).run B) u (2 * calls G w N)
  (∀ c, (both C (Repair.game T c).last).chance A ≤ hidden v n (terms c B v N + e)) ∧
  (both C (Recorded.game T E).last).chance A ≤ hidden v n (terms .released B v N + more u N + e)
export Rime.Estimates.Wide (zero)
/-- The terms after key generation. -/
def restFlags {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice) (weak : Bool)
    (B : Dealt.Input (Masked.setting ρ W) → Prog (Dealt.Call (Masked.signer ρ W)) Dealt.Call.Reply Dealt.Output) (v : Gains) (N : ℕ) : ℝ :=
  masked C' x weak ((Shown.toShown C').run B) (v.under (max · 1) (8 * (N + 2))) N
/-- Both claims at each row, for the adversaries and gains that meet P. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachFlags fun ρ _ C' ld x => let w := Rest.Share.work ρ; let t := whole p _ w C' ld (restFlags C' x)
    (∀ A v N, P (Ask.isOra Call.isOra) A v → Sends (Ask.isOra Call.isOra) A N → Under w Released t (zero ρ) A v N) ∧
    ∀ wire A v N, Whole.Wired wire "rime/flags-65/" → P (Ask.isOra Whole.Ask.isOra) A v → Sends (Ask.isOra Whole.Ask.isOra) A N →
      UnderBoth (Whole.codeFlags wire) w Released t (zero ρ) A v N
def Bound : Prop := Each p fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each p fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each p fun {I Q α R} o A v =>
  ∃ (F : Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The games answer a call of either hash by one call at the same input, with no draw and no change of state, and toWide
reads no data at a call. -/
def Host : Prop := ∀ G (T : Signer G) l s, (∀ p, (game l).host (.x p) s = .ask (.inr (.inl p)) fun r => .ret (r, s)) ∧
  (∀ z h, (game (T := T) l).host (.send (.ora z) h) s = .ask (.inr (.inr z)) fun r => .ret (r, s)) ∧
  ∀ C : Whole.Coding T, (∀ p, (both C l).host (.x p) s = .ask (.inr (.inl p)) fun r => .ret (r, s)) ∧
    (∀ y h, (both C l).host (.send (.hash (.o y)) h) s = .ask (.inr (.inr (.o y))) fun r => .ret (Whole.shown C false y r, s)) ∧
    ∃ ans, (toWide C).Reads (Ask.isOra Whole.Ask.isOra) (Ask.isOra Call.isOra) (fun _ => ()) ans id

/-- The calls of SHAKE128 and of the typed oracles. -/
abbrev mark : Ask (Plain (T := T)) → Bool := Ask.isOra Call.isOra
/-- The own calls of a step of planted, over a layer with c calls for a call and w' own calls for a move. -/
def atop (G : Setting) (w c w' : ℕ) : ℕ := 30 * (p.own G w + 1) * c + 2 * w'
/-- The row of MSIS in run r. -/
def Msis (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Solver ((planted p T C' ld r).comp (Sess.toMsis T C')) mark (fun _ => true)
    (fun A => (Sess.toMsis T C').run ((planted p T C' ld r).run A)) (fun s => (stored p s.1, ())) (p.fits ld ·.1.1) (p.width G)
    (atop p G w 1 (max w (G.n * (G.n + 1)))) True p.codes
/-- The rows of the forgers of identity keys, of the keys of new seeds, and of ML-KEM-1024 and F in run r. The
distinguisher of ML-KEM-1024 in run r is the one that draws a seed for each run up to the cap in its first step. -/
def RowsKey (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let D := toMat T; let U := upper C' ld T r; let U₀ := Still.Keygen.upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver (D.comp ((Shell.toEuf T).comp (toSigner G.W.identity i))) mark (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run (D.run A))) (fun _ => ((), (), ())) (fun _ => True) 2 (2 * work G w + 1) False) ∧
  (∀ c i j, Solver (D.comp ((Moves.toLasting T c).comp (toLast G.W.kem _ _ M.keys M.perKey i j))) mark (fun _ => false)
    (fun A => (toLast G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run (D.run A))) (fun _ => ((), (), ())) (fun _ => True) 2
    (2 * n + 1) False) ∧
  (∀ c j i, Solver (D.comp (((Moves.toStill T).comp (U₀.comp (toKem T c C' ld))).comp (toPair G.W.kem (G.n ^ 2) j i))) mark
    (fun _ => false) (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run (D.run A)))) (fun _ => ((), (), ()))
    (fun _ => True) 2 (2 * n + 1) False) ∧
  ∀ c i, Solver (D.comp (((Moves.toStill T).comp (U₀.comp (toPrf T c C' ld))).comp (toKey G.W.prf i))) mark (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run (D.run A)))) (fun s => ((), s.2.1.2.2.data, ())) (·.2.1.Fits ld) 2
    (4 * n + 3) False
/-- The row of the forger in the price of prefixes. -/
def Forger (T : Signer G) (w : ℕ) : Prop := ∀ i,
  Solver ((toMat T).comp ((Whole.toRec T).comp (((Moves.moves 0 T).comp (Whole.toEufOpen T)).comp (toSigner G.W.identity i))))
    mark (fun _ => false) (fun A => (toSigner G.W.identity i).run ((Whole.toEufOpen T).run ((Moves.moves 0 T).run
      ((Whole.toRec T).run ((toMat T).run A))))) (fun _ => ((), (), (), ())) (fun _ => True) 2 (4 * work G w + 1) False
/-- The rows of the problem that hides the piece, SelfTargetMSIS and MSIS in run r. -/
def RowsFlags {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Rest.Share.work ρ; let D := planted p T C' ld r; let X := Shown.toShown C'
  let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'; let F := Rest.Core.Many.frame ρ W x.tries
  let k := p.width (Masked.setting ρ W)
  let own (n : ℕ) := atop p (Masked.setting ρ W) w 2 (16 + (ρ.n + 2) * (w + 3 * ((ρ.K + 1) * n)))
  (∀ weak, Solver (D.comp (X.comp (L.comp (J.comp (Rest.Core.toGrid F (.claim weak)))))) mark (fun _ => false)
    (fun A => (Rest.Core.toGrid F (.claim weak)).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (stored p s.1, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => p.fits ld d.1.1 ∧ Bound.Cells W.qC d.2.2.1 ∧ Written (8 * F.na) d.2.2.2.2) k (own (9 * (x.tries + 1))) True p.codes) ∧
  Solver (D.comp (X.comp (L.comp (J.comp (Rest.Core.toSis F))))) mark (fun _ => true)
    (fun A => (Rest.Core.toSis F).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (stored p s.1, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => p.fits ld d.1.1 ∧ Bound.Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2) k (own (16 * (x.tries + 1))) True p.codes ∧
  Msis p T w C' ld r
/-- Each solver but the key-only forger and the program of slip is a quantum program around the adversary, with counted calls. -/
def Rows : Prop := EachFlags fun ρ W C' ld x => Forger (Masked.signer ρ W) (Rest.Share.work ρ) ∧
  ∀ r, RowsKey (Masked.signer ρ W) (Rest.Share.work ρ) C' ld r ∧ RowsFlags p C' ld x r
/-- The layer from bytes to uses of the hash, toWide, renames each call x to pt x and reads its answer back by m. It makes
of a quantum adversary A the one whose tree is A's tree with its calls so renamed (movedTree), with A's registers,
first vector, acts, layers and counts. If A writes each answer by the code of its type, so does the new adversary. -/
def Lifts : Prop := ∀ G (T : Signer G) (C : Whole.Coding T), ∃ (pt : Ask (Bare C) → Ask (Plain (T := T)))
    (m : (x : Ask (Bare C)) → (pt x).Reply Call.Reply → x.Reply Whole.Ask.Reply),
  (∀ A i, (toWide C).run A i = _root_.Rime.Whole.moved pt m (A i)) ∧
  ∀ A : Quantum.Attacker (Party G → Option G.W.identity.VK) (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G),
  let A' : Quantum.Attacker _ (Ask (Plain (T := T))) (Ask.Reply Call.Reply) (Forgery G) :=
    ⟨A.S, A.start, fun i => _root_.Rime.Whole.movedTree pt m (A.tree i)⟩
  A'.shadow = (toWide C).run A.shadow ∧ ∀ q d h, (A.Caps (Ask.isOra Whole.Ask.isOra) 1 q d h → A'.Caps mark 1 q d h) ∧
    ∀ enc (code : (β : Type) → β → A.S.V), (∀ y u a, enc (.send (.hash (.o y)) u) (C.fill (C.sort y) a 0) = code _ a) →
      (∀ p a, enc (.x p) a = code _ a) → A.Usual (Ask.isOra Whole.Ask.isOra) enc q d h →
      A'.Usual mark (fun x => code (x.Reply Call.Reply)) q d h
def Through : Prop := Facts ∧ Bound p ∧ Counted p ∧ Quantum p ∧ Host ∧ Rows p ∧ Lifts
def Claims : Prop := Through tested
end Rime.Estimates.Repair.Wide
