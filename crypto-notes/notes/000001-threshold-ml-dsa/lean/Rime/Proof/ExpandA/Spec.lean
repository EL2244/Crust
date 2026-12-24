import Rime.Model.ExpandA
import Rime.Proof.HashBytes.Spec
open Common.Hop Rime.Bound Rime.Recorded Rime.Whole
noncomputable section
namespace Rime.Wide
open Classical Finset Function Shared.Games Common Rime.Bound Rime.Keygen
variable {G : Setting} {T : Signer G}
def Facts : Prop := (LeftInverse intt ntt ∧ RightInverse intt ntt) ∧
  (∀ a (u : Full), taken (fill a u.1) = taken u.1 ∧ rej (fill a u.1) = a ∧ fill (rej u.1) (fill a u.1) = u.1) ∧
  (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ .ofReal (1 / 2 ^ 1400)
def whole (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G)
    (rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ)
    (c : Win) (A : Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  solvers.terms T c C' ld w ((toMat T).run A) (v.under (· + 1) 0) N fun r => let B := (planted T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0
def hidden (v : Gains) (n : ℕ) (x : ℝ) : ℝ := (√(x + v.hideE 1 n (1 / 2 ^ 1400)) + v.hideX 1 n (1 / 2 ^ 1400)) ^ 2
def Under (w : ℕ) (E : Notion G) (terms : Win → Attacker T → Gains → ℕ → ℝ) (more : Gains → ℕ → ℝ)
    (A : Attacker T) (v : Gains) (N : ℕ) : Prop := let n := 30 * calls G w N
  (∀ c, (game (Rime.game T c).last).chance A ≤ hidden v n (terms c A v N)) ∧
  (game (Recorded.game T E).last).chance A ≤ hidden v n (terms .released A v N + more (v.under (· + 1) 0) N)
def UnderBoth (C : Whole.Coding T) (w : ℕ) (E : Notion G) (terms : Win → Attacker T → Gains → ℕ → ℝ)
    (more : Gains → ℕ → ℝ) (A : Both C) (v : Gains) (N : ℕ) : Prop :=
  let n := 30 * calls G w N; let B := (toWide C).run A; let u := v.under (· + 1) 0
  let e := Whole.heading ((toMat T).run B) u (2 * calls G w N)
  (∀ c, (both C (Rime.game T c).last).chance A ≤ hidden v n (terms c B v N + e)) ∧
  (both C (Recorded.game T E).last).chance A ≤ hidden v n (terms .released B v N + more u N + e)
def zero (ρ : Row) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  (EachOpen fun ℓ _ C' ld x => let t := whole _ (Sess.work ℓ) C' ld (opened C' x)
    (∀ A v N, P (Ask.isOra Call.isOra) A v → Sends (Ask.isOra Call.isOra) A N → Under (Sess.work ℓ) Opened t (fun _ _ => 0) A v N) ∧
    ∀ w A v N, Whole.Wired w "rime/open-65/" → P (Ask.isOra Whole.Ask.isOra) A v → Sends (Ask.isOra Whole.Ask.isOra) A N →
      UnderBoth (codeOpen w) (Sess.work ℓ) Opened t (fun _ _ => 0) A v N) ∧
  EachMasked fun ρ _ C' ld x => let t := whole _ (Share.work ρ) C' ld (masked C' x)
    (∀ A v N, P (Ask.isOra Call.isOra) A v → Sends (Ask.isOra Call.isOra) A N → Under (Share.work ρ) Released t (zero ρ) A v N) ∧
    ∀ w A v N, WiredMasked w → P (Ask.isOra Whole.Ask.isOra) A v → Sends (Ask.isOra Whole.Ask.isOra) A N →
      UnderBoth (codeMasked w) (Share.work ρ) Released t (zero ρ) A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Host : Prop := ∀ G (T : Signer G) l s, (∀ p, (game l).host (.x p) s = .ask (.inr (.inl p)) fun r => .ret (r, s)) ∧
  (∀ z h, (game (T := T) l).host (.send (.ora z) h) s = .ask (.inr (.inr z)) fun r => .ret (r, s)) ∧
  ∀ C : Whole.Coding T, (∀ p, (both C l).host (.x p) s = .ask (.inr (.inl p)) fun r => .ret (r, s)) ∧
    (∀ y h, (both C l).host (.send (.hash (.o y)) h) s = .ask (.inr (.inr (.o y))) fun r => .ret (Whole.shown C false y r, s)) ∧
    ∃ ans, (toWide C).Reads (Ask.isOra Whole.Ask.isOra) (Ask.isOra Call.isOra) (fun _ => ()) ans id

abbrev mark : Ask (Plain (T := T)) → Bool := Ask.isOra Call.isOra
def atop (G : Setting) (w c w' : ℕ) : ℕ := 30 * (work G w * (work G w + width G + 1) + 1) * c + 2 * w'
def Msis (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Solver ((planted T C' ld r).comp (Sess.toMsis T C')) mark (fun _ => true)
    (fun A => (Sess.toMsis T C').run ((planted T C' ld r).run A)) (fun s => (stored s.1, ())) (·.1.1.Fits ld) (width G)
    (atop G w 1 w) True
def RowsKey (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let M := toMat T; let U := upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver (M.comp ((Shell.toEuf T).comp (toSigner G.W.identity i))) mark (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run (M.run A))) (fun _ => ((), (), ())) (fun _ => True) 2 (2 * work G w + 1) False) ∧
  (∀ c j i, Solver (M.comp ((U.comp (toKem T c C' ld)).comp (toPair G.W.kem (G.n ^ 2) j i))) mark (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run (M.run A)))) (fun _ => ((), (), ())) (fun _ => True) 2
    (2 * n + 1) False) ∧
  ∀ c i, Solver (M.comp ((U.comp (toPrf T c C' ld)).comp (toKey G.W.prf i))) mark (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run (M.run A)))) (fun s => ((), s.2.1.2.data, ())) (·.2.1.Fits ld) 2
    (4 * n + 3) False
def Forger (T : Signer G) (w : ℕ) : Prop := ∀ i,
  Solver ((toMat T).comp ((Whole.toRec T).comp ((Shell.toEuf T).comp (toSigner G.W.identity i)))) mark (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run ((toMat T).run A)))) (fun _ => ((), (), (), ()))
    (fun _ => True) 2 (4 * work G w + 1) False
def RowsOpen {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Open.signer ℓ W; let w := Sess.work ℓ; let D := planted T C' ld r; let L := Sess.toTries C'
  let J := Core.Single.toIdeal ℓ W Bound.mark; let F := Core.Single.frame ℓ W (Constants.leastM ℓ) x.tries; let k := width (Open.setting ℓ W)
  let own (n : ℕ) := atop (Open.setting ℓ W) w 2 (w + (2 ^ ℓ.n + 1) * n); let cells := (ℓ.K + 5) * W.qC
  (∀ weak, Solver (D.comp (L.comp (J.comp (Core.toKey F (.claim weak))))) mark (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.kept.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells cells d.2.1 ∧ Written (8 * F.na) d.2.2.2) k (own ((ℓ.K + 1) * (9 * (x.tries + 1)))) True) ∧
  Solver (D.comp (L.comp (J.comp (Core.toSis F)))) mark (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.kept.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells cells d.2.1 ∧ Written F.na d.2.2.2) k (own ((ℓ.K + 1) * (16 * (x.tries + 1)))) True ∧
  Msis T w C' ld r ∧
  (∀ weak, Solver (D.comp (L.comp (Sess.toStreams ℓ W weak))) mark (fun _ => false)
    (fun A => (Sess.toStreams ℓ W weak).run (L.run (D.run A))) (fun s => (stored s.1, s.2.1.kept.cells, ()))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells cells d.2.1) k (own (16 * ℓ.K + 7)) False) ∧
  ∀ j, Solver (D.comp ((Sess.toForge C').comp (toSigner W.identity j))) mark (fun _ => false)
    (fun A => (toSigner W.identity j).run ((Sess.toForge C').run (D.run A))) (fun s => (stored s.1, (), ())) (·.1.1.Fits ld) k
    (atop (Open.setting ℓ W) w 1 w) False
def RowsMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Share.work ρ; let D := planted T C' ld r; let L := Share.toSums C'
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let own (n : ℕ) := atop (Masked.setting ρ W) w 2 (w + 3 * ((ρ.K + 1) * n))
  (∀ weak, Solver (D.comp (L.comp (J.comp (Core.toKey F (.claim weak))))) mark (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written (8 * F.na) d.2.2.2) k (own (9 * (x.tries + 1))) True) ∧
  Solver (D.comp (L.comp (J.comp (Core.toSis F)))) mark (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written F.na d.2.2.2) k (own (16 * (x.tries + 1))) True ∧
  Msis T w C' ld r
/-- Each reduction below the inner game, but the key-only forger, as a quantum program: its layer, the data that it reads
at a call, its calls for a call and its own calls for a message. -/
def Rows : Prop :=
  (EachOpen fun ℓ W C' ld x => Forger (Open.signer ℓ W) (Sess.work ℓ) ∧
    ∀ r, RowsKey (Open.signer ℓ W) (Sess.work ℓ) C' ld r ∧ RowsOpen C' ld x r) ∧
  EachMasked fun ρ W C' ld x => Forger (Masked.signer ρ W) (Share.work ρ) ∧
    ∀ r, RowsKey (Masked.signer ρ W) (Share.work ρ) C' ld r ∧ RowsMasked C' ld x r
/-- The layer from bytes to uses of the hash, toWide, renames each call x to pt x and reads its answer back by m. It makes
of a quantum adversary A the one whose tree is A's tree with its calls so renamed (movedTree), with A's registers,
first vector, acts, layers and counts. If A writes each answer by the code of its type, so does the new adversary. -/
def Lifts : Prop := ∀ G (T : Signer G) (C : Whole.Coding T), ∃ (pt : Ask (Bare C) → Ask (Plain (T := T)))
    (m : (x : Ask (Bare C)) → (pt x).Reply Call.Reply → x.Reply Whole.Ask.Reply),
  (∀ A i, (toWide C).run A i = Whole.moved pt m (A i)) ∧
  ∀ A : Quantum.Attacker (Party G → Option G.W.identity.VK) (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G),
  let A' : Quantum.Attacker _ (Ask (Plain (T := T))) (Ask.Reply Call.Reply) (Forgery G) :=
    ⟨A.S, A.start, fun i => Whole.movedTree pt m (A.tree i)⟩
  A'.shadow = (toWide C).run A.shadow ∧ ∀ q d h, (A.Caps (Ask.isOra Whole.Ask.isOra) 1 q d h → A'.Caps mark 1 q d h) ∧
    ∀ enc (code : (β : Type) → β → A.S.V), (∀ y u a, enc (.send (.hash (.o y)) u) (C.fill (C.sort y) a 0) = code _ a) →
      (∀ p a, enc (.x p) a = code _ a) → A.Usual (Ask.isOra Whole.Ask.isOra) enc q d h →
      A'.Usual mark (fun x => code (x.Reply Call.Reply)) q d h
def Claims : Prop := Facts ∧ Bound ∧ Counted ∧ Quantum ∧ Host ∧ Rows ∧ Lifts
end Rime.Wide
