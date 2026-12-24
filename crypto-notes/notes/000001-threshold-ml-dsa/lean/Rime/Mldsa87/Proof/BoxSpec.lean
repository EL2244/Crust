import Rime.Mldsa87.Proof.IdealSpec
/-! # The stamped form: from the box to the problems

Two layers play the box. toTokens plays it over the calls of commitments, with all keys, for the step to the gadget.
toIdeal plays it over the ideal box, with no secret of the key but the pieces that the caller names. The bound covers
the redraw of a piece, exact Gaussians in place of the sampler, the step to the gadget, ideal rejection and the ideal
box. In the game staged of Rime.Mldsa87.Proof.BoxPlan, which the proof uses, the flags and sums of a session with a
full slot are drawn at its first answer. Draws are exact: the layers draw discrete Gaussians, biased coins and laws
given an event, and the bound has no term for a program that makes these draws. -/
open Rime.Constants Rime.Mldsa87.Constants Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Common
open Rime.Lemmas.OneRound.Tok (scheme Widths)
open Rime.Mldsa87.Tokens (realHead)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {κ Q : Type} {R : Q → Type}
/-- The rate p_pass: 1 if no piece is drawn again, and otherwise the probability that one draw gives a piece that is kept. -/
def passRate (G : Setting) : ℝ :=
  if G.t < G.n ∨ ∀ x, G.redraw x then 1 else (chance (tryLaw G) fun x => ∃ E ∈ x, G.redraw (scaled E)).toReal
/-- The law of the number of the try that Piece returns, given that it returns one. -/
def count (G : Setting) : PMF (Fin 64) := (given (pieceLaw G (List.finRange 64)) (·.isSome)).map fun x => (x.map (·.1)).getD 0
/-- Whether some draw of a Commit fails. -/
def voidLaw (ρ : Row) : PMF Bool := (bodyLaw ρ).map (·.isNone)
abbrev Caller (ρ : Row) (W : World ρ.n) := Key × Mat → Prog (Call ρ W) Call.Reply (Dig × Bytes)

/-- The seed rho, A, the number of the try and the hidden piece, drawn at the start. -/
structure Start where (rho : Key) (A : Mat) (r : Fin 64) (s : Pair)
/-- A state that holds the hidden piece from the start, where x is what a game keeps of its commitments. -/
structure Front (ρ : Row) (W : World ρ.n) (κ : Type) where
  (k : Start) (asked : Bool) (img : Option (PieceSet (Gs ρ W) → Vec 8 Fq)) (shares : Fin ρ.n → Option (Pieces ρ W)) (lost : Bool)
  (book : Book ρ W) (x : κ)
variable (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
namespace Front
variable (s : Front ρ W κ)
def tries : Option (Fin 64) × Front ρ W κ := (if s.asked then none else some s.k.r, { s with asked := true })
def deal (img : PieceSet (Gs ρ W) → Vec 8 Fq) : Option (Vec 8 Fq) × Front ρ W κ :=
  if s.asked ∧ s.img = none then (some (image s.k.A s.k.s), { s with img := some (update img C' (image s.k.A s.k.s)) })
  else (none, s)
def load (i : Fin ρ.n) (E : Pieces ρ W) : Bool × Front ρ W κ := match s.img with
  | some img => if i ∉ W.C ∧ s.shares i = none then
      let E := if i ∈ C'.1 then E else update E C' s.k.s
      if (∀ C ∈ held (G := Gs ρ W) i, image s.k.A (E C) = img C) ∧
          ∀ S : SignerSet (Gs ρ W), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf E i S) then
        (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true })
    else (false, s)
  | none => (false, s)
def activate (tk : Fin W.qC) (total : Parts ρ) (lists : Fin ρ.n → Option (Fin W.qC)) : Bool × Front ρ W κ :=
  let r := s.book.activate tk total lists; (r.1, { s with book := r.2 })
/-- The number of the next commitment, if party i may commit for the signer set. -/
def fresh (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) : Option (Fin W.qC) :=
  s.book.fresh.filter fun _ => ¬ s.lost ∧ i ∈ honest S ∧ ∀ j ∉ W.C, (s.shares j).isSome
/-- The integer share of party i in the signer set. -/
def share (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) : Pair := shareOf ((s.shares i).getD 0) i S
/-- The verdict of the box. -/
def ending (hash : Bytes → Prog Q R Out) (o : Dig × Bytes) : Prog Q R Bool := s.img.elim (pure false) fun img =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, x ∉ s.book.given)) <$> accepted hash ⟨s.k.rho, s.k.A, high (∑ C, img C)⟩ o.1 o.2
end Front
/-- The challenge inputs of an entry. -/
def points (A : Mat) (total : Parts ρ) (mu : Dig) (y : Fin ρ.K → Offsets) (u : Mixes ρ) (k : Fin ρ.K) : Bytes :=
  pointAt A ρ.hidden mu (aim A total k (y k) (u k))
/-- The flags of the cores x under the challenges c, by the accept test, which here also fails once its integer e reaches
2^58. -/
def flags (c : Fin ρ.K → Option Challenge) (N : Pair) (x : Cores ρ) : PMF (Fin ρ.K → Bool) :=
  each ρ.K fun k => (c k).elim (pure false) fun c => Constants.flagLaw ρ.Z ρ.L ρ.lnMZ c N (x k)
/-- The answer of commitment n on an entry, from its cores and its mixed columns plus free parts, with the new records and
responses. -/
def respond (b : Book ρ W) (z : Fin W.qC → Fin ρ.K → Vec 7 Fq) (n : Fin W.qC) (a : Slot ρ W) (c : Fin W.qC × Dig) (N : Pair)
    (v : Cores ρ × Cores ρ) (x : Fin ρ.K → Bytes) (p : Fin ρ.K → Option Pick) :
    PMF ((Fin ρ.K → Bool × Option (Vec 7 Fq)) × Book ρ W × (Fin W.qC → Fin ρ.K → Vec 7 Fq)) :=
  (flags (fun k => (p k).map (·.c)) N v.1).map fun f =>
    let z := update z n fun k => (p k).elim 0 fun y => modq (v.1 k + v.2 k).1 + scale y.c ((ρ.L : Fq)⁻¹ • modq N.1)
    let b := b.give n a (.inl c) f x
    (fun k => (f k, if b.Released a (.inl c) k then some (a.sum (z · k)) else none), b, z)

/-- The private tables of toTokens: FIPS 204's hash, the table of names and the offsets. -/
inductive Low (ρ : Row) (W : World ρ.n) | f (y : Bytes) | gm (h : B 55) | offsets (tk : Fin W.qC) (mu : Dig)
abbrev Low.Ans : Low ρ W → Type | f _ => Out | gm _ => B 9 | offsets .. => Fin ρ.K → Offsets
def Low.law : (z : Low ρ W) → PMF z.Ans | f _ | gm _ | offsets .. => unif _
abbrev U (ρ : Row) (W : World ρ.n) := Prog (Tokens.Call ρ W.qC ⊕ Low ρ W) (Two Tokens.Call.Reply Low.Ans)
def token (x : Tokens.Call ρ W.qC) : U ρ W x.Reply := Common.call (Sum.inl x)
def low' (z : Low ρ W) : U ρ W z.Ans := Common.call (Sum.inr z)
/-- How toTokens answers oracle calls, from the set of active commitments alone. -/
def overTokens (live : Fin W.qC → Bool) : (x : Call ρ W) → U ρ W x.Reply
  | .f y => low' (.f y)
  | .gm h => low' (.gm h)
  | .ct tk mu => if live tk then token (.ct tk mu) else pure 0
  | .digits tk mu k => if live tk then token (.digits tk mu k) else pure 0
  | .offset tk mu k => if live tk then (· k) <$> low' (.offsets tk mu) else pure (Classical.arbitrary _)
  | .tries | .deal _ | .commit .. | .ask .. | .askOff .. => pure none
  | .load .. | .activate .. => pure false
/-- The layer draws the hidden piece and the vectors of commitments that are not eligible from exact laws. Eligible
commitments lie below it. -/
def toTokens : Layer (Key × Mat) (Call.Reply (ρ := ρ) (W := W)) (Dig × Bytes) Mat (Tokens.Call.Reply (ρ := ρ) (n := W.qC)) Bool where
  σ := Front ρ W ((Fin W.qC → Body ρ) × (Fin W.qC → Fin ρ.K → Vec 7 Fq))
  Z := Low ρ W
  V := Low.Ans
  ν := Low.law
  first A := do
    let rho ← sample (unif Key); let r ← sample (count (Gs ρ W)); let s ← sample ρ.dist.exact
    pure ((rho, A), ⟨⟨rho, A, r, s⟩, false, none, fun _ => none, false, .empty, fun _ => ⟨0, 0, 0⟩, 0⟩)
  host
    | .tries, s => pure s.tries
    | .deal img, s => pure (s.deal C' img)
    | .load i E, s => pure (s.load C' i E)
    | .activate tk total lists, s => pure (s.activate tk total lists)
    | .commit i S, s => match s.fresh i S with
      | some n => do
        if ← sample (voidLaw ρ) then pure (none, { s with book := s.book.made n none }) else
          let s := { s with book := s.book.made n (some (i, S)) }
          if Leads i S then (fun r => (some (r.2, fun a => encode ρ.nu (r.1 a)), s)) <$> token (.show n)
          else (fun b => (some (shown s.k.A b), { s with x := (update s.x.1 n b, s.x.2) })) <$> sample (bodies ρ true)
      | none => pure (none, s)
    | .ask n tk mu, s => match (s.book.may n tk mu).filter fun _ => ¬ s.lost with
      | some (i, a) => do
        let g ← low' (.gm (head mu)); let ct ← token (.ct tk mu); let u ← each ρ.K fun k => token (.digits tk mu k)
        if Named tk mu g ∧ low ρ.wb ct ∧ narrow u then do
          let v ← if n = tk then Option.join <$> token (.ask tk mu) else sample ((realHead s.k.A (s.x.1 n)).late u)
          v.elim (pure (some none, { s with book := s.book.stop n })) fun v => do
            let x := points s.k.A a.total mu (← low' (.offsets tk mu)) u
            let p ← each ρ.K fun k => pick (fun y => low' (.f y)) ρ.filt (x k)
            (fun r => (some (some r.1), { s with book := r.2.1, x := (s.x.1, r.2.2) })) <$>
              sample (respond s.book s.x.2 n a (tk, mu) (s.share i a.S) v x p)
        else pure (none, s)
      | none => pure (none, s)
    | .askOff n ct c, s => match (s.book.mayOff n ct).filter fun _ => ¬ s.lost with
      | some (i, S) => do
        if ← sample (abortLaw ρ) then pure (some none, { s with book := s.book.stop n }) else
          (fun f => (some (some f), { s with book := s.book.note n (.inr ct) f })) <$>
            sample (flags (fun k => (c k).filter (admissible ρ.filt)) (s.share i S) (s.x.1 n).x)
      | none => pure (none, s)
    | x, s => (·, s) <$> overTokens (fun tk => (s.book.slots tk).isSome) x
  last o s := s.ending (fun y => low' (.f y)) o

/-- What toIdeal keeps of a commitment: columns and the images of its nonces if it is not eligible, columns and cells for
type G, and nothing for type U. -/
inductive Img (ρ : Row) | plain (R : Fin ρ.m → Pair) (w : Fin ρ.K → Vec 8 Fq) | lead (R : Fin ρ.m → Pair) (d : Tops ρ) | mute
def Img.cols : Img ρ → Fin ρ.m → Pair | plain R _ | lead R _ => R | mute => 0
def Img.images : Img ρ → Fin ρ.K → Vec 8 Fq | plain _ w => w | _ => 0
def Img.cells : Img ρ → Option (Tops ρ) | lead _ d => some d | _ => none
/-- The law of an abort for each type. -/
def Img.stops : Img ρ → PMF Bool | plain .. => abortLaw ρ | lead .. => coin O.fails | mute => pure true
/-- What a Commit shows and keeps, where w is the law of the image of one nonce. -/
def makeLaw (A : Mat) (w : PMF (Vec 8 Fq)) (lead : Prop) : PMF (Wh ρ × Img ρ) := let S := scheme ρ O.gad A
  if lead then Lemmas.OneRound.Tok.mix O.share ((unif (Cols ρ)).bind fun D => S.mu.map fun d => ((d, fun a => encode ρ.nu (D a)), .mute))
    (S.PR.bind fun R => S.mu.map fun d => ((d, fun a => encode ρ.nu (S.D true R a)), .lead R d))
  else S.PR.bind fun R => (each ρ.K fun _ => w).map fun w =>
    ((fun k => encode 13 (w k), fun a => encode ρ.nu (image A (R a))), .plain R w)
/-- The cells of tk, if it has type G and each honest signer of its slot has a commitment. Such a slot is full. -/
def Slot.full (a : Slot ρ W) (x : Fin W.qC → Img ρ) (tk : Fin W.qC) : Option (Tops ρ) :=
  (x tk).cells.filter fun _ => ∀ j ∈ honest a.S, (a.mates j).isSome
/-- The first part of the sum of the honest signers' mixed columns. -/
def Slot.mixed (a : Slot ρ W) (x : Fin W.qC → Img ρ) (u : Digits ρ) : Vec 7 Fq := a.sum fun n => modq (mix u fun c => ((x n).cols c).1)
/-- Flags of chance r at the attempts that have a challenge. -/
def tosses (r : ℝ) {α : Type} (c : Fin ρ.K → Option α) : PMF (Fin ρ.K → Bool) :=
  each ρ.K fun k => (c k).elim (pure false) fun _ => coin r
/-- The state of toIdeal, which holds the pieces that the caller names, and not the hidden one. -/
structure Relay (ρ : Row) (W : World ρ.n) where
  (A : Mat) (r : Fin 64) (asked dealt : Bool) (shares : Fin ρ.n → Option (Pieces ρ W)) (book : Book ρ W)
  (x : Fin W.qC → Img ρ)
abbrev Y (ρ : Row) (W : World ρ.n) := Prog (Ideal.Call ρ W.qC ⊕ Fin W.qC × Dig) (Two Ideal.Call.Reply fun _ => Dig)
def below (x : Ideal.Call ρ W.qC) : Y ρ W x.Reply := Common.call (Sum.inl x)
/-- How toIdeal answers oracle calls, from the set of active commitments alone. Its private table holds the session
identifiers. -/
def overIdeal (live : Fin W.qC → Bool) : (x : Call ρ W) → Y ρ W x.Reply
  | .f y => below (.f y)
  | .gm h => below (.gm h)
  | .ct tk mu => if live tk then Common.call (Sum.inr (tk, mu)) else pure 0
  | .digits tk mu k => below (.digits tk mu k)
  | .offset tk mu k => below (.offset tk mu k)
  | .tries | .deal _ | .commit .. | .ask .. | .askOff .. => pure none
  | .load .. | .activate .. => pure false
/-- The layer over the ideal box. It runs no check of Load, draws the images of nonces uniformly and flags by coins, and
asks the ideal box for the flags and sums of full slots. -/
def toIdeal : Layer (Key × Mat) (Call.Reply (ρ := ρ) (W := W)) (Dig × Bytes) (Key × Mat)
    (Ideal.Call.Reply (ρ := ρ) (T := W.qC)) (Dig × Bytes) where
  σ := Relay ρ W
  Z := Fin W.qC × Dig
  V _ := Dig
  ν _ := unif Dig
  first i := do pure (i, ⟨i.2, ← sample (count (Gs ρ W)), false, false, fun _ => none, .empty, fun _ => .mute⟩)
  host
    | .tries, s => pure (if s.asked then none else some s.r, { s with asked := true })
    | .deal img, s => if s.asked then (·, { s with dealt := true }) <$> below (.deal (∑ C ∈ univ.erase C', img C))
      else pure (none, s)
    | .load i E, s => pure (if s.dealt ∧ i ∉ W.C ∧ s.shares i = none then (true, { s with shares := update s.shares i (some E) })
      else (false, s))
    | .commit i S, s => match s.book.fresh.filter fun _ => i ∈ honest S ∧ ∀ j ∉ W.C, (s.shares j).isSome with
      | some n => do
        if ← sample (voidLaw ρ) then pure (none, { s with book := s.book.made n none }) else
          (fun r => (some r.1, { s with book := s.book.made n (some (i, S)), x := update s.x n r.2 })) <$>
            sample (makeLaw O s.A (unif _) (Leads i S))
      | none => pure (none, s)
    | .activate tk total lists, s => let r := s.book.activate tk total lists; let s := { s with book := r.2 }
      match r.1, r.2.toks tk, r.2.slots tk with
      | true, some (i, _), some a => (fun _ => (true, s)) <$> below (.plant tk ⟨(a.full s.x tk).isSome, honest a.S, i, total,
          (a.full s.x tk).getD 0, fun k => a.sum fun n => (s.x n).images k,
          ∑ j ∈ honest a.S, shareOf (update ((s.shares j).getD 0) C' 0) j a.S⟩)
      | _, _, _ => pure (r.1, s)
    | .ask n tk mu, s => match s.book.may n tk mu with
      | some (i, a) => do
        let g ← below (.gm (head mu)); let ct : Dig ← Common.call (Sum.inr (tk, mu)); let u ← each ρ.K fun k => below (.digits tk mu k)
        let gone := (some none, { s with book := s.book.stop n }); let fits := (a.full s.x tk).isSome
        if Named tk mu g ∧ low ρ.wb ct ∧ narrow u then do
          if ← sample (if fits ∧ n = tk then pure false else (s.x n).stops O) then pure gone
          else if fits then (fun
            | some (some z) => (some (some fun k => ((z k).1, (z k).2.map (· + a.mixed s.x (u k)))),
                { s with book := s.book.note n (.inl (tk, mu)) fun k => (z k).1 })
            | some none => gone
            | none => (none, s)) <$> below (.peek tk mu i)
          else do
            let x := points s.A a.total mu (← each ρ.K fun k => below (.offset tk mu k)) u
            let p ← each ρ.K fun k => pick (fun y => below (.f y)) ρ.filt (x k)
            (fun f => (some (some fun k => (f k, none)), { s with book := s.book.note n (.inl (tk, mu)) f })) <$>
              sample (tosses ρ.rate p)
        else pure (none, s)
      | none => pure (none, s)
    | .askOff n ct c, s => match s.book.mayOff n ct with
      | some _ => do
        if ← sample (abortLaw ρ) then pure (some none, { s with book := s.book.stop n }) else
          (fun f => (some (some f), { s with book := s.book.note n (.inr ct) f })) <$>
            sample (tosses ρ.rate fun k => (c k).filter (admissible ρ.filt))
      | none => pure (none, s)
    | x, s => (·, s) <$> overIdeal (fun tk => (s.book.slots tk).isSome) x
  last o _ := pure o

/-- The factor of smoothing at 2^-400. -/
def near : ℝ := ratio (2 ^ (-400 : ℤ))
variable (ρ W) in
/-- The factor for drawing images uniformly. -/
def spread : ℝ := near ^ (ρ.K * (W.qC + ρ.honest #W.C * W.qS))
variable (ρ W) in
/-- The factor for drawing one sum for all honest signers, and for coins on the grid of 2^-128. -/
def peel : ℝ := let h := ρ.honest #W.C; ((near * Constants.conv) ^ (h + 2) * (1 + 2 ^ (-120 : ℤ)) ^ h) ^ (ρ.K * W.qS)
variable (w : Widths ρ) (r : Tokens.Rates) (a : ℝ) (B : Caller ρ W) (v : Gains) (g : More) (N : ℕ)
/-- The bound on the game with the types U and G: a matrix that is not good, images, ideal rejection at the order a, sums
and the ideal box. -/
def typed : ℝ := let n := (4 * ρ.K + 1) * (N + 2)
  Constants.deltaA + spread ρ W * (Real.exp (ρ.loss #W.C W.qS a / a) * (peel ρ W *
    Ideal.bound O ((toIdeal C' O).run B) (v.under (max · 1) n) (g.under (max · 1) n) (N + 2)) ^ (1 - 1 / a))
/-- The adversary's gains below toTokens. -/
def gainsT : Gains := v.under (max · 1) ((ρ.K + 1) * (N + 2))
/-- The further gains below toTokens. -/
def moreT : More := g.under (max · 1) ((ρ.K + 1) * (N + 2))
/-- The bound on the box: the factor 1 / passRate, a matrix that is not good, the step to exact Gaussians at the order
16,384, and the step to the gadget around typed. -/
def bound : ℝ := 1 / passRate (Gs ρ W) * (1 / 2 ^ 3799 + Real.exp (ρ.lossS W.qC) *
  Tokens.bound O w r ((toTokens C').run B) (gainsT (ρ := ρ) v N) (moreT (ρ := ρ) g N) (N + 2) (typed C' O a B v g N) ^ (1 - 1 / 16384 : ℝ))
/-- The chance in the box is at most bound, for each row that passes Fine, a cap of 1 to 2^68 commitments, a set C' that
holds the corrupt parties, each sampler, widths, rates and order in range, and each caller that meets the gains with
at most N messages. -/
def Bound : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
  (w : Widths ρ) (r : Tokens.Rates) (a : ℝ) (B : Caller ρ W) (v : Gains) (g : More) (N : ℕ), ρ.Fine → W.C ⊆ C'.1 → 1 ≤ W.qC →
  W.qC ≤ 2 ^ 68 → O.Ok → 2 ≤ a → r.Ok ((moreT (ρ := ρ) g N).mark 1 (N + 2 + 2)) → v.Bounds Call.isOra B → v.Plus →
  g.Bounds Call.isOra B → g.Marks Call.isOra B → Sends Call.isOra B N → (box ρ W C').chance B ≤ bound C' O w r a B v g N
/-- Each layer answers an oracle call by at most one call, below or of a private table, from one bit for each commitment.
A step makes at most 4 K + 4 calls of oracles below and of private tables, and at most one message below. -/
def Shape : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn),
  ((toTokens C').Reads Call.isOra Tokens.Call.isOra (fun s tk => (s.book.slots tk).isSome) overTokens (max · 1) ∧
    (toTokens C').Steps Call.isOra (Sum.elim Tokens.Call.isOra fun _ => true) (fun _ => True) (4 * ρ.K + 4) ∧
    (toTokens C').Steps Call.isOra (onBelow Tokens.Call.isOra) (fun _ => True) (ρ.K + 1) ∧
    (toTokens C').Steps Call.isOra (onBelow (!Tokens.Call.isOra ·)) (fun _ => True) 1) ∧
  ((toIdeal C' O).Reads Call.isOra Ideal.Call.isOra (fun s tk => (s.book.slots tk).isSome) overIdeal (max · 1) ∧
    (toIdeal C' O).Steps Call.isOra (Sum.elim Ideal.Call.isOra fun _ => true) (fun _ => True) (4 * ρ.K + 4) ∧
    (toIdeal C' O).Steps Call.isOra (onBelow Ideal.Call.isOra) (fun _ => True) (4 * ρ.K + 1) ∧
    (toIdeal C' O).Steps Call.isOra (onBelow (!Ideal.Call.isOra ·)) (fun _ => True) 1) ∧
  (∀ z, (toIdeal C' O).ν z = unif Dig) ∧ ∀ z : Low ρ W, ∃ (_ : Fintype z.Ans) (_ : Nonempty z.Ans), z.law = unif z.Ans
end Rime.Mldsa87.Box
