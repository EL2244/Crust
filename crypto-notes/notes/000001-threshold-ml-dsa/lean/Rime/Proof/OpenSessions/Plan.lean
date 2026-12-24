import Rime.Proof.OpenSessions.Game
import Rime.Proof.Tools.BoxSpec
open Common
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q Z α : Type} {R : Q → Type} {V : Z → Type}
abbrev Input (ℓ : Line) (W : World ℓ.n) := Dealt.Input (setting ℓ W)
abbrev Replies (ℓ : Line) (W : World ℓ.n) := Dealt.Call.Reply (T := Sig ℓ W)
abbrev Player (ℓ : Line) (W : World ℓ.n) := Input ℓ W → Prog (Dealt.Call (Sig ℓ W)) (Replies ℓ W) Dealt.Output
abbrev isOra : Dealt.Call (Sig ℓ W) → Bool := Dealt.Call.isOra

def starts (rho : Key) (A : Mat) : Prog Q R (Input ℓ W × State ℓ W) :=
  (fun ks => ((rho, A, fun i => (W.identity.gen (ks i)).1), .start rho A ks fun i => (W.identity.gen (ks i)).1)) <$> sample (unif (Parties ℓ → Key))
def first : Prog Q R (Input ℓ W × State ℓ W) := do let rho ← sample (unif Key); starts rho (← sample (unif Mat))
def drawn (h : (x : Pt ℓ W) → Kept ℓ W → Prog Q R x.Ans) (f : Bytes → Prog Q R Out) : Sim ℓ W R where
  h := h
  f := f
  seeds _ _ := up (sample (unif _))
  coins _ _ := sample (unif _)
  close st x n K := (fun v => (v, { K.note (.inl (st.pt x)) (st.digest v) with made := update K.made n x })) <$> st.read (h · K) x
  «show» _ n _ K := pure (K.made n, K)
  sign _ ks msg rnd := pure (W.identity.sign (W.identity.gen ks).2 (ascii "rime/open-65/session") msg rnd)
  tries := sample (pieceLaw (setting ℓ W) (List.finRange 64))
  deal A x _ := pure (Common.image A x)
  check j x e := pure (checkAt ℓ (ℓ.place j) (scaled (x + e)))
  renew _ _ k _ := pure (some k)
  results := eager f
def real : Sim ℓ W (Dealt.Ora.Ans (T := Sig ℓ W)) :=
  let base : Sim ℓ W (Dealt.Ora.Ans (T := Sig ℓ W)) := drawn (fun x _ => call (R := Dealt.Ora.Ans) (Dealt.Ora.s (T := Sig ℓ W) x)) fun y => call (Dealt.Ora.f y)
  { base with
    seeds := fun gid i => do
      let lab ← look base (.offer gid i (← up (sample (unif Seed))))
      up ((fun s (k : Index ℓ) => s (.ofNat _ k)) <$> call (Dealt.Ora.own i (.seeds lab)))
    coins := fun i tau => do
      pure (← call (Dealt.Ora.own i (.dither tau)), ← call (Dealt.Ora.own i (.sd tau)), ← call (Dealt.Ora.own i (.rnd tau)),
        ← call (Dealt.Ora.own i (.coins tau))) }
inductive Own (ℓ : Line) (W : World ℓ.n) | h (x : Pt ℓ W) | pad (gid : Dig) (i : Parties ℓ) (S : Set ℓ W) (d : Dig)
abbrev Own.Ans : Own ℓ W → Type | h x => x.Ans | pad .. => Wraps ℓ
def Own.law : (z : Own ℓ W) → PMF z.Ans | h x => x.law | pad .. => unif _
abbrev Side (R : Q → Type) (ℓ : Line) (W : World ℓ.n) := Prog (Q ⊕ Own ℓ W) (Common.Two R Own.Ans)
def own (z : Own ℓ W) : Side R ℓ W z.Ans := call (Sum.inr z)
def base (parted : Bool) : (x : Pt ℓ W) → Side R ℓ W x.Ans
  | .cm g i S x => if parted then do let d := (← own (.h (.cm g i S x))).1; pure (d, ← own (.pad g i S d)) else own (.h (.cm g i S x))
  | x => own (.h x)
def overlaid (b : (x : Pt ℓ W) → Prog Q R x.Ans) (x : Pt ℓ W) (K : Kept ℓ W) : Prog Q R x.Ans :=
  split (fun st sd => (K.cells (st, sd)).elim (st.read b sd) pure) b x
def written (b : (x : Pt ℓ W) → Prog Q R x.Ans) (f : Bytes → Prog Q R Out) : Sim ℓ W R := { drawn (overlaid b) f with
  close := fun st _ _ => up (sample st.law)
  «show» := fun st _ v K => (fun x => (x, { K.show st x v with cells := update K.cells (st, x) (some v) })) <$> sample (unif Seed) }
def pairLaw (W : World ℓ.n) (P : Place) : PMF (Key × Dig) := given (unif _) fun x => (nonceOf (W := W) P x).isSome
def nonceLaw (W : World ℓ.n) (P : Place) : PMF Pair := (pairLaw W P).map fun x => (nonceOf (W := W) P x).getD 0
def atLive {β : Type} (pick : Key) (y : Fin ℓ.K → β) (other : Index ℓ → β) (j : Index ℓ) : β :=
  ((List.finRange ℓ.K).find? (live ℓ.K pick · = j)).elim (other j) y
def renewed (b : (x : Pt ℓ W) → Prog Q R x.Ans) (f : Bytes → Prog Q R Out) : Sim ℓ W R := { written b f with
  renew := fun g i k c => up do
    let P := placeOf ℓ i k.S.1
    let pair ← sample (each _ fun _ : Index ℓ => pairLaw W P); let y ← sample (each ℓ.K fun _ => nonceLaw W P)
    let x := atLive c.pick y fun j => (nonceOf (W := W) P (pair j)).getD 0
    pure (some { k with pair := pair, x := x, hv := fun j => encodeHigh (Common.image g.A (x j)) })
  results := fun g a k c pad _ => do
    let dv ← sample (sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)); resultsOf f g a k c pad dv (← sample (unif _)) }

variable (C' : PieceSet (setting ℓ W))
def fipsLaw : (y : Bytes) → PMF Out := fun _ => unif Out
abbrev Low (ℓ : Line) (W : World ℓ.n) : Bytes ⊕ Own ℓ W → Type := Common.Two (fun _ => Out) Own.Ans
def fips (y : Bytes) : Side (fun _ : Bytes => Out) ℓ W Out := call (Sum.inl y)
abbrev Event (ℓ : Line) (W : World ℓ.n) := Bool → State ℓ W → Prop
def gameBy (ν : (z : Z) → PMF (V z)) (m : Sim ℓ W V) (c : Win) (E : Event ℓ W) : Game (Input ℓ W) (Replies ℓ W) Dealt.Output :=
  .on ν first (answer m C') (ending m c E)
def low (m : Sim ℓ W (Low ℓ W)) := gameBy C' (laws fipsLaw Own.law) m
def logged := gameBy C' Dealt.Ora.law real
def early := low C' (drawn (fun x _ => base false x) fips)
def late (parted : Bool) := low C' (written (base parted) fips)
def lazily := low C' (renewed (base true) fips)
def clear : Event ℓ W := fun ok s => ok ∧ s.kept.Clear
def backed (c : Win) : Event ℓ W := fun ok s => ok ∧ s.kept.Clear ∧ (c = .weak ∨ s.Backed)
def sharp (c : Win) : Event ℓ W := fun ok s => ok ∧ s.kept.Apart ∧ (c = .weak ∨ s.Backed)

def above (x : Q) : Prog (Q ⊕ Z) (Common.Two R V) (R x) := call (R := Common.Two R V) (Sum.inl x)
abbrev Signers (W : World ℓ.n) := {i : Parties ℓ // Honest (G := setting ℓ W) i}
def toForge : Layer (Input ℓ W) (Replies ℓ W) Dealt.Output (Signers W → W.identity.VK) (Signing W.identity (Signers W))
    (Option (Signers W × Signed × W.identity.Sig)) :=
  let m : Sim ℓ W (Common.Two (Signing W.identity (Signers W)) (Low ℓ W)) :=
    { drawn (fun x _ => call (Sum.inr (Sum.inr (Own.h x)))) fun y => call (Sum.inr (Sum.inl y)) with
      sign := fun i _ msg rnd => if h : Honest (G := setting ℓ W) i then above (⟨i, h⟩, (ascii "rime/open-65/session", msg), rnd) else pure none }
  { σ := State ℓ W, Z := Bytes ⊕ Own ℓ W, V := Low ℓ W, ν := laws fipsLaw Own.law
    first := fun vk => (fun y : Input ℓ W × State ℓ W =>
      let vs := fun i => if h : Honest (G := setting ℓ W) i then vk ⟨i, h⟩ else y.2.vs i
      ((y.1.1, y.1.2.1, vs), { y.2 with vs := vs })) <$> first
    host := answer m C'
    last := fun _ s => pure <| s.group.bind fun g => ((s.kept.passed.product (univ : Finset (Signers W)).toList).find? fun y =>
      W.identity.verify (s.vs y.2) (ascii "rime/open-65/session") (signed g.gid (_root_.Rime.number (G := setting ℓ W) y.2.1) y.1.2.1) (y.1.2.2 y.2) ∧
        ∀ S msg, (y.2.1, Note.bind S y.1.2.1 msg) ∉ s.log).map fun y =>
      (y.2, (ascii "rime/open-65/session", signed g.gid (_root_.Rime.number (G := setting ℓ W) y.2.1) y.1.2.1), y.1.2.2 y.2) }
def caller : Sim ℓ W (Common.Two (Tries.Call.Reply (ℓ := ℓ)) (Own.Ans (W := W))) :=
  { written (base true) fun y => above (Tries.Call.f y) with
    tries := (fun r : Option (Fin 64) => r.map (·, 0)) <$> above Tries.Call.tries
    deal := fun _ _ rest => (fun r : Option (Vec 6 Fq) => r.getD 0) <$> above (Tries.Call.deal rest)
    check := fun j _ e => above (Tries.Call.load j e)
    renew := fun g i k c K => do
      let P := placeOf ℓ i k.S.1
      let pads ← each (β := Wraps ℓ) ℓ.n fun j => if j ∈ k.S.1.erase i then own (.pad g.gid j k.S (c.cms j)) else pure 0
      let pair ← sample (each _ fun _ : Index ℓ => pairLaw W P)
      let r : Option (Fin ℓ.K → High) ← above (Tries.Call.bind (K.rows.idxOf (i, k.S)) c.mu c.pick
        fun j => c.sealed j - (∑ n, pads n + k.sw) (live ℓ.K c.pick j))
      pure (r.elim (none, K) fun hv => (some { k with
        pair := pair, slot := K.slots
        hv := atLive c.pick hv fun j => encodeHigh (Common.image g.A ((nonceOf (W := W) P (pair j)).getD 0)) },
        { K with slots := K.slots + 1 }))
    results := fun _ _ k _ _ _ => (fun r : Option (Results ℓ) => r.getD fun _ => none) <$> above (Tries.Call.sign k.slot) }
def toTries : Layer (Input ℓ W) (Replies ℓ W) Dealt.Output (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) where
  σ := State ℓ W
  Z := Own ℓ W
  V := Own.Ans
  ν := Own.law
  first i := starts i.1 i.2
  host := answer caller C'
  last o _ := pure (format o.1 o.2.1, o.2.2.1)

def boxAnswer (W : World ℓ.n) (f : Bytes → Prog Q R Out) (draw : Place → Prog Q R (Option (Fin ℓ.K → Pair))) :
    (x : Tries.Call ℓ) → Tries.State ℓ × Bool → Prog Q R (x.Reply × Tries.State ℓ × Bool)
  | .bind r mu pick off, (s, won) => match s.key, s.rows[r]? with
    | some t, some (P, N) => if s.bound.length < W.qS then do
        match ← draw P with
        | some x => do
          let hv := fun k => encodeHigh (Common.image s.A (x k))
          let p ← each ℓ.K fun k => steer f s.A t ℓ.hidden mu.bytes (dec ℓ.t (off k + (hv k).wrap))
          pure (some hv, { s with bound := s.bound ++ [⟨P, N, mu, pick, x, p, false⟩] }, won)
        | none => pure (none, s, true)
      else pure (none, s, won)
    | _, _ => pure (none, s, won)
  | x, (s, won) => (fun r => (r.1, r.2, won)) <$> (Tries.answer W x s).via f
def boxFirst : Prog Q R ((Key × Mat) × Tries.State ℓ × Bool) :=
  (fun i => (i, ⟨i.1, i.2, none, none, [], false, []⟩, false)) <$> sample (unif (Key × Mat))
def boxLast (f : Bytes → Prog Q R Out) (weak : Bool) (o : Bytes × Bytes) (s : Tries.State ℓ × Bool) : Prog Q R Bool :=
  if s.2 then pure true else s.1.key.elim (pure false) fun t =>
    (fun r => decide (¬ s.1.lost ∧ ∃ x ∈ r, Tries.Wins weak s.1 x)) <$> pointOf f ⟨s.1.rho, s.1.A, high t⟩ o.1 o.2
def streamed (ℓ : Line) (W : World ℓ.n) (weak : Bool) : Game (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) :=
  .on (V := fun _ => Out) fipsLaw boxFirst (boxAnswer W call fun P => some <$> sample (each ℓ.K fun _ => nonceLaw W P))
    (boxLast call weak)
def twice (next : Prog Q R Strings) (P : Place) : Prog Q R (Option (Fin ℓ.K → Pair)) :=
  (fun x => if ∀ k, (x k).isSome then some fun k => (x k).getD 0 else none) <$> each ℓ.K fun _ => do
    (gaussianSample (32 * P.V, 1) (P.V, 1) (← next)).elim (gaussianSample (32 * P.V, 1) (P.V, 1) <$> next) fun x => pure (some x)
def toStreams (ℓ : Line) (W : World ℓ.n) (weak : Bool) :
    Layer (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) Unit (fun _ : Unit => Strings) Bool where
  σ := Tries.State ℓ × Bool
  Z := Bytes
  V _ := Out
  ν := fipsLaw
  first _ := boxFirst
  host := boxAnswer W (fun y => call (Sum.inr y)) (twice (above ()))
  last := boxLast (fun y => call (Sum.inr y)) weak
def void (ℓ : Line) : ℝ := ⨆ j, ((unif Strings).map (gaussianSample (32 * (ℓ.place j).V, 1) ((ℓ.place j).V, 1)) none).toReal

def toMsis {G : Setting} (T : Signer G) (C' : PieceSet G) :
    Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output Mat (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := Dealt.State T
  Z := Dealt.Ora T
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first A := do
    let rho ← sample (unif Key); let ks ← sample (unif (Party G → Key))
    pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
  host x s := (Dealt.answer C' x s).via fun | .f y => call (Sum.inl y) | z => call (Sum.inr z)
  last o s := let z (y : Bytes) : Vec 5 Fq := (Strong.sigDecode y).elim 0 (·.z)
    pure (z o.2.2.1 - z o.2.2.2, -s.A.app (z o.2.2.1 - z o.2.2.2))

structure Fit (C' : PieceSet (setting ℓ W)) : Prop where (inside : W.C ⊆ C'.1) (few : ℓ.K + 4 ≤ 160) (fits : ℓ.t ≤ ℓ.n)
def work (ℓ : Line) : ℕ := 20 * (ℓ.K + 4) + 2 * ℓ.n + 16
def seedCount (W : World ℓ.n) : ℕ := 2 * (ℓ.K + 4) * W.qOff + W.qC
def Each (P : ∀ (ℓ : Line) (W : World ℓ.n), PieceSet (setting ℓ W) → Win → Player ℓ W → Prop) : Prop :=
  ∀ (ℓ : Line) (W : World ℓ.n) C' c B, Fit C' → c ≠ .strong → P ℓ W C' c B
def Stores : Prop := Each fun ℓ W C' c B => (dealtGame (Sig ℓ W) c C').chance B ≤ (logged C' c fun ok _ => ok).chance B
def Clashes : Prop := Each fun ℓ _ C' c B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N →
  (logged C' c fun ok _ => ok).chance B ≤ (logged C' c clear).chance B + v.collide 1 (work ℓ * (N + 2)) (1 / 2 ^ 512)
def Onces : Prop := Each fun _ W C' c B => (logged C' c clear).chance B ≤ (early C' c clear).chance B + W.qOff ^ 2 / 2 ^ 384
def Backs : Prop := Each fun _ W C' c B => (early C' c clear).chance B ≤ (early C' c (backed c)).chance B +
  if c = .weak then 0 else ∑ j : Signers W, euf W.identity ((toSigner W.identity j).run ((toForge C').run B))
def Pads : Prop := Each fun ℓ W C' c B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N →
  let n := work ℓ * (N + 2); let μ : ℝ := seedCount W / 2 ^ 384
  ∃ a, 0 ≤ a ∧ (early C' c (backed c)).chance B ≤ a + seedCount W ^ 2 / 2 ^ 385 ∧
    Near a ((late C' false c (sharp c)).chance B) (v.hideX 1 n μ) (v.hideE 1 n μ)
def Parts : Prop := Each fun ℓ _ C' c B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N →
  (late C' false c (sharp c)).chance B ≤ (late C' true c (sharp c)).chance B + v.factor 1 (work ℓ * (N + 2)) (2 ^ 512)
def Renews : Prop := Each fun _ _ C' c B => (late C' true c (sharp c)).chance B ≤ (lazily C' c (sharp c)).chance B
def Boxes : Prop := Each fun ℓ W C' c B =>
  (lazily C' c (sharp c)).chance B ≤ (streamed ℓ W (c = .weak)).chance ((toTries C').run B)
def Streams : Prop := ∀ (ℓ : Line) (W : World ℓ.n) weak B, (streamed ℓ W weak).chance B ≤ (triesOpen ℓ W weak).chance B +
  streams W.prf ((toStreams ℓ W weak).run B ()) + W.qS * ℓ.K * void ℓ ^ 2

def Sessions : Prop := Each fun ℓ W C' c B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N →
  let n := work ℓ * (N + 2); let μ : ℝ := seedCount W / 2 ^ 384; let D := (toTries C').run B; let weak : Bool := c = .weak
  (dealtGame (Sig ℓ W) c C').chance B ≤ v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 384 + seedCount W ^ 2 / 2 ^ 385 +
    (if c = .weak then 0 else ∑ j : Signers W, euf W.identity ((toSigner W.identity j).run ((toForge C').run B))) +
    (√((triesOpen ℓ W weak).chance D + streams W.prf ((toStreams ℓ W weak).run D ()) + W.qS * ℓ.K * void ℓ ^ 2 +
      v.factor 1 n (2 ^ 512) + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2
def Two : Prop := ∀ (G : Setting) (T : Signer G) C' B,
  (dealtGame T .strong C').chance B ≤ (dealtGame T .released C').chance B + Strong.msis ((toMsis T C').run B)
def Works : Prop := ∀ (ℓ : Line) (W : World ℓ.n) g a room (x : Req ℓ W) s, Law.Calls (fun _ => true) (Open.step g a room x s) (work ℓ)

abbrev Cells (ℓ : Line) (W : World ℓ.n) := (p : Stem ℓ W × Seed) → Option p.1.Ans
def reads {G : Setting} {T : Signer G} (s : (x : T.P) → Prog Q R (T.A x)) (f : Bytes → Prog Q R Out) :
    (x : Dealt.Call T) → Prog Q R x.Reply
  | .s x => s x | .f y => f y | .tries => pure none | .deal _ => pure none | .load .. => pure false | .name .. => pure ()
  | .request .. => pure (none, [])
def boxReads (f : Bytes → Prog Q R Out) : (x : Tries.Call ℓ) → Prog Q R x.Reply
  | .f y => f y | .tries => pure none | .deal _ => pure none | .load .. => pure false | .bind .. => pure none | .sign _ => pure none
abbrev every {Q' : Type} (o' : Q' → Bool) : Q' ⊕ Z → Bool := Sum.elim o' fun _ => true
def TriesShape : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (setting ℓ W)),
  (toTries C').Reads isOra Tries.Call.isOra (·.kept.cells) (fun t => reads (T := Sig ℓ W)
    (fun x => overlaid (base true) x { Kept.empty with cells := t }) fun y => above (Tries.Call.f y)) (max · 2) ∧
  ∃ Inv, (∀ s, Inv s → {p | s.kept.cells p ≠ none}.encard ≤ ((ℓ.K + 5) * W.qC : ℕ)) ∧
    (toTries C').Steps isOra (every Tries.Call.isOra) Inv (work ℓ) ∧
    (toTries C').Steps isOra (onBelow Tries.Call.isOra) Inv (work ℓ) ∧
    (toTries C').Steps isOra (onBelow (!Tries.Call.isOra ·)) Inv (2 ^ ℓ.n)
def OtherShapes : Prop := (∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (setting ℓ W)),
    (toForge C').Reads isOra (fun _ => false) (fun _ => ()) (fun _ => reads (T := Sig ℓ W)
      (fun x => call (Sum.inr (Sum.inr (Own.h x)))) fun y => call (Sum.inr (Sum.inl y))) (fun _ => 1) ∧
    (toForge C').Steps isOra (every fun _ => false) (fun _ => True) (work ℓ) ∧
    (toForge C').Steps isOra (onBelow fun _ => true) (fun _ => True) 1) ∧
  (∀ (ℓ : Line) (W : World ℓ.n) weak, (toStreams ℓ W weak).Reads Tries.Call.isOra (fun _ => false) (fun _ => ())
      (fun _ => boxReads fun y => call (Sum.inr y)) (fun _ => 1) ∧
    (toStreams ℓ W weak).Steps Tries.Call.isOra (every fun _ => false) (fun _ => True) (16 * ℓ.K + 7) ∧
    (toStreams ℓ W weak).Steps Tries.Call.isOra (onBelow fun _ => true) (fun _ => True) (2 * ℓ.K)) ∧
  ∀ (G : Setting) (T : Signer G) C' w, (∀ g a room x s, Law.Calls (fun _ => true) (T.step g a room x s) w) →
    (toMsis T C').Reads Dealt.Call.isOra (fun _ => true) (fun _ => ()) (fun _ => reads
      (fun x => call (Sum.inr (Dealt.Ora.s x))) fun y => call (Sum.inl y)) (max · 1) ∧
    (toMsis T C').Steps Dealt.Call.isOra (every fun _ => true) (fun _ => True) w
end Rime.Sess
