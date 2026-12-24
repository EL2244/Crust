import Rime.Mldsa87.Proof.HashBytes.GameSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Encoding
variable {G : Setting} {T : Signer G} {α : Type} (C : Coding T)
def Headed (y : Bytes) : Prop := 64 < y.length ∧ ∃ s ∈ tags, y.take 64 = padded s
structure Coding.Sound : Prop where
  one : Set.InjOn C.code {z | C.Own z}
  head : ∀ z, C.Own z → Headed (C.code z)
  fill : ∀ (z : Ora T) a r, (∀ rho, z ≠ .a rho) → C.reading (stream (C.fill z a r)) z = a
  rest : ∀ (z : Ora T) a, (∀ rho, z ≠ .a rho) → (C.packing z a).length ≤ C.L
  law : ∀ z : Ora T, (∀ rho, z ≠ .a rho) → (z.law.bind fun a => (unif (B C.L)).map (C.fill z a)) = unif (B C.L)
  count : ∀ x, Countable (T.A x)
def typed (l : Last T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) := { Mldsa87.game T .weak with last := l }
def toTyped (whole : Bool) : Layer (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Call.Reply (T := T)) (Forgery G) where
  σ := Unit
  Z := Bytes
  V _ := B C.L
  ν _ := unif _
  first vk := pure (vk, ())
  host
    | .hash (.o y), s => .ask (.inl (.ora (C.sort y))) fun a =>
        if whole then .ask (.inr y) fun r => .ret (C.fill _ a r, s) else .ret (C.fill _ a 0, s)
    | .hash (.a rho), s => .ask (.inl (.ora (.a rho))) fun a => .ret (a, s)
    | .send x _, s => .ask (.inl x) fun a => .ret (a, s)
  last f _ := pure f
abbrev Both (C : Coding T) : Bytes ⊕ Ora T → Type := Two (fun _ => B C.L) Ora.Ans
def joined : (z : Hash) → Prog (Bytes ⊕ Ora T) (Both C) (z.Ans C.L)
  | .o y => .ask (.inr (C.sort y)) fun a => .ask (.inl y) fun r => .ret (C.fill _ a r)
  | .a rho => .ask (.inr (.a rho)) .ret
def mid (whole : Bool) (l : Last T) : Game (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) :=
  .on (laws (fun _ => unif _) Ora.law) (((raise ((Mldsa87.game T .weak).first ())).via C.text).via (joined C))
    (fun x s => (answer C whole x s).via (joined C)) fun f s => ((raise (l f s)).via C.text).via (joined C)

def Good (z : Ora T) : Prop := (∃ rho, z = .a rho) ∨ C.sort (C.code z) = z
def Rare : (z : Ora T) → z.Ans → Prop | .f _, o => Headed (B.bytes o) | _, _ => False
def fips : Ora T → Bool | .f _ => true | _ => false
def Proper {Q : Type} {R : Q → Type} (good : Q → Prop) (rare : (x : Q) → R x → Prop) : Prog Q R α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw p k, P => ∀ b ∈ p.support, Proper good rare (k b) P
  | .ask x k, P => good x ∧ ∀ r, rare x r ∨ Proper good rare (k r) P
def Marked (s : State T) : Prop := ∃ a ∈ s.signers, Half a.1.rho
def found (f : Forgery G) (s : State T) : X T (Option (Group G)) := s.description.elim (pure none) fun p => (check p f.recoveryData).run
def halved (T : Signer G) := typed (T := T) fun f s =>
  lower ((fun g => decide (Marked s ∨ g.isSome ∧ Half f.recoveryData.publicValues.rho)) <$> found f s)
def rarely (l : Last T) := (typed l).logged Call.isOra fips fun _ _ log => ∃ a ∈ log, Rare a.1 a.2
structure Orderly (l : Last T) (Inv : State T → Prop) : Prop where
  first : Proper (Good C) Rare (raise ((Mldsa87.game T .weak).first ())) fun r => Inv r.2
  host : ∀ x s, C.Fair x → Inv s → Proper (Good C) Rare (Mldsa87.answer x s) fun r => Inv r.2 ∨ Marked r.2
  found : ∀ f s, Inv s → Proper (Good C) Rare (found f s) fun _ => True
  last : ∀ f s, Inv s → ¬ Half f.recoveryData.publicValues.rho → Proper (Good C) Rare (raise (l f s)) fun _ => True
  shape : ∀ f s, ∃ k, raise (l f s) = Whole.found f s >>= k ∧ k none = pure false
def GoodAsk : Mldsa87.Ask G T.P → Prop | .h x => C.Own (.s x) | .f y => ¬ Headed y | _ => True
def RareAsk : (x : Mldsa87.Ask G T.P) → x.Reply T.A → Prop | .f _, o => Headed (B.bytes o) | _, _ => False
def Plainly (l : List (Note G)) : Prop := ∀ ct pts, .answer ct pts ∈ l → ∀ x ∈ pts, ¬ Headed x.2
def Clean : Prop := ∃ ok : T.Link → Prop, ok T.empty ∧ ∀ g a room x s, ¬ Half g.rho → ok s →
  Proper (GoodAsk C) RareAsk (T.step g a room x s) fun r => ok r.2.1 ∧ Plainly r.2.2
structure Sizes (w : Wire G) : Prop where (fits : w.Fits) (ct : ∀ x, (w.ct x).length = 1568) (few : G.n ≤ 8) (pre : w.pre.length ≤ 16)
def points (l : List (Party G × Note G)) : List Bytes := l.flatMap fun | (_, .answer _ pts) => pts.map (·.2) | _ => []
def Fine {Q : Type} {R : Q → Type} (good : Q → Prop) (rare : (x : Q) → R x → Prop) (hash : Bytes → Prog Q R Out) : Prop :=
  ∀ y, ¬ Headed y → Proper good rare (hash y) fun o => ¬ Headed (B.bytes o)
abbrev Verdict (G : Setting) := PK → List (Party G × Note G) → Forgery G → Prog Bytes (fun _ => Out) Bool
def Ending (l : Last T) : Prop := ∃ v : Verdict G,
  (∀ f s, raise (l f s) = found f s >>= fun o => o.elim (pure false) fun g =>
    (v g.pk (under s.log g.gid) f).via fun y => call (Ora.f y)) ∧
  (∀ k m f, ¬ Half k.rho → (∀ x ∈ points m, ¬ Headed x) →
    Proper (¬ Headed ·) (fun _ o => Headed (B.bytes o)) (v k m f) fun _ => True) ∧
  ∀ k m f, Law.Calls (fun _ => true) (v k m f) ((points m).length + 14)

def Tabled : Prop := ∀ G (T : Signer G) (C : Coding T) whole l A, C.Sound → (game C whole l).chance A = (mid C whole l).chance A
def Strays : Prop := ∀ G (T : Signer G) (C : Coding T) whole l Inv A, C.Sound → Orderly C l Inv →
  let B := (toTyped C whole).run A
  (mid C whole l).chance A ≤ (typed l).chance B + (rarely l).chance B + (halved T).chance B
def Orders : Prop := ∀ G (T : Signer G) (C : Coding T) l, C.Sound → Sizes C.w → Clean C → Ending l → ∃ Inv, Orderly C l Inv
def Few (T : Signer G) (w : ℕ) : Prop := ∀ g a room x s, Leaves (fun r => (points (r.2.2.map (a.i, ·))).length ≤ w) (T.step g a room x s)
def Rares : Prop :=
  ∀ G (T : Signer G) C' ld w (l : Last T) (B : Mldsa87.Attacker T) (v : Gains) N, Keygen.Fit T C' ld w → Few T w → Ending l → v.Bounds Call.isOra B →
    Sends Call.isOra B N → (rarely l).chance B ≤ max 0 (v.search 1 (2 * Keygen.calls G w N) (72 / 2 ^ 512))
def Halves : Prop := ∀ G (T : Signer G) C' ld w (B : Mldsa87.Attacker T) (v : Gains) N, Keygen.Fit T C' ld w → Keygen.Pos v → v.Bounds Call.isOra B →
  Sends Call.isOra B N → let n := 2 * Keygen.calls G w N; let μ : ℝ := G.n / 2 ^ 256
  (halved T).chance B ≤ (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (72 / 2 ^ 256))
    + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Keygen.Shell.toEuf T).run ((toRec T).run B)))
    + v.hideE 1 n μ + G.n ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
structure Served (C : Coding T) (w : ℕ) : Prop where (sound : C.Sound) (sizes : Sizes C.w) (clean : Clean C) (few : Few T w)
def Steps : Prop := ∀ G (T : Signer G) (C : Coding T) whole l C' ld w A (u : Gains) N, Served C w → Keygen.Fit T C' ld w → Ending l →
  let B := (toTyped C whole).run A
  Keygen.Pos u → u.Bounds Call.isOra B → Sends Call.isOra B N →
  (game C whole l).chance A ≤ (typed l).chance B + heading B u (2 * Keygen.calls G w N)
end Rime.Mldsa87.Whole
