import Ogive.Proof.Plan.ThreeHide
import Ogive.Proof.Three.MarksOnce
/-! # Three signers on the box of terms: the tariff, the invariants and the steps in the early world -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
variable {Γ : Setting} {α : Type}
abbrev St (Γ : Setting) := (box Γ).State
abbrev Tb (Γ : Setting) := (box Γ).Table

/-! ## The tariff -/
/-- The public part of a point that holds a hidden value. -/
inductive Face (Γ : Setting)
  | str (pid : Hash) (G : Finset Γ.Party) (x : Use Γ) | coins (pid : Hash) (G : Finset Γ.Party) (j : ℕ) | noise (pid : Hash) (G : Finset Γ.Party) (j : ℕ)
  | cmt (pid : Hash) (a K : ℕ) (i : Γ.Party) | shf (d₁ : Hash) (k : ℕ) | msk (pb : Hash) (i : Γ.Party) | bld (lb : Hash)
def Hd.face : Hd Γ → Option (Face Γ)
  | str pid G x => some (.str pid G x) | coins pid G j => some (.coins pid G j) | noise pid G j => some (.noise pid G j) | cmt pid a K i => some (.cmt pid a K i)
  | shf _ _ d₁ k => some (.shf d₁ k) | msk pb S p _ => some (.msk pb (S p)) | bld _ _ lb => some (.bld lb) | _ => none
def faceAt : Cell Γ → Option (Face Γ)
  | .ora (.inr (.inl (.stream _ pid G (.nonce t j)))) => some (if Γ.u ∈ G then .coins pid G j else .str pid G (.nonce t j))
  | .ora (.inr (.inl (.stream _ pid G (.noise t j)))) => some (if Γ.u ∈ G then .noise pid G j else .str pid G (.noise t j))
  | .ora (.inr (.inl (.stream _ pid G x))) => some (.str pid G x) | .ora (.inr (.inl (.commit pid a K i _))) => some (.cmt pid a K i)
  | .ora (.inr (.inl (.shift _ d₁ k))) => some (.shf d₁ k) | .ora (.inr (.inl (.mask pb i _))) => some (.msk pb i)
  | .ora (.inr (.inl (.blind _ lb))) => some (.bld lb) | _ => none
def κ : ℝ≥0∞ := 1 / 2 ^ 256
def tariff : (box Γ).Tariff := ⟨fun z h => if ∃ f ∈ h.face, f ∈ faceAt z then κ else 0, fun _ _ => 0, fun _ => κ, 1 / 2 ^ 512⟩
/-- No two handles have one face. -/
def Sparse (l : List (Hd Γ)) : Prop := ∀ h ∈ l, ∀ h' ∈ l, ∀ f ∈ h.face, f ∈ h'.face → h = h'
def cap (s : St Γ) : ℝ≥0∞ := κ * (s.asked.length + s.tried.length : ℕ) + 1 / 2 ^ 512 * Terms.tri s.count
variable (G : Tb Γ)
/-- What each call of the box must meet. -/
def Ok (s : St Γ) (x : (box Γ).Call) : Prop := ¬ s.hit → tariff.Fair s x ∧ Sparse (Terms.step false G x s).2.made
/-- What then holds on all states. -/
structure Base (s : St Γ) : Prop where
  (paid : s.Paid tariff) (le : s.charge ≤ cap s) (calm : s.Calm false G) (facts : Terms.Fits s.facts (Terms.val false G))
/-- The calls of p from s are fair, and Q holds at the end if no call has hit. -/
def Run (p : X Γ α) (s : St Γ) (Q : α → St Γ → Prop) : Prop :=
  Base G s → Along (Terms.steps false G) (Ok G) p s fun a s' => Base G s' ∧ (¬ s'.hit → Q a s')

/-! ## What the box may have shown -/
/-- The cells that public calls reach. -/
def Tame : Cell Γ → Prop
  | .ora (.inr (.inr (.mask ..))) | .ora (.inr (.inr (.number ..))) | .ora (.inr (.inr (.piece ..))) => True
  | .ora (.inr (.inr x)) => x.Known | .ora _ => True | _ => False
def Hd.Shape : Hd Γ → Prop
  | sd _ _ _ i => i ≠ Γ.u | coins _ G _ | noise _ G _ => Γ.u ∈ G | str _ G x => Γ.u ∈ G → ∃ d j, x = .half d j | cmn G _ => Γ.u ∉ G
  | bld S _ _ => Γ.u ∉ univ.image S | msk _ S p _ => Seated .three S ∧ S p ≠ Γ.u | junk => False | _ => True
variable (β : Books Γ) (e : Extra Γ)
/-- The party has sent Release on lb. -/
def Sent (m : Γ.Party) (lb : Hash) : Prop := ∃ d c, e.lbs (m, d) = some c ∧ c.2.2 = lb
/-- A fact may read the handle. -/
def Open : Hd Γ → Prop
  | .key G _ => Γ.u ∈ G | .toss pid => (β.pools pid).isSome | .str _ G (.half d j) => Γ.u ∈ G ∨ (β.lists (j, d)).isSome
  | .sd pid a K _ => ∃ w, e.plan (pid, a) = some (K, w) | .gate l m ct => (l = Γ.u ∨ m = Γ.u) ∨ ∃ pid a o, β.opens (l, pid, a) = some o ∧ o.ct = ct
  | .seal l m lb => (l = Γ.u ∨ m = Γ.u) ∨ Sent e m lb | .cmn .. => False | _ => True
/-- The look belongs to an Open. -/
def Seen (b : Gated Γ) : Prop := ∃ o P, β.opens (b.i, b.pid, b.a) = some o ∧ β.seat b.i b.pid = some P ∧ o.K = b.K ∧ o.ct = b.ct ∧ b.S = P.S ∧ b.p = P.p
/-- Why a handle is still shut. -/
def Hid : Hd Γ → Prop
  | .cmt pid a K _ => ¬ ∃ w, e.plan (pid, a) = some (K, w) | .msk _ S p lb => ∃ q, q ≠ p ∧ S q ≠ Γ.u ∧ ¬ Sent e (S q) lb
  | .coins .. | .noise .. | .shf .. => False | _ => True
/-- Where the books hold a handle. -/
def Filed : Hd Γ → Prop
  | .cmt pid _ _ i => ∃ P ∈ β.pools pid, Sits i P | .shf pid S d _ => (β.live d).isSome ∧ ∃ i l, β.lists (i, d) = some l ∧ l.pid = pid ∧ l.more.S = S
  | .msk pb S p lb => ∃ d c y l, e.lbs (S p, d) = some c ∧ c.2.2 = lb ∧ β.gave (S p, d) = some y ∧ y.pb = pb ∧
      β.lists (S p, d) = some l ∧ l.more.S = S
  | .bld S pid lb => ∃ i d c l, e.lbs (i, d) = some c ∧ c.2.2 = lb ∧ β.lists (i, d) = some l ∧ l.pid = pid ∧ l.more.S = S
  | _ => True
/-- What the proof of hiding needs of the books. It follows from TidyBlocks. -/
structure Blocks : Prop where
  pools : ∀ pid P, β.pools pid = some P → Seated .three P.S
  opens : ∀ i pid a o, β.opens (i, pid, a) = some o → ∃ P ∈ β.pools pid, Sits i P
  contents : ∀ y y' o o', β.opens y = some o → β.opens y' = some o' → o.ct = o'.ct → y.2 = y'.2 ∧ o = o'
  planned : ∀ pid a P K cm sum, β.pools pid = some P → β.Complete P.S pid a K cm sum → ∃ w, e.plan (pid, a) = some (K, w)
variable (s : St Γ)
structure Guard : Prop where
  facts : ∀ φ ∈ s.facts, (∀ h ∈ φ.reads, Open β e h) ∨ ∃ b y, φ = .seen b y ∧ Seen β b
  shut : ∀ h ∈ s.shut, ¬ h.Known ∧ Hid e h
  shape : ∀ h ∈ s.made, h.Shape
  lean : Sparse s.made
  tame : ∀ z ∈ s.asked, Tame z
  toks : ∀ pid a K i, (Hd.sd pid a K i ∈ s.made → Hd.tok pid a K i ∈ s.made) ∧
    (Hd.tok pid a K i ∈ s.made → Terms.Fact.has (𝒯 := box Γ) (.tok pid a K i) (G.pub (atH (.token pid a K i))) ∈ s.facts)

/-! ## The books and the oracle -/
/-- The point was called, and has the answer y. -/
def Has (z : Cell Γ) (y : z.Ans) : Prop := z ∈ s.asked ∧ G.pub z = y
/-- What honest code and public code read. -/
def inner (A : Mat) (z : Ora .three Γ) : z.Ans := seen .plain A G.pub (fun _ => none) z
def outer (z : Ora .three Γ) : z.Ans := G.pub (.ora z)
structure WiredBlocks : Prop where
  sent : ∀ i pid a K x, β.sent (i, pid, a) = some (K, x) → Hd.cmt pid a K i ∈ s.made ∧ Terms.val false G (.cmt pid a K i) = x
  opens : ∀ i pid a o P, β.opens (i, pid, a) = some o → β.pools pid = some P →
    Has G s (atH (.content pid P.S a o.K o.cm o.sum)) o.ct ∧ ∀ l, Sum.inl (o.cm l) ∈ s.noted
  unlocked : ∀ pid a K i, Hd.cmt pid a K i ∈ s.made → Hd.cmt pid a K i ∉ s.shut → ∃ w, e.plan (pid, a) = some (K, w)
  reads : ∀ y ∈ β.asked, Has G s (atH (.commit y.pid y.a y.K y.i y.sd)) y.x
  read : ∀ pid a K i sd, atH (.commit pid a K i sd) ∈ s.asked → (⟨pid, a, K, i, sd, G.pub (atH (.commit pid a K i sd))⟩ : Read Γ) ∈ β.asked
  plan : ∀ pid a K w P cm sum, e.plan (pid, a) = some (K, w) → β.pools pid = some P → β.Complete P.S pid a K cm sum →
    ∃ pad : Fin 3 → Fin 64 → Γ.ρ.Half, (w = below K fun t => Γ.ρ.opened (sum t - Form.three.add fun l => pad l t)) ∧ ∀ l,
      (P.S l ≠ Γ.u → pad l = (((β.sent (P.S l, pid, a)).map (·.2.2)).bind (padsOf K)).getD 0) ∧
      (P.S l = Γ.u → ∀ sd x, Has G s (atH (.commit pid a K Γ.u sd)) x → x.1 = cm l → pad l = (padsOf K x.2).getD 0)
variable (a : Rho × Mat)
structure WiredLists : Prop where
  lists : ∀ y l k, β.lists y = some l → β.key = some k →
    Has G s (atH (.list l.pid l.more.S l.more.approvers l.more.w l.mu (l.places.map fun x => (x.j, x.ct)))) y.2 ∧
    ∃ o, Has G s (atY (Common.take 64 (G.pub (atY (PK.of a k.2).encode)) ++ l.more.msg)) o ∧ Common.take 64 o = l.mu
  digs : ∀ y l k (t : ℕ) z, β.lists y = some l → β.key = some k → (e.digs y)[t]? = some z →
    z.places = Hop.eval (outer G) (picks a.2 k.2 y.2 l z.coin (startOf β y.1 y.2 t) z.n) ∧
    ∃ d₀, Has G s (atH (.stage d₀ z.n z.kit (z.places.map (·.2.2.ctilde)))) z.d ∧ match t with
      | 0 => Has G s (atH (.opened y.2 z.coin)) d₀
      | t + 1 => ∃ z' ∈ (e.digs y)[t]?, ∃ c ∈ z.told, Has G s (atH (.claim z'.d c.1 z'.places.length 0 c.2)) d₀
  pbs : ∀ y (t : ℕ) z, (β.stages y)[t]? = some z → Has G s (atH (.asked (match t with | 0 => y.2 | t + 1 => (β.stages y)[t]?.elim 0 (·.pb)) z.rq)) z.pb
  gave : ∀ y z, β.gave y = some z → Has G s (atH (.asked ((β.stages y).getLast?.elim 0 (·.pb)) (.release z.n z.told))) z.pb
  lbs : ∀ y c, e.lbs y = some c → ∃ z ∈ (e.digs y).getLast?, ∃ d, Has G s (atH (.claim z.d c.1.1 c.2.1 (claimed c.2.1) c.1.2)) d ∧ Has G s (atH (.call d c.2.1)) c.2.2
  masked : ∀ i d c y l P, e.lbs (i, d) = some c → β.gave (i, d) = some y → β.at i d = some (l, P) → β.sealed (i, d) = none → Hd.msk y.pb P.S P.p c.2.2 ∈ s.made
structure Inv : Prop where
  (guard : Guard G β e s) (filed : ∀ h ∈ s.made, Filed β e h) (blocks : WiredBlocks G β e s) (lists : WiredLists G β e s a)

/-! ## The steps -/
def isBad : Sec Γ → Bool | .cell _ | .write _ => true | _ => false
/-- On the early box a call has the answer of the plain mode (modules Three/HideAnswers). -/
def Answers : Prop := ∀ (Γ : Setting) (G : Tb Γ) A (c : Sec Γ) s, ¬ isBad c → NoDraw (tr c) ∧ NoDraw (serveSec .plain A c fun _ => none) ∧
  Hop.eval G.pub (serveSec .plain A c fun _ => none) = ((Terms.runs false G (tr c) s).1, fun _ => none)
/-- The vault of these games makes no other call (the same modules). -/
def Spares : Prop := ∀ (Γ : Setting) a x₀ β e, (∀ x : Op Γ, Law.Calls isBad (answer late a x₀ x β e) 0) ∧ ∀ o, Law.Calls isBad (verdict late a x₀ o β e) 0
/-- A step of the class c is fair, fails no check on digests unless a call hits, and keeps the invariant. -/
def Keeps (c : {Γ : Setting} → Op Γ → Prop) : Prop := ∀ (Γ : Setting) (G : Tb Γ) a x₀ (x : Op Γ) β e s, c x → e.Fine → Tidy late β e → Pre β e x → MarksStep.Once β e →
  Inv G β e s a → Run G ((step late a x₀ x β e).via tr) s fun y s' => ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a)
def early : Op Γ → Prop | .ora _ | .deal _ | .toss .. | .commit .. => True | _ => False
def opening : Op Γ → Prop | .open .. => True | _ => False
def taking : Op Γ → Prop | .take .. => True | _ => False
def listing : Op Γ → Prop | .name .. | .list .. | .coin .. | .shows .. => True | _ => False
def scoring : Op Γ → Prop | .score .. => True | _ => False
def giving : Op Γ → Prop | .release .. => True | _ => False
/-- A forgery on a message of no opened list has a new μ (modules Three/HideEnd). -/
def Ends : Prop := ∀ (Γ : Setting) (G : Tb Γ) a x₀ o β e s, e.Fine → Tidy late β e → Inv G β e s a → Run G (last o (a, x₀, β, e)) s fun b _ =>
  (Hop.eval G.pub ((verdict (plain 2) a x₀ o β e).serve (serveSec .plain a.2) fun _ => none)).1 = true → b = true
def isPaid : (box Γ).Call → Bool | .ask _ | .make _ | .bind _ | .note _ | .test _ => true | _ => false
/-- The calls of the box that cost (modules Three/HideCount). -/
def Counts : Prop := ∀ (Γ : Setting) (B : Caller Γ) q n, Counts3 B q n → Law.Calls isPaid (play first serve last B) (4 * hashes q n)
/-- The join (modules Three/HideJoin). -/
def Joins : Prop := Tidies → Answers → Spares → Keeps early → Keeps opening → Keeps taking → Keeps listing → Keeps scoring → Keeps giving → Ends →
  Counts → Enters
end Ogive.Three.Proof.Hide
