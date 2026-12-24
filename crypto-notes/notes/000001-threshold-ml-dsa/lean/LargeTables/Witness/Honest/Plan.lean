import LargeTables.Statement.Programs.Joined
import LargeTables.Statement.Engine.Honest
import LargeTables.Statement.Wire.Honest
import LargeTables.Proof.Honest.Passes
import LargeTables.Proof.Join.Values

/-! # Honest runs: the coordinators and the claims

No holder is corrupt. A written coordinator runs batches, key generation, Commit and one list. -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Name Shares Sums committed)

/-! ## One batch on the engine, from any state -/
section Engine
variable {G : Setting}
/-- The vectors of points of given wires fit their degrees. -/
def Given (P : G.Program) (t : G.Store) (mem : G.H → G.Dg → G.Outs) : Prop := (∀ j ρ x, (P.given j t (mem j) ρ x).isSome) ∧
  ∀ ρ x, (G.kind ρ).Fits univ ((P.shape ρ x).deg G.f) fun j => (P.given j t (mem j) ρ x).getD 0
/-- A start of the run on values: given wires from their points, sources and masks in their domains, and chosen rows from the private values. -/
def Starts (P : G.Program) (t : G.Store) (mem : G.H → G.Dg → G.Outs) (priv : G.H → G.Priv) (w : G.Vals) : Prop := ∀ ρ x, match P.role ρ x with
  | .stored _ | .carried .. => w.1 ρ x = (P.shape ρ x).values univ fun j => (P.given j t (mem j) ρ x).getD 0
  | .known y => w.1 ρ x = y
  | .drawn | .kept _ => w.1 ρ x ∈ (P.shape ρ x).domain
  | .chosen feed => w.1 ρ x = ∑ l, feed l (priv l)
  | _ => w.1 ρ x = 0
end Engine
/-- **A batch passes from any state** in which all holders have drawn n salts and hold the given wires. All get one digest and points of the values that the
program computes, and keep them. The last term pays for a name or a digest that one of c earlier calls holds. -/
def PassesAnywhere : Prop := ∀ (G : Setting) (C' B : Finset G.H) (X : G.Profile) (P : G.Program) fix (ask : (G.H → G.Dg) → G.Name) priv (n c : ℕ) (s : G.State),
  G.Ok → P.Good → P.Corrects fix → #B = G.f → #C' = G.f → (∀ σ, X (ask σ) = some ⟨P, σ⟩) → s.1.parties.known.isSome → (∀ j, s.1.salts.count j = n) →
  Given P s.1.store s.1.memory → Tab.size s.2 ≤ c →
  mean (lawWith (host C' X) (batch P B fix ask priv (n + 1)) s) (fun r => ind (¬ ∃ g w y, Starts P s.1.store s.1.memory priv w ∧ ∀ j,
    r.1 j = some (g, P.outs C' (P.run w P.depth) y j) ∧ r.2.1.memory j g = P.outs C' (P.run w P.depth) y j)) ≤
    .ofReal (15 * G.top * P.load + (G.top + 6) * (c + G.top + 6) / Fintype.card G.Dg)

/-! ## The coordinator in the game -/
/-- One call for each holder, in turn. -/
def every {H Q β : Type} {R : Q → Type} [Fintype H] [Inhabited β] (f : H → Prog Q R β) : Prog Q R (H → β) :=
  (univ : Finset H).toList.foldlM (fun y j => update y j <$> f j) default
variable {p : Profile} {F : Frame p}
section Player
variable {Z β : Type} {B : Z → Type}
def turned (β : Type) (B : Z → Type) (x : F.Turn Z) : F.Player Z β B (x.Reply β B) := call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B)) (.inr x)
/-- What the coordinator does in the engine: at the start, and between the starts and the results of run n, where it learns the last digest. -/
structure Clerk (F : Frame p) (Z β : Type) (B : Z → Type) where
  init : Prog Z B Unit
  mid : F.Order → ℕ → (p.Party → Option (F.Dg × β)) → Prog Z B F.Dg
variable (K : Clerk F Z β B)
/-- A batch as run n: salts, starts, the rounds, and the collection. It gives the last digest and what the holders send. -/
def batchOn (o : F.Order) (n : ℕ) : F.Player Z β B (F.Dg × (p.Party → Option F.Sent)) := do
  let σ : p.Party → Option F.Dg ← every fun j => turned β B (.draw j)
  let a : p.Party → Option (F.Dg × β) ← every fun j => turned β B (.start j (o, fun l => (σ l).getD (Classical.arbitrary _)))
  let g ← (K.mid o n a).via fun z => turned β B (.engine z)
  pure (g, ← every fun j => turned β B (.collect j n))
/-- The points in the messages of a list. -/
def pointsOf (m : p.Party → Option F.Sent) (l : p.Party) : F.Entries := ((m l).map (·.1)).getD {}
/-- The replies to a list. -/
def listOn (β : Type) (B : Z → Type) (m : p.Party → Option F.Sent) : F.Player Z β B (p.Party → Option F.Sent) :=
  every fun j => turned β B (.take j (∑ l ∈ univ.erase j, ((m l).map (·.2 j)).getD 0) (pointsOf m))
/-- **Key generation:** two batches and four lists. It gives the name of the key and the public key. -/
def keyOn : F.Player Z β B (F.Dg × Public) := do
  let (g, m₁) ← batchOn K .first 1
  let _ ← listOn β B m₁
  let (_, m₂) ← batchOn K (.second g (opened fun a => Entries.at (pointsOf m₁) (.inr a))) 2
  let m₃ ← listOn β B m₂; let A : Option Mat ← turned β B .matrix
  let m₄ ← listOn β B m₃; let _ ← listOn β B m₄
  pure (g, (seedOf fun a => Entries.at (pointsOf m₃) (.inr a), A.getD 0), imageOf fun a => Entries.at (pointsOf m₄) (.inr a))
/-- A move of the game on messages. -/
def movedOn (β : Type) (B : Z → Type) : (x : Bytes ⊕ Wire.Turn F.rings) → F.Player Z β B (Two (fun _ => Out) Wire.Turn.Reply x)
  | .inl z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B)) (.inl z)
  | .inr (.move x) => turned β B (.move x)
  | .inr .key => pure none
  | .inr (.share _) | .inr (.make _) | .inr (.hold ..) => pure ()
/-- Commit on the attempt a, and w* with r digits. All terms of a place of w but the last count as zero, as in Statement/Wire/Honest. -/
def opening (r : ℕ) (k : Public) (a : Name) : Adversary p (Sums × Moulin.Digits) := do
  let s : Sums := (← LargeTables.ask (.commit a ⟨0, 0, 0, 0, 0, 0⟩)).getD 0
  let w := committed r k.1.2 s.1 (List.replicate (p.T₂ - 1) 0 ++ [s.2])
  (∅ : Finset p.Party)ᶜ.toList.forM fun j => do let _ ← LargeTables.ask (.take j a w)
  pure (s, w)
/-- Commit, and one list of the signers S on the attempt a, its coin and the kit κ, on messages. -/
def closing (R : Wire.Rings p) (r : ℕ) (S : Finset p.Party) (k : Public) (msg : Bytes) (a κ : Name) : Wire.Player R (Option Sig) := do
  let named : MoulinTables.Item → Wire.Named R := fun _ => .coin 0 0
  let ((s, w), T) ← (opening r k a).serve (Wire.Clerk.clerk ∅ named 0) {}
  let sums := List.replicate (a + 1) s
  (fun o => o.1.bind (·.sig)) <$> (serveList ∅ k sums ⟨S, msg, a, [⟨a, w, κ⟩]⟩ [1]).serve (Wire.Clerk.clerk ∅ named fun b => (sums.getD b 0).1) T
/-- **A whole run:** the key, from a dealer or from key generation, a batch of attempts, a batch of kits, and Commit and three rounds on one of each. It gives the
public key and the signature. -/
def signWith (dealer : Bool) (r : ℕ) (S : Finset p.Party) (msg : Bytes) (a : F.Index) : F.Player Z β B (Public × Option Sig) := do
  K.init.via fun z => turned β B (.engine z)
  let (kid, k, n) ← if dealer then (do let k : Option Public ← turned β B .key; turned β B (.share (fun _ => {}) 0); pure (none, k.getD default, 0))
    else (fun x => (some x.1, x.2, 2)) <$> keyOn K
  (k, ·) <$> (do
    let (g, _) ← batchOn K (.attempts kid (a.val + 2)) (n + 1); let (g', _) ← batchOn K (.kits kid (a.val + 2)) (n + 2)
    (closing F.rings r S k msg (F.name g a) (F.name g' a)).via (movedOn β B))
/-- The signature of this run. -/
def signOn (dealer : Bool) (r : ℕ) (S : Finset p.Party) (msg : Bytes) (a : F.Index) : F.Player Z β B (Option Sig) := (·.2) <$> signWith K dealer r S msg a
end Player

/-- The rounds of a batch on the real engine, with the last digest, which the coordinator forms from the public replies. -/
def mailRounds (P : F.setting.Program) (B : Finset p.Party) (c : p.Party → F.setting.Drafts) (n : ℕ) :
    ℕ → (p.Party → F.setting.Sent) → F.Dg × ℕ → Prog F.Mail (fun z => Call.Ans _ z.call) F.Dg
  | 0, _, g => pure g.1
  | i + 1, m, g => do
    let e (j : p.Party) := P.answer B c m j
    let pub : Option F.setting.Pub := ((univ : Finset p.Party).toList.head?.map e).bind fun
      | .notes x => some (.notes x) | .level x => some (.level x) | .blind x => some (.blind x)
      | .form _ y o => some (.opened (fun l ρ => if ρ ∈ P.rings then listAt ρ F.setting.f' y ((F.kind ρ).pts.x l) else 0) o) | _ => none
    let g' ← pub.elim (pure g) fun x => (fun a : F.Dg × F.setting.Coins => (a.1, g.2 + 1)) <$> call (Mail.hash (.chain g.2 g.1 x))
    mailRounds P B c n i (← every fun j => call (Mail.reply j n (e j))) g'
/-- The coordinator of the real engine, with the corrections fix and new polynomials that vanish on B. It names zero streams. -/
def mailClerk (X : F.Rules) (B : Finset p.Party) (fix : F.Order → F.Dg → (p.Party → F.Listed) →+ p.Party → F.setting.Drafts) :
    Clerk F F.Mail F.setting.Sent fun z => Call.Ans _ z.call where
  init := call (Mail.fix fun _ => ⟨0, 0, 0, 0, 0, 0⟩)
  mid o n a := (X.program o).elim (pure (Classical.arbitrary _)) fun P => let m (j : p.Party) : F.setting.Sent := ((a j).map (·.2)).getD .stop
    let g := (((univ : Finset p.Party).toList.head?.bind a).map (·.1)).getD (Classical.arbitrary _)
    mailRounds P B (fix o g fun j => match m j with | .deal _ l => l | _ => 0) n (P.depth + P.height + 5) m (g, 0)
/-- The coordinator beside the functionality. It lets all pass, with zero shifts and zero points of C'. -/
def runClerk (F : Frame p) : Clerk F F.setting.Adv ℕ (Adv.Ans _) where
  init := call (Adv.ready (G := F.setting))
  mid _ n a := do
    let _ ← every fun j => call (R := Adv.Ans _) (Adv.pass (G := F.setting) j n [] 0 0)
    pure ((((univ : Finset p.Party).toList.head?.bind a).map (·.1)).getD (Classical.arbitrary _))

/-! ## The claims on the game -/
/-- All holders have stored one key, and it is good. -/
def Stored (s : F.Home) (C' : Finset p.Party) : Prop := (∃ g, ∀ j, s.stage j = .stored (some g)) ∧ s.desk.book.key ≠ none ∧ s.Good ∅ C'
/-- **An honest run stores a good key** at all holders, beside the functionality. -/
def KeyStores : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair), Setup F X ∅ C' → F.Sized →
  0 < (func ∅ C' X.profile).Pr (closed ((fun r => Stored r.2 C') <$> runs ∅ C' Q F.runPorts false ν
    (do (runClerk F).init.via (fun z => turned _ _ (.engine z)); keyOn (runClerk F))))
/-- The corrections of all programs. -/
def Mended (X : F.Rules) (fix : F.Order → F.Dg → (p.Party → F.Listed) →+ p.Party → F.setting.Drafts) : Prop := ∀ o P, X.program o = some P → P.Corrects fun g => fix o g
/-- **The same on the messages of the real engine.** -/
def KeyStoresOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) fix,
  Setup F X ∅ C' → F.Sized → Mended X fix → 0 < (real ∅ C' X.profile).Pr (closed ((fun r => Stored r.2 C') <$> runs ∅ C' Q F.mailPorts false ν
    (do (mailClerk X C' fix).init.via (fun z => turned _ _ (.engine z)); keyOn (mailClerk X C' fix))))
/-- The stock verifier accepts the output under the stored key, and the message is signed. -/
def signing {Q Z β : Type} {A : Q → Type} {B : Z → Type} (C' : Finset p.Party) (N : ℕ) (E : Ports F Q A Z β B) (dealer : Bool) (ν : Shares → PMF Pair)
    (P : F.Player Z β B (Option Sig)) (msg : Bytes) : Prog (Q ⊕ Bytes) (Two A fun _ => Out) Prop := do
  let (y, s) ← runs ∅ C' N E dealer ν P
  match y, s.desk.book.key with
  | some y, some k => pure ((← accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 k.pk msg y) ∧ msg ∈ s.desk.book.signed ∧ ¬ s.split)
  | _, _ => pure False
/-- At zero shares the sampler can give zero, and -1 at places of the wide part. -/
def Gives (ν : Shares → PMF Pair) : Prop := ∀ (a : Shares) (y : Pair), (∀ i, a.1 i = none ∧ y.1 i = 0 ∨ a.1 i = some 0 ∧ (y.1 i = 0 ∨ y.1 i = -1)) →
  (∀ i, (a.2 i = none ∨ a.2 i = some 0) ∧ y.2 i = 0) → y ∈ (ν a).support
/-- **A whole run on the messages of the real engine can sign,** with a dealer or with key generation, for each set of T signers, each message and each such
sampler. -/
def SignsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' S : Finset p.Party) (Q r : ℕ) (dealer : Bool) (msg : Bytes) fix (h : 1 < F.most) ν,
  Setup F X ∅ C' → F.Sized → Mended X fix → Gives ν → #S = p.T → 1 ≤ Q → p.rank = Moulin.ranked → MoulinTables.digitError r p.T₂ ≤ 40000 →
  0 < (real ∅ C' X.profile).Pr (closed (signing C' Q F.mailPorts dealer ν (signOn (mailClerk X C' fix) dealer r S msg ⟨0, by omega⟩) msg))

end LargeTables.Witness.Honest
