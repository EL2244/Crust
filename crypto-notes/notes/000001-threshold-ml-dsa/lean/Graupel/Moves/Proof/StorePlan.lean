import Graupel.Moves.Statement.Claim
/-! # Across resharing under adaptive corruption: the games on the stores, and their hops -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Nothing)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α : Type} (F : Prims E L kem.CT)

/-! ## A ledger beside the stores -/
/-- The events of the stores, and what the proof notes beside them: a tag is sent or passes under a hidden key, a nonce is
drawn, a run gets its mark, a coin key is read, a hidden stored key is zero, a capsule is opened, a machine is corrupted, a capsule is sent,
and a call has a form that the parties' code does not make. -/
inductive Mark (L : Line) (CT : Type)
  | event (e : Event L CT) | told (h : Label L CT) (x : TagIn) | passed (h : Label L CT) (x : TagIn) | drew (u : Digest)
  | joined (rid : Digest) | kept (s : Seat L) (k : Key) (handle record : Digest) | zero
  | opened (s : Seat L) (c : CT) | fell (s : Seat L) | aimed (s : Seat L) (r : ℕ) (me k : Number) (tid : Digest) (dest : Seat L) | odd
/-- The name of the key that a reference names, if it is hidden. -/
def Vault.shut (v : Vault L kem) (s : Seat L) (ref : Ref) : Option (Label L kem.CT) :=
  (v.label s (match ref with | .held j => .held j | .made r k => .made r k)).filter v.Hidden
/-- What a call with the reply y adds after its events, from the states before and after it. -/
def noted (v v' : Vault L kem) : (x : Door L kem) → x.Reply → List (Mark L kem.CT)
  | .key s _ (.tag ref x), _ => ((v.shut s ref).map (.told · x)).toList
  | .key s _ (.test ref x _), true => ((v.shut s ref).map (.passed · x)).toList
  | .key _ _ (.draw _ _ .nonce _), u => [.drew u]
  | .key s _ (.keep r _ handle share N), _ => .kept s (v.ring s).hk handle (record F s.2 share N (v'.ring s).held) ::
      if ∃ j ≠ s.2, (v.shut s (.made r (newNo j))).isSome ∧ (v'.ring s).held j = 0 then [.zero] else []
  | .key s _ (.link r _ k _ got), _ => if ((v.ring s).sent r k).isSome then [.opened s got] else []
  | .join rid _, _ => [.joined rid]
  | .fall s _, _ => [.fell s]
  | _, _ => []
/-- The machine reads a stored key while it keeps no share, or at a party outside the new committee. -/
def Vault.Stray (v : Vault L kem) (s : Seat L) (j : Party) : Prop := (v.origin s).elim (s.1 ≠ 0) (·.2.2 ≤ j.val)
/-- Forms of calls that the parties' code does not make: such a read; a capsule to oneself, a second one at the same place, or
one that gives a number of a request a second machine; a pair key with no capsule sent for it; and a share that is kept
with no pair key toward an honest party. -/
def Odd (l : List (Mark L kem.CT)) (v : Vault L kem) (s : Seat L) : KeyCall L kem.CT → Prop
  | .sign j _ | .tag (.held j) _ | .test (.held j) .. => v.Stray s j
  | .draw me .. => me.val < 128 ∧ v.Stray s s.2
  | .send r me _ k tid d => (me.val < 128 ∧ v.Stray s s.2) ∨ me = k ∨ d = s ∨ ∃ s' r' me' k' tid' d', .aimed s' r' me' k' tid' d' ∈ l ∧
      ((s', r', k') = (s, r, k) ∨ tid' = tid ∧ ∃ a ∈ [(me, s), (k, d)], ∃ b ∈ [(me', s'), (k', d')], a.1 = b.1 ∧ a.2 ≠ b.2)
  | .link r me k tid _ => ((v.ring s).sent r k).isSome ∧ ∀ d, .aimed s r me k tid d ∉ l
  | .keep r _ _ _ N => ∃ j : Party, j.val < N ∧ j ≠ s.2 ∧ (s.1, j) ∉ v.fallen ∧
      ∀ h ∈ v.link s r (newNo j), h.ends ≠ (s, s.1, j) ∧ h.ends ≠ ((s.1, j), s)
  | _ => False
/-- What a call adds before its events. -/
def warned (l : List (Mark L kem.CT)) (v : Vault L kem) : Door L kem → List (Mark L kem.CT)
  | .key s _ x => (match x with | .send r me _ k tid d => [.aimed s r me k tid d] | _ => []) ++ if Odd l v s x then [.odd] else []
  | _ => []
/-- The ledger after a call, newest first. -/
def ledger (l : List (Mark L kem.CT)) (v v' : Vault L kem) (x : Door L kem) (y : x.Reply) : List (Mark L kem.CT) :=
  noted F v v' x y ++ (v'.log.take (v'.log.length - v.log.length)).map .event ++ warned l v x ++ l
/-- The stores on hidden keys, with the ledger, which fin reads beside the caller's verdict. -/
def hidden (fin : Bool → List (Mark L kem.CT) → Prop) : Game (Seat L → kem.EK) (Door.Reply (L := L) (kem := kem)) Bool :=
  .on Spot.law ((fun k => (k.1, Vault.first k.1 k.2, [])) <$> closed (rings L kem))
    (fun x (s : Vault L kem × List (Mark L kem.CT)) => (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> stores F (tabled call) x s.1)
    fun b s => pure (decide (fin b s.2))
section
variable (l : List (Mark L CT))
/-- No end of the key was corrupted in l. -/
def Shut (h : Label L CT) : Prop := .fell h.ends.1 ∉ l ∧ .fell h.ends.2 ∉ l
/-- The mark is a read under a hidden key. -/
def Mark.Claims (h : Label L CT) (k : Key) (x : PrfIn CT) : Mark L CT → Prop
  | .event (.used h' k' x' true) => h' = h ∧ k' = k ∧ x' = x
  | .kept s k' a b => h = .hk s ∧ k' = k ∧ x = .coinKey a b
  | _ => False
/-- The mark is a read under a named key, hidden or not. -/
def Mark.Uses (h : Label L CT) (k : Key) (x : PrfIn CT) (e : Mark L CT) : Prop := e.Claims h k x ∨ e = .event (.used h k x false)
/-- Inputs that two keys may read: each end of a pair may hold a key of its own. -/
def Twofold : PrfIn CT → Prop | .pair .. | .tag _ | .point .. | .stored .. => True | _ => False
/-- Inputs whose value must be fresh when it is read. -/
def Once : PrfIn CT → Prop | .draw _ _ .nonce _ | .capsule .. => True | _ => False
variable (e : Mark L CT)
/-- The public table is read at a hidden key, on an input that goes with one that was or is now read under this key. -/
def Guess : Prop := (∃ k x h x', e = .event (.asked k x) ∧ tagOf x' = tagOf x ∧ Shut l h ∧ ∃ e' ∈ l, e'.Claims h k x') ∨
  ∃ h k x x', e.Claims h k x ∧ tagOf x' = tagOf x ∧ .event (.asked k x') ∈ l
/-- Forms and orders of calls that the protocol does not make. An input has a second name, or a third if two keys may read it. A name
has two keys. The stream of a pair in a run is read under two names or on two inputs. A fresh input is read twice, a
machine keeps a second share, a corruption names another share than the one that was kept, or a key or a stream belongs to a
run with no mark. -/
def Clash : Prop := e = .odd ∨ ∃ h k x, e.Uses h k x ∧ (
  (¬ Twofold x ∧ ∃ h' ≠ h, ∃ k' x', tagOf x' = tagOf x ∧ ∃ e' ∈ l, e'.Uses h' k' x') ∨
  (Twofold x ∧ ∃ h₁ ≠ h, ∃ h₂ ≠ h, h₁ ≠ h₂ ∧ (∃ k', ∃ e' ∈ l, e'.Claims h₁ k' x) ∧ ∃ k', ∃ e' ∈ l, e'.Claims h₂ k' x) ∨
  (∃ k' ≠ k, ∃ x', ∃ e' ∈ l, e'.Uses h k' x') ∨
  (∃ rid lo hi pad, x = .point rid lo hi pad ∧ e.Claims h k x ∧ ∃ h' k' lo' hi' pad', lo'.party = lo.party ∧ hi'.party = hi.party ∧
    (h', PrfIn.point rid lo' hi' pad') ≠ (h, x) ∧ ∃ e' ∈ l, e'.Claims h' k' (.point rid lo' hi' pad')) ∨
  (Once x ∧ ∃ e' ∈ l, e'.Uses h k x) ∨ (∃ s a b k' c d, e = .kept s k a b ∧ .kept s k' c d ∈ l) ∨
  (∃ s a b, e = .event (.used (.hk s) k (.coinKey a b) true) ∧ .kept s k a b ∉ l) ∨
  (∃ rid, ((∃ s, h = .coin s (some rid)) ∨ (∃ c i j, h = .pair c (some rid) i j) ∨ ∃ lo hi pad, x = .point rid lo hi pad) ∧ .joined rid ∉ l))
/-- The rare events: a guess, a capsule that opens to another key, a capsule for an honest machine that was made or opened before, a tag that passes
and was not sent, a nonce that was drawn before, two names of one input with one key, and a stored key that is zero. -/
def Lucky : Prop := (Guess l e ∧ ¬ Clash l e) ∨ (∃ c a b k k' x, e.Uses (.capsule c a b) k x ∧ .event (.wrapped c k' a b true) ∈ l ∧ k' ≠ k) ∨
  (∃ c k a b k' a' b', e = .event (.wrapped c k a b true) ∧ (.event (.wrapped c k' a' b' true) ∈ l ∨ .opened b c ∈ l)) ∨
  (∃ h x, e = .passed h x ∧ .told h x ∉ l) ∨ (∃ u, e = .drew u ∧ .drew u ∈ l) ∨
  (¬ Clash l e ∧ ∃ h h' k x, e.Claims h k x ∧ h' ≠ h ∧ ∃ e' ∈ l, e'.Claims h' k x) ∨ e = .zero
/-- Some mark meets P, beside the marks before it. -/
def Ever (P : List (Mark L CT) → Mark L CT → Prop) : Prop := ∃ e l', e :: l' <:+ l ∧ P l' e
end
/-- The game that is lost at a rare event or a clash, and the game that is won by a clash with no rare event and no
collision of records so far. -/
def good := hidden F fun b l => b ∧ ¬ Ever l Lucky ∧ ¬ Ever l Clash
def clashing := hidden F fun _ l => Ever l fun l' e => Clash l' e ∧ ¬ Ever (e :: l') Lucky ∧
  twins F (records ((e :: l').filterMap fun | .event y => some y | _ => none)) = none
/-- The real stores, where the caller loses if two records have one hash. -/
def honest : Game (Seat L → kem.EK) (Door.Reply (L := L) (kem := kem)) Bool := real F fun b v => b && (twins F (records v.log)).isNone

/-! ## The hop to hidden keys -/
/-- Marks the calls of the PRF, the calls of machines with the lists of nonces, the capsules for one machine, all capsules,
and the capsules that are opened. -/
def Door.asks : Door L kem → Bool | .ask .. => true | _ => false
def Door.toward (s : Seat L) : Door L kem → Bool | .key _ _ (.send _ _ _ _ _ d) => d = s | _ => false
def Door.sends : Door L kem → Bool | .key _ _ (.send ..) => true | _ => false
def Door.links : Door L kem → Bool | .key _ _ (.link ..) => true | _ => false
/-- The counts of a caller of the stores. -/
def Counted (B : (Seat L → kem.EK) → Prog (Door L kem) Door.Reply α) (q m : ℕ) (n : L.Place → ℕ) : Prop := ∀ i,
  Law.Calls Door.asks (B i) q ∧ Law.Calls (!Door.asks ·) (B i) m ∧ Law.Calls Door.sends (B i) (256 * ∑ r, n r) ∧
  ∀ s, Law.Calls (Door.toward s) (B i) (if s.2.val < L.n s.1 then n s.1 else 0)
/-- The terms on ML-KEM for a caller of the stores. -/
def kemTerms (B : (Seat L → kem.EK) → Prog (Door L kem) Door.Reply α) (δ γ : ℝ) (n : L.Place → ℕ) : ℝ := let N : ℝ := 256 * ∑ r, n r
  ∑ s : Seat L with s.2.val < L.n s.1, ∑ j ∈ range (n s.1), (|kem.cca ((toCca F s j).run B)| + δ + N * γ) + N ^ 2 * γ
/-- A corrupted machine makes no call, each machine is corrupted once, and keys are picked before any machine calls. -/
def Orderly : List (Seat L) → Bool → Prog (Door L kem) Door.Reply α → Prop
  | _, _, .ret _ => True
  | C, b, .draw _ k => ∀ y, Orderly C b (k y)
  | C, _, .ask (.key s ..) k => s ∉ C ∧ ∀ y, Orderly C true (k y)
  | C, b, .ask (.fall s _) k => s ∉ C ∧ ∀ y, Orderly (s :: C) b (k y)
  | C, b, .ask (.pick _) k => ¬ b ∧ ∀ y, Orderly C true (k y)
  | C, b, .ask (.ask ..) k | C, b, .ask (.join ..) k => ∀ y, Orderly C b (k y)
/-- The real and the hidden stores answer alike until a rare event or a clash. -/
def Until : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) B, (∀ i, Orderly [] false (B i)) →
  (honest F).chance B ≤ (good F).chance B + (clashing F).chance B +
    (hidden F fun _ l => Ever l fun l' e => Lucky l' e ∧ ¬ Ever l' Clash ∧ ¬ Ever l' Lucky).chance B
/-- The first such event is a rare one with small chance. -/
def Rarely : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) B δ γ (q m : ℕ) n, (∀ i, Orderly [] false (B i)) →
  kem.Fails δ → kem.Spread γ → Counted B q m n →
  (hidden F fun _ l => Ever l fun l' e => Lucky l' e ∧ ¬ Ever l' Clash ∧ ¬ Ever l' Lucky).chance B ≤
    kemTerms F B δ γ n + (4 * q + 2 ^ 11 * m) / 2 ^ 256 + 2 ^ 9 * m ^ 2 / 2 ^ 512

/-! ## The players with their checks -/
variable (S : Source) (rel : Bool)
/-- The other messages on which a party ran W1. -/
def others (w : Log (scheme F)) (msg : Bytes) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.inl (.openers ..)) _ => if r.msg = msg then none else some r.msg | _ => none
/-- The message does not count as signed. -/
def Fresh (g : Players F) (msg : Bytes) : Prop :=
  if rel then ∀ y z, New g.log (Released g.log g.record y z) msg else ∀ y, New g.log (g.log.Released y) msg
/-- The verdict, lost if the trace is not alive and if another message has the same μ. -/
def verdict (f : Bytes × Sig) (g : Players F) : Prog Oracles Oracles.Ans Bool := do
  let H (x : Bytes) : Prog Oracles Oracles.Ans Out := call (Sum.inl (Oracle.H x))
  let ok ← accepts H 55 g.log.pub.1.pk f.1 f.2
  let own ← digest H g.log.pub.1.pk f.1; let os ← (others F g.log f.1).mapM (digest H g.log.pub.1.pk)
  pure (decide (ok ∧ Fit g.log ∧ Fresh F rel g f.1 ∧ g.trace.Alive F g.handle ∧ own ∉ os))
def checked := players F S Tamper.Release.Opens (fun κ => decide (Short κ)) (verdict F rel) false
/-- The chance of a forgery at the count that rel chooses. -/
def forging (A : Adversary F S) : ℝ := if rel then forgeBy F S Tamper.Release.Opens A else forge F S .opened A
/-- One statement for all sources, lines and bounded adversaries. -/
def Always (p : ∀ (S : Source) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT), Adversary F S → ℕ → ℕ → (L.Place → ℕ) → Prop) : Prop :=
  ∀ S E L kem F A q M n, Sized L → Bounded F A q M n → p S E L kem F A q M n
/-- Collisions of the hash, repeated strings and two messages with one μ. Histories are formed by running steps again. -/
def Outer : Prop := Always fun S _ _ _ F A q M _ => ∀ rel, let k : ℝ := q + 2 ^ 15 * (M + 2)
  forging F S rel A ≤ advCollision F A + 1 / 2 ^ 256 + k * (k - 1) / 2 / 2 ^ 512 + (honest F).chance ((checked F S rel).run A)
/-- The players keep the order and the counts, and their last step does not reach the stores. -/
def Played : Prop := Always fun S _ _ _ F A q M n => ∀ rel, (∀ i, Orderly [] false ((checked F S rel).run A i)) ∧
  Counted ((checked F S rel).run A) (q + 2 ^ 16 * M) (2 ^ 16 * M) n ∧
  ∀ δ γ, kemTerms F ((checked F S rel).run A) δ γ n = advKem F A δ γ n
/-- They make no clash before a rare event. -/
def Sound : Prop := Always fun S _ _ _ F A _ _ _ => ∀ rel, (clashing F).chance ((checked F S rel).run A) = 0
/-- The last message comes no later than a release under any test. -/
def Later : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) A test, forge F S .answered A ≤ forgeBy F S test A
end Graupel.Reshare.Moves
