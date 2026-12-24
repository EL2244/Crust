import Refine.Freshet.Statement.Holds
/-!
# The claims on the code of the views

One claim for each public call on settings, members, terms, tables, votes, notarizations, finalizations and cards. In
f x ⦃ r => P r ⦄ the call f x returns some r for which P r holds, so it does not panic, overflow or read out of range.
Incoming bytes are any strings of under 2^61 bytes. Each claim gives the whole result: the reply, the next state with its
invariant, or the kind of refusal.

The claims rest on duties of the caller. The claims on a value take the setting under which it was made (Prepare.Guards says what gathered votes do under another), and public fields are read and not written. A
holding is loaded once, since loading clears its marks. Each session has a note of its own. An Opened or a Carded that did not come from check has passed the same tests in
the caller. The dealer for tests, Debug and the bodies of ML-KEM have no claim. Prepare.Guards has the claim on Members::fit.
-/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical Polynomial
open Refine.Nilas (Within modQ IsMat)
open Refine.RangeKeys (fq Red rowsOf Wide Gives Replies A32 A64)
open Refine.RangeKeys.Spec (lagrange points pack zeros evaluate)
open Refine.QuorumLock (Elem elem Reduced AllReduced)

/-- A string has under 2^61 bytes. -/
def Short (l : List U8) : Prop := l.length < 2 ^ 61
/-- The step changed the state x to y and gave r, as s says. A refusal leaves the state as it was. -/
def Steps {α β σ τ : Type} (f : α → β) (g : σ → τ) (I : σ → Prop) (x : σ) (r : core.result.Result α freshet.Abort) (y : σ)
    (s : Except Spec.Abort (β × τ)) : Prop :=
  match r with
  | .Ok a => s = .ok (f a, g y) ∧ I y
  | .Err k => s = .error k ∧ y = x
/-- The same for a step with no reply. -/
abbrev Changes {σ τ : Type} (g : σ → τ) (I : σ → Prop) (x : σ) (r : core.result.Result Unit freshet.Abort) (y : σ)
    (s : Except Spec.Abort τ) : Prop := Steps id g I x r y (((), ·) <$> s)
variable (O : Oracles) (s : Setting)

/-- The setting for N parties, and the sizes and weights that it gives. -/
def Settings : Prop :=
  (∀ n, setting.Setting.new n ⦃ r => if (⟨n.val⟩ : Setting).Ok then ∃ x, r = .Ok x ∧ SettingIs x ⟨n.val⟩ else r = .Err .Members ⦄) ∧
  ∀ x s, SettingIs x s → x.row_len ⦃ r => r.val = s.rowLen ⦄ ∧ x.share_len ⦃ r => r.val = s.shareLen ⦄ ∧
    x.first_len ⦃ r => r.val = s.firstLen ⦄ ∧ x.second_len ⦃ r => r.val = s.secondLen ⦄ ∧
    x.claim_len ⦃ r => r.val = s.claimLen ⦄ ∧ x.record_len ⦃ r => r.val = s.recordLen ⦄ ∧
    (∀ c : Usize, c.val ≤ s.n → x.list_len c ⦃ r => r.val = s.listLen c.val ⦄) ∧
    (∀ u : Usize, u.val < s.slots → x.slot u ⦃ r => r.val < q ∧ (r.val : Fq) = slot u.val ⦄) ∧
    (∀ a b : U32, a.val ∈ s.parties → b.val ∈ s.parties → x.inverse_gap a b ⦃ r => r.val < q ∧ (r.val : Fq) = (a.val - b.val : Fq)⁻¹ ⦄) ∧
    ∀ (P : Slice U32) (a : U32), (nats P.val).Nodup → nats P.val ⊆ s.parties → a.val < q →
      x.weights P a ⦃ r => Red r.val ∧ fq r.val = lagrange (points (nats P.val)) a.val ⦄

/-- The members, the strings that they sign, and lists of signatures. -/
def Lists : Prop := ∀ [X : Ext] (x : setting.Setting), Under X O x s →
  (∀ frame (keys : Slice U8), members.Members.new x frame keys ⦃ r =>
    Gives id membersOf (fun _ => True) r (newMembers O s (bytes frame.val) (bytes keys.val)) ⦄) ∧
  (∀ (m : members.Members) (i : Usize) (body σ : Slice U8), Short body.val →
    m.message i body ⦃ r => bytes r.val = (membersOf m).message i.val (bytes body.val) ⦄ ∧
    m.verify i body σ ⦃ b => b = true ↔ (membersOf m).Signed O i.val (bytes body.val) (bytes σ.val) ⦄ ∧
    m.check x body i σ ⦃ b => b = true ↔ (membersOf m).Fit s ∧ (membersOf m).Check O s (bytes body.val) i.val (bytes σ.val) ⦄) ∧
  (∀ (c : Usize) (list : Slice U8), members.signers x c list ⦃ r => r.map (nats ·.val) = signers s c.val (bytes list.val) ⦄ ∧
    (c.val < s.n → s.listLen (c.val + 1) ≤ list.val.length →
      members.signature x list c ⦃ r => bytes r.val = signature s (bytes list.val) c.val ⦄)) ∧
  (∀ who : Slice Usize, nats who.val ⊆ s.parties → members.head x who ⦃ r => bytes r.val = listHead s (nats who.val) ⦄) ∧
  ∀ tab, members.retirement tab ⦃ r => bytes r.val = [14] ++ bytes tab.val ⦄

/-- Terms on any values of their fields with note and keys under 2^61 bytes, and entries whose high bits lie below 16. -/
def Readers : Prop := Wide → ∀ x, SettingIs x s →
  (∀ first views span, table.Terms.count x first views span ⦃ r =>
    Gives id (·.val) (fun _ => True) r (keyCount s first.val views.val span.val) ⦄) ∧
  (∀ (b : Slice U8) (a : Usize), Short b.val → table.Terms.decode x b a ⦃ r =>
    Gives id (fun y => (termsOf y.1, y.2.val)) (fun y => (termsOf y.1).Ok s) r (readTerms s (bytes b.val) a.val) ⦄) ∧
  (∀ τ : table.Terms, Short τ.note.val → Short τ.keys.val → τ.encode ⦃ r => bytes r.val = (termsOf τ).bytes ⦄ ∧
    (∀ v, τ.place v ⦃ r => Gives id (·.val) (fun _ => True) r ((termsOf τ).place v.val) ⦄) ∧
    (∀ M : Slice U8, τ.view_of M ⦃ r => Gives id (·.val) (fun _ => True) r ((termsOf τ).viewOf (bytes M.val)) ⦄) ∧
    τ.expand ⦃ r => if (termsOf τ).Expand then ∃ k, r = .Ok k ∧ KeysAre k.val (termsOf τ) else r = .Err .Malformed ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) (e : table.Entry), Short out.val → Within 16 6 e.w1.val →
    e.put out ⦃ r => bytes r.val = bytes out.val ++ (entryOf e).bytes ⦄ ∧
    table.Entry.put_none out ⦃ r => bytes r.val = bytes out.val ++ be 4 noNonce ++ zeros 770 ⦄) ∧
  (∀ (b : Slice U8) (a n : Usize), a.val + n.val ≤ b.val.length → n.val ≤ 8 →
    table.number b a n ⦃ r => r.val = numberAt (bytes b.val) a.val n.val ⦄) ∧
  ∀ base : Slice U32, s.Rising (nats base.val) → table.extension x base ⦃ r => (∀ w ∈ r.val, Red w.val) ∧ rowsOf r.val =
    (List.range (s.n + 1)).map fun a : ℕ => if a ∈ nats base.val then [] else lagrange (points (nats base.val)) a ⦄

/-- Tables. -/
def Tables : Prop :=
  (∀ [X : Ext] (x : setting.Setting) (b : Slice U8), Under X O x s → Short b.val → table.Table.decode x b ⦃ r =>
    Gives id tableOf TableGood r (readTable O s (bytes b.val)) ⦄) ∧
  (∀ plan (τ : table.Terms) (base entries : Slice U8), Wide → Short τ.note.val → Short τ.keys.val →
    base.val.length + entries.val.length < 2 ^ 60 → table.Table.encode plan τ base entries ⦃ r =>
      bytes r.val = bytes plan.val ++ (termsOf τ).bytes ++ bytes base.val ++ bytes entries.val ⦄) ∧
  ∀ T, TableGood T → table.Table.impl.bytes T ⦃ r => bytes r.val = (tableOf T).bytes ⦄ ∧
    (∀ p : Usize, p.val < T.terms.views.val → T.nonce p ⦃ r => r.val = ((tableOf T).entry p.val).nonce ⦄) ∧
    ∀ v, T.place v ⦃ r => Gives id (·.val) (fun _ => True) r ((tableOf T).place v.val) ⦄

/-- The card of a session, and the test of a finalization by FIPS 204's Verify, with loops cut at the bounds of the crate mldsa. -/
def Cards : Prop := ∀ [X : Ext] (x : setting.Setting), Under X O x s →
  (∀ b : Slice U8, Short b.val →
    card.Carded.read x b ⦃ r => Gives id (fun y => (cardedOf y.1, y.2.val)) (fun y => CardedGood s y.1) r (readCard s (bytes b.val)) ⦄ ∧
    ∀ m count, (membersOf m).Fit s → card.Carded.check x m count b ⦃ r =>
      Gives id cardedOf (CardedGood s) r (checkCard O s (membersOf m) count.val (bytes b.val)) ⦄) ∧
  (∀ k (M fin : Slice U8), CardedGood s k → Short M.val →
    k.verify M fin ⦃ b => b = true ↔ (cardedOf k).Takes Stock (bytes M.val) (bytes fin.val) ⦄) ∧
  (∀ m tab (τ : table.Terms), τ.note.val.length + τ.keys.val.length < 2 ^ 61 →
    card.front tab τ ⦃ r => bytes r.val = bytes tab.val ++ (termsOf τ).bytes ⦄ ∧
    card.statement m tab τ ⦃ r => bytes r.val = vouchBody (membersOf m) (bytes tab.val) (termsOf τ) ⦄) ∧
  ∀ a M : Slice U8, Short a.val → Short M.val → card.salted a M ⦃ r => bytes r.val = bytes a.val ++ bytes M.val ⦄

/-- The polynomial with these coefficients, lowest first. -/
def polyOf (p : List U32) : Fq[X] := ∑ k ∈ Finset.range p.length, monomial k (p[k]!.val : Fq)
/-- The decoder, on any values at distinct parties. -/
def Decoder : Prop := ∀ x, SettingIs x s →
  (∀ (p : Slice U32) (a : U32), Red p.val → a.val < q → decode.evaluate p a ⦃ r => r.val < q ∧ (r.val : Fq) = (polyOf p.val).eval (a.val : Fq) ⦄) ∧
  ∀ (P y : Slice U32) (d : Usize), (nats P.val).Nodup → nats P.val ⊆ s.parties → y.val.length = P.val.length → Red y.val →
    d.val ≤ s.n → decode.nearest x P y d ⦃ r => r.map (polyOf ·.val) = nearest (nats P.val) (fq y.val) d.val ∧
      ∀ p ∈ r, Red p.val ∧ p.val.length ≤ d.val + 1 ∧ p.val.getLast? ≠ some 0#u32 ⦄

/-- The choice of a shift, among 512 times 16 at most. -/
def Steers : Prop := ∀ [X : Ext] (A : Mat), Runs X O → (∀ m, IsMat m A → steer.Steer.new m ⦃ r => SteerIs r A ⦄) ∧
  ∀ x nonce w (count : U16), SteerIs x A → Within q 6 w.val → count.val ≤ 16 → x.entry nonce w count ⦃ e =>
    entryOf e = steer O A nonce.val (modQ 6 w.val) count.val ∧ Within 16 6 e.w1.val ⦄

/-- The public constants, and the copies. -/
def Constants : Prop :=
  SALT_LEN.val = 48 ∧ FINAL_LEN ⦃ r => r.val = 3357 ⦄ ∧ table.ENTRY_LEN ⦃ r => r.val = 774 ⦄ ∧ table.NONE.val = noNonce ∧ table.SHIFTS.val = 8192 ∧
  [members.LOCKED, members.VOUCH, members.RETIRE, members.JOIN].map (·.val) = [12, 13, 14, 15] ∧
  [setting.LOCKS, setting.POLY_LEN, setting.TAG_LEN, setting.SPICE_LEN].map (·.val) = [4, 736, 10, 16] ∧
  ints setting.KEY_FIRST.val = [1, 7, 0, 0, 0, 0] ∧ ints setting.KEY_SECOND.val = [1, 3, 0, 0, 0, 0] ∧
  ints setting.NONCE_FIRST.val = [1, 7, 49, 346, 519, 0] ∧ (∀ x, setting.Setting.Insts.CoreCloneClone.clone x = ok x) ∧
  (∀ x, table.Terms.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, lock.Ballot.Insts.CoreCloneClone.clone x = ok x) ∧
  ∀ x, notarization.Opened.Insts.CoreCloneClone.clone x = ok x

variable [Lock]
/-- The hashes of a view, each on its byte form. -/
def Labels : Prop := ∀ [X : Ext], Wide → Runs X O → ∀ (d : A64) (b c : Slice U8) (n : Usize), Short b.val → Short c.val →
  label.table n b ⦃ r => bytes r.val = bytesG O "freshet/table" (le 1 n.val ++ bytes b.val) 64 ⦄ ∧
  label.members n b c ⦃ r => bytes r.val = bytesG O "freshet/members" (le 1 n.val ++ bytes b.val ++ bytes c.val) 64 ⦄ ∧
  label.digest d b ⦃ r => bytes r.val = digest O (bytes d.val) (bytes b.val) ⦄ ∧
  label.multipliers d ⦃ r => ∀ k < 2, Reduced r.val[k]! ∧ elem U r.val[k]! = multiplier O (bytes d.val) k ⦄ ∧
  label.salt d b ⦃ r => bytes r.val = bytesG O "freshet/salt" (bytes d.val ++ bytes b.val) 48 ⦄ ∧
  (∀ coins : A32, label.private coins d b n ⦃ r => Red r.val ∧
    fq r.val = valsG O "freshet/private" (bytes coins.val ++ bytes d.val ++ bytes b.val) 0 n.val ⦄) ∧
  ∀ l i j : U8, label.spice b l d ⦃ r => bytes r.val = spice O (bytes b.val) l.val (bytes d.val) ⦄ ∧ ∀ a, Reduced a →
    label.check d l i a ⦃ r => bytes r.val = check O (bytes d.val) l.val i.val (elem U a) ⦄ ∧
    label.pad d i a n ⦃ r => Red r.val ∧ fq r.val = pad O (bytes d.val) i.val (elem U a) n.val ⦄ ∧
    (b.val.length = 16 → label.tag d l b i j a ⦃ r => bytes r.val = tag O (bytes d.val) l.val (bytes b.val) i.val j.val (elem U a) ⦄)
/-- The writers of shares and elements, and the weighted sum of a column. -/
def Writers : Prop := Wide → ∀ (out : alloc.vec.Vec U8) (v : Slice U32) (l : Slice Elem), Short out.val → Red v.val → (∀ a ∈ l.val, Reduced a) →
  (256 ∣ v.val.length → v.val.length < 2 ^ 56 → holding.put_share out v ⦃ r => bytes r.val = bytes out.val ++ pack (fq v.val) ⦄) ∧
  (l.val.length < 2 ^ 56 → holding.put_elements out l ⦃ r => bytes r.val = bytes out.val ++ encs (elems l.val) ⦄) ∧
  (v.val.length ≤ l.val.length → holding.carry l v ⦃ r => Reduced r ∧ elem U r = carry (elems l.val) (fq v.val) ⦄)
/-- A holding keeps its invariant for its own table. With a table of another digest, each step refuses. Another table with the same digest, as from a collision
of G, passes this test, and the steps have a claim on it only if the holding keeps its invariant for it too. -/
def Own (T : table.Table) (h : holding.Holding) : Prop := h.tab = T.tab → HoldingGood (tableOf T) h
/-- The head of a holding, loading, and the two votes with the marks of plain votes. -/
def Votes : Prop :=
  (∀ (me : Usize) tab seed (keys : Slice U32), Wide → Red keys.val → 256 ∣ keys.val.length → keys.val.length < 2 ^ 56 →
    holding.Holding.head me tab seed keys ⦃ r => bytes r.val.val = holdingHead me.val (bytes tab.val) (bytes seed.val) (fq keys.val) ⦄) ∧
  (∀ h, holding.Holding.impl.bytes h ⦃ r => bytes r.val = (holdingOf h).bytes ⦄ ∧ holding.Holding.impl.me h = ok h.me) ∧
  ∀ [X : Ext] (T : table.Table), Wide → Runs X O → TableGood T →
    (∀ b, holding.Holding.load T b ⦃ r => Gives id holdingOf (HoldingGood (tableOf T)) r (load (tableOf T) (bytes b.val.val)) ⦄) ∧
    ∀ h, Own T h →
      (∀ v, h.pass T v ⦃ r y => Changes holdingOf (Own T) h r y ((holdingOf h).pass (tableOf T) v.val) ⦄ ∧
        h.pass_final T v ⦃ r y => Changes holdingOf (Own T) h r y ((holdingOf h).passFinal (tableOf T) v.val) ⦄) ∧
      ∀ M : Slice U8, Short M.val →
        h.notarize T M ⦃ r y => Steps (bytes ·.val) holdingOf (Own T) h r y ((holdingOf h).notarize O (tableOf T) (bytes M.val)) ⦄ ∧
        ∀ o : notarization.Opened, o.n.val = (tableOf T).s.n → h.finalize T M o ⦃ r y =>
          Steps (bytes ·.val) holdingOf (Own T) h r y ((holdingOf h).finalize O (tableOf T) (bytes M.val) (openedOf o)) ⦄

/-- The test of a notarization, and the challenge that follows from it. -/
def Notarizations : Prop := ∀ [X : Ext] (x : setting.Setting), Under X O x s →
  (∀ M b : Slice U8, Short M.val →
    notarization.Claim.read x M b ⦃ r =>
      Gives id claimOf (fun c => AllReduced c.poly.val (s.f + 1) ∧ c.n.val = s.n) r (readClaim O s (bytes M.val) (bytes b.val)) ⦄ ∧
    (∀ m, (membersOf m).Fit s → notarization.Claim.check x m M b ⦃ r =>
      Gives id openedOf (·.n.val = s.n) r (checkClaim O s (membersOf m) (bytes M.val) (bytes b.val)) ⦄) ∧
    ∀ tab, Short b.val → notarization.statement tab b M ⦃ r => bytes r.val = statement (bytes tab.val) (bytes b.val) (bytes M.val) ⦄) ∧
  (∀ c : notarization.Claim, c.accept ⦃ o => openedOf o = (claimOf c).accept ∧ o.n = c.n ⦄ ∧ ∀ i : Usize, i.val ≤ s.n →
    AllReduced c.poly.val (s.f + 1) → Short c.message.val → c.statement i ⦃ r => bytes r.val = (claimOf c).body O i.val ⦄) ∧
  ∀ o : notarization.Opened, notarization.Opened.impl.tab o = ok o.tab ∧ ∀ T, TableGood T → Short o.message.val →
    o.n.val = (tableOf T).s.n → o.challenge T ⦃ r => Gives id challengeOf ChallengeGood r ((openedOf o).challenge O (tableOf T)) ⦄

/-- The rows of a lock, and the gathering of notarize votes. The count of tests lies below 2^61. -/
def Gathers : Prop := ∀ [X : Ext] (x : setting.Setting), Under X O x s →
  (∀ l dig, lock.Tally.new x l dig ⦃ y => tallyOf y = .new s l.val (bytes dig.val) ∧ TallyGood O s y ⦄) ∧
  (∀ (p : Slice Elem) (i : Usize), (∀ a ∈ p.val, Reduced a) → i.val < q →
    lock.value_at p i ⦃ r => Reduced r ∧ elem U r = valueAt (elems p.val) i.val ⦄) ∧
  (∀ y, TallyGood O s y → (∀ i, y.has i ⦃ b => b = true ↔ (tallyOf y).Has i.val ⦄) ∧
    y.false_rows x ⦃ r => nats r.val = (tallyOf y).falseRows O s ⦄ ∧
    ∀ order, y.tests.val < 2 ^ 61 → lock.Tally.open y x order ⦃ r z => tallyOf z = (tallyOf y).open O s (nats order.val) ∧
      TallyGood O s z ∧ r.map (·.val) = if z.opened.val = [] then none else some z.opened.val ⦄) ∧
  (∀ tab (M : Slice U8), Short M.val →
    notarization.Rows.new x tab M ⦃ y => votesOf y = .new O s (bytes tab.val) (bytes M.val) ∧ RowsGood O s y ⦄) ∧
  ∀ y, RowsGood O s y →
    (∀ i (vote : Slice U8), y.add x i vote ⦃ r z => Changes votesOf (RowsGood O s) y r z ((votesOf y).add s i.val (bytes vote.val)) ⦄) ∧
    ∀ order, y.tally.tests.val < 2 ^ 61 → notarization.Rows.open y x order ⦃ r z =>
      (r.map fun a => (bytes a.1.val, nats a.2.val), votesOf z) = (votesOf y).open O s (nats order.val) ∧ RowsGood O s z ⦄

/-- The gathering of finalize votes into one signature. The three counts lie below 2^61. -/
def Assembles : Prop := ∀ [X : Ext] (x : setting.Setting), Under X O x s →
  (∀ tab (M : Slice U8), Short M.val →
    finalization.Shares.new x tab M ⦃ y => sharesOf y = .new O s (bytes tab.val) (bytes M.val) ∧ SharesGood O s y ⦄) ∧
  ∀ y, SharesGood O s y →
    (∀ i (vote : Slice U8), y.add x i vote ⦃ r z => Changes sharesOf (SharesGood O s) y r z ((sharesOf y).add s i.val (bytes vote.val)) ⦄) ∧
    ∀ T o coins order, TableGood T → (o.dig = y.dig → o.tab = T.tab → (tableOf T).s = s) → Short o.message.val →
      o.n.val = (tableOf T).s.n →
      y.tally.tests.val < 2 ^ 61 → y.met.val < 2 ^ 61 → y.decodings.val < 2 ^ 61 → y.assemble T o coins order ⦃ r z =>
        (r.map fun a => (bytes a.1.val, nats a.2.val), sharesOf z) =
          (sharesOf y).assemble O (tableOf T) (openedOf o) (bytes coins.val) (nats order.val) ∧ SharesGood O s z ⦄

end Refine.Freshet
