import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Sessions
open Moulin MoulinMajority MoulinHelped
/-! # The pieces of a round as plain values at fixed tables

Each piece of a session that asks the oracles alone has one value at the tables. These are its closed forms, which the
lemmas on the code take as their specifications, and the lemmas that next computes them. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} (X : Tables)

/-- p sends nothing, reads no seed, leaves the line l as it is, and ends with r. -/
def GivesOn (l : Line) (p : Prg α) (r : Except Halt α) : Prop := next X p.run l = .done r l
/-- The same on every line. -/
def Gives (p : Prg α) (r : Except Halt α) : Prop := ∀ l, GivesOn X l p r
namespace Ev
theorem next_bind (p : Prog Query Query.Ans α) (f : α → Prog Query Query.Ans β) (l : Line) :
    next X (p >>= f) l = match next X p l with
      | .done a l' => next X (f a) l' | .wait m k l' => .wait m (fun g => k g >>= f) l' := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact ih _ l
  | ask q k ih =>
    show next X (.ask q fun r => k r >>= f) l = _
    cases q <;> first | rfl | exact ih _ _
theorem prg_bind (x : Prg α) (f : α → Prg β) (l : Line) : next X (x >>= f).run l = match next X x.run l with
    | .done (.ok a) l' => next X (f a).run l' | .done (.error e) l' => .done (.error e) l'
    | .wait m k l' => .wait m (fun r => k r >>= ExceptT.bindCont f) l' := by
  show next X (x.run >>= ExceptT.bindCont f) l = _
  rw [next_bind]
  rcases next X x.run l with ⟨(e | a), l'⟩ | _ <;> rfl
theorem run_bind (x : Run G α) (f : α → Run G β) (H : Here G) (l : Line) :
    next X ((x >>= f).run H).run l = match next X (x.run H).run l with
      | .done (.ok (a, H')) l' => next X ((f a).run H').run l' | .done (.error e) l' => .done (.error e) l'
      | .wait m k l' => .wait m (fun r => k r >>= ExceptT.bindCont fun y => (f y.1).run y.2) l' := by
  show next X (x.run H >>= fun y => (f y.1).run y.2).run l = _
  rw [prg_bind]
  rcases next X (x.run H).run l with ⟨(e | ⟨a, H'⟩), l'⟩ | _ <;> rfl
variable {X} {l : Line}
theorem pure' (a : α) : GivesOn X l (pure a : Prg α) (.ok a) := rfl
theorem pure_of {a b : α} (h : a = b) : GivesOn X l (pure a : Prg α) (.ok b) := h ▸ rfl
theorem halt' (h : Halt) : GivesOn X l (halt h : Prg α) (.error h) := rfl
theorem bind' {p : Prg α} {f : α → Prg β} {a r} (h : GivesOn X l p (.ok a)) (k : GivesOn X l (f a) r) : GivesOn X l (p >>= f) r := by
  unfold GivesOn at *; rw [prg_bind, h]; exact k
theorem bind_err {p : Prg α} {f : α → Prg β} {e} (h : GivesOn X l p (.error e)) : GivesOn X l (p >>= f) (.error e) := by
  unfold GivesOn at *; rw [prg_bind, h]
theorem map' {p : Prg α} (f : α → β) {a} (h : GivesOn X l p (.ok a)) : GivesOn X l (f <$> p) (.ok (f a)) := by
  have : f <$> p = p >>= fun a => pure (f a) := by
    show ExceptT.map f p = ExceptT.bind p _
    unfold ExceptT.map ExceptT.bind ExceptT.bindCont; congr 2
  rw [this]; exact bind' h (pure' _)
theorem seq' {p : Prg (α → β)} {q : Prg α} {f a} (h : GivesOn X l p (.ok f)) (k : GivesOn X l q (.ok a)) :
    GivesOn X l (p <*> q) (.ok (f a)) := bind' (f := fun f => f <$> q) h (map' f k)
theorem need_of {p : Prop} {_ : Decidable p} {e} (h : p) : GivesOn X l (need p e) (.ok ()) := by unfold need; rw [if_pos h]; rfl
theorem need_not {p : Prop} {_ : Decidable p} {e} (h : ¬ p) : GivesOn X l (need p e) (.error e) := by unfold need; rw [if_neg h]; rfl
theorem fn' (f : Fun) : GivesOn X l (query (.fn f)) (.ok (X.call f)) := rfl
theorem ora' (z : Box.Ora) : GivesOn X l (query (.ora z)) (.ok (X.ora z)) := rfl
theorem dec' (ct : Bytes) : GivesOn X l (query (.dec ct)) (.ok (X.K.dec (X.K.gen l.host.seed).2 ct)) := rfl
theorem hash' (w parts) : GivesOn X l (hashAt w parts) (.ok (List.ofFn (X.hashOf w parts))) := map' _ (fn' _)
theorem g' (w parts) : GivesOn X l (gAt w parts) (.ok (X.gOf w parts)) := fn' _
theorem prf' (k w parts) : GivesOn X l (prfAt k w parts) (.ok (X.prfOf k w parts)) := fn' _
theorem mapM_loop {γ : Type} {f : γ → Prg α} {g : γ → α} : ∀ (xs : List γ) (accept : List α), (∀ x ∈ xs, GivesOn X l (f x) (.ok (g x))) →
    GivesOn X l (List.mapM.loop f xs accept) (.ok (accept.reverse ++ xs.map g))
  | [], accept, _ => by simpa [List.mapM.loop] using pure' _
  | x :: xs, accept, h => by
    rw [List.mapM.loop]
    refine bind' (h x (by simp)) ?_
    simpa using mapM_loop xs (g x :: accept) fun y hy => h y (by simp [hy])
theorem mapM' {γ : Type} {f : γ → Prg α} (g : γ → α) (xs : List γ) (h : ∀ x ∈ xs, GivesOn X l (f x) (.ok (g x))) :
    GivesOn X l (xs.mapM f) (.ok (xs.map g)) := by simpa [List.mapM] using mapM_loop xs [] h
theorem filterAux {γ : Type} {f : γ → Prg Bool} {g : γ → Bool} : ∀ (xs accept : List γ), (∀ x ∈ xs, GivesOn X l (f x) (.ok (g x))) →
    GivesOn X l (List.filterAuxM f xs accept) (.ok ((xs.filter g).reverse ++ accept))
  | [], accept, _ => by simpa [List.filterAuxM] using pure' _
  | x :: xs, accept, h => by
    rw [List.filterAuxM]
    refine bind' (h x (by simp)) ?_
    have := filterAux xs (cond (g x) (x :: accept) accept) fun y hy => h y (by simp [hy])
    cases e : g x <;> simpa [List.filter_cons, e] using this
theorem filterM' {γ : Type} {f : γ → Prg Bool} (g : γ → Bool) (xs : List γ) (h : ∀ x ∈ xs, GivesOn X l (f x) (.ok (g x))) :
    GivesOn X l (xs.filterM f) (.ok (xs.filter g)) := by
  unfold List.filterM
  exact bind' (filterAux xs [] h) (by simpa using pure' _)
theorem each' : ∀ (n : ℕ) {f : Fin n → Prg α} (g : Fin n → α), (∀ i, GivesOn X l (f i) (.ok (g i))) → GivesOn X l (each n f) (.ok g)
  | 0, _, g, _ => by rw [show g = Fin.elim0 from funext fun i => i.elim0]; exact pure' _
  | n + 1, f, g, h => by
    rw [each]
    refine bind' (h 0) (bind' (each' n (fun i => g i.succ) fun i => h _) ?_)
    rw [show (Except.ok g : Except Halt _) = .ok (Fin.cons (g 0) fun i => g i.succ) from congrArg _ (Fin.cons_self_tail g).symm]
    exact pure' _
/-- Steps of a session on its state. -/
theorem lift_ok {p : Prg α} {a} (h : GivesOn X l p (.ok a)) (f : α → Run G β) (H : Here G) :
    next X ((lift p >>= f).run H).run l = next X ((f a).run H).run l := by
  have : GivesOn X l ((lift p : Run G α).run H) (.ok (a, H)) := bind' h (pure' _)
  rw [run_bind, this]
theorem lift_err {p : Prg α} {e} (h : GivesOn X l p (.error e)) (f : α → Run G β) (H : Here G) :
    next X ((lift p >>= f).run H).run l = .done (.error e) l := by
  have : GivesOn X l ((lift p : Run G α).run H) (.error e) := bind_err h
  rw [run_bind, this]
theorem get_bind (f : Here G → Run G β) (H : Here G) : next X (((get : Run G _) >>= f).run H).run l = next X ((f H).run H).run l := rfl
theorem set_bind (H' : Here G) (f : PUnit → Run G β) (H : Here G) :
    next X (((set H' : Run G _) >>= f).run H).run l = next X ((f ⟨⟩).run H').run l := rfl
theorem pure_bind' (a : α) (f : α → Run G β) (H : Here G) :
    next X (((pure a : Run G α) >>= f).run H).run l = next X ((f a).run H).run l := rfl
theorem run_pure (a : α) (H : Here G) : next X ((pure a : Run G α).run H).run l = .done (.ok (a, H)) l := rfl
theorem lift_halt (h : Halt) (H : Here G) : next X ((lift (halt h) : Run G α).run H).run l = .done (.error h) l := rfl
end Ev
open Refine.Helped.Ev

def hashed (w : String) (parts : List Bytes) : Bytes := List.ofFn (X.hashOf w parts)
namespace Here
variable (H : Here G)
/-- The bytes of an entry of bytes for the coordinator in round n + 1: commitments to seeds, commitments to session keys,
or audited seeds. -/
def entryAt (b : Message G) : MoulinHelped.Field G → Bytes
  | .octets _ => let l := H.l
    if l.n = 0 then H.seeds.zipIdx.flatMap fun (x, c) => (X.gOf "seed" [x, l.nonce, le 2 (l.task.number l.party), le 2 c]).read 0 192
    else if l.n = 1 then (l.task.partners l.party).flatMap fun j => (X.gOf "key" ([H.runs j] ++ l.sid :: (l.ends j).map fun i => le 2 (l.task.number i))).read 0 192
    else (l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c []
  | .nonces => H.l.nonce
  | f@(.ciphertexts ..) => (f.targets H.l.task H.l.party).flatMap fun j => (H.sent j).1
  | f@(.deal d) => (f.targets H.l.task H.l.party).flatMap fun j => MoulinHelped.pack (dealForm H.l.task d) (b.deal d j)
  | .sum _ f => if H.l.task.receivers = ∅ then MoulinHelped.pack f b.sum else if H.l.party ∈ H.l.task.parties then MoulinHelped.pack (f.take 2) b.sum
      else MoulinHelped.pack (f.drop 2) (skip (5912, 2608) b.sum)
  | f@(.list _) | f@(.echo ..) => MoulinHelped.pack (f.entry H.l.task H.l.party) (b.entry H.l.party)
  | .batched _ x => MoulinHelped.pack [x] b.toCoordinator
  | .toCoordinator _ f => MoulinHelped.pack f b.toCoordinator
  | .packed n => (packing H.l.task H.l.party n b).flatMap fun x => MoulinHelped.pack [x.1] x.2
  | _ => []
theorem entry_gives (b : Message G) (f : MoulinHelped.Field G) : Gives X (H.entry b f) (.ok (H.entryAt X b f)) := by
  intro l
  cases f
  case octets =>
    simp only [entry, entryAt]
    rcases hn : H.l.n with _ | _ | n
    · simp only [if_true, List.flatMap]
      exact map' _ (mapM' _ _ fun x _ => map' _ (g' ..))
    · simp only [Nat.zero_add, one_ne_zero, if_false, if_true, List.flatMap]
      exact map' _ (mapM' _ _ fun x _ => map' _ (g' ..))
    · simp only [Nat.succ_ne_zero, if_false, show n + 1 + 1 ≠ 1 by omega]
      exact pure' _
  all_goals exact pure' _
def tagAt (w : String) (i j : Party G) (x : Bytes) : Bytes :=
  (X.prfOf (H.keys (if i = H.l.party then j else i)) "echo" (H.l.tagged w i j x)).read 0 32
/-- The tags that follow the entry x of the field f. -/
def tagsAt (b : Message G) (f : MoulinHelped.Field G) : Bytes := match f with
  | .echo w .. => (f.targets H.l.task H.l.party).flatMap fun j => H.tagAt X w H.l.party j (H.entryAt X b f)
  | .batched w _ => (f.targets H.l.task H.l.party).flatMap fun j => H.tagAt X w H.l.party j (MoulinHelped.pack (f.piece H.l.task).1 (b.entry j))
  | _ => []
/-- The message of the body b, with tags, and without them as a replay forms it. -/
def messageAt (b : Message G) : Bytes := (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap fun f => H.entryAt X b f ++ H.tagsAt X b f
theorem message_gives (b : Message G) : Gives X (H.message b) (.ok (H.messageAt X b)) := by
  intro l
  unfold message messageAt
  rw [List.flatMap]
  refine map' _ (mapM' _ _ fun f _ => bind' (H.entry_gives X b f l) ?_)
  have tg (w : String) (y : Party G → Bytes) : GivesOn X l ((f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j))
      (.ok ((f.targets H.l.task H.l.party).map fun j => H.tagAt X w H.l.party j (y j))) :=
    mapM' _ _ fun j _ => by unfold tagAt; rw [if_pos rfl]; exact map' _ (prf' ..)
  cases f
  case echo => exact map' _ (tg _ _)
  case batched => exact map' _ (tg _ _)
  all_goals simpa [tagsAt] using pure' _
/-- The senders whose tags fail. -/
def spoiledAt (x : Cut G) : Finset (Party G) := ((x.ps.filter fun ((f, j), y) => match f with
  | .echo w .. => y ≠ H.tagAt X w j H.l.party (x.bytes j)
  | .batched w _ => y.drop (y.length - 32) ≠ H.tagAt X w j H.l.party (y.take (y.length - 32))
  | _ => false).map (·.1.2)).toFinset
theorem spoiled_gives (x : Cut G) : Gives X (H.spoiled x) (.ok (H.spoiledAt X x)) := by
  intro l
  unfold spoiled spoiledAt
  refine map' _ (filterM' _ _ fun ⟨⟨f, j⟩, y⟩ _ => ?_)
  have tg (w : String) (e : Bytes) : GivesOn X l (H.tag j w j H.l.party e) (.ok (H.tagAt X w j H.l.party e)) := by
    unfold tagAt; rw [show (if j = H.l.party then H.l.party else j) = j by split <;> simp_all]; exact map' _ (prf' ..)
  cases f
  case echo => simpa using map' _ (tg _ _)
  case batched => simpa using map' _ (tg _ _)
  all_goals exact pure' _
/-- The session identifier and the stream of the audit after a reply with the pieces x. -/
def ridAt (x : Cut G) : Bytes := if H.l.n = 0 then hashed X "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes) else H.l.sid
def auditAt (x : Cut G) : MoulinHelped.Stream := if H.l.n = 2 ∧ H.l.task.attempts ≠ 0 then X.gOf "audit" [H.ridAt X x, x.word] else 0
/-- The link after the reply, and the head of the reply. -/
def linkAt (x : Cut G) (common : Bytes) : Link G :=
  let l := { H.l with sid := H.ridAt X x, n := H.l.n + 1, digest := hashed X "view" [if H.l.n = 0 then H.ridAt X x else H.l.digest, common] }
  let r := l.common x { pk := fun _ => [] } (H.auditAt X x) common
  { l with ditherSalt := (if H.l.n = 1 then x.word else l.ditherSalt), audited := (if H.l.n = 2 then r.audited else l.audited) }
def landingAt (x : Cut G) (common : Bytes) : Landing G :=
  let l := H.linkAt X x common; let r := l.common x { pk := fun _ => [] } (H.auditAt X x) common
  ⟨H.l.n, x, r, if H.spread then l.received x false else r.list⟩
/-- The outcome of the tests on form, own entry and tags: the pieces, or the halt with the word left. -/
def testAt (common private' : Bytes) : Except (Halt × Option Bytes) (Cut G) :=
  match H.l.cut common private' with
  | none => .error (.malformed, none)
  | some x => if ∃ y ∈ x.listed H.l.party, y.2 ≠ H.entryAt X H.l.last y.1 then .error (.changed, none) else
    match ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min with
    | some j => if H.l.task.attempts = 0 then .error (.falseTag, none) else .error (.blame, some (le 1 (H.l.task.number j)))
    | none => .ok x
/-- The own listed values read back as they were sent, whenever the own listed bytes are those sent. -/
def ReadsBack : Prop := ∀ x common private', H.l.cut common private' = some x →
  (∀ y ∈ x.listed H.l.party, y.2 = H.entryAt X H.l.last y.1) → H.lists →
  (H.landingAt X x common).lst H.l.party = H.l.last.entry H.l.party
theorem takeHead_next (hb : H.ReadsBack X) (common private' : Bytes) (l : Line) :
    next X ((takeHead common private').run H).run l = match H.testAt X common private' with
      | .error (h, w) => .done (.error h) (w.elim l fun y => { l with left := some (some y) })
      | .ok x => if H.l.n = 2 ∧ H.l.task.attempts ≠ 0 ∧ ¬ Served (H.auditAt X x) H.l.task.audits H.l.task.candidates 0 then .done (.error .spent) l
          else .done (.ok (H.landingAt X x common, { H with l := H.linkAt X x common })) l := by
  unfold takeHead testAt
  rw [get_bind]
  dsimp only
  cases hc : H.l.cut common private' with
  | none => rfl
  | some x =>
    dsimp only
    have rest : (∀ y ∈ x.listed H.l.party, y.2 = H.entryAt X H.l.last y.1) →
        next X ((do
          let bad ← lift (H.spoiled x)
          let sid ← lift (if H.l.n = 0 then hashAt "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes) else pure H.l.sid)
          let dg ← lift (hashAt "view" [if H.l.n = 0 then sid else H.l.digest, common])
          let n := H.l.n
          let l := { H.l with sid := sid, n := n + 1, digest := dg }
          let a ← lift (if n = 2 ∧ H.l.task.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
          let r := l.common x { pk := fun _ => [] } a common
          let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
          let lst := if H.spread then l.received x false else r.list
          lift (need (¬ (H.lists ∧ lst l.party ≠ l.last.entry l.party)) (.failed .inconsistent))
          match ((H.echo.erase l.party).filter (· ∈ bad)).min with
          | some j => if H.l.task.attempts = 0 then lift (halt .falseTag) else do
              let _ ← lift (query (.leave (some (le 1 (H.l.task.number j))))); lift (halt .blame)
          | none => do
            lift (need (n = 2 ∧ H.l.task.attempts ≠ 0 → Served a H.l.task.audits H.l.task.candidates 0) .spent)
            set { H with l := l }
            pure (⟨n, x, r, lst⟩ : Landing G) : Run G (Landing G)).run H).run l =
        match (match ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min with
          | some j => if H.l.task.attempts = 0 then .error (.falseTag, none) else .error (.blame, some (le 1 (H.l.task.number j)))
          | none => .ok x : Except (Halt × Option Bytes) (Cut G)) with
        | .error (h, w) => .done (.error h) (w.elim l fun y => { l with left := some (some y) })
        | .ok x => if H.l.n = 2 ∧ H.l.task.attempts ≠ 0 ∧ ¬ Served (H.auditAt X x) H.l.task.audits H.l.task.candidates 0 then .done (.error .spent) l
            else .done (.ok (H.landingAt X x common, { H with l := H.linkAt X x common })) l := by
      intro he
      rw [lift_ok (H.spoiled_gives X x l)]
      rw [lift_ok (a := H.ridAt X x) (by unfold ridAt hashed; split; exacts [hash' .., pure' _])]
      rw [lift_ok (hash' ..)]
      dsimp only
      rw [lift_ok (a := H.auditAt X x) (by unfold auditAt; split; exacts [g' .., pure' _])]
      refine (lift_ok (need_of fun h => h.2 (hb x common private' hc he h.1)) _ _).trans ?_
      cases ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min with
      | coe j =>
        by_cases h : H.l.task.attempts = 0
        · show next X ((if _ then _ else _ : Run G _).run H).run l = _
          rw [if_pos h]; simp only [h, if_true]; rfl
        · show next X ((if _ then _ else _ : Run G _).run H).run l = _
          rw [if_neg h]; simp only [h, if_false]; rfl
      | top =>
        by_cases h : H.l.n = 2 ∧ H.l.task.attempts ≠ 0 ∧ ¬ Served (H.auditAt X x) H.l.task.audits H.l.task.candidates 0
        · exact (lift_err (need_not fun u => h.2.2 (u ⟨h.1, h.2.1⟩)) _ _).trans (if_pos h).symm
        · exact (lift_ok (need_of fun u => by by_contra v; exact h ⟨u.1, u.2, v⟩) _ _).trans (Eq.trans rfl (if_neg h).symm)
    cases hy : x.listed H.l.party with
    | none =>
      rw [if_neg (show ¬ ∃ y ∈ (none : Option (MoulinHelped.Field G × Bytes)), y.2 ≠ H.entryAt X H.l.last y.1 by simp)]
      exact rest (by simp [hy])
    | some y =>
      dsimp only
      rw [lift_ok (H.entry_gives X _ _ l)]
      by_cases e : y.2 = H.entryAt X H.l.last y.1
      · rw [lift_ok (need_of e), if_neg (show ¬ ∃ z ∈ some y, z.2 ≠ H.entryAt X H.l.last z.1 by simpa using e)]
        exact rest (by simpa [hy] using e)
      · rw [lift_err (need_not e), if_pos ⟨y, rfl, e⟩]; rfl
/-- The streams that name i and then j, for the other party o. -/
def arcAt (o i j : Party G) : PairStreams := fun u n =>
  let one (h : Bool) : ℕ := if u = .online then (X.prfOf (H.keys o) "pad" [H.l.sid, H.l.task.part i, H.l.task.part j, le 8 (modulus h)]).draw (modulus h) n
    else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u h).input with
      | some y => (X.gOf y.1 (H.runs o :: y.2)).draw (modulus h) n | none => 0
    else 0
  ((one false : Fp), (one true : Fq))
theorem arc_gives (o i j : Party G) : Gives X (H.arc o i j) (.ok (H.arcAt X o i j)) := by
  intro l
  unfold arc
  let one (u : Use) (h : Bool) : MoulinHelped.Drawn := fun n =>
    if u = .online then (X.prfOf (H.keys o) "pad" [H.l.sid, H.l.task.part i, H.l.task.part j, le 8 (modulus h)]).draw (modulus h) n
    else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u h).input with
      | some y => (X.gOf y.1 (H.runs o :: y.2)).draw (modulus h) n | none => 0
    else 0
  have ho (u : Use) (h : Bool) : GivesOn X l (if u = .online then drawnOf h <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)])
      else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u h).input with
        | some y => drawnOf h <$> gAt y.1 (H.runs o :: y.2) | none => pure 0
      else pure 0 : Prg MoulinHelped.Drawn) (.ok (one u h)) := by
    by_cases a : u = .online
    · simp only [one, a, if_true]; exact map' _ (prf' ..)
    · by_cases b : o ∈ H.l.task.partners H.l.party
      · simp only [one, a, b, if_true, if_false]
        cases (H.l.streamId i j u h).input
        · exact pure' _
        · exact map' _ (g' ..)
      · simp only [one, a, b, if_false]; exact pure' _
  refine bind' (mapM' (fun u n => (((one u false n : ℕ) : Fp), ((one u true n : ℕ) : Fq))) _ fun u _ => seq' (map' _ (ho u false)) (ho u true)) ?_
  have e : (fun u => (uses.map fun u n => (((one u false n : ℕ) : Fp), ((one u true n : ℕ) : Fq))).getD (uses.idxOf u) 0) = H.arcAt X o i j := by
    funext u
    have hu : u ∈ uses := by simp [uses]
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
    rfl
  rw [← e]; exact pure' _
/-- The pair key with party j, from the ciphertext ct that it sent, where seed is the seed of the own ML-KEM key. -/
def pairKeyAt (seed : Dig) (j : Party G) (ct : Bytes) : Bytes :=
  let t := H.l.task; let i := H.l.party
  let y := if t.receivers = ∅ then H.l.parts.getD 3 [] else hashed X "task" H.l.parts
  let c := if t.number i < t.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
  xor64 (X.prfOf (List.ofFn (H.sent j).2) "pair" ([t.part i, t.part j, y] ++ c))
    (X.prfOf (List.ofFn (X.K.dec (X.K.gen seed).2 ct)) "pair" ([t.part j, t.part i, y] ++ c))
/-- The session key with party j under the pair key k. -/
def runKeyAt (k : Bytes) (j : Party G) : Bytes := (X.prfOf k "run" (H.l.sid :: (H.l.ends j).map H.l.task.part)).read 0 64
/-- The pair keys and session keys after the first reply. -/
def keyedAt (seed : Dig) (x : Cut G) : Here G :=
  let keys (j : Party G) := ((x.ps.map fun p => (p.1.2, H.pairKeyAt X seed p.1.2 p.2)).lookup j).getD (H.keys j)
  { H with keys := keys, runs := fun j => if j ∈ H.l.task.partners H.l.party then H.runKeyAt X (keys j) j else [] }
theorem lookup_map_self {κ γ : Type} [DecidableEq κ] (f : κ → γ) (j : κ) : ∀ xs : List κ,
    (xs.map fun i => (i, f i)).lookup j = if j ∈ xs then some (f j) else none
  | [] => by simp
  | i :: xs => by
    rw [List.map_cons, List.lookup_cons, lookup_map_self f j xs]
    by_cases e : j = i
    · simp [e]
    · simp [e, beq_false_of_ne e]
theorem keyed_gives (x : Cut G) (hct : ∀ p ∈ x.ps, X.K.ct p.2) (l : Line) :
    GivesOn X l (H.keyed X.K x) (.ok (H.keyedAt X l.host.seed x)) := by
  unfold keyed keyedAt
  dsimp only
  by_cases hn : H.l.task.receivers = ∅
  all_goals
    simp only [hn, if_true, if_false]
    first | refine bind' (pure' _) ?_ | refine bind' (hash' ..) ?_
    refine bind' (mapM' (fun p => (p.1.2, H.pairKeyAt X l.host.seed p.1.2 p.2)) _ fun ⟨⟨f, j⟩, ct⟩ hp =>
      bind' (need_of (hct _ hp)) (bind' (prf' ..) (bind' (dec' _) (bind' (prf' ..) ?_)))) ?_
    · simp only [pairKeyAt, hn, if_true, if_false]; exact pure' _
    refine bind' (mapM' (fun j => (j, H.runKeyAt X (((x.ps.map fun p => (p.1.2, H.pairKeyAt X l.host.seed p.1.2 p.2)).lookup j).getD
      (H.keys j)) j)) _ fun j _ => map' _ (prf' ..)) ?_
    refine pure_of ?_
    congr 1
    funext j
    rw [lookup_map_self]
    split <;> rfl
/-- The state after the tail of a reply, on the caller's side h. -/
def tailAt (h : Host) (y : Landing G) : Here G :=
  let H := if y.n = 0 then H.keyedAt X h.seed y.x else H
  let l := H.l; let t := l.task
  { H with
    l := { l with taken := (fit G.point t.parties t.f y.r.list).elim 0 fun c => (List.range l.live).countP fun n => (c 0 n).1 = 1 }
    named := if y.n = 0 then fun j => if j ∈ (t.partyList ++ t.receiverList).erase l.party then some (H.arcAt X j l.party j, H.arcAt X j j l.party) else none
      else H.named
    handed := t.receives y.n H.handed (l.received y.x)
    dith := if y.n = 1 then fun c => H.seeds[c]?.elim 0 fun s =>
        ditherOf t.roundingRow (nth fun j : Fin 8 => X.gOf "dither" (s :: l.dither c ++ [le 2 j])) else H.dith
    wide := if y.n = 22 ∧ t matches .keygen _ then
        wideOf fun j : Fin 4 => X.gOf "draw" [(h.source X).read 0 64, text "wide", le 2 j] else H.wide
    past := y.r :: H.past }
theorem takeTail_next (y : Landing G) (hct : y.n = 0 → ∀ p ∈ y.x.ps, X.K.ct p.2) (l : Line) :
    next X ((takeTail X.K y).run H).run l = .done (.ok ((y.r, y.lst), H.tailAt X l.host y))
      (if y.n = 22 ∧ H.l.task matches .keygen _ then { l with host := l.host.later } else l) := by
  unfold takeTail tailAt
  rw [get_bind]
  dsimp only
  rw [lift_ok (a := if y.n = 0 then H.keyedAt X l.host.seed y.x else H)
    (by split; exacts [H.keyed_gives X y.x (hct ‹_›) l, pure' _])]
  have et : (if y.n = 0 then H.keyedAt X l.host.seed y.x else H).l = H.l := by split <;> rfl
  generalize (if y.n = 0 then H.keyedAt X l.host.seed y.x else H) = H1 at et ⊢
  rw [← et]
  rw [lift_ok (a := if y.n = 0 then ((H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party).map
      fun j => (j, H1.arcAt X j H1.l.party j, H1.arcAt X j j H1.l.party) else [])
    (by split; exacts [mapM' _ _ fun j _ => seq' (map' _ (H1.arc_gives X ..)) (H1.arc_gives X ..), pure' _])]
  rw [lift_ok (a := if y.n = 1 then H1.seeds.zipIdx.map fun (s, c) =>
      ditherOf H1.l.task.roundingRow (nth fun j : Fin 8 => X.gOf "dither" (s :: H1.l.dither c ++ [le 2 j])) else [])
    (by split; exacts [mapM' _ _ fun j _ => map' _ (each' _ _ fun _ => g' ..), pure' _])]
  have e1 : (if y.n = 0 then fun j => List.lookup j (if y.n = 0 then ((H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party).map
      fun j => (j, H1.arcAt X j H1.l.party j, H1.arcAt X j j H1.l.party) else []) else H1.named) =
      if y.n = 0 then fun j => if j ∈ (H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party then
        some (H1.arcAt X j H1.l.party j, H1.arcAt X j j H1.l.party) else none else H1.named := by
    split
    · funext j; exact lookup_map_self (fun j => (H1.arcAt X j H1.l.party j, H1.arcAt X j j H1.l.party)) j _
    · rfl
  have e2 : (if y.n = 1 then fun c => (if y.n = 1 then H1.seeds.zipIdx.map fun (s, c) =>
      ditherOf H1.l.task.roundingRow (nth fun j : Fin 8 => X.gOf "dither" (s :: H1.l.dither c ++ [le 2 j])) else []).getD c 0 else H1.dith) =
      if y.n = 1 then fun c => H1.seeds[c]?.elim 0 fun s =>
        ditherOf H1.l.task.roundingRow (nth fun j : Fin 8 => X.gOf "dither" (s :: H1.l.dither c ++ [le 2 j])) else H1.dith := by
    split
    · funext c
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
      cases H1.seeds[c]? <;> simp
    · rfl
  rw [e1, e2]
  by_cases hw : y.n = 22 ∧ H1.l.task matches .keygen _
  · rw [if_pos hw]; erw [if_pos hw, if_pos hw]; rw [run_bind]
    have g : GivesOn X { l with host := l.host.later }
        ((fun v => wideOf v) <$> each 4 fun j => gAt "draw" [(l.host.source X).read 0 64, text "wide", le 2 j])
        (.ok (wideOf fun j : Fin 4 => X.gOf "draw" [(l.host.source X).read 0 64, text "wide", le 2 j])) :=
      map' _ (each' _ _ fun _ => g' ..)
    have : next X ((lift (do
        let u ← query .fresh
        (fun v => wideOf v) <$> each 4 fun j => gAt "draw" [u.read 0 64, text "wide", le 2 j]) : Run G Vals).run H).run l =
        .done (.ok (wideOf fun j : Fin 4 => X.gOf "draw" [(l.host.source X).read 0 64, text "wide", le 2 j], H))
          { l with host := l.host.later } := bind' (f := fun a => pure (a, H)) g (pure' _)
    rw [this]; rfl
  · rw [if_neg hw]; erw [if_neg hw, if_neg hw]; rfl
/-- The state in which the message of the step s, with the body b, has left. -/
def sending (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Here G :=
  let H := H.staged step; { H with l := { H.l with last := b }, echo := echo, lists := lists, spread := spread }
/-- The message is the last of the session. -/
def IsLast : Prop := H.l.fields.any (fun
  | .echo w _ to' .. => H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H.l.attempts ≠ 0
  | .sum .. => if H.l.fast then H.l.n = H.l.start + 3 else if H.l.task.receivers = ∅ then H.l.n = 19 ∧ H.l.task.attempts ≠ 0 else H.l.party ∈ H.l.task.parties
  | _ => false)
theorem send_next (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (l : Line) :
    next X ((oneRound X.K b echo lists spread step).run H).run l =
      let H' := H.sending b echo lists spread step; let m := H'.messageAt X b
      if H'.IsLast then .done (.ok (.last m, H')) l
      else .wait (if H'.Sends then some m else none) (fun g => ((answer X.K (step matches .commit) g).run H').run) l := by
  unfold oneRound
  rw [get_bind]
  dsimp only
  rw [lift_ok ((H.staged step).message_gives X b l), set_bind, send]
  by_cases h : (H.sending b echo lists spread step).IsLast
  · rw [if_pos h]; erw [if_pos h]; rfl
  · rw [if_neg h]; erw [if_neg h]; rfl
/-- The pad among the parties S on the context y. -/
def padsOnAt (S : Finset (Party G)) (y : Bytes) : Vals := let l := H.l
  ((((S.erase l.party).sort (· ≤ ·)).filter fun _ => l.party ∈ S).map fun j n =>
    let one (h : Bool) : ℕ := nth (drawnOf h (X.prfOf (H.keys j) "pad"
      (y :: (if l.party < j then [l.party, j] else [j, l.party]).map l.task.part ++ [le 8 (modulus h)]))) n
    (if l.party < j then 1 else -1 : Twin) * ((one false : Fp), (one true : Fq))).sum
theorem padsOn_gives (S y) : Gives X (H.padsOn S y) (.ok (H.padsOnAt X S y)) := fun _ =>
  map' _ (mapM' _ _ fun _ _ => seq' (map' _ (map' _ (prf' ..))) (map' _ (prf' ..)))
/-- The pad of a round of a four-round phase. -/
abbrev padsAt : Vals := H.padsOnAt X H.l.task.signers H.context
theorem pads_gives : Gives X H.pads (.ok (H.padsAt X)) := H.padsOn_gives X _ _
/-- The context of the pad before a step. -/
def contextAt (step : Step) : Bytes := let w := (H.past.headD {}).sum
  match step with
  | .testValue _ => List.ofFn (X.hashOf "mask" [H.context, factsOf (ofP H.masked) H.asked w step, H.lastCommon])
  | .accept _ | .release _ => List.ofFn (X.hashOf "mask" [H.context, ({ H.l with n := H.l.n - 1 } : Link G).later w H.lastCommon, H.lastCommon])
  | _ => H.l.digest
theorem padOn_gives (step : Step) : Gives X (H.padOn step) (.ok (H.contextAt X step)) := fun _ => by
  cases step <;> first | exact hash' .. | exact pure' _
/-- The state before the message of a step of a four-round phase. -/
def turned (step : Step) : Here G := { H.staged step with context := H.contextAt X step }
/-- The state in which the message of the step s of a short phase has left, on the points keep. -/
def briefing (s : Outgoing G OutputShares) (keep : OutputShares) : Here G :=
  let H := H.turned X s.step; let y := (s.body (additiveShares H.l.task H.l.party keep)).sum + H.padsAt X
  { H with l := { H.l with last := { sum := if s.holds H.full then s.shown y else 0 } }, full := if s.holds H.full then y else H.full,
           passed := decide (s.holds H.full), echo := s.echo, lists := s.lists, spread := s.spread }
theorem sendShort_next (s : Outgoing G OutputShares) (keep : OutputShares) (l : Line) :
    next X ((sendShort X.K s keep).run H).run l =
      let H' := H.briefing X s keep; let m := H'.messageAt X H'.l.last
      if H'.IsLast then .done (.ok (.last m, H')) l
      else .wait (if H'.Sends then some m else none) (fun g => ((answer X.K false g).run H').run) l := by
  unfold sendShort
  rw [get_bind]
  dsimp only
  rw [lift_ok (H.padOn_gives X s.step l)]
  erw [lift_ok ((H.turned X s.step).pads_gives X l)]
  by_cases h : (H.briefing X s keep).IsLast <;> [rw [if_pos h]; rw [if_neg h]] <;>
    by_cases c : s.holds (H.staged s.step).full <;> simp only [briefing, show (H.turned X s.step).full = (H.staged s.step).full from rfl, c,
      if_true, if_false] at h ⊢ <;>
    erw [lift_ok ((H.turned X s.step).message_gives X _ l), set_bind, send]
  all_goals first | (erw [if_pos h]; rfl) | (erw [if_neg h]; rfl)
theorem message_nil (b : Message G) (h : ¬ H.Sends) : H.messageAt X b = [] := by
  unfold messageAt
  rw [List.filter_eq_nil_iff.2 fun f hf hs => h ⟨f, hf, by simpa using hs⟩]; rfl
theorem message_getD (b : Message G) : (if H.Sends then some (H.messageAt X b) else none).getD [] = H.messageAt X b := by
  split
  · rfl
  · exact (H.message_nil X b ‹_›).symm
/-- The state and the caller's side after a reply whose tests pass. -/
def afterAt (h : Host) (x : Cut G) (common : Bytes) : Here G :=
  tailAt X { H with l := H.linkAt X x common } h (H.landingAt X x common)
def lineAfter (l : Line) : Line := if H.l.n = 22 ∧ H.l.task matches .keygen _ then { l with host := l.host.later } else l
/-- The draw of the audit finds no byte. -/
def SpentAt (x : Cut G) : Prop := H.l.n = 2 ∧ H.l.task.attempts ≠ 0 ∧ ¬ Served (H.auditAt X x) H.l.task.audits H.l.task.candidates 0
/-- A whole reply: the tests, and then the state in which the steps go on. -/
theorem take_next (hb : H.ReadsBack X) (common private' : Bytes) (l : Line)
    (hct : H.l.n = 0 → ∀ x, H.l.cut common private' = some x → ∀ p ∈ x.ps, X.K.ct p.2) :
    next X ((take X.K common private').run H).run l = match H.testAt X common private' with
      | .error (h, w) => .done (.error h) (w.elim l fun y => { l with left := some (some y) })
      | .ok x => if H.SpentAt X x then .done (.error .spent) l
          else .done (.ok (((H.landingAt X x common).r, (H.landingAt X x common).lst), H.afterAt X l.host x common)) (H.lineAfter l) := by
  unfold take
  rw [run_bind, H.takeHead_next X hb]
  cases ht : H.testAt X common private' with
  | error e => rfl
  | ok x =>
    have hc : H.l.cut common private' = some x := by
      unfold testAt at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · split at ht
          · split at ht <;> cases ht
          · cases ht; assumption
    dsimp only
    by_cases h : H.SpentAt X x
    · rw [if_pos h]; erw [if_pos h]
    · rw [if_neg h]; erw [if_neg h]; exact takeTail_next X _ (H.landingAt X x common) (fun h => hct h x hc) l
theorem cut_of_test {common private' : Bytes} {x : Cut G} (ht : H.testAt X common private' = .ok x) :
    H.l.cut common private' = some x := by
  unfold testAt at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
    · split at ht
      · split at ht <;> cases ht
      · cases ht; assumption
end Here

/-- What a session does with the answer where it waits in the early steps kf, in the state H, and goes on with rest. -/
def earlyK (H : Here G) (kf : Broadcast G → (Party G → Vals) → PreCommit G α) (lock : Bool) (rest : Last α → Run G β) : Waiting G β :=
  fun g => (((Here.answer X.K lock g >>= Here.onward fun r l => early X.K (kf r l)) >>= rest).run H).run
/-- The same in the late steps. -/
def lateK (H : Here G) (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G α) (lock : Bool) (rest : Last α → Run G β) : Waiting G β :=
  fun g => (((Here.answer X.K lock g >>= Here.onward fun r l => late X.K keep (serve keep) (kf r l)) >>= rest).run H).run
variable (H : Here G) (l : Line)
theorem early_fail (rest : Last α → Run G β) :
    next X ((early X.K (.fail : PreCommit G α) >>= rest).run H).run l = .done (.error (.failed H.why)) l := rfl
theorem early_done (a : α) (rest : Last α → Run G β) :
    next X ((early X.K (.done a) >>= rest).run H).run l = next X ((rest (.done a)).run H).run l := rfl
theorem early_send (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G α) (rest : Last α → Run G β) :
    next X ((early X.K (.send s k) >>= rest).run H).run l =
      let H' := H.sending (s.body H.own) s.echo s.lists s.spread s.step; let m := H'.messageAt X (s.body H.own)
      if H'.IsLast then next X ((rest (.last m)).run H').run l
      else .wait (if H'.Sends then some m else none) (earlyK X H' k (s.step matches .commit) rest) l := by
  rw [early, run_bind, get_bind, run_bind, Here.send_next]
  dsimp only
  by_cases h : (H.sending (s.body H.own) s.echo s.lists s.spread s.step).IsLast
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl
theorem late_fail (keep : OutputShares) (rest : Last α → Run G β) :
    next X ((late X.K keep (serve keep) (.fail : PostCommit G α) >>= rest).run H).run l = .done (.error (.failed H.why)) l := rfl
theorem late_done (keep : OutputShares) (a : α) (rest : Last α → Run G β) :
    next X ((late X.K keep (serve keep) (.done a) >>= rest).run H).run l = next X ((rest (.done a)).run H).run l := rfl
theorem late_send (keep : OutputShares) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G α) (rest : Last α → Run G β) :
    next X ((late X.K keep (serve keep) (.send s k) >>= rest).run H).run l =
      let H' := H.sending (s.body keep) s.echo s.lists s.spread s.step; let m := H'.messageAt X (s.body keep)
      if H'.IsLast then next X ((rest (.last m)).run H').run l
      else .wait (if H'.Sends then some m else none) (lateK X H' keep k (s.step matches .commit) rest) l := by
  rw [late, run_bind, run_bind, Here.send_next]
  dsimp only
  by_cases h : (H.sending (s.body keep) s.echo s.lists s.spread s.step).IsLast
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl
/-- A call of the late steps that is served with the answer y, after which the caller's side is l'. -/
theorem late_ask (keep : OutputShares) (x : Ask) (k : x.Ans → PostCommit G α) (rest : Last α → Run G β) {y : x.Ans} {l' : Line}
    (h : next X ((serve keep x).run H).run l = .done (.ok (y, H)) l') :
    next X ((late X.K keep (serve keep) (.ask x k) >>= rest).run H).run l =
      next X ((late X.K keep (serve keep) (k y) >>= rest).run H).run l' := by
  rw [late, run_bind, run_bind, h, run_bind]
theorem serve_matrix (keep : OutputShares) (rho) : next X ((serve keep (.matrix rho)).run H).run l = .done (.ok (X.ora (.a rho), H)) l := rfl
theorem serve_weights (keep : OutputShares) (sid ω) :
    next X ((serve keep (.weights sid ω)).run H).run l = .done (.ok (X.ora (.tie sid ω), H)) l := rfl
theorem serve_report (keep : OutputShares) (key) : next X ((serve keep (.report key)).run H).run l = .done (.ok ((), H)) l := rfl
/-- The same in a short phase. -/
def shortK (H : Here G) (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G Unit) (rest : Last Unit → Run G β) : Waiting G β :=
  fun g => (((Here.answer X.K false g >>= Here.onward fun r l => lateShort X.K keep (serve keep) (kf r l)) >>= rest).run H).run
theorem short_fail (keep : OutputShares) (rest : Last Unit → Run G β) :
    next X ((lateShort X.K keep (serve keep) (.fail : PostCommit G Unit) >>= rest).run H).run l = next X ((rest (.done ())).run H).run l := rfl
theorem short_done (keep : OutputShares) (a : Unit) (rest : Last Unit → Run G β) :
    next X ((lateShort X.K keep (serve keep) (.done a) >>= rest).run H).run l = next X ((rest (.done a)).run H).run l := rfl
theorem short_send (keep : OutputShares) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (rest : Last Unit → Run G β) :
    next X ((lateShort X.K keep (serve keep) (.send s k) >>= rest).run H).run l =
      let H' := H.briefing X s keep; let m := H'.messageAt X H'.l.last
      if H'.IsLast then next X ((rest (.last m)).run H').run l
      else .wait (if H'.Sends then some m else none) (shortK X H' keep k rest) l := by
  rw [lateShort, run_bind, run_bind, Here.sendShort_next]
  dsimp only
  by_cases h : (H.briefing X s keep).IsLast
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl
theorem short_ask (keep : OutputShares) (x : Ask) (k : x.Ans → PostCommit G Unit) (rest : Last Unit → Run G β) {y : x.Ans} {l' : Line}
    (h : next X ((serve keep x).run H).run l = .done (.ok (y, H)) l') :
    next X ((lateShort X.K keep (serve keep) (.ask x k) >>= rest).run H).run l =
      next X ((lateShort X.K keep (serve keep) (k y) >>= rest).run H).run l' := by
  rw [lateShort, run_bind, run_bind, h, run_bind]
/-- The step of a session that waits in the early steps. -/
theorem earlyK_reply (kf : Broadcast G → (Party G → Vals) → PreCommit G α) (lock : Bool) (rest : Last α → Run G β) (hb : H.ReadsBack X)
    (common private' : Bytes) (hct : H.l.n = 0 → ∀ x, H.l.cut common private' = some x → ∀ p ∈ x.ps, X.K.ct p.2) :
    next X (earlyK X H kf lock rest (some (common, private'))) l = match H.testAt X common private' with
      | .error (h, w) => .done (.error h) (w.elim l fun y => { l with left := some (some y) })
      | .ok x => if H.SpentAt X x then .done (.error .spent) l else
          next X ((early X.K (kf (H.landingAt X x common).r (H.landingAt X x common).lst) >>= rest).run
            (H.afterAt X l.host x common)).run (H.lineAfter l) := by
  unfold earlyK
  rw [run_bind, run_bind]
  have e : next X ((Here.answer X.K lock (some (common, private'))).run H).run l =
      next X ((Here.take X.K common private' >>= fun a => pure (Last.done a)).run H).run l := rfl
  rw [e, run_bind, H.take_next X hb common private' l hct]
  cases H.testAt X common private' with
  | error e => rfl
  | ok x =>
    dsimp only
    by_cases h : H.SpentAt X x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, run_bind]; rfl
/-- The step of a session that waits in the late steps. -/
theorem lateK_reply (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G α) (lock : Bool) (rest : Last α → Run G β)
    (hb : H.ReadsBack X) (common private' : Bytes) (hn : H.l.n ≠ 0) :
    next X (lateK X H keep kf lock rest (some (common, private'))) l = match H.testAt X common private' with
      | .error (h, w) => .done (.error h) (w.elim l fun y => { l with left := some (some y) })
      | .ok x => if H.SpentAt X x then .done (.error .spent) l else
          next X ((late X.K keep (serve keep) (kf (H.landingAt X x common).r (H.landingAt X x common).lst) >>= rest).run
            (H.afterAt X l.host x common)).run (H.lineAfter l) := by
  unfold lateK
  rw [run_bind, run_bind]
  have e : next X ((Here.answer X.K lock (some (common, private'))).run H).run l =
      next X ((Here.take X.K common private' >>= fun a => pure (Last.done a)).run H).run l := rfl
  rw [e, run_bind, H.take_next X hb common private' l fun h => absurd h hn]
  cases H.testAt X common private' with
  | error e => rfl
  | ok x =>
    dsimp only
    by_cases h : H.SpentAt X x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, run_bind]; rfl
/-- The step of a short phase that waits. -/
theorem shortK_reply (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G Unit) (rest : Last Unit → Run G β)
    (hb : H.ReadsBack X) (common private' : Bytes) (hn : H.l.n ≠ 0) :
    next X (shortK X H keep kf rest (some (common, private'))) l = match H.testAt X common private' with
      | .error (h, w) => .done (.error h) (w.elim l fun y => { l with left := some (some y) })
      | .ok x => if H.SpentAt X x then .done (.error .spent) l else
          next X ((lateShort X.K keep (serve keep) (kf (H.landingAt X x common).r (H.landingAt X x common).lst) >>= rest).run
            (H.afterAt X l.host x common)).run (H.lineAfter l) := by
  unfold shortK
  rw [run_bind, run_bind]
  have e : next X ((Here.answer X.K false (some (common, private'))).run H).run l =
      next X ((Here.take X.K common private' >>= fun a => pure (Last.done a)).run H).run l := rfl
  rw [e, run_bind, H.take_next X hb common private' l fun h => absurd h hn]
  cases H.testAt X common private' with
  | error e => rfl
  | ok x =>
    dsimp only
    by_cases h : H.SpentAt X x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, run_bind]; rfl
theorem ended_next {γ : Type} (lock : Bool) : next X ((Here.ended lock : Run G γ).run H).run l =
    if H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ lock then
      .done (.error .shown) { l with left := some (some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs)) }
    else .done (.error .over) l := by
  unfold Here.ended
  rw [get_bind]
  split <;> rfl
/-- The request to end, in the early steps. -/
theorem earlyK_end (kf : Broadcast G → (Party G → Vals) → PreCommit G α) (lock : Bool) (rest : Last α → Run G β) :
    next X (earlyK X H kf lock rest none) l = if H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ lock then
      .done (.error .shown) { l with left := some (some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs)) }
      else .done (.error .over) l := by
  unfold earlyK
  rw [run_bind, run_bind, Here.answer, ended_next]
  by_cases h : H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ lock
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
theorem lateK_end (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G α) (lock : Bool) (rest : Last α → Run G β)
    (h : ¬ H.l.runBelow.isLeft) : next X (lateK X H keep kf lock rest none) l = .done (.error .over) l := by
  unfold lateK
  rw [run_bind, run_bind, Here.answer, ended_next, if_neg fun u => h u.2.2.1]
theorem shortK_end (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G Unit) (rest : Last Unit → Run G β)
    (h : ¬ H.l.runBelow.isLeft) : next X (shortK X H keep kf rest none) l = .done (.error .over) l := by
  unfold shortK
  rw [run_bind, run_bind, Here.answer, ended_next, if_neg fun u => h u.2.2.1]
end Refine.Helped
