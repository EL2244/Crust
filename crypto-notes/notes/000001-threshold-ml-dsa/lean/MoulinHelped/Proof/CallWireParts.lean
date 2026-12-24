import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.LinkKeepChain
import MoulinHelped.Proof.Packed.SizeForms
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (k : Kit G) (t : Task G) (c : ℕ) (x : Cut G) (s : Wires G) (common : Bytes) (bad : Finset (Party G)) (m : Option Bytes)

def primed (l : Link G) (a : Stream) : Link G :=
  { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then (l.common x s a common).audited else l.audited
           masked := if l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0 then decoded l.task (l.common x s a common).list else l.masked }
def after' (l : Link G) (r : Broadcast G) (before now : List Step) : Link G :=
  let at' := if before.length < now.length then .inr before.length else l.runBelow
  let live := match at'.getRight?.bind (now[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let l₁ := if before.length < now.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  let picks := match at'.getRight?.bind (now[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  { l₁ with
    runBelow := at', live := live, taken := (MoulinMajority.fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
    picks := picks }
def stepped (l : Link G) (r : Broadcast G) : W G Bytes :=
  down .look >>= fun before => down (.step l (marked m r) ⟨fun _ => none, l.received x, bad⟩) >>= fun said => down .look >>= fun now =>
    if before.2.length < now.2.length then
      modify (fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }) >>= fun _ =>
        (after' t l r before.1 now.1).put c (l.deposits said)
    else (after' t l r before.1 now.1).put c (l.deposits said)
def stepping (l : Link G) (a : Stream) : W G Bytes := let r := l.common x s a common
  (primed x s common l a).owing (marked m r) >>= fun l => stepped t c x bad m l r
theorem owing_none {l : Link G} (r : Broadcast G) (h : ¬ (l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0)) (u : l.fast = false ∨ l.attempts = 0) :
    l.owing r = pure l := by
  unfold Link.owing; rw [if_neg h, if_neg (by rcases u with u | u <;> simp [u])]
def auditing (rid : Bytes) (l : Link G) : W G Bytes := if l.n = 3 ∧ t.attempts ≠ 0 then
  down (.sec (.ask (.g (label "audit") (encode [rid, x.word])))) >>= stepping t c x s common bad m l else pure 0 >>= stepping t c x s common bad m l
def sealing (l : Link G) (rid : Bytes) : W G Bytes := let v := viewed (if l.n = 0 then rid else l.digest) common m; Hash v.1 v.2 >>= fun dg =>
  let l' := { l with sid := rid, n := l.n + 1, digest := dg }
  if l'.n = 1 then l'.keyed k x s >>= auditing l.task c x s common bad m rid else pure l' >>= auditing l.task c x s common bad m rid
def viewing (l : Link G) (rid : Bytes) : W G Bytes := l.facts x s common >>= fun m => sealing k c x s common bad m l rid
theorem viewing_none {l : Link G} (rid : Bytes) (h : l.fast = false ∨ l.attempts = 0) :
    viewing k c x s common bad l rid = sealing k c x s common bad none l rid := by
  unfold viewing; rw [h.elim facts_long facts_plain]; rfl
def testing (l : Link G) : W G Bytes := l.spoiled x >>= fun bad =>
  if l.n = 0 then Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) >>= viewing k c x s common bad l
  else pure l.sid >>= viewing k c x s common bad l
theorem reply_eq (l : Link G) (own : Bytes) : l.reply k c common own = get >>= fun s => need' l.isOpen >>= fun _ =>
    modify (fun s => { s with links := s.links.set c { l with isOpen := false } }) >>= fun _ => (l.cut common own).elim failure fun x =>
      (x.listed l.party).elim (testing k c x s common l) fun y => l.entry l.last y.1 >>= fun e => need' (y.2 = e) >>= fun _ =>
        testing k c x s common l := by
  unfold Link.reply
  rcases l.cut common own with _ | x
  · rfl
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y <;> rfl
def launch (j : Party G) (parts : List Bytes) (version : Bytes) (keys : Party G → ℕ) : W G Bytes := do
  need' (version = text "moulin-h-1")
  let c ← down .count
  let .sent b ← down (.start j t) | failure
  let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
  down (.sec .source)
  let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
    let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568
    need' (k.K.key key)
    let some y ← down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) | failure
    pure (i, y)
  if t.attempts = 0 then down (.sec .source)
  let nonce ← down (.sec .nonce)
  let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => down (.sec .seed)
  let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  modify fun s => { s with links := s.links ++ [l] }
  l.put s.links.length (.sent b)
theorem opening_rule {j data} (Φ Ψ : W G Bytes → Prop) (got : ∀ f : Wires G → W G Bytes, Φ (f s) → Ψ (get >>= f)) (fail : Φ failure) (need : ∀ p q, Φ q → Φ (need' p >>= fun _ => q))
    (hash : ∀ key f, (∀ y, Φ (f y)) → Φ (keyHash key >>= f))
    (go : ∀ parts v t keys, decodeParts data = some parts → Φ (launch k t s j parts v keys)) : Ψ (startRun k j data) := by
  unfold startRun
  refine got _ ?_
  split
  swap; · exact fail
  rename_i v _ _ _ _ _ _ e
  extract_lets home points jp
  have u (x) : Φ (pure x >>= jp) := by
    refine (congrArg Φ ?_).mp (go _ v x.1 x.2 e)
    refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun c => congrArg (_ >>= ·) (funext fun y => ?_)))
    cases y <;> rfl
  have n : Φ (failure >>= jp) := fail
  clear_value jp
  split
  swap; · exact fail
  dsimp only
  split
  · exact need _ _ (u _)
  · exact hash _ _ fun _ => need _ _ (u _)
  · exact hash _ _ fun _ => need _ _ (u _)
  · split
    exacts [hash _ _ fun _ => need _ _ (u _), n]
  · exact n
end MoulinHelped.ByteBlame.Road
