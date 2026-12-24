import MoulinCores.Witness.Engine.Runs.Turns
import MoulinCores.Witness.Engine.Runs.Post
import MoulinCores.Witness.Engine.Honest.OnEngine

/-! # An honest coordinator on the messages of the engine

The coordinator draws salts, sends the request, adds the MACs of Join, the messages of each round and those of Verdict, and keeps the chain of
digests by calls of the engine's hash. After three batches it runs the steps after the message. No party is corrupt. -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew)
  (write : ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party) (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)

def mail (x : Bytes ⊕ F.Turn (F.Mail ∅ C')) := askOn (F.Dg × (p.Party → F.Mac)) (fun z : F.Mail ∅ C' => Call.Ans _ z.call) x
/-- The calls of a batch, as moves of the game. -/
def toMail : (z : (F.setting ∅ C').Call) → F.MailPlayer ∅ C' (Call.Ans _ z)
  | .hash z => mail (.inr (.engine (.hash z))) | .join j n y _ => mail (.inr (.engine (.join j n y)))
  | .reply j n e _ => mail (.inr (.engine (.reply j n e))) | .verdict j n y => mail (.inr (.engine (.verdict j n y)))
  | .fix _ | .store .. | .aside .. => pure () | .draw _ | .start .. | .result .. | .peek .. => pure none
variable (F C') in
/-- The known streams. They are zero but for `side`, the part that serves the link and the check, which holds one arbitrary value. -/
def blankTable : (F.setting ∅ C').Table := ⟨fun _ _ => (default, 0), fun _ _ => Classical.arbitrary _, 0, 0, 0, 0, 0⟩
/-- Batch number `n`. It gives the last digest and the replies. -/
def mailBatch (k : Program) (n : ℕ) (g : F.Dg) : F.MailPlayer ∅ C' (F.Dg × F.Values) := do
  let M := (F.preparers c).toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> mail (.inr (.draw j))) fun _ => g
  let b ← M.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    mail (.inr (.start j (.inl (order c k g salt))))) (g, 0)
  let u := plan X c k g 0 (blankTable F C') 0 write lead (back k)
  let r ← (Post.post u.prog u.gather write (n + 1) () b.1 b.2).via toMail
  (p.signers c).toList.forM fun j => do let _ ← mail (.inr (.collect j (n + 1)))
  pure r
/-- The honest coordinator on messages. The attempt names the nonce by the last digest of its batch. -/
def mailCoordinator (a₀ : F.Index) (g : F.Dg) (msg : Bytes) : F.MailPlayer ∅ C' (Option Sig) := do
  let some k ← mail (.inr (.key default 0)) | pure none
  mail (.inr (.engine (.fix fun _ => blankTable F C')))
  let _ ← mailBatch X c write lead back .kits 0 g
  let r ← mailBatch X c write lead back .nonces 1 g
  let e ← mailBatch X c write lead back .attempts 2 r.1
  (afterAt c 2 k msg fun i => (Order.sumOfCells a₀ e.2 i / 2 ^ (p.r - 4) : ℕ)).via (lateOn _ _)

/-- Packed values read back. -/
def ReadsBack : Prop := ∀ k g x b, let P := (plan X c k g 0 (blankTable F C') 0 write lead (back k)).prog
  P.bundle x = some b → ∀ τ : F.Values, back k x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x
/-- **An honest run on the messages of the engine can sign,** beside random oracles and from key generation on. The frame has no tags, the layouts do not read the
salts, strings and packed values read as they were written (strings under each program and at the places of all rounds), and each check ring has 16 or more residues. -/
def SignsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (k : ℕ) (ε : ℝ) (N : Counts)
  write lead back (a₀ : F.Index) (g : Fin 3 ↪ F.Dg) (msg : Bytes), Joined X k → F.tagged = false → 16 ≤ k → F.rings.Ok ε → a₀.val = 0 → 1 ≤ N.tries → 1 ≤ N.tests →
  (∀ i, ∃ x, p.Inside i x) → (∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) → (∀ P r y, X.read P r (write r y) = some y) →
  ReadsBack X c write lead back → 0 < (real X.profile).Pr (signingOn N (F.mailPorts ∅ C') (mailCoordinator X c write lead back a₀ (g 1) msg) msg [msg])

/-! ## Under fixed functions -/
variable (hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z)
/-- On the digest `d` the coins meet no node, as the program `k` of the run reads them. -/
def Misses (k : Program) (g d : F.Dg) : Prop := ∀ r e, let o := order c k g fun _ => g
  ¬ Proof.Honest.Hits (o.program' (X.layout o)) r ((X.layout o).coins r (hash (.chain r d e)).2)
/-- The honest parties under a fixed function. -/
def parties (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Call.Ans _ z × (F.setting ∅ C').Real) := fixed hash (engine X.profile z u)
variable {X c write lead back hash} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {s : F.Home ∅ C'}
  {u : (F.setting ∅ C').Real} {k : Program} {n m : ℕ} {g : F.Dg} {hid : (F.setting ∅ C').Table}
variable (X N H T hash key) in
abbrev onMail := stepOn N H T (F.mailPorts ∅ C') (parties X hash) key
variable (X N H T hash key) in
/-- The calls of a batch, beside the memory `s`. -/
def beside (s : F.Home ∅ C') (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Call.Ans _ z × (F.setting ∅ C').Real) :=
  (lawWith (onMail X hash N H T key) (toMail z) (s, u)).map fun r => (r.1, r.2.2)
theorem beside_mail (z : F.Mail ∅ C') (u) : (lawWith (onMail X hash N H T key) (mail (.inr (.engine z))) (s, u)) =
    (parties X hash z.call u).map fun r => (r.1, s, r.2) := by
  rw [mail, askOn, lawWith_call, onMail, stepOn_engine]; erw [lawWith_call]
theorem acts : Post.Acts X.profile hash (beside X hash N H T key s) () := fun u => by
  have e (z : F.Mail ∅ C') : ((lawWith (onMail X hash N H T key) (mail (.inr (.engine z))) (s, u)).map fun r => (r.1, r.2.2)) =
      parties X hash z.call u := by rw [beside_mail, PMF.map_comp]; exact PMF.map_id _
  exact ⟨fun z => e (.hash z), fun j n m => e (.join j n m), fun j n y => e (.reply j n y), fun j n y => e (.verdict j n y)⟩
theorem law_toMail {α : Type} (q : Prog (F.setting ∅ C').Call (Call.Ans _) α) (u) : lawWith (onMail X hash N H T key) (q.via toMail) (s, u) =
    (lawWith (beside X hash N H T key s) q u).map fun r => (r.1, s, r.2) := by
  have one (z u) : lawWith (onMail X hash N H T key) (toMail z) (s, u) = (beside X hash N H T key s z u).map fun r => (r.1, s, r.2) := by
    have e (z : F.Mail ∅ C') : lawWith (onMail X hash N H T key) (mail (.inr (.engine z))) (s, u) =
        ((lawWith (onMail X hash N H T key) (mail (.inr (.engine z))) (s, u)).map fun r => (r.1, r.2.2)).map fun r => (r.1, s, r.2) := by
      rw [beside_mail, PMF.map_comp, PMF.map_comp]; rfl
    cases z
    case hash z => exact e (.hash z)
    case join j n y _ => exact e (.join j n y)
    case reply j n y _ => exact e (.reply j n y)
    case verdict j n y => exact e (.verdict j n y)
    all_goals rw [beside, toMail, lawWith_pure, PMF.pure_map, PMF.pure_map]
  induction q using Prog.induction_do generalizing u with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    simp only [via_bind, via_call]
    rw [lawWith_seq, lawWith_seq, lawWith_call, one, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

variable (F C') in
/-- The store after key generation. -/
def keyStore (key : Key) : (F.setting ∅ C').Store
  | .short n, i => if n.val = 16 then some (F.short.alg (key.2.1 i.2), F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (key.2.1 i.2)) 0) else none
  | .low, _ | .high, _ => none
theorem shares_fill (z v) : F.short.pts.Shares (F.short.slot z) Set.univ p.f (F.short.pts.fill (F.short.slot z) C'.1 v 0) v := by
  have := (Proof.fills _ _ F.short.pts _ (F.short.isSlot z) C'.1 v 0).1
  rwa [C'.2] at this
theorem mail_key (ht : KeyTest key.2.1) (hu : u.store = fun _ _ => none) : onMail X hash N H T key (.inr (.key default 0)) ({}, u) =
    .pure (some key.pub, { desk := { book := { key := some key.pub, keyed := True } } }, { u with store := keyStore F C' key }) := by
  let v (i : F.Position × Entry) := F.short.alg (key.2.1 i.2)
  let y (i : F.Position × Entry) := F.short.pts.fill (F.short.slot i.1) C'.1 (v i) 0
  have loop (l : List (F.Position × Entry)) (u : (F.setting ∅ C').Real) : lawWith (parties X hash) (l.forM fun i => (F.mailPorts ∅ C').store i (v i) (y i)) u =
      .pure ((), { u with store := l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) u.store }) := by
    induction l generalizing u with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  let I (t : (F.setting ∅ C').Store) := (∀ k, k ≠ .short ⟨16, by omega⟩ → ∀ i, t k i = none) ∧
    ∀ i, t (.short ⟨16, by omega⟩) i = none ∨ t (.short ⟨16, by omega⟩) i = some (v i, y i)
  have put (l : List (F.Position × Entry)) (t : (F.setting ∅ C').Store) (h : I t) :
      let t' := l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) t
      I t' ∧ ∀ i, (i ∈ l ∨ (t (.short ⟨16, by omega⟩) i).isSome) → (t' (.short ⟨16, by omega⟩) i).isSome := by
    induction l generalizing t with
    | nil => exact ⟨h, fun i hi => hi.resolve_left List.not_mem_nil⟩
    | cons i l ih =>
      have ap := put_apply t (.short ⟨16, by omega⟩) i (v i) (y i) ⟨_, rfl⟩ (shares_fill _ _)
      have := ih (t.put (.short ⟨16, by omega⟩) i (v i) (y i)) ⟨fun k e i' => by rw [put_other t e]; exact h.1 k e i', fun i' => by
        rw [ap]; split_ifs with z
        exacts [.inr (by rw [z.1]), h.2 _]⟩
      refine ⟨this.1, fun i' hi => this.2 i' ?_⟩
      by_cases e : i' ∈ l
      · exact .inl e
      refine .inr ?_
      rw [ap]; split_ifs with z
      · rfl
      · by_cases e' : i' = i
        · subst e'; exact Option.isSome_iff_ne_none.2 fun x => z ⟨rfl, x⟩
        · simpa [e, e'] using hi
  have eq : univ.toList.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) u.store = keyStore F C' key := by
    have := put univ.toList u.store (by rw [hu]; exact ⟨fun _ _ _ => rfl, fun _ => .inl rfl⟩)
    funext k i
    cases k with
    | short n =>
      obtain ⟨n, hn⟩ := n
      by_cases e : n = 16
      · subst e
        rcases this.1.2 i with x | x
        · have := this.2 i (.inl (mem_toList.2 (mem_univ i))); rw [x] at this; cases this
        · exact x
      · exact (this.1.1 (.short ⟨n, hn⟩) (fun x => e (by cases x; rfl)) i).trans (if_neg e).symm
    | low => exact this.1.1 .low nofun i
    | high => exact this.1.1 .high nofun i
    | _ => exact i.elim
  rw [onMail, stepOn_turn, turn, if_neg not_false]
  simp only [if_pos ht, Option.isSome_some, if_true, plainOn_bind]
  rw [lawWith_seq, show plainOn H T (univ.toList.forM fun i => port _) =
    univ.toList.forM fun i => (F.mailPorts ∅ C').store i (v i) (y i) from ?_, loop, eq, PMF.pure_bind]
  · exact PMF.pure_map ..
  · induction (univ : Finset (F.Position × Entry)).toList with
    | nil => rfl
    | cons i l ih => erw [plainOn_bind, plainOn_port]; exact congrArg _ (funext fun _ => ih)

variable (c key n hid) in
/-- The state before batch `n`. -/
structure Waiting (s : F.Home ∅ C') (u : (F.setting ∅ C').Real) : Prop where
  keyed : s.desk.book.key = some key.pub ∧ s.named = default
  sizes : s.orders.length = n ∧ s.desk.book.requests.length = n
  counts : ∀ j ∈ F.preparers c, s.salts j = n ∧ u.count j = n
  idle : ∀ j m, n ≤ m → s.desk.book.status j m = .idle
  still : Still s
  known : u.hid = hid ∧ u.known = some (fun _ => blankTable F C') ∧ u.store = keyStore F C' key

theorem mail_draws (h : Waiting c key n hid s u) : Meet false (lawWith (onMail X hash N H T key)
    ((F.preparers c).toList.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> mail (.inr (.draw j))) fun _ => g) (s, u))
    fun r => ∃ a b d e, r.2 = ({ s with salts := a }, { u with count := b, salt := d, stood := e }) ∧
      (∀ j ∉ F.preparers c, r.1 j = g) ∧ ∀ j ∈ F.preparers c, a j = n + 1 ∧ b j = n + 1 ∧ d j = some (r.1 j) ∧ e j = u.store := by
  refine (Meet.foldlM (Inv := fun l t r => ∃ a b d e, r = ({ s with salts := a }, { u with count := b, salt := d, stood := e }) ∧
      (∀ j ∉ F.preparers c, t j = g) ∧
      ∀ j ∈ F.preparers c, if j ∈ l then a j = n + 1 ∧ b j = n + 1 ∧ d j = some (t j) ∧ e j = u.store else a j = n ∧ b j = n)
    (F.preparers c).toList [] (fun l j rest t r e ⟨a, b, d, e', hr, out, i⟩ => ?_)
    ⟨s.salts, u.count, u.salt, u.stood, rfl, fun _ _ => rfl, fun j hj => by simpa using h.counts j hj⟩).mono fun r _ ⟨a, b, d, e, hr, out, i⟩ =>
      ⟨a, b, d, e, hr, out, fun j hj => by simpa [hj] using i j hj⟩
  obtain ⟨hj, hl, -⟩ := split_toList e
  subst hr
  refine .fmap (.call ?_)
  rw [onMail, stepOn_draw j (by simp [h.keyed.1])]
  erw [lawWith_call]
  rw [parties, engine, if_pos ⟨notMem_empty _, by simp [h.known.2.1]⟩, Threshold.Witness.fixed_map,
    show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
  refine .map (.map (.of_all fun x _ => ⟨_, _, _, _, rfl, fun l' hl' => (update_of_ne (fun z : l' = j => hl' (z ▸ hj)) ..).trans (out l' hl'), fun l' hl' => ?_⟩))
  have := i l' hl'; have := i j hj
  by_cases z : l' = j
  · subst z; simp_all
  · simp_all [update_of_ne z]

end MoulinCores.Run.Honest
