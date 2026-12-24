import MoulinCores.Proof.Wire.FirstPlan
import MoulinCores.Proof.Wire.Ends.Facts
import MoulinCores.Proof.Wire.OuterGame

/-! # The signer of the first kind as a caller of the board, and counts of calls -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)

/-- The desk, the vault and the noises. -/
abbrev St (R : Rings p) := Desk R × Vault p × (Name → p.Party → Vec 5 Fq)
def post (x : Bytes ⊕ Post R) : Caller R (Two (fun _ => Out) Post.Reply x) := call (R := Two (fun _ => Out) Post.Reply) x
/-- The label reads a kit. -/
def Masks : Label R → Prop | .top .. => False | .stage _ s _ => s = p.last | _ => True
def fixedOf (W : Desk R) (V : Vault p) (a : Name) : Fixed := ⟨(V.tries a).arc, W.lead a, (V.tries a).point, key.2⟩
/-- The job for an attempt, a nonce and a kit. -/
def jobAt (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (c : p.Crew) (a ν κ : Name) : Job R :=
  ⟨c, W.points a ν κ, fixedOf key W V a, ν, κ, (V.nonces ν).product, (V.kits κ).mask, Fin.ofNat 64 (V.kits κ).cell, y a⟩
/-- The points with all that a kit or a pool names left out. -/
def bareNamed (m : Named R) : Named R :=
  { m with holds := { m.holds with mask := default, cells := default }, blind := 0, screen := 0, factor := 0 }
def bare (J : Job R) : Job R := { J with named := bareNamed J.named, kit := 0, mask := 0, cell := 0 }
def jobOf (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (r : Request p) (l : Label R) : Job R :=
  let J := jobAt key W V y (W.crew r l) l.attempt (r.nonce l.attempt.2) l.kit
  if Masks l then J else bare J
/-- The nonce and the kit whose points a deposit reads. -/
def lotNames (W : Desk R) : Lot → Name × Name | .pool n => (0, (n, 0)) | .kit κ => (0, κ) | .nonce ν => (ν, (W.pool ν.1, 0))
def gave (W : Desk R) (j : p.Party) (y : Lot) (named : ℕ → Named R) : Desk R :=
  { (W.name none named).name y.batch named with deposited := insert (j, y) W.deposited }
def check (W : Desk R) (a : Name) (j : p.Party) (ok : Prop) : Desk R := { W with checked := if ok then insert (a, j) W.checked else W.checked }
def answered (W : Desk R) (a : Name) (j : p.Party) : Desk R := { W with answered := insert (a, j) W.answered }
/-- The message that a step sends, with its request. -/
def toSend (B : Book p) (sends : Option (p.Party × Label R)) := sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·)
/-- The call that fixes a rounded attempt. -/
def fixing (W : Desk R) (V : Vault p) : Option Name → Caller R Unit
  | some a => post (.inr (.fix a (fixedOf key W V a))) | none => pure ()
/-- The call for a message or a test. -/
def posting {β : Type} (r : β) (s : St R) (reply : Tag R) : Option ((p.Party × Label R) × Request p) → Option (Name × p.Party × View) →
    Caller R ((β × Option ((l : Label R) × l.Msg) × Prop) × St R)
  | some ((j, l), req), _ => (fun m => ((r, some ⟨l, m⟩, False), s)) <$> post (.inr (.send j l (jobOf key s.1 s.2.1 s.2.2 req l)))
  | none, some (a, j, v) => (fun ok : Prop => ((r, none, ok), check s.1 a j ok, s.2)) <$> post (.inr (.test a j v reply))
  | none, none => pure ((r, none, False), s)
/-- What follows the step of the book. -/
def restL (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (x : Call p) (named : ℕ → Named R) (pool : ℕ) (reply : Tag R)
    (o : (x.Reply × Book p) × Vault p) : Caller R ((Move.call x named pool reply).Reply × St R) :=
  let y' := noiseAfter V o.2 y x; let W' := W.note named pool o.1.2 x o.1.1
  fixing key W'.1 o.2 (rounds x o.1.1) >>= fun _ => posting key o.1.1 (W'.1, o.2, y') reply (toSend o.1.2 W'.2) (testing o.1.2 x o.1.1)
/-- One move, with messages, deposits and tests left to the board. -/
def outerMove : (x : Move R) → St R → Caller R (x.Reply × St R)
  | .hash z, s => (·, s) <$> post (.inr (.hash z))
  | .deposit j l named, (W, V, y) => if h : ∃ c, W.Deposits panel C j l c then
      (fun d => (some d, gave W j l named, V, y)) <$> post (.inr (.give j l
        (jobAt key (gave W j l named) V y h.choose 0 (lotNames W l).1 (lotNames W l).2)))
    else pure (none, W, V, y)
  | .answer a j e, (W, V, y) => match W.book.releases a j, W.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ W.answered then pure (none, W, V, y) else
      (fun m => (some m, answered W a j, V, y)) <$> post (.inr (.send j (.answer a v e) (jobOf key W V y r (.answer a v e))))
    | _, _ => pure (none, W, V, y)
  | .call x named pool reply, (W, V, y) => if W.Admits N x then
      (Book.step C N x W.book).serve (early (fun z => post (.inl z)) key) V >>= restL key W V y x named pool reply
    else pure ((Call.refuse x, none, False), W, V, y)
def outerHost : (x : Bytes ⊕ Move R) → St R → Caller R (Two (fun _ => Out) Move.Reply x × St R)
  | .inl z, s => (·, s) <$> post (.inl z)
  | .inr x, s => outerMove panel C N key x s
/-- The last test of the game. -/
def won (a : Bytes × Sig) (B : Book p) : P Prop := (fun b => b ∧ B.key ≠ none ∧ a.1 ∉ B.signed) <$> accepts call 55 key.pub.pk a.1 a.2
/-- The whole game as a caller of the board. -/
def outer (A : Player R (Bytes × Sig)) : Caller R Prop := do
  let key ← sample (ideal Stock.key)
  let r ← A.serve (outerHost panel C N key) ({}, {}, 0)
  (won key r.1 r.2.1.book).via fun z => post (.inl z)

/-! ## Counts -/
theorem costs_outer {c : Bytes ⊕ Post R → ℕ} {d : Bytes ⊕ Move R → ℕ} (h₀ : ∀ z, c (.inl z) = 0) (h₁ : ∀ a f, c (.inr (.fix a f)) = 0)
    (h₂ : ∀ z, c (.inr (.hash z)) ≤ d (.inr (.hash z))) (h₃ : ∀ j l J n, c (.inr (.give j l J)) ≤ d (.inr (.deposit j l n)))
    (h₄ : ∀ j l J a j' e, c (.inr (.send j l J)) ≤ d (.inr (.answer a j' e)))
    (h₅ : ∀ j l J x n k r, c (.inr (.send j l J)) ≤ d (.inr (.call x n k r)))
    (h₆ : ∀ a j v t x n k r, c (.inr (.test a j v t)) ≤ d (.inr (.call x n k r)))
    {A : Player R (Bytes × Sig)} {n : ℕ} (hA : Costs d A n) : Costs c (outer panel C N A) n := by
  have z (x) : Costs c (post (R := R) (.inl x)) 0 := Costs.call (h₀ x).le
  refine Costs.bind (a := 0) (Costs.sample _ 0) (fun key => ?_) (by rw [zero_add])
  refine Costs.bind (b := 0) (Costs.serve ?_ hA _) (fun r => Costs.via (c := fun _ => 0) z (Costs.zero _ 0)) le_rfl
  rintro (x | x) ⟨W, V, y⟩
  · exact ((z x).le (Nat.zero_le _)).map
  · cases x with
    | hash z => exact (Costs.call (h₂ z)).map
    | deposit j l named =>
      simp only [outerHost, outerMove]
      split_ifs
      · exact (Costs.call (h₃ ..)).map
      · trivial
    | answer a j e =>
      simp only [outerHost, outerMove]
      split
      · exact Costs.ite trivial (Costs.call (h₄ ..)).map
      · trivial
    | call x named pool reply =>
      refine Costs.ite ((costs_early z key _ V).bind (fun o => Costs.bind (a := 0) ?_ (fun _ => ?_) (zero_add _).le) (zero_add _).le) trivial
      · cases rounds x o.1.1 with
        | none => trivial
        | some a => exact Costs.call (h₁ ..).le
      · rcases toSend o.1.2 _ with _ | ⟨⟨j, l⟩, r⟩
        · rcases testing o.1.2 x o.1.1 with _ | ⟨a, j, v⟩
          · trivial
          · exact (Costs.call (h₆ ..)).map
        · exact (Costs.call (h₅ ..)).map

theorem outer_calls {A : Player R (Bytes × Sig)} {h h' m : ℕ} (hA : A.Calls h h' m) : (outer panel C N A).Calls h' m := by
  refine ⟨costs_iff.1 (costs_outer panel C N (fun _ => rfl) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => le_rfl) (costs_iff.2 hA.2.1)),
    costs_iff.1 (costs_outer panel C N (fun _ => rfl) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ => Bool.toNat_le _) (fun _ _ _ _ _ _ _ => Bool.toNat_le _) (fun _ _ _ _ _ _ _ _ => le_rfl) (costs_iff.2 hA.2.2))⟩

end MoulinCores.Wire.First.Ends
