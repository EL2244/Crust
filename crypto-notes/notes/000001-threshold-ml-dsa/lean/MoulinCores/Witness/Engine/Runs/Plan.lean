import MoulinCores.Witness.Engine.Honest.Signs

/-! # Two more honest runs: the parts that they share

The steps after the message call no port. So they are read once, on the memory of the signers alone, for the attempt of any batch, on new or
carried blocks and under any points of `C⁺`. -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Frame
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (c : p.Crew) (N : Counts) (H : Bytes → Out) (T : (z : Wire.Table F.rings) → z.Val)

section Ports
variable {Q Z β σ : Type} {A : Q → Type} {B : Z → Type}
/-- A move of the adversary, for any ports. -/
def askOn (β : Type) (B : Z → Type) (x : Bytes ⊕ F.Turn Z) : F.Player Z β B (Two (fun _ => Out) (Turn.Reply β B) x) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B)) x
/-- A move of `Wire/Game` after the message. -/
def lateOn (β : Type) (B : Z → Type) : (x : Bytes ⊕ Move F.rings) → F.Player Z β B (Two (fun _ => Out) Move.Reply x)
  | .inl z => askOn β B (.inl z)
  | .inr (.hash z) => askOn β B (.inr (.hash z))
  | .inr (.call x _ marks) => askOn β B (.inr (.late x marks))
/-- The code with `H` and `T` in place of the oracles beside the engine. -/
def plainOn {α : Type} (m : F.Code Q A α) : Prog Q A α :=
  m.via fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (T z)
/-- One move, with the memory of the signers and the state of a host `h` behind the ports. -/
def stepOn (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → σ → PMF (A z × σ)) (key : Key) :
    (x : Bytes ⊕ F.Turn Z) → F.Home ∅ C' × σ → PMF (Two (fun _ => Out) (Turn.Reply β B) x × F.Home ∅ C' × σ) :=
  under h fun x s => plainOn H T (match x with | .inl z => (·, s) <$> hashed z | .inr x => turn N E key x s)
end Ports

/-- The steps after the message for the attempt of batch `n`, beside the clerk, with the public part `lead` of the top. -/
def afterAt (n : ℕ) (k : Public) (msg : Bytes) (lead : High) : Wire.Player F.rings (Option Sig) :=
  Prod.fst <$> (MoulinCores.Honest.second (p.signers c) n k msg).serve (clerk c (fun _ => default) (unmarked _)) { lead := update 0 (n, 0) lead }

/-- The slots are those of the first attempt and the first kit. -/
def Placed (h : F.rings.Holds) : Prop := (∀ e, (h.top e).1 = ((places F).top e).1) ∧ (∀ i, (h.point i).1 = default) ∧ (∀ i, (h.s₁ i).1 = default) ∧
  (∀ i, (h.s₂ i).1 = default) ∧ (∀ i, (h.product i).1 = default) ∧ (∀ i, (h.gamma i).1 = default) ∧ h.mask.1 = default ∧
  ∀ i, (h.cells i).1 = ((places F).cells i).1
/-- The memory at the message. The attempt of batch `n` names the nonce of batch 1 and the blocks `cd`, and the points of all signers are those of
the values in `V`, with the points `h` at `C⁺`. -/
structure ReadyAt (key : Key) (n : ℕ) (cd : Option Name) (h : F.rings.Holds) (s : F.Home ∅ C') (V : Vault p) (lead : High) : Prop where
  key' : s.desk.book.key = some key.pub
  named : s.named = default ∧ Placed h
  requests : (∃ r, s.desk.book.requests[n]? = some r ∧ r.crew = c ∧ r.nonce 0 = (1, 0) ∧ ∀ b, r.carried 0 b = cd) ∧
    ∃ r, s.desk.book.requests[0]? = some r ∧ r.crew = c
  quiet : s.desk.book.tops (n, 0) = (fun _ => none) ∧ s.desk.book.opens (n, 0) = (fun _ _ => none) ∧ s.desk.book.releases (n, 0) = (fun _ => none) ∧
    s.desk.marks = (fun _ _ => none) ∧ s.desk.tested = ∅ ∧ (n, 0) ∈ s.desk.book.rounded
  held : ∀ j ∈ p.signers c, s.desk.book.held j (.kit (0, 0)) = some .free ∧ s.desk.book.held j (.nonce (1, 0)) = some (.bound (n, 0)) ∧
    (∀ b, s.desk.book.held j (.block (cd.getD (n, 0), b)) = some (.bound (n, 0))) ∧ s.desk.book.phase j (n, 0) = some (.ready, { msg := [] })
  points : ∀ j ∈ p.signers c, s.lead j (n, 0) = lead ∧ s.points key j (n, 0) (1, 0) (0, 0) =
    h.zip (values key { lead := update 0 (n, 0) lead } V (n, 0) (0, 0)) (F.rings.pointOf C'.1 j)
  noise : (V.tries (n, 0)).plan.nonce = (1, 0) ∧ modq (V.tries (n, 0)).noise.1 = ∑ j ∈ p.signers c, s.noise (n, 0) j

/-- **After the message,** behind any ports, for the first attempt on new blocks and for a second one on the blocks of the first. -/
def SignsAt : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (c : p.Crew) (N : Counts) H T (Q Z β σ : Type) (A : Q → Type)
  (B : Z → Type) (E : Ports F ∅ C' Q A Z β B) (g : (z : Q) → σ → PMF (A z × σ)) (key : Key) (msg : Bytes) (ε : ℝ) (n : ℕ) (cd : Option Name)
  (h : F.rings.Holds) (s : F.Home ∅ C') (u : σ) (V : Vault p) (lead : High), p.Ok → F.rings.Ok ε →
  (n = 2 ∧ cd = none ∧ 1 ≤ N.tries ∨ n = 3 ∧ cd = some (2, 0) ∧ 2 ≤ N.tries) → 1 ≤ N.tests → KeyTest key.2.1 → ReadyAt c key n cd h s V lead →
  ∀ r ∈ (lawWith (stepOn N H T E g key) ((afterAt c n key.pub msg lead).via (lateOn β B)) (s, u)).support,
    msg ∈ r.2.1.desk.book.signed ∧ s.desk.book.signed ⊆ r.2.1.desk.book.signed ∧
    (MoulinCores.Honest.Pass H key msg V n → r.1 = some (MoulinCores.Honest.sigOf H key msg V n))

theorem step_eq (X : F.Rules ∅ C') (hash key) : step X N H T hash key = stepOn N H T (F.runPorts ∅ C') (host X.profile X.matching hash) key := by
  have (α : Type) (m : F.Code (F.setting ∅ C').Both (Both.Ans _) α) : plain H T m = plainOn H T m := by
    unfold plain plainOn; congr 1; funext z; rcases z with (z | z) | z <;> rfl
  unfold step stepOn; congr 1; funext x s; rw [this]; cases x <;> rfl

/-- Key generation and a run of the coordinator `P` behind the ports `E`. The result says that the stock verifier accepts the output on `msg`, and that
all of `msgs` are signed. -/
def signingOn {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F ∅ C' Q A Z β B) (P : F.Player Z β B (Option Sig)) (msg : Bytes)
    (msgs : List Bytes) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := F.Home ∅ C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N E key x s) {}
    match σ with
    | some σ => pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ msgs ⊆ s.desk.book.signed)
    | none => pure False

/-- A signature under fixed functions beside the engine is a possible result beside random oracles. -/
theorem mem_signingOn {Q Z β σ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {g : (z : Q) → σ → PMF (A z × σ)}
    {P : F.Player Z β B (Option Sig)} {key msg msgs u} (hk : key ∈ (ideal Stock.key).support) {r sg}
    (hr : r ∈ (lawWith (stepOn N H T E g key) P ({}, u)).support) (e : r.1 = some sg) (hv : Valid H key.pub.pk msg sg)
    (hs : msgs ⊆ r.2.1.desk.book.signed) : (True, r.2.2) ∈ (lawWith g (signingOn N E P msg msgs) u).support := by
  have eq {α : Type} (m : F.Code Q A α) : (m.via (answered T)).via (answered (V' := fun _ => Out) H) = plainOn H T m := by
    rw [via_via, plainOn]; congr 1; funext x
    rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via]
  refine mem_aside (law_full T) _ ?_
  rw [← lawWith_via, eq, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    cases x <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, via_bind, via_accepts', hashed, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)

end MoulinCores.Run.Honest
