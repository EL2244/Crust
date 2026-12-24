import MoulinTables.Statement.Engine.Translator
import MoulinTables.Witness.Wire.Run.Hosts
import MoulinCores.Witness.Engine.Honest.Meet

/-! # An honest coordinator around the engine

No party is corrupt. One batch makes a nonce, a kit and a coin. Then the clerk of `Statement/Wire/Honest` runs Commit and one list on them. -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Wire.Clerk Frame
open MoulinCores (Valid commitment)
open MoulinCores.Run.Honest (drive host)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

/-! ## The steps after the batch, on the items with the name `n` -/
/-- Commit and `w*`, with `r` digits. All terms of a place but the last one count as zero. -/
def opening (n : Name) (points : Split p) (r : ℕ) (k : Public) : Adversary p (Sums × Moulin.Digits) := do
  let s := (← MoulinTables.ask (.commit n points)).getD 0
  let w := committed r k.1.2 s.1 (List.replicate (p.T₂ - 1) 0 ++ [s.2])
  p.preparers.toList.forM fun j => do let _ ← MoulinTables.ask (.take j n w)
  pure (s, w)
/-- Commit and one list of the signers `S`, on messages, from the book `B`. The list of sums stands for a table that gives `s` at the name `n`. -/
def closing (n : Name) (R : Rings p) (C' : Finset p.Party) (Q r : ℕ) (S : Finset p.Party) (k : Public) (msg : Bytes) (B : Book p) : Wire.Player R (Option Sig) := do
  let ((s, w), T) ← (opening n (Named.split (R := R) C' {} n) r k).serve (clerk ∅ C' Q 0) { book := B }
  (fun o => o.1.bind (·.sig)) <$> (serveList ∅ k (List.replicate (n + 1) s) ⟨S, msg, n, [⟨n, w, n⟩]⟩ [1]).serve (clerk ∅ C' Q fun _ => s.1) T
/-- The book after the batch: each preparer holds the three items. -/
def filled (n : Name) (p : Profile) (k : Public) : Book p where
  key := some k
  keyed := True
  made := Set.univ
  mark j y := if j ∈ p.preparers then (if y = .attempt n then some .waits else if y = .kit n ∨ y = .coin n then some .free else none) else none
/-- The moves that stand after a batch. -/
def After {R : Rings p} : Bytes ⊕ Move R → Prop | .inr (.call x _) => Frame.Late x | _ => True

/-- **On messages the steps after the batch can sign.** Some secrets that a batch on zero pieces can give, and some oracles, let them end with a valid signature. -/
def Closes : Prop := ∀ (p : Profile) (R : Rings p) (C' S : Finset p.Party) (Q r : ℕ) (ε : ℝ) (H : Bytes → Out) (key : Key) (msg : Bytes),
  p.Ok → R.Ok ε → #C' = p.f → (∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers) → S ⊆ p.preparers → #S = p.T → 1 ≤ Q →
  p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2 →
  Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → Only After (closing 0 R C' Q r S key.pub msg (filled 0 p key.pub)) ∧
  ∃ (g : (z : Wire.Table R) → z.Val) (n k : _), n ∈ (Vault.answer key (.nonce 0 0) ({} : Vault p)).support ∧ k ∈ (Vault.answer key (.kit 0 0) n.2).support ∧
    ∃ e ∈ (lawWith (wire H g key ∅ C' Q) (closing 0 R C' Q r S key.pub msg (filled 0 p key.pub)) ({ book := filled 0 p key.pub }, k.2)).support,
      ∃ σ ∈ e.1, Valid H key.pub.pk msg σ ∧ msg ∈ e.2.1.book.signed

/-! ## Moves behind any ports -/
section Ports
variable {Q Z β τ : Type} {A : Q → Type} {B : Z → Type}
def askOn (β : Type) (B : Z → Type) (x : Bytes ⊕ F.Turn ∅ C' Z) : F.Player ∅ C' Z β B (Two (fun _ => Out) (Turn.Reply β B) x) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := ∅) (C' := C') β B)) x
/-- A move of `Wire/Game` after the batch. -/
def lateOn (β : Type) (B : Z → Type) : (x : Bytes ⊕ Move F.R) → F.Player ∅ C' Z β B (Two (fun _ => Out) Move.Reply x)
  | .inl z => askOn β B (.inl z)
  | .inr (.hash z) => askOn β B (.inr (.hash z))
  | .inr (.commit j a) => askOn β B (.inr (.commit j a))
  | .inr (.show j n i k) => askOn β B (.inr (.show j n i k))
  | .inr (.call x _) => askOn β B (.inr (.late x))
variable (N : ℕ) (H : Bytes → Out) (g : (z : Wire.Table F.R) → z.Val)
/-- The code with `H` and `g` in place of the oracles beside the engine. -/
def plainOn {α : Type} (m : F.Code Q A α) : Prog Q A α :=
  m.via fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (g z)
/-- One move, with the memory of the preparers and the state of a host `h` behind the ports. -/
def stepOn (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) (υ : F.Dg → F.Rounds) :
    (x : Bytes ⊕ F.Turn ∅ C' Z) → F.Home × τ → PMF (Two (fun _ => Out) (Turn.Reply β B) x × F.Home × τ) :=
  under h fun x s => plainOn H g (match x with | .inl z => (·, s) <$> Frame.hashed z | .inr x => turn N E key υ x s)
/-- Key generation and a run of the coordinator `P` behind the ports. The result says that the stock verifier accepts the output, and that the message is signed. -/
def signingOn (E : Ports F ∅ C' Q A Z β B) (P : F.Player ∅ C' Z β B (Option Sig)) (msg : Bytes) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
    let (σ, s) ← P.serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn N E key υ x s) {}
    match σ with
    | some σ => pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False
end Ports

/-- What `j` holds under the name 0 are its points of the values in `V` and of the keys in `g`, for the named points `m`. -/
structure Holds {R : Rings p} (C' : Finset p.Party) (key : Key) (V : Vault p) (g : (z : Wire.Table R) → z.Val) (j : p.Party) (m : Mine R) : Prop where
  slots : m.nonceSlot 0 = default ∧ m.kitSlot 0 = default
  key' : (m.s₁ = fun t l => R.ptsQ.fill (R.lanes.x t) C' (modq key.2.1 l) 0 j) ∧ m.gram = fun i => R.ptsL.fill 0 C' (R.up ((values key V : Values R).gram i)) 0 j
  nonce : (m.x₁ 0 = fun i => R.pts₁.fill (R.slot₁ default) C' ((V.nonces 0).x.1 i) 0 j) ∧ m.x₂ 0 = fun i => R.pts₂.fill (R.slot₂ default) C' ((V.nonces 0).x.2 i) 0 j
  mask : (m.μ₀ 0 = fun i => R.ptsQ.fill 0 C' ((V.nonces 0).mask i) 0 j) ∧
    ∀ i : Fin (5 * 256), ∀ s : Fin (p.T - p.f), i.val % (p.T - p.f) = s.val → m.μ 0 i = R.ptsQ.fill (R.lanes.x s) C' ((V.nonces 0).mask i) 0 j
  test : (m.second 0 = fun i => R.ptsL.fill 0 C' (R.up ((V.nonces 0).second i)) 0 j) ∧ m.mask 0 = R.ptsL.fill 0 C' (R.up (V.kits 0).mask) 0 j ∧
    m.bit 0 = fun b => R.ptsK.fill (R.slotK default) C' ((values key V : Values R).bit 0 b) 0 j
  seeds : let s : KitKeys R := g (.kitKeys 0); let z : Named R := {}
    (m.seed 0 = fun l => (R.ptsK.fill (R.slotK default) C' (z.seeds C' s l).1 0 j, R.ptsK.fill (R.slotK default) C' (z.seeds C' s l).2 0 j)) ∧
    (m.guard 0 = fun l => (R.ptsL.fill 0 C' (z.guardKey C' s l) 0 j, R.ptsL.fill 0 C' (s l).2.2 0 j)) ∧
    m.ownSeed 0 = z.seeds C' s j ∧ m.ownGuard 0 = z.guardKey C' s j
  coin : let s : CoinKeys R := g (.coinKeys 0); let z : Named R := {}; let κ := R.enc (V.coins 0)
    m.toss 0 = (R.ptsK.fill 0 C' κ.1 0 j, R.ptsK.fill 0 C' κ.2 0 j) ∧
    (m.gate 0 = fun l => (R.ptsK.fill 0 C' (z.gateKey C' s l) 0 j, R.ptsK.fill 0 C' (s l).2.1 0 j, R.ptsK.fill 0 C' (s l).2.2 0 j)) ∧
    m.ownGate 0 = z.gateKey C' s j

/-- **After the batch the moves are those of `Wire/Game`,** behind any ports. -/
def Mirrors : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (N : ℕ) (ε : ℝ) H g (Q Z β τ α : Type) (A : Q → Type) (B : Z → Type)
  (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) υ (s : F.Home) (u : τ) (V : Vault p) (P : Wire.Player F.R α),
  p.Ok → F.R.Ok ε → s.desk = { book := filled 0 p key.pub } → s.shifts = V.shifts → (∀ j ∈ p.preparers, Holds C'.1 key V g j (s.mine j)) → Only After P →
  ∀ e ∈ (lawWith (wire H g key ∅ C'.1 N) P (s.desk, V)).support,
    ∃ e' ∈ (lawWith (stepOn N H g E h key υ) (P.via (lateOn β B)) (s, u)).support, e'.1 = e.1 ∧ e'.2.1.desk.book = e.2.1.book

/-! ## The batch on the functionality -/
variable (X : F.Rules ∅ C')
/-- All known streams are zero but for `side`, the part that serves the link and the check, which holds one arbitrary value. -/
def zero (F : Frame p) (C' : Sets p.Party p.f) : (F.setting ∅ C').Table :=
  ⟨fun _ _ => (default, 0), fun _ _ => Classical.arbitrary _, 0, 0, 0, 0, 0⟩
/-- The request for one nonce, one kit and one coin. -/
def order (salt : p.Party → F.Dg) : F.Order := ⟨1, 1, 1, salt⟩
/-- The name of the first items of a batch. -/
def firstName (rid : F.Dg) : Name := (Fintype.equivFin F.Dg rid).val * F.most
/-- The key, the known streams and one batch, which ends with the digest `d`. It gives the key and the name of the items. -/
def prepare (d : F.Dg) : F.RunPlayer ∅ C' (Option (Public × Name)) := do
  let ask := askOn (F := F) (C' := C') ℕ (Adv.Ans (F.setting ∅ C'))
  let k ← ask (.inr (.key (fun _ => {}) fun _ => 0))
  ask (.inr (.fix (zero F C')))
  let M := p.preparers.toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD d)) <$> ask (.inr (.draw j))) fun _ => d
  let rid ← M.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl (order salt))))) d
  let _ ← (drive ((order salt).program (X.layout (order salt))) (fun _ _ => 0) rid 1 d).via fun z => ask (.inr (.engine z))
  M.forM fun j => do let _ ← ask (.inr (.collect j 1))
  pure (k.map (·, firstName rid))
/-- The honest coordinator on the functionality. -/
def coordinator (N r : ℕ) (S : Finset p.Party) (d : F.Dg) (msg : Bytes) : F.RunPlayer ∅ C' (Option Sig) := do
  let some (k, n) ← prepare X d | pure none
  (closing n F.R C'.1 N r S k msg (filled n p k)).via (lateOn _ _)
/-- The first state of the functionality, with the hidden streams `t`. -/
def start (t : F.Dg → F.Sources × F.Values) : (F.setting ∅ C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩

/-- **An honest batch passes on the functionality.** Under all fixed functions, hidden streams and pieces `υ_U`, each preparer holds the nonce, the kit and
the coin of the batch. -/
def BatchPasses : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N : ℕ) (ε : ℝ) H g hash (key : Key) υ (d : F.Dg) t
  (a : F.Index), Joined X k ε → a.val = 0 → KeyTest key.2 →
  ∀ e ∈ (lawWith (stepOn N H g (F.runPorts ∅ C') (host X.profile matching hash) key υ) (prepare X d) ({}, start t)).support,
    ∃ rid, ∀ j ∈ p.preparers, e.2.1.desk.book.mark j (.attempt (F.name rid a)) = some .waits ∧
      e.2.1.desk.book.mark j (.kit (F.name rid a)) = some .free ∧ e.2.1.desk.book.mark j (.coin (F.name rid a)) = some .free
/-- **An honest run on the functionality can sign,** beside random oracles and from key generation on. -/
def SignsOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes), Joined X k ε → 0 < F.most → F.nonceSlot 0 = default → F.kitSlot 0 = default → S ⊆ p.preparers → #S = p.T → 1 ≤ N →
  p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 →
  0 < (func X.profile matching).Pr (signingOn N (F.runPorts ∅ C') (coordinator X N r S d msg) msg)

end MoulinTables.Run.Honest
