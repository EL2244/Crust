import MoulinCores.Witness.Engine.Runs.MailSigns

/-! # Honest runs on the engine sign whenever the tests pass

A positive chance can be met by luck. Here all oracles and hidden streams are fixed, the known sources and masks and the points that the coordinator names for
`C⁺` are zero, and the claims hold on each path. A run is cut after the
signers have joined the batch of attempts, where the engine holds their entries `W_j`. No party is corrupt. -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew)

/-- The points of all signers are those of the values in `V`, for some points at `C⁺`. The nonce is short, `e_u` is true, and the coin is one that
the coin can give. -/
structure Shares (key : Key) (s : F.Home ∅ C') (V : Vault p) : Prop where
  points : ∃ h, Placed h ∧ ∀ j ∈ p.signers c, s.points key j (2, 0) (1, 0) (0, 0) =
    h.zip (values key { lead := update 0 (2, 0) (s.lead j (2, 0)) } V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
  nonce : let n := V.nonces (1, 0)
    (V.tries (2, 0)).plan.nonce = (1, 0) ∧ size n.x ≤ 28 ∧ n.reply = (fun i => (cross n.x key.2.1 i : Short)) - ∑ U, n.known U - n.hidden ∧
    ∃ z : Entry → p.Party → F.short.R, ∀ j ∈ p.signers c, ∀ i, s.point j (1, 0) (.short ⟨16, by omega⟩) (·, i) =
      F.short.pts.fill (F.short.slot (F.nonceSlot 0)) C'.1 (F.short.alg (n.x i)) (z i) j
  coin : (V.kits (0, 0)).coin ∈ (coin p.k).support
section Tests
variable (H : Bytes → Out) (key : Key) (msg : Bytes) (a₀ : F.Index) (W : p.Party → Vec 6 Fq)
/-- The signature of the true values. The first part of the noise is read from the memory of the signers. -/
def trueSig (s : F.Home ∅ C') (V : Vault p) : Sig :=
  let w := (V.tries (2, 0)).arc; let ct := commitment H key.pub.pk msg w; let ch := sampleInBall (H ct)
  signature key.pub ct ch w (∑ j ∈ p.signers c, s.noise (2, 0) j + modq (scale ch key.2.1))
/-- No term is void, and the tests of `SignsWhen` pass. The second part of the noise is read from the entries `W`, and each holder of a dither adds 2
to the bound on the error. -/
def Tests (s : F.Home ∅ C') (V : Vault p) : Prop :=
  let σ := trueSig c H key msg s V; let ch := sampleInBall (H σ.ct)
  let y' := centred (∑ j ∈ p.signers c, W j - key.1.2.app (∑ j ∈ p.signers c, s.noise (2, 0) j))
  (∀ j ∈ p.signers c, ∀ l ∈ p.signers c, (s.results j 2).map (·.shown (.void a₀ l)) = some 0) ∧ Admitted ch ∧
  (∀ i, p.Inside i (V.low key (2, 0) ch i)) ∧ (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := ch, kit := (0, 0) }) ∧
  size (centred σ.z) < 524288 - 196 ∧ 2 * size (scale ch (low key.pub.2) - y') + p.cellError + 2 * F.core.holders < 2 * 261888 ∧ weight σ.h ≤ 55
/-- The message is signed, and the signers hold points of true values. If the tests pass on these values, the output is their signature, and the stock
verifier accepts it. -/
def SignsTrue (out : Option Sig) (s : F.Home ∅ C') : Prop := msg ∈ s.desk.book.signed ∧ ∃ V, Shares c key s V ∧
  (Tests c H key msg a₀ W s V → out = some (trueSig c H key msg s V) ∧ Valid H key.pub.pk msg (trueSig c H key msg s V))
end Tests
/-- The premises of a run. -/
def Fit (k : ℕ) (ε : ℝ) (N : Counts) (key : Key) (a₀ : F.Index) : Prop := Joined X k ∧ F.tagged = false ∧ F.rings.Ok ε ∧ a₀.val = 0 ∧
  1 ≤ N.tries ∧ 1 ≤ N.tests ∧ 5 ≤ p.r ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1

/-! ## On the functionality -/
/-- `coordinator` up to the joins of the batch of attempts. -/
def opening (g : Fin 3 → F.Dg) : F.RunPlayer ∅ C' (Option (Public × F.Order × F.Dg)) := do
  let some k ← ask (.inr (.key default 0)) | pure none
  ask (.inr (.engine (.fix fun _ _ _ => (default, 0))))
  let _ ← batch X c .kits 0 (g 0) (g 1); let _ ← batch X c .nonces 1 (g 1) (g 1)
  let M := (F.preparers c).toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD (g 2))) <$> ask (.inr (.draw j))) fun _ => g 2
  let o := order c .attempts (g 1) salt
  let rid ← M.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl o)))) (g 2)
  pure (some (k, o, rid))
/-- The rest. -/
def ending (a₀ : F.Index) (g : F.Dg) (msg : Bytes) : Option (Public × F.Order × F.Dg) → F.RunPlayer ∅ C' (Option Sig)
  | none => pure none
  | some (k, o, rid) => do let e ← closing X c o rid 2 g; after c k msg fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ)
/-- **On the functionality,** under functions that give the three requests different names. -/
def SignsWhenOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (a₀ : F.Index) (g : Fin 3 ↪ F.Dg)
  (msg : Bytes), coordinator X c a₀ g msg = opening X c g >>= ending X c a₀ (g 2) msg ∧
  ∀ k ε N H T hash key t, Fit X k ε N key a₀ → Apart c hash →
    ∀ m ∈ (lawWith (step X N H T hash key) (opening X c g) ({}, start t)).support, ∃ y, m.1 = some y ∧
      ∀ r ∈ (lawWith (step X N H T hash key) (ending X c a₀ (g 2) msg m.1) m.2).support,
        SignsTrue c H key msg a₀ (fun j => ((m.2.2.records y.2.2).bind (·.priv j)).elim 0 (· a₀)) r.1 r.2.1
/-- **The tests can pass together,** on some path of a run on the functionality. The window holds `16 Γ J` for the reply to zero cells, and the bound on the
error leaves room. -/
def TestsMet : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (a₀ : F.Index) (g : Fin 3 ↪ F.Dg)
  (msg : Bytes) k ε N H T key, Fit X k ε N key a₀ → size key.2.1 ≤ 4 → Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) →
  let x := 16 * ((Common.q - 1) / 2 ^ p.r * (flat p * 2 ^ (p.r - p.r₂)))
  x < Common.q → (∀ i, p.Inside i x) → 2 * (49 * 4096 + 196) + p.cellError + 2 * F.core.holders < 2 * 261888 →
  ∃ hash t, Apart c hash ∧ ∃ m ∈ (lawWith (step X N H T hash key) (opening X c g) ({}, start t)).support, ∃ y, m.1 = some y ∧
    ∃ r ∈ (lawWith (step X N H T hash key) (ending X c a₀ (g 2) msg m.1) m.2).support, ∃ V, Shares c key r.2.1 V ∧
      Tests c H key msg a₀ (fun j => ((m.2.2.records y.2.2).bind (·.priv j)).elim 0 (· a₀)) r.2.1 V

/-! ## On the messages of the engine -/
variable (write : ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party)
  (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)
/-- `mailCoordinator` up to the joins of the batch of attempts, with the last digests of the pool and of the nonces. -/
def mailOpening (g : F.Dg) : F.MailPlayer ∅ C' (Option (Public × F.Dg × F.Dg × F.Dg × (p.Party → p.Party → F.Mac))) := do
  let some k ← mail (.inr (.key default 0)) | pure none
  mail (.inr (.engine (.fix fun _ => blankTable F C')))
  let r₀ ← mailBatch X c write lead back .kits 0 g
  let r₁ ← mailBatch X c write lead back .nonces 1 g
  let M := (F.preparers c).toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD r₁.1)) <$> mail (.inr (.draw j))) fun _ => r₁.1
  let b ← M.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    mail (.inr (.start j (.inl (order c .attempts r₁.1 salt))))) (r₁.1, 0)
  pure (some (k, r₀.1, r₁.1, b))
/-- The rest. -/
def mailEnding (a₀ : F.Index) (msg : Bytes) : Option (Public × F.Dg × F.Dg × F.Dg × (p.Party → p.Party → F.Mac)) → F.MailPlayer ∅ C' (Option Sig)
  | none => pure none
  | some (k, _, g, b) => do
    let u := plan X c .attempts g 0 (blankTable F C') 0 write lead (back .attempts)
    let e ← (Post.post u.prog u.gather write 3 () b.1 b.2).via toMail
    (p.signers c).toList.forM fun j => do let _ ← mail (.inr (.collect j 3))
    (afterAt c 2 k msg fun i => (Order.sumOfCells a₀ e.2 i / 2 ^ (p.r - 4) : ℕ)).via (lateOn _ _)
/-- The entry of a party that waits for the reply to Join. -/
def entryOf (a₀ : F.Index) : (F.setting ∅ C').Run → Vec 6 Fq | .joining L => L.priv a₀ | _ => 0
/-- **On the messages of the engine,** under functions whose coins meet no node as the layouts read them, if the pool and the nonces end with different digests. The layouts do
not read the salts, and strings and packed values read as they were written (strings under each program and at the places of all rounds). The premise on coins
covers the three programs and all named digests. It is met
if all layouts read coins alike (`Witness/Engine/When/Misses`), and it can fail for all functions if layouts read coins by the named digest. -/
def SignsWhenOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) write lead back (a₀ : F.Index)
  (g : F.Dg) (msg : Bytes), mailCoordinator X c write lead back a₀ g msg = mailOpening X c write lead back g >>= mailEnding X c write lead back a₀ msg ∧
  ∀ k ε N H T hash key hid, Fit X k ε N key a₀ → (∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) →
    (∀ P r y, X.read P r (write r y) = some y) → ReadsBack X c write lead back → (∀ k g d, Misses X c hash k g d) →
    ∀ m ∈ (lawWith (onMail X hash N H T key) (mailOpening X c write lead back g) ({}, Real.first hid)).support, ∃ y, m.1 = some y ∧ (y.2.1 ≠ y.2.2.1 →
      ∀ r ∈ (lawWith (onMail X hash N H T key) (mailEnding X c write lead back a₀ msg m.1) m.2).support,
        SignsTrue c H key msg a₀ (fun j => entryOf a₀ (m.2.2.runs j 3)) r.1 r.2.1)

/-! ## The memory at the message, in both runs -/
/-- The number of the batch of a program. -/
def turnOf : Program → ℕ | .kits => 0 | .nonces => 1 | .attempts => 2
/-- The book after the three batches. -/
structure Booked (key : Key) (s : F.Home ∅ C') : Prop where
  keyed : s.desk.book.key = some key.pub ∧ s.named = default
  requests : ∃ n n', s.desk.book.requests = [reqOf F c .kits n, reqOf F c .nonces n', reqOf F c .attempts 1]
  still : Still s ∧ (2, 0) ∈ s.desk.book.rounded
  held : ∀ j ∈ p.signers c, s.desk.book.held j (.kit (0, 0)) = some .free ∧ s.desk.book.held j (.nonce (1, 0)) = some (.bound (2, 0)) ∧
    (∀ b, s.desk.book.held j (.block ((2, 0), b)) = some (.bound (2, 0))) ∧ s.desk.book.phase j (2, 0) = some (.ready, { msg := [] })
/-- The terms `d` give the reply and the notes, and they add up to the entries `W`, the dithers and the wire. -/
def Termed (o : F.Order) (P : (F.setting ∅ C').Program) (h : (F.setting ∅ C').Hand) (a₀ : F.Index) (W : p.Party → F.Index → Vec 6 Fq) (e : F.Values) : Prop :=
  ∃ d : p.Party → Vec 6 Fq, e (.terms a₀) = rule F C' (.terms a₀) (fun j => if j ∈ p.signers c then Order.cells (p := p) (d j) else 0) ∧
    ∑ j ∈ p.signers c, d j = ∑ j ∈ p.signers c, o.ownTerm a₀ j (P.own j h (W j)) + P.summed h 0 (.terms a₀) ∧
    ∀ j ∈ p.signers c, e (.void a₀ j) = if Order.Void (d j) then 1 else 0
/-- The three batches have passed on true runs. -/
def Closed (key : Key) (a₀ : F.Index) (W : p.Party → F.Index → Vec 6 Fq) (out : F.Values) (s : F.Home ∅ C') : Prop :=
  Booked c key s ∧ ∃ (g : Program → F.Dg) (salt : Program → p.Party → F.Dg) (a : Program → F.Sources × F.Values) (w : Program → p.Party → F.Index → Vec 6 Fq)
    (e : Program → F.Values) (z : Program → (F.setting ∅ C').Outs),
    let o (k : Program) := order c k (g k) (salt k); let P (k : Program) := (o k).program' (X.layout (o k)); let h (k : Program) := handOf (C' := C') key (a k)
    (∀ k, (P k).TrueRun (h k) (w k) (e k)) ∧ out (.terms a₀) = e .attempts (.terms a₀) ∧ Termed c (o .attempts) (P .attempts) (h .attempts) a₀ W (e .attempts) ∧
    ∀ j ∈ p.signers c, ∀ k, ∃ r, s.results j (turnOf k) = some r ∧ (k = .attempts → r.shown (.terms a₀) = e k (.terms a₀) ∧
      ∀ l ∈ p.signers c, r.shown (.void a₀ l) = e k (.void a₀ l)) ∧ ∀ κ n sl, (∀ v, (P k).out κ n = some v → v.wire.slot = sl) →
      ((r.held κ n).map (·.point)).getD 0 =
        (F.kind κ).pts.fill ((F.kind κ).slot sl) C'.1 ((((P k).out κ n).map fun v => (P k).wire v.wire none (h k) (e k)).getD 0) (z k κ n) j

end MoulinCores.Run.Honest
