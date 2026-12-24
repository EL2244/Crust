import MoulinCores.Statement.Engine.Translator
import MoulinCores.Witness.Wire.Coordinator
import MoulinCores.Proof.Honest.Run
import SeedEngine.Statement.Promise

/-! # An honest coordinator on the functionality of the engine

The coordinator drives a batch round by round. It asks for the open places, lets all preparers enter on the true public values, and names
lists and sums as they came. After three batches it runs the steps after the message as `Witness/Wire/Coordinator` does. No party is corrupt. -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Circuits

/-- All results meet `Φ`, or, if `all` is false, some result does. -/
def Meet (all : Bool) {α : Type} (l : PMF α) (Φ : α → Prop) : Prop := if all then ∀ a ∈ l.support, Φ a else ∃ a ∈ l.support, Φ a

/-! ## One batch, for any program -/
section Batch
variable {G : Setting} [G.Chosen]
/-- The reply at a sum place, from the messages. -/
abbrev Rule (G : Setting) := (p : G.Place) → (G.H → (G.kind (G.sort p)).V) → (G.kind (G.sort p)).V
variable (P : G.Program) (rule : Rule G) (rid : G.Dg) (n : ℕ)
/-- All preparers enter on the values `e`. -/
def enterAll (e : G.Replies) : G.Acts (G.H → G.Replies) :=
  P.preparers.toList.foldlM (fun m j => update m j <$> call (R := Adv.Ans G) (Adv.enter j n e 0)) 0
/-- Round `r`, after the values `e` of the earlier rounds. -/
def roundOf (e : G.Replies) (r : ℕ) : G.Acts G.Replies := do
  let a : G.Replies ← call (R := Adv.Ans G) (Adv.show rid {p | P.round p = r})
  let m ← enterAll P n e
  let e' : G.Replies := fun p => if P.round p = r then
    (match P.role p with | .opened .. => a p | .sum .. => rule p (m · p) | _ => ∑ j, m j p) else e p
  call (R := Adv.Ans G) (Adv.name rid e'); pure e'
/-- The batch from Join on. All pass with the digest `g`, and the points of `C⁺` are named as zero. -/
def drive (g : G.Dg) : G.Acts G.Replies := do
  P.preparers.toList.forM fun j => call (R := Adv.Ans G) (Adv.go j n)
  let e ← (List.range P.depth).foldlM (fun e r => roundOf P rule rid n e (r + 1)) 0
  let _ ← enterAll P n e
  P.preparers.toList.forM fun j => call (R := Adv.Ans G) (Adv.judge j n (some (g, e, fun _ => none, 0)))
  pure e
/-- A call of the adversary's side, with the entry `y` given before each act. -/
def handOn (y : G.Read → G.Entry) (z : G.Adv) : Prog G.Both (Both.Ans G) (Adv.Ans G z) := do
  if let .enter j n .. := z then call (R := Both.Ans G) (Sum.inl (User.give j n y))
  call (R := Both.Ans G) (Sum.inr z)
/-- The functionality under a fixed function in place of its hash. -/
def host (X : G.Profile) (M : G.Program → G.Matching) (h : (z : G.Hash) → Hash.Ans G z) : (c : G.Both) → G.Func → PMF (Both.Ans G c × G.Func)
  | .inl c, s => fixed h (user X c s)
  | .inr c, s => fixed h (adversary M c s)

/-- All preparers have joined the name with the private values `w`, and nothing else has happened on it. -/
structure Begun (s : G.Func) (B : G.Record) (w : G.H → G.Priv) (g : G.Dg) : Prop where
  record : s.records rid = some B ∧ B.req.prog = P
  fresh : B.named = 0 ∧ B.stage = 0 ∧ B.given = (fun _ _ => none) ∧ B.terms = (fun _ _ => none) ∧ B.own = (fun _ => none) ∧
    ¬ B.spoiled ∧ B.first = none
  joined : ∀ j ∈ P.preparers, B.priv j = some (w j) ∧ s.stand j n = .joined rid
  digest : s.made g = none
/-- The replies `e` at sum places follow the rule on terms that add up. If `zero` holds, all terms are zero. -/
def Summed (h : G.Hand) (w : G.H → G.Priv) (y : G.Read → G.Entry) (zero : Prop) (e : G.Replies) : Prop :=
  ∀ p S term ws cut b, P.role p = .sum S term ws cut b → ∃ d : G.H → (G.kind (G.sort p)).V,
    e p = rule p (fun j => if j ∈ S then cut (d j) else 0) ∧ (zero → d = 0) ∧
    ∑ j ∈ S, d j = ∑ j ∈ S, P.privately j (P.own j h (w j)) e (y (P.early j (Program.held j h.t))) p + P.summed h e p
/-- The result of a target on the run `e`, with the points of `C⁺` at zero. -/
def resultOf (h : G.Hand) (e : G.Replies) (g : G.Dg) (j : G.H) : G.Result :=
  ⟨g, P.showing j e fun _ => none, fun s o => (P.out s o).map fun u => let v := P.wire u.wire none h e
    ⟨u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩, (G.kind s).pts.fill ((G.kind s).slot u.wire.slot) G.plus.1 v 0 j,
      if j ∈ u.knows then some v else none⟩⟩
/-- All preparers have passed on a true run, and nothing else has changed but entries and what `go` notes. -/
structure Ended (s s' : G.Func) (h : G.Hand) (w : G.H → G.Priv) (y : G.Read → G.Entry) (g : G.Dg) (zero : Prop) (out : G.Replies) : Prop where
  passed : ∃ e, P.pub out = P.pub e ∧ P.TrueRun h w e ∧ Summed P rule h w y zero e ∧ ∀ j ∈ P.preparers, s'.stand j n = .passed (resultOf P rid h e g j)
  same : s'.hid = s.hid ∧ s'.known = s.known ∧ s'.store = s.store ∧ s'.count = s.count ∧ s'.salt = s.salt ∧ s'.stood = s.stood
  others : (∀ r, r ≠ rid → s'.records r = s.records r) ∧ (∀ j m, m ≠ n → s'.stand j m = s.stand j m) ∧ ∀ g', g' ≠ g → s'.made g' = s.made g'
end Batch

/-- **An honest batch passes on the functionality.** The program has its shape and no round after the weights, all targets prepare, honest code meets its
claims, and ties and tests hold on true replies. On some path all terms are zero, if they may be. -/
def Drives : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (hash : (z : G.Hash) → Hash.Ans G z) (P : G.Program)
  (rule : Rule G) (rid g : G.Dg) (n : ℕ) (y : G.Read → G.Entry) (s : G.Func) (B : G.Record) (w : G.H → G.Priv) (all : Bool),
  G.corrupt = ∅ → P.Shape X → P.Meets → P.targets = P.preparers → P.tail = 0 → Begun P rid n s B w g →
  let h := B.hand (s.streams B.req.prog rid)
  P.Values h → (∀ j ∈ P.preparers, P.allowed j (w j)) →
  (∀ e, (∀ j ∈ P.preparers, P.Stands h w e j) → P.Linked → P.gap h e = 0) →
  (∀ e, (∀ p, P.Checked p → e p = P.truth h w e p) → (∀ p, P.IsSum (.prog p) → ∃ m, e p = rule p m) →
    ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) e))) →
  (all = false → ∀ p S term ws cut b, P.role p = .sum S term ws cut b → ∀ (e : G.H → G.Replies) e',
    ∑ j ∈ S, P.privately j (P.own j h (w j)) (e j) (y (P.early j (Program.held j h.t))) p + P.summed h e' p = 0) →
  Meet all (lawWith (host X M hash) ((drive P rule rid n g).via (handOn y)) s) fun r => Ended P rule rid n s r.2 h w y g (all = false) r.1

/-! ## The coordinator -/
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew)
def ask (x : Bytes ⊕ F.Turn (F.setting ∅ C').Adv) : F.RunPlayer ∅ C' (Two (fun _ => Out) (Frame.Turn.Reply (F.Dg × ℕ) (Adv.Ans _)) x) :=
  call (R := Two (fun _ => Out) (Frame.Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting ∅ C')))) x
variable (F C') in
/-- The reply of the terms: the sum of the cells plus `2^(r - 5) + T/2`, rounded to the nearest multiple of `2^(r - r₂)`, in its top `r₂` bits. -/
def rule : Rule (F.setting ∅ C')
  | .terms _, m => fun i => ((2 * ∑ j, (m j i).val + 2 ^ (p.r - 4) + p.T + 2 ^ (p.r - p.r₂)) / (2 * 2 ^ (p.r - p.r₂)) % 2 ^ p.r₂ : ℕ)
  | _, _ => 0
/-- The request for one item of a program. An attempt names the first nonce of the batch with the digest `g`, and new blocks. A batch of
nonces names the pool with this digest. -/
def order (k : Program) (g : F.Dg) (salt : p.Party → F.Dg) : F.Order := 
  { program := k, crew := c, size := 1, turn := 0, nonce a := (g, a), carried _ _ := none, salt, pool := some g }
/-- Batch number `n`, which ends with the digest `g`. -/
def batch (k : Program) (n : ℕ) (g g₁ : F.Dg) : F.RunPlayer ∅ C' F.Values := do
  let M := (F.preparers c).toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> ask (.inr (.draw j))) fun _ => g
  let o := order c k g₁ salt
  let rid ← M.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl o)))) g
  let e ← (drive (o.program' (X.layout o)) (rule F C') rid (n + 1) g).via fun z => ask (.inr (.engine z))
  (p.signers c).toList.forM fun j => do let _ ← ask (.inr (.collect j (n + 1)))
  pure e
/-- The known streams are zero. A pool, a batch of nonces and a batch of attempts follow. -/
def prepare (g : Fin 3 → F.Dg) : F.RunPlayer ∅ C' F.Values := do
  ask (.inr (.engine (.fix fun _ _ _ => (default, 0))))
  let _ ← batch X c .kits 0 (g 0) (g 1); let _ ← batch X c .nonces 1 (g 1) (g 1); batch X c .attempts 2 (g 2) (g 1)
/-- A move of `Wire/Game` after the message. -/
def late : (x : Bytes ⊕ Move F.rings) → F.RunPlayer ∅ C' (Two (fun _ => Out) Move.Reply x)
  | .inl z => ask (.inl z)
  | .inr (.hash z) => ask (.inr (.hash z))
  | .inr (.call x _ marks) => ask (.inr (.late x marks))
/-- The steps after the message, beside the clerk, with the public part `lead` of the top. -/
def after (k : Public) (msg : Bytes) (lead : High) : F.RunPlayer ∅ C' (Option Sig) :=
  (Prod.fst <$> (MoulinCores.Honest.second (p.signers c) 2 k msg).serve (clerk c (fun _ => default) (Frame.unmarked _))
    { lead := update 0 (2, 0) lead }).via late
/-- The honest coordinator. `a₀` is the first index of a batch. -/
def coordinator (a₀ : F.Index) (g : Fin 3 → F.Dg) (msg : Bytes) : F.RunPlayer ∅ C' (Option Sig) := do
  let some k ← ask (.inr (.key default 0)) | pure none
  let e ← prepare X c g
  after c k msg fun i => (Frame.Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ)

/-! ## Runs under fixed functions -/
variable (N : Counts) (H : Bytes → Out) (T : (z : Wire.Table F.rings) → z.Val) (hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z)
/-- The code with `H` and `T` in place of the oracles beside the engine. -/
def plain {α : Type} (m : F.Code (F.setting ∅ C').Both (Both.Ans _) α) : Prog (F.setting ∅ C').Both (Both.Ans _) α :=
  m.via fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (T z)
/-- One move of the game on runs, with the memory of the signers and the state of the functionality. -/
def step (key : Key) : (x : Bytes ⊕ F.Turn (F.setting ∅ C').Adv) → F.Home ∅ C' × (F.setting ∅ C').Func →
    PMF (Two (fun _ => Out) (Frame.Turn.Reply (F.Dg × ℕ) (Adv.Ans _)) x × F.Home ∅ C' × (F.setting ∅ C').Func) :=
  under (host X.profile X.matching hash) fun x s => plain H T (match x with
    | .inl z => (·, s) <$> Frame.hashed z | .inr x => Frame.turn N (F.runPorts ∅ C') key x s)

variable (F) in
/-- The slots of the first attempt and the first kit, with zero at `C⁺`. -/
def places : F.rings.Holds :=
  { (default : F.rings.Holds) with top e := (F.groupSlot 0 (F.e.seat e.1).1, 0), cells _ := (F.kitSlot 0, 0) }
/-- The memory at the message. The points of all signers are those of the values in `V`, with zero at `C⁺`. -/
structure Ready (key : Key) (s : F.Home ∅ C') (V : Vault p) (lead : High) : Prop where
  key' : s.desk.book.key = some key.pub
  named : s.named = default
  requests : (∃ r, s.desk.book.requests[2]? = some r ∧ r.program = .attempts ∧ r.crew = c ∧ r.size = 1 ∧ r.nonce 0 = (1, 0) ∧
    ∀ b, r.carried 0 b = none) ∧ ∃ r, s.desk.book.requests[0]? = some r ∧ r.crew = c
  quiet : s.desk.book.tops = (fun _ _ => none) ∧ s.desk.book.opens = (fun _ _ _ => none) ∧ s.desk.book.releases = (fun _ _ => none) ∧
    s.desk.marks = (fun _ _ => none) ∧ s.desk.tested = ∅ ∧ (2, 0) ∈ s.desk.book.rounded
  held : ∀ j ∈ p.signers c, s.desk.book.held j (.kit (0, 0)) = some .free ∧ s.desk.book.held j (.nonce (1, 0)) = some (.bound (2, 0)) ∧
    (∀ b, s.desk.book.held j (.block ((2, 0), b)) = some (.bound (2, 0))) ∧ s.desk.book.phase j (2, 0) = some (.ready, { msg := [] })
  points : ∀ j ∈ p.signers c, s.lead j (2, 0) = lead ∧ s.points key j (2, 0) (1, 0) (0, 0) =
    (places F).zip (values key { lead := update 0 (2, 0) lead } V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
  noise : (V.tries (2, 0)).plan.nonce = (1, 0) ∧ modq (V.tries (2, 0)).noise.1 = ∑ j ∈ p.signers c, s.noise (2, 0) j

/-- **After the message.** From such a memory the message is signed, and if the tests pass on `V` the output is the signature of its values. -/
def SignsAfter : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (N : Counts) H T hash (key : Key)
  (msg : Bytes) (ε : ℝ) (s : F.Home ∅ C') (f : (F.setting ∅ C').Func) (V : Vault p) (lead : High), p.Ok → F.rings.Ok ε → 1 ≤ N.tries → 1 ≤ N.tests →
  size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 → Ready c key s V lead →
  ∀ r ∈ (lawWith (step X N H T hash key) (after c key.pub msg lead) (s, f)).support, msg ∈ r.2.1.desk.book.signed ∧
    (MoulinCores.Honest.Pass H key msg V → r.1 = some (MoulinCores.Honest.sigOf H key msg V))

/-! ## One point at which all tests pass -/
/-- The values of a batch with the hidden stream `a`, known streams zero, no carried wire and the key in the store. -/
def handOf (key : Key) (a : F.Sources × F.Values) : (F.setting ∅ C').Hand :=
  ⟨pick (G := F.setting ∅ C') a fun _ => (default, 0), fun _ _ => none, 0, fun
    | .short n, i => if n.val = 16 then F.short.alg (key.2.1 i.2) else 0 | .low, _ | .high, _ => 0⟩
/-- The reply of the terms if all cells are zero. -/
def flat (p : Profile) : ℕ := (2 ^ (p.r - 4) + p.T + 2 ^ (p.r - p.r₂)) / (2 * 2 ^ (p.r - p.r₂)) % 2 ^ p.r₂
/-- All terms sum to zero, and the values of true runs pass all tests. The point `v s o` stands for the value of the output `o` in the batch that makes it. -/
def IsPoint (key : Key) (msg : Bytes) (a₀ : F.Index) (a : Program → F.Sources × F.Values) (y : p.Party → Pair) (V : Vault p) : Prop :=
    let lead : High := fun _ => (flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ)
    MoulinCores.Honest.Pass H key msg V ∧ (V.tries (2, 0)).plan.nonce = (1, 0) ∧
    modq (V.tries (2, 0)).noise.1 = ∑ j ∈ p.signers c, modq (y j).1 ∧ (∀ k, (a k).2 = 0) ∧
    ∀ (g : Program → F.Dg) (salt : Program → p.Party → F.Dg) (w : p.Party → F.Index → Vec 6 Fq), (∀ j ∈ p.signers c, w j a₀ = image key.1.2 (y j)) →
      let P (k : Program) := (order c k (g k) (salt k)).program' (X.layout (order c k (g k) (salt k)))
      let h (k : Program) := handOf (C' := C') key (a k)
      (∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, (P .attempts).privately j ((P .attempts).own j (h .attempts) (w j)) (e j) () (.terms a₀) +
        (P .attempts).summed (h .attempts) e' (.terms a₀) = 0) ∧
      ∀ (e : Program → F.Values) (w' : Program → p.Party → F.Index → Vec 6 Fq), (∀ k, (P k).TrueRun (h k) (w' k) (e k)) →
        e .attempts (.terms a₀) = (fun _ => (flat p : Fq)) →
        let v (k : Program) (s : Frame.Sort') (o : F.Made s) : (F.kind s).P :=
          (((P k).out s o).map fun u => (P k).wire u.wire none (h k) (e k)).getD 0
        let o := values key ({ lead := update 0 (2, 0) lead } : Desk F.rings) V (2, 0) (0, 0)
        (∀ x, o.top x = F.embE (v .attempts .bit (.inr (.inl (a₀, x))))) ∧ (∀ i, o.point i = F.embQ (v .attempts .residue (true, a₀, i))) ∧
        (∀ i, o.product i = F.embP (v .nonces .wide (a₀, some i))) ∧ o.mask = F.embP (v .kits .wide (a₀, none)) ∧
        ∀ i, o.cells i = F.embE (v .kits .bit (.inr (.inr (a₀, i))))
/-- **A good point.** Some hidden streams and noises form such a point. -/
def GoodPoint : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (k : ℕ) (H : Bytes → Out) (key : Key)
  (msg : Bytes) (a₀ : F.Index), Joined X k → a₀.val = 0 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 → (∀ i, ∃ x, p.Inside i x) →
  Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) →
  ∃ a y V, IsPoint X c H key msg a₀ a y V

end MoulinCores.Run.Honest
