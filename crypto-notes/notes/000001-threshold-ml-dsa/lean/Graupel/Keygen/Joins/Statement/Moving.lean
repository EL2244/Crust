import Graupel.Keygen.Joins.Statement.OneKey
import Graupel.Keygen.Joins.Statement.Sides
/-! # Graupel with no dealer, across resharing, with one ML-KEM key for each honest place

These claims follow Theorem 3 (a) of proofs/graupel-keygen.md and forms (i) and (ii) of Theorem 2 in proofs/graupel-strong.md, for one line
of committees, in a coarser form. Unlike Resharing, each honest party of committee 0 has one ML-KEM key, which serves key generation and
the move from this committee. So the adversary may replay a capsule of key generation in a move, and it may hand a capsule of a move to key
generation. The steps of a move, with their tags, are those of Graupel.Statement.Resharing.Steps.

The later game is that of Resharing. It does not hold the decapsulation keys of committee 0. Before such a machine forms the pair keys of a
run, the game asks for up to 256 halves under its key and sets the pair keys. Same says that this is the step of a machine with that key.

*Limits.* The adversary is classical, corruption is static, the line is fixed, and the caps, premises and limits of Staged, Resharing and
OneKey hold. The set-up makes the ML-KEM keys of corrupt machines for resharing, so a corrupt place that lists the key of an honest place is
not covered. G is fixed before the keys are drawn, so the hash of the committee enters it only by the number that the task cites, as in Links.Statement.Made,
and the capsules of key generation have
fresh coins. G and the PRF of resharing are read as one function on two kinds of labels. Beside one corrupt member fewer than the
threshold, one refused command to reshare toward a committee that is not sound ends the protection of the key.

*Price.* The step back of OneKey and the four terms of Sides stand under the power and are paid for each session. Take IND-CCA at
2 ^ (-128), 2 ^ 38 slots and 256 honest places. The terms on ML-KEM then give 2 ^ (-86.3) at Q = 1 and 2 ^ (-76.4) at Q = 2 ^ 10, where proofs/graupel-keygen.md has
2 ^ (-90). Failures at 2 ^ (-174.8) add 2 ^ (-133.6) for each session before the power, and they pass 2 ^ (-131) at 16 committees of 128. All messages count as calls for γ, so the term on the spread of capsules is
2 ^ 105 γ at 2 ^ 64 messages, where Resharing has 2 ^ 81 γ: it passes 2 ^ (-131) from γ = 2 ^ (-236) on, and 1 from 2 ^ (-105) (computed). OneKeyCounts gives the calls, but for
the last step by points. -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links.Joins.OneKey (Exchanged Sender holding)
open Tamper.Release (Opens)
open IdealKeygen (Blind Correct fill exchange)
open AfterKeygen (Rings)
open Strong
/-- ML-KEM as the games of key generation read it. -/
@[reducible] def capsule (kem : Kem) : Capsule Key := ⟨kem.EK, kem.DK, kem.CT, kem.keygen, fun e => (unif Key).map (kem.encaps e), kem.decaps⟩
/-- The input of a half of a pair key. -/
abbrev Pairing (CT : Type) := Number × Number × Digest × CT × CT
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}

/-! ## The pair keys of a run -/
/-- Round 2 at a machine with the state z: for each peer its capsule and the input under the secret of this capsule, with the machine's half. -/
def wanted (F : Prims E L kem.CT) (z : (scheme F).State) (r : ℕ) : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT → Number → Option (kem.CT × Pairing kem.CT × Key)
  | .inr (.inr (.greetings u caps)), k => match z.1.runs r with
    | .greeted o tid nonce => if On (fun k => o.q.Old k ∨ o.q.New k) u ∧ u o.me = some nonce ∧ On (o.q.Keyed o.me) caps then
        (caps k).bind fun got => (z.2.1.sent r k).map fun (c, mine) =>
          let lo := if o.me < k then c else got; let hi := if o.me < k then got else c
          (got, (k, o.me, tid, lo, hi), F.prf mine (.pair o.me k tid lo hi))
      else none
    | _ => none
  | _, _ => none
/-- The store after these links, for the halves h of the peers. -/
def linked (g : Ring kem) (r : ℕ) (w : Number → Option (kem.CT × Pairing kem.CT × Key)) (h : Number → Key) : Ring kem :=
  { g with sent := update g.sent r fun k => if (w k).isSome then none else g.sent r k
           made := update g.made r fun k => (w k).elim (g.made r k) fun y => xor y.2.2 (h k) }
/-- The PRF of resharing on such an input. -/
def half (F : Prims E L kem.CT) (k : Key) (p : Pairing kem.CT) : Key := F.prf k (.pair p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
/-- **With the halves under its own key, a machine takes the same step**, whatever key d its store then holds. -/
def Same : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (z : (scheme F).State) m r x d, let w := wanted F z r x
  (scheme F).step m r x () (z.1, { linked z.2.1 r w (fun k => (w k).elim 0 fun y => half F (kem.decaps z.2.1.dk y.1) y.2.1) with dk := d }, z.2.2) =
    (fun y => (y.1, y.2.1, { y.2.2.1 with dk := d }, y.2.2.2)) <$> (scheme F).step m r x () z

/-! ## The game -/
variable (C : Finset (Seat L)) {R : ℕ} (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) {σ : Slots} [AddCommGroup Key]
  (party : Fin σ.U → Fin (L.n 0)) (G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key)
/-- The machine of a host, and the scheme that carries the table of G. -/
def seat (u : Fin σ.U) : Seat L := (0, .ofNat 128 (party u))
def table (k : Key) (c : kem.CT) (y : Fin σ.U × Sender J (capsule kem)) : Key := Links.OnKem.half party G k (.inr (.inl (y.2, y.1, c)))
abbrev shown : Kem := kem.showing (table C J party G)
variable (F : Prims E L kem.CT) (c : Count) (win : Win E L (shown C J party G) α) (out : α → α)
/-- Signing and resharing, where the hosts have the keys of key generation. The oracle for weights is a further oracle. -/
def opener : Links.Joins.OneKey.Opener (capsule kem) σ (Pairing kem.CT) J.late.Hist α :=
  let M := moving (kem := shown C J party G) F C J.late c win out
  let RO := Two (Two Oracle.Ans (Exchanged (capsule kem) σ (Pairing kem.CT))) fun _ : Digest × ByParty Digest => Fin 40 → Vec 180 (Fin 256)
  let route : (z : Oracles) → Prog _ RO z.Ans := fun | .inl z => call (Sum.inl (Sum.inl z)) | .inr z => call (Sum.inr z)
  let ready (s : List (Stored J.late.Hist) ⊕ M.S) : Prog _ RO M.S := s.elim (fun l => do
    let k ← sample (keys L (shown C J party G)); let ek ← call (R := RO) (Sum.inl (Sum.inr .keys))
    pure (l.foldr M.store (Board.first (kem := shown C J party G) F C (fun s => if h : ∃ u, s = seat party u then (ek h.choose, 0) else k.1 s, k.2)))) pure
  Later.under (τ := Digest × ByParty Digest → Option _) {
    S := List (Stored J.late.Hist) ⊕ M.S
    Q := M.Q
    R := Two (fun _ => Option ((Output ⊕ Reply kem.CT) × List (Note (types L (shown C J party G).EK))))
      (Two (fun _ => Fin 40 → Vec 180 (Fin 256)) fun _ => (Seat L → kem.EK) × (Seat L → Option (Ring (shown C J party G))))
    isOracle := M.isOracle
    init := .inl []
    answer := fun
      | .inl (m, r, x), s => do
        let b : Board (kem := shown C J party G) F ← ready s; let z := b.g.state m
        let b ← if h : (∃ u, m = seat party u) ∧ Runs b.stored m ∧ Allowed (kem := shown C J party G) F b.g.log m r x then
            let w := wanted (kem := shown C J party G) F z r x
            (fun v => { b with g.state := update b.g.state m (z.1, linked z.2.1 r w v, z.2.2) }) <$> each 256 fun k =>
              (w k).elim (pure 0) fun y => call (R := RO) (Sum.inl (Sum.inr (.half h.1.choose y.1 y.2.1)))
          else pure b
        Prod.map id .inr <$> (M.answer (.inl (m, r, x)) b).via route
      | .inr (.inl z), s => (·, s) <$> call (R := RO) (Sum.inr z)
      | .inr (.inr _), s => (fun b => ((fun m => (b.rings.1 m).1, (issued C b.rings).2), .inr b)) <$> ready s
    store y := Sum.map (y :: ·) (M.store y)
    last a s := ready s >>= fun b => (M.last a b).via route } (fun z t => Suite.lookup t z) fun _ => none
/-- The game after the step back. -/
abbrev held := holding (opener C J party G F c win out) party G fun k y => half F k y.1

/-! ## The reduction -/
variable {C J party G F c win out} (B : Ideal.Adversary (held C J party G F c win out))
/-- The adversary in the game of Sides. It makes the capsules of key generation itself, and it keeps a table for G on them. -/
def asking : Sides.Asking (rehashed (kem := shown C J party G) F) α := fun y => do
  let F' := rehashed (kem := shown C J party G) F
  let t := y.1.1; let s := spread t.ρ t.seed; let ek (u : Fin σ.U) : kem.EK := (y.1.2 (seat party u)).1
  let cap ← sample (each σ.n fun a => (capsule kem).encaps (ek (σ.host a))); let ct (a) := (cap a).1
  let tell (x : AfterKeygen.Call F') : Prog _ (Two (AfterKeygen.Reply F') fun _ : Sides.Side L kem (Fin σ.U × Sender J (capsule kem)) => Key)
    (AfterKeygen.Reply F' x) := call (Sum.inl x)
  (fun r => out r.1) <$> (B (IdealKeygen.seeded s t)).serve
    (σ := (Turns.Keys.Stage × Finset Party) × (Fin σ.n × Sender J (capsule kem) × Fin σ.U × kem.CT → Option Key)) (fun
    | .oracle z, v => (·, v) <$> (turn s t.seed z).via fun z => tell (.inl (.inl (.oracle (.inl z))))
    | .later (.inl (.inl (m, r, x))), v => (·, v) <$> if Runs v.1.2 m then tell (.inl (.inl (.step m r x))) else pure none
    | .later (.inl (.inr (.inl z))), v => (·, v) <$> tell (.inl (.inl (.oracle (.inr z))))
    | .later (.inl (.inr (.inr _))), v => pure ((fun m => (y.1.2 m).1, fun m => (y.2 m).map fun z => bare z.2.1), v)
    | .later (.inr .keys), v => pure (ek, v)
    | .later (.inr (.send a)), v => pure (ct a, v)
    | .later (.inr (.half j x z)), v => (slotOf (κ := capsule kem) ct j x none).elim ((·, v) <$> call (Sum.inr (seat party j, x, j, z)))
        fun a => (fun r => (r.1, v.1, r.2)) <$> Suite.lookup v.2 (a, z, j, x)
    | .choose h, v => (fun r => (r, if r.isSome then ((.changing, v.1.2), v.2) else v)) <$> tell (.inr h)
    | .name d, ((.changing, l), w) =>
        (fun _ => ((), (.signing, l), w)) <$> tell (.inl (.inr { d.change with handle := J.late.digest d.origin }))
    | .store i, ((.signing, l), w) => pure ((), (.signing, if i ∈ Whole.honest (L.n 0) (bad C 0) then insert i l else l), w)
    | .name _, v | .store _, v => pure ((), v)) ((.choosing, ∅), fun _ => none)
/-- The chance that a solver finds a collision of the two hashes, as in Resharing. -/
def clash : ℝ := let Λ := J.late; Common.collision (.random Oracle.dist)
  (fun y => pure (Sum.elim Λ.hash (fun x : Digest × ByParty Values => F.hash (.inr (.handle x.1 x.2))) y)) <|
  (fun r => match r.2.1, r.2.2 with
    | .storing _ d _, .inr ((.inr b, _), _) => (.inl (Channels.lastInput Λ.hash d.origin.1 d.origin.2),
        .inr ((b.made.find? fun x => F.hash (.inr (.handle x.1 x.2)) = Λ.digest d.origin).getD (0, fun _ => none)))
    | _, _ => (.inr (0, fun _ => none), .inr (0, fun _ => none))) <$> Ideal.play (L.t 0) (L.n 0) (bad C 0) _ call seeds B

/-! ## Claims -/
/-- The evaluator does not read the seed, the count fits, and the hosts are the honest parties of committee 0. -/
abbrev Always (p : ∀ (_ : Count) (E : Evaluator) (L : Line) (kem : Kem) (C : Finset (Seat L)) R
    (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) (σ : Slots) [AddCommGroup Key] (_ : Fin σ.U → Fin (L.n 0))
    (_ : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key) (_ : Prims E L kem.CT), Prop) : Prop :=
  ∀ c E L kem C R J σ [AddCommGroup Key] party G F, Blind E → c.Fits (L.t 0) (L.n 0) (bad C 0) → Injective party →
    (∀ i, (∃ u, (0, i) = seat party u) ↔ i ∈ Whole.honest (L.n 0) (bad C 0)) → p c E L kem C R J σ party G F
/-- **The step to the game of Sides**, for both goals. -/
def Staged : Prop := Always fun c E L _ C _ J _ _ party G F => Fits C →
  let Step {α : Type} (win : Win E L (shown C J party G) α) (out : α → α) := ∀ B : Ideal.Adversary (held C J party G F c win out),
    let F' := rehashed (kem := shown C J party G) F; let A := Sides.answered (asking B)
    Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B ≤ clash B + (Generated.course F' C c.ideal.test).success win A ∧
      ∀ qH M, Ideal.Counted B qH M → ∀ y, Law.Calls (AfterKeygen.isOracle _) (A y) qH ∧ Law.Calls (!AfterKeygen.isOracle _ ·) (A y) M ∧
        Law.Calls Sum.isRight (asking B y) M
  Step plainGoal id ∧ ∀ n, Step pointGoal (Keygen.Joins.first n)
/-- **Unforgeability across resharing under one ML-KEM key, plain and by points.** The terms on the hash and the PRF are on F itself. -/
def Unforgeable : Prop := Always fun c E _ _ C _ J _ _ party G F => ∀ x ∈ generatorTerms, ∀ y ∈ Turns.Keys.classicalTerms, ∀ k : ℕ → _,
  (∀ M, k M ∈ Sides.kemTerms C M) → ∀ (ε : ℝ) loads, 0 ≤ ε → Correct E ε → Fits C → let F' := rehashed (kem := shown C J party G) F
  let u M B p := Sides.outer (γ := table C J party G) F (Sides.sides F C (k M) B) (Option.map (Prod.map respread respread) <$> p)
  Links.Joins.OneKey.Within loads (opener C J party G F c plainGoal id) party G _ (fun B qH M => clash B + Sides.plain F' C x y ε (u M) (asking B) qH M) ∧
  ∀ n, Links.Joins.OneKey.Within loads (opener C J party G F c pointGoal (Keygen.Joins.first n)) party G _ fun B qH M =>
    clash B + Sides.points F' C x y ε (u M) n (asking B) qH M
end Graupel.Reshare.Joins.Moving
