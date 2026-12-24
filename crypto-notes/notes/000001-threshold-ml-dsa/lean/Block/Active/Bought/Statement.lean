import Block.Active.Witness.Play
/-! # A block with one honest signer signs under the rules for blocks

The setting of `Block/Active/Witness/Play`: three parties hold the key at `T = 2`, and party 2 is corrupt. Here parties 0 and 2 sign, so all signers but
one are corrupt. The relay runs the code of party 2 in key generation, in the block on the engine, in the loading of the key and in the four rounds. It
draws the zero-shares and the dithers of party 2 and names these zero-shares when the block passes. One command to party 0 takes up the block. So the
order of moves and the cap on blocks leave room for the setting that the design is for. The chance is shown to be positive along one path, on which
the key, the matrix and the nonce are 0, the hash is constant and the zero-shares clear the nonce of party 2. It says nothing on how often. -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinTracked.Signer (row)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
variable [Params]

abbrev loaded (old : ℕ) : Job trio {2} 256 := ⟨.batch {0, 2} 0 old 238⟩
/-- The request to parties 0 and 2 for the first attempt of the block. -/
def request (key : Key) (msg : Bytes) : Request τ := ⟨⟨key, com⟩, {0, 2}, msg, .attempt 2 (0 : Fin 238)⟩
variable {T : Tools G₃}
/-- `Played.keygen`, which also gives the public part of the stored share of `s₁` modulo `q`. -/
def keygen (sid : ℕ) (me : Fetched) : Net T (Key × Vec 5 ℤ) := do
  let at' (L : List In) := Place.at ⟨sid, .keygen com, none, L⟩; let pad (L) (h) : Val := side (T := T) (·.1) .pad (at' L, h)
  let (_, _, v) ← Played.round 0 (.inl (.keygen com (.keygen sid))) (fun _ => .none) (me.keying.first true me.wide 0 + pad [] [])
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, _, s) ← Played.round 0 (.inr x₁) (fun _ => .none) (me.keying.seed + pad [x₁] [])
  let sd : LateSeed := ungroup (s .seed)
  let (e, h) ← vow 0 (.seed sd) (at' [.seed sd, x₁], []) (me.keying.seedCheck true sd (v .load))
  let g ← OptionT.lift (oracle (.weights (label sid) sd)); let A ← OptionT.lift (oracle (.expandA sd.rho))
  let (l, l', o) ← Played.round 0 (.inr .go) e (me.keying.opened true g A + pad [.go, .committed, .seed sd, x₁] h)
  let t := invFun slotsAt (o .opened).2.2; let Xi : Fin 21 → Fp := ungroup (o .opened).1; let x₃ := In.opened Xi (o .opened).2.1 t
  let (e, _) ← vow 0 x₃ (at' [x₃, .go, .committed, .seed sd, x₁], h)
    (me.keying.openedCheck true g A (Xi - shift g 0 (v .conv).2) (o .opened).2.1 t)
  let l ← need l; let l' ← need l'
  both 0 (.listed fun j => pick l.2.2 l'.2.2 (listing g me.dealt.2) j) e
  pure (keyOf sd t, dqOf 0 (v .conv).1)
/-- The zero-share of party 2 beside party 0 alone. -/
def beside {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (l : Label (Octets 64) Bits (Octets 64)) (v : T.suite.View) : M :=
  -read (known (l, 0, 2, v))
/-- A step of party 0 at the view `v`, and the sum of its padded message and the padded value `own` of party 2. -/
def summed (n : ℕ) (x : Command τ ⊕ In) (v : T.suite.View) (own : Val) : Net T Val := do
  let y ← go 0 n x .none; pure ((← need (padOf y.2)) + (own + beside (·.1) .pad v))
/-- A check at the view `v`, where party 2 commits to `own`. It gives the history after the check. -/
def checked (n : ℕ) (x : In) (v : T.suite.View) (own : F) : Net T T.suite.Hist := do
  let m ← go 0 n (.inr x) .none; let y ← need (vowOf m.2)
  let g ← OptionT.mk (resource (.inr (.G (rounds.ctx v.1.1) 2 default)))
  let c : T.suite.Com := (g.1, g.2 + shareBits (own + beside (·.2.1) .check v)); let L := pick y.1 c c
  let m ← go 0 n (.inr .committed) (.commitments v.1 L fun _ => (known (.commitment c, 2, 0, v)).2.2)
  let u ← need (openingOf m.2)
  let h := v.2 ++ [.inl (listOf v.1.2 L)]; let r := pick u.1 default default
  let _ ← go 0 n (.inr .go) (.openings v.1 r fun _ => (known (.opening default, 2, 0, v.1, h)).2.2)
  pure (h ++ [.inr (listOf v.1.2 r)])
/-- The load of the block with the coin `k`, one attempt and the last step of party 0. Party 2 holds `me` from the block and the stored shares `sh` and `sq`,
and it sends what `Machine.batch` and `Machine.online` send. -/
def sign (key : Key) (old : ℕ) (k : kit.Pub) (me : Fetched) (sh : Auth) (sq : Vec 5 Fq) (msg : Bytes) : Net T Unit := do
  let t := Task.batch old ⟨key, com⟩ {0, 2} k; let a : MoulinTracked.Signer.Slot := (0 : Fin 238)
  let A ← OptionT.lift (oracle (.expandA key.1))
  let d ← summed 2 (.inl (.other (.batch 2 old {0, 2} k))) (Place.at ⟨2, t, none, []⟩, [])
    (me.batch.first (t.weight Fp 2 • sh) fun a => packed A (me.lifted false a))
  let y := In.loaded (d .load) (d .dw)
  let h ← checked 2 y (Place.at ⟨2, t, none, [y]⟩, []) (me.batch.check (d .load))
  let x := me.attempt false A a; let at' (L : List In) : T.suite.View := (Place.at ⟨2, t, some (a, msg), L ++ [y]⟩, h)
  let w ← summed 3 (.inl (.sign (request key msg))) (at' []) (Field.W.of (x.openW false (d .dw a)))
  let (p, u) ← OptionT.mk (Prog.via oracle (digest (call <| Oracle.hash ·) ⟨key.1, A, key.2⟩ msg >>= fun mu =>
    x.openV false (call <| Oracle.hash ·) row (d .load).1 A mu (w .W)))
  let v ← summed 3 (.inr (.W (w .W))) (at' [.W (w .W)]) (Field.v.of u)
  let s ← summed 3 (.inr (.v (v .v))) (at' [.v (v .v), .W (w .W)]) (Field.masked.of (x.openCheck row (d .load).1 p.c (d .dw a) (w .W) (v .v)))
  let z ← summed 3 (.inr (.sum (s .masked))) (at' [.sum (s .masked), .v (v .v), .W (w .W)])
    (Field.z.of (x.respond p.c (t.weight Fq 2 • sq + me.pads.2) (s .masked)))
  let _ ← go 0 4 (.inl (.coordinate (request key msg))) .none; let _ ← go 0 4 (.inr (.last (me.pub a) (w .W) (z .z))) .none
/-- What party 2 makes of its outputs in the block, with its zero-shares `ζ` and its dithers `e`. -/
def share (s : Crs G₃) (key : Key) (old : ℕ) (ζ : Pads) (e : MoulinTracked.Signer.Slot → Pair) (k : Option (Kept G₃)) : Fetched := (k.bind fun k => k.out.map fun out =>
  let sh := Joined.Layout.opened out.told; let t := loaded old
  trim (taskOf key (coinOf out.told) t) (Live t sh) False
    ⟨0, batchOf false t sh (unlisted (out.held.map ((scene (rules 4) s t).share 2 k.σ))), 0, ζ, e, 0, pubOf t sh⟩).getD default
variable (T) (num : MoulinBlock.EngineWire.Name G₃ → ℕ → Piece → ℕ)
/-- Key generation on the engine and the rounds that open the key. It also gives the stored shares of party 2. -/
def opening : Net T (Key × ℕ × Crs G₃ × Auth × Vec 5 Fq) := do
  let s ← OptionT.mk (resource (.inl .crs))
  let sid := num (made, nonces made 0) 1
  let (passed, k, d, _) ← OptionT.lift
    ((MoulinBlock.EngineWire.Played.session T.wider made 0 s (rules 4) 21 fun d => ((0, ⟨sid d, keyOf 0 0, 0, 0⟩) : ℕ × Entry)).via inEngine)
  need passed
  let me := mine s (k 2); let (key, dq) ← keygen (sid d) me
  pure (key, sid d, s, me.dealt.1, me.dealt.2.1 + modq dq)
variable {T} in
/-- The block on the engine, then the load and the attempt. -/
def block (key : Key) (old : ℕ) (s : Crs G₃) (sh : Auth) (sq : Vec 5 Fq) (msg : Bytes) : Net T Key := do
  let ζ ← OptionT.lift (sample (unif Pads)); let e ← OptionT.lift (sample (each kit.m fun _ => dither kit.d₁ kit.d₂))
  let (passed, k, _, told) ← OptionT.lift ((MoulinBlock.EngineWire.Played.session T.wider (loaded old) 2 s (rules 4) 15
    fun _ => ((2, ⟨0, key, fun _ => ζ, 0⟩) : ℕ × Entry)).via inEngine)
  need passed
  let told ← need told
  sign key old (coinOf told) (share s key old ζ e (k 2)) sh sq msg
  pure key
def relay (msg : Bytes) : Moves T (Session τ × Request τ) :=
  (fun r => let x := r.getD (keyOf 0 0); (⟨⟨x, com⟩, 0, 4⟩, request x msg)) <$> OptionT.run do
    let (key, old, s, sh, sq) ← opening T num
    let _ ← go 0 1 (.inl (.other (.coin 2 old))) .none
    block key old s sh sq msg

/-! ## The claims -/
variable {T}
/-- An honest coordinator notes a valid signature on a request of whose signers all but one are corrupt. The honest signer took up a block and released
its first message of the attempt, which it does only for a loaded block whose set is that of the request. -/
def signed : Goal (heard caps T limits 4).onBoard (Session τ × Request τ) := fun x g => do
  pure ((← (board caps T limits 4).delivered x g) ∧ ∃ i ∈ x.2.signers, (∀ j ∈ x.2.signers, g.log.Corrupt j ↔ j ≠ i) ∧
    g.log.Answered i x.2 ∧ ∃ n, g.log.Noted i n (.token ()))
def Plays : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 → 0 < chance party F₀ Ψ signed (handing a b (relay T num msg))
omit [Params] in
/-- **A block with one honest signer signs on real messages**, at both parameter sets. -/
def Passes : Prop := @Plays .small ∧ @Plays .large
omit [Params] in
/-- **The relay keeps the order of moves and the caps.** `Played.Meets` has the other premises, for the same list of committees. -/
def Meets : Prop := ∀ [Params], AtCaps caps limits 4 64 64 4 256 2048 ∧ ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n),
  MoulinBlock.Active.Bounded (handing (κ := κ) (X := X) a b (relay T num msg)) 64 64 4 256 1024 1024 2
end Block.Active.Bought
