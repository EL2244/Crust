import Refine.MoulinBlock.Statement.Shorter
import Refine.MoulinBlock.Statement.EnginePath
import Refine.MoulinUnaided.Statement.EnginePath
import Refine.MoulinUnaided.Statement.Met
/-! # The engine of key sessions in the model with blocks

Refine.MoulinUnaided ties the lattice engine of key generation and resharing to the party of Moulin.Engine. Block.Joined runs
these sessions on the party of MoulinBlock.Engine, with room for more ciphertexts, pairs and opened values and with the
constants of shorter sessions. Here the values at the larger counts are cut down to the smaller ones, and each run of
the first party is the shadow of a run of the second. Paths see the law of each draw, and do not say
how likely a run is. -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Common _root_.Moulin _root_.MoulinBlock.Engine
open _root_.Block.Joined (Params Members layout)
open _root_.Block.Joined.Layout (kindOf)
variable {G : Setup} {α β : Type}

/-! ## Values at the smaller counts -/
def fieldUp : Moulin.Engine.Field G → Field G
  | .line l => .line l | .ct k => .ct (upCt k) | .ka r => .ka r | .kb r => .kb r | .cm g => .cm g | .x p => .x (upPair p)
  | .tau l => .tau l | .z p => .z p
def columnUp : Moulin.Engine.Column G → Column G
  | .ph k => .ph (upCt k) | .sk => .sk | .uk => .uk | .e0 r => .e0 r | .e1 r => .e1 r | .rk j i => .rk j i | .e2 j i => .e2 j i
  | .e3 g => .e3 g
def echoDown : Echo → Moulin.Engine.Echo | .one => .one | .two => .two | .three => .three | .four => .four | .final => .final
/-- Toss 1 without the public signs, and toss 2. -/
def firstDown (c : Coin1 G) : Moulin.Engine.Coin1 G := fun r s => c.1 r (columnUp s)
def secondDown (c : Coin2) : Moulin.Engine.Coin2 :=
  (c.1, fun l x => c.2 l (x.map (fun y => (upPair y.1, y.2)) (Fin.castLE (by decide))))
def coinsDown (c : Coins G) : Moulin.Engine.Coins G := (firstDown c.1, secondDown c.2.1, c.2.2)
def bodyDown (b : Body G) : Moulin.Engine.Body G := ⟨b.ring ∘ fieldUp, b.pr, cellsDown b.cells, b.vals, b.y⟩
def sentDown (m : Sent G) : Moulin.Engine.Sent G := ⟨bodyDown m.body, m.echo.map echoDown, m.dealing, m.coin.map coinsDown⟩
def gotDown (r : Got G) : Moulin.Engine.Got G := ⟨bodyDown r.body, cellsDown r.held, r.given, coinsDown r.coin, r.g, r.rest⟩
def drawsDown (x : FirstDraws G) : Moulin.Engine.FirstDraws G :=
  ⟨x.w, x.e, x.nz ∘ upCt, x.e0, x.e1, x.ym, x.cu, x.gm, x.loose⟩
/-- The scene D on the layout L'. -/
def sceneDown (D : Scene G) (L' : Moulin.Engine.Layout G) : Moulin.Engine.Scene G :=
  ⟨⟨D.s.a ∘ upCt, D.s.ka, D.s.ca, D.s.cb, D.s.cm, D.s.Ae, D.s.W⟩, narrowTask D.t, L', D.V ∘ fieldUp, firstDown D.c1, secondDown D.c2,
    fun l => (narrowForm (D.lane l).1, (D.lane l).2)⟩

/-! ## Shadows -/
/-- The body of the message has nothing past the smaller counts. The value that the message carries for a toss is free. -/
def Silent (m : Sent G) : Prop := (∀ f ∉ Set.range fieldUp, m.body.ring f = 0) ∧ m.body.cells = 0
/-- Each run of p' is the shadow of a run of p, on any replies that are cut down to those of p'. The messages of p are cut down
to those of p' and lose by it only parts of the values that they carry for tosses. Both runs stop at a failed test, or both end with results that meet R. Both keep
any rule on draws that leaves large coins free, so p draws under the laws of p'. -/
def Shadows (R : α → β → Prop) (p : Steps G α) (p' : Moulin.Engine.Steps G β) : Prop :=
  ∀ A : MoulinUnaided.Engine.Rule, (∀ n z, 2 ^ 1000 ≤ n → A.coin n z) → ∀ t' b, MoulinUnaided.Engine.PathBy A p'.run t' b →
    ∀ rs : List (Got G), rs.map gotDown = t'.map (·.2) → ∃ t a, Engine.PathBy A p.run t a ∧
    t.map (·.2) = rs ∧ t.map (sentDown ·.1) = t'.map (·.1) ∧ (∀ x ∈ t, Silent x.1) ∧ Option.Rel R a b
variable (End : Results → Moulin.Engine.Results → Prop)
/-- Both parties keep the same shares, points, opened values and forms, and outputs that meet End. -/
def KeptAs (k : Kept G) (k' : Moulin.Engine.Kept G) : Prop := k.σ ∘ upVar = k'.σ ∧ k.given = k'.given ∧ Option.Rel End k.out k'.out ∧
  k.h = k'.h ∧ cellsDown k.cells = k'.cells ∧ k.seen = k'.seen.map (Prod.map formUp id) ∧ k.lo = k'.lo
/-- The layout L is L', whose program opens at most 2^21 values. -/
def Within (L : Layout G) (L' : Moulin.Engine.Layout G) : Prop :=
  Shrinks End L L' ∧ ∀ cells g, (L'.run cells g).Within (fun _ => True) 2097152

/-! ## The claims -/
omit End in
/-- **The parties.** The first draws, the run of a party of the engine with the rounds of its program and its dealing, and
the run of a new party of a resharing. The three masks that depend on the session are those of Moulin.Engine. -/
def Parties : Prop :=
  (projMask false = .wide 21 182778553957199204 ∧ productMask false = .wide 45 0 ∧ claimMask false = .wide 51 0) ∧
  ∀ (G : Setup) End (j : Party G), Shadows (drawsDown · = ·) (.lift (drawn j false)) (.lift (Moulin.Engine.drawn j)) ∧
    (∀ (D : Scene G) L' x, Within End D.L L' → Shadows (KeptAs End) (D.party j x) ((sceneDown D L').party j (drawsDown x))) ∧
    ∀ ρ, Shadows (KeptAs End) (newcomer j ρ) (Moulin.Engine.newcomer j ρ)
omit End in
/-- **A run of the steps is a run of the party with blocks.** The steps are those of Refine.MoulinUnaided on the scene cut down, and
they refuse nothing. The party starts on the draws x of the upload and gets the replies r. Its five messages of the engine have
the bytes that the steps send, for each path of the program's rounds in between, on the shares σ that the steps give. The path
is for loose inputs 0, so its dealing in message 2 is not that of a key session, and the claim does not bind it. -/
def OnPath : Prop := ∀ (G : Setup) End H (j : Party G) (D : Scene G) L' x (r : ℕ → Got G) f l a t weigh s₃ s₅ b shares,
  let D' := sceneDown D L'; let r' n := gotDown (r n)
  Within End D.L L' → drawsDown x = MoulinUnaided.Engine.drawnOf H (MoulinUnaided.Wire.Stream.first (f 1) 64) j 0 →
  MoulinUnaided.Engine.Ran H j D' f l a t r' weigh s₃ s₅ b shares →
  ∃ σ : Moulin.Engine.Var → Fp, (∀ k c, σ (.inl (k, c)) = cell (D.phase x (upCt k)) c) ∧
    shares = MoulinUnaided.Engine.slotted D.L.pairs.length (fun p c => σ (.inr (p, c)) - D.back j (r 3) (upPair p, c)) ∧
    ∀ between' kept' (rs : List (Got G)), MoulinUnaided.Engine.Between j r' s₃ s₅ σ between' kept' → rs.map gotDown = between'.map (·.2) →
      ∃ (m : ℕ → Sent G) (between : List (Sent G × Got G)) (kept : Kept G),
        let bytes n pr := MoulinUnaided.Engine.sent D' j ((m n).body.ring ∘ fieldUp) pr
        Engine.PathBy (MoulinUnaided.Engine.Sampled H (MoulinUnaided.Engine.keysOf f)) (D.party j x).run ([(m 1, r 1), (m 2, r 2), (m 3, r 3)] ++ between ++ [(m 6, r 6), (m 7, r 7), (m 8, r 8)]) (some kept) ∧
        b 1 = bytes 1 0 .upload ∧ b 2 = bytes 2 0 .jointKey ∧ b 3 = bytes 3 (m 3).body.pr .multiply ∧ b 6 = bytes 6 0 .commit ∧
        b 8 = bytes 8 0 .respond ∧ (∀ n ∈ [1, 2, 3, 6, 7, 8], Silent (m n)) ∧ between.map (·.2) = rs ∧
        between.map (sentDown ·.1) = between'.map (·.1) ∧ KeptAs End kept kept'
omit End in
/-- Such a run exists, with a path between for all values σ. The witness is that of Refine.MoulinUnaided: one signer, no
ciphertexts, a task that is no key session, hashes picked for it, and no demand on outputs. -/
def Runnable : Prop := ∃ (G : Setup) (End : _) (H : _) (j : Party G) (D : Scene G), ∃ L' x, ∃ r : ℕ → Got G,
  ∃ f l a t weigh s₃ s₅ b shares, let r' n := gotDown (r n)
    Within End D.L L' ∧ drawsDown x = MoulinUnaided.Engine.drawnOf H (MoulinUnaided.Wire.Stream.first (f 1) 64) j 0 ∧
    MoulinUnaided.Engine.Ran H j (sceneDown D L') f l a t r' weigh s₃ s₅ b shares ∧ ∀ σ, ∃ between' kept', ∃ rs : List (Got G),
      MoulinUnaided.Engine.Between j r' s₃ s₅ σ between' kept' ∧ rs.map gotDown = between'.map (·.2)
omit End in
/-- **The key sessions of the game with blocks meet the premise Within**, and their scenes, cut down, are those at which
Refine.MoulinUnaided seats the code's engine. -/
def Placed : Prop := ∀ [Params] (Z : Members) C R (D : Scene (Z.setup C R)), D.t.Ok → (kindOf D.t).Deals → D.L = layout D.t →
  ∃ L', Within (Hands (kindOf D.t)) D.L L' ∧ ∀ j (σ : MoulinUnaided.Wire.Seat), D.T ≤ 128 →
    σ.signers = (Engine.signers D).map (Z.setup C R).point → (Engine.signers D)[σ.place]? = some j →
    MoulinUnaided.Met.Sits (kindDown (kindOf D.t)) (sceneDown D L') j σ
end Refine.MoulinBlock.Shorter
