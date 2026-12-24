import Refine.MoulinBlock.Statement.EngineSteps
import Refine.MoulinUnaided.Statement.EngineModel
/-! # The steps of the engine of a block and the model's party

The functions below give each message and test from drawn values. The model's party is a program over them that draws
its values, and each step of EngineSteps calls them on values read from streams. -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Finset Common _root_.MoulinBlock.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Landed Abort check)
open Refine.MoulinUnaided.Engine (elem inTurn kept stream chain secretsOf linkWeights challengeOf slotted keyMasks errorMasks OwnKey)
open Refine.MoulinUnaided
variable {G : Setup}

variable (D : Scene G) (j : Party G) (x : FirstDraws G)
/-! ## Messages and tests on drawn values -/
def square (_ : Fin 1) : O := x.w .sk * x.w .sk
def noiseTerm (r : Fin 1) : O := x.e1 r * x.w .sk + x.e0 r * x.w .uk
/-- The party's values with lk, and its share of Ko under the pad z. -/
def keyValues (g : Fin 1 → O) : Part G → O | .lk r => g r - square x r | y => x.w y
def keyMessage (w : Part G → O) (g : Fin 1 → O) (z : O) : Field G → O
  | .line (.ko r) => cut 41 (D.plain w (.ko r) + g r - noiseTerm x r + z) | _ => 0
def hidden (u : Fin 728 → Cell → Fp) (p : Fin 728) : O := uncell fun c => if D.L.Shown D.t p c then 0 else u p c
def ownValues (w : Part G → O) (ph : Fin 656 → O) : Slot G → O
  | .ph k => ph k | .sk => x.w .sk | .uk => x.w .uk | .e0 r => x.e0 r | .e1 r => x.e1 r
  | .rk i e => w (.rk i e) | .e2 i e => x.e (.ua i e) | .e3 g => x.e (.ub g)
def productValues (w : Part G → O) (ph : Fin 656 → O) (pm hm : Fin 728 → O) (p : Fin 728) : O :=
  D.J (w .sk) (fun r => w (.lk r)) p - D.dot p ph ph + near (pm p) (D.dot p ph ph + hm p)
def OwnTerms (ow : Fin 728 → O) : Prop :=
  ∀ (l : Fin 3) (d : Fin 8), Inner (9 * 2 ^ 152) (claimMargin D.L.block) (x.cu l d + co (D.weigh l d ow 0) 0)
def commitMessage (v : Slot G → O) (w mw : Part G → O) (me : Relation G → O) : Field G → O
  | .line (.cl c) => pos (Relation.cl (G := G) c).mod (D.Ξ c (six x.ym) v (w .sk) (fun r => w (.lk r)) + x.gm c)
  | .tau l => tau (D.map mw + me) l | _ => 0
def response (z : Part G → O) : Field G → O | .z (.rk i e) => z (.rk i e) | .z .ck => z .ck | _ => 0

/-- The first draws, from the masks ga of the lanes and the uniform part u of the masks of the claims. -/
def formed (w : Part G → O) (e : Relation G → O) (nz : Fin 656 → O) (e0 e1 : Fin 1 → O) (ym : Fin 3 → Fin 256 → ℤ)
    (cu ga : Fin 3 → Fin 8 → ℤ) (u : Fin 36 → O) (lo : Inputs) : FirstDraws G :=
  let ln (c : ℕ) : ℤ := if c < 12 then 0 else nth (nth (fun l => moved (cu l + ga l) 0) ((c - 12) / 8)) ((c - 12) % 8)
  ⟨w, e, nz, e0, e1, ym, cu, fun c => u c + (ln c - co (u c) 0 : ℤ), lo⟩

/-! ## The model's party over these functions -/
def drawnBy : PartyProg G (FirstDraws G) := do
  let (w, e) ← secrets j .small
  let nz ← family fun _ => elt 1 (draw (.wide 16 9062201101803))
  let e0 ← family fun _ => elt 1 (draw .small); let e1 ← family fun _ => elt 1 (draw .small)
  let ym ← family fun i => family fun _ => draw (![.wide 22 187917426909946968, .wide 5 5778, .wide 6 0] i)
  let cu ← family fun _ => family fun _ => _root_.MoulinBlock.Engine.interval (9 * 2 ^ 152)
  let ga ← family fun _ => family fun _ => draw (.wide 51 1642492255488433999629502841505270534891003)
  let u ← family fun _ => elt 128 (below Q)
  pure (formed w e nz e0 e1 ym cu ga u (← drawLoose))
def frontBy (m : Field G → O) : Steps G (Front G) := do
  let ph := D.phase x
  let (r1, D) ← D.exchange j 1 { body.ring := m }
  let ga : Fin 2 → Fin 1 → O ← family fun _ => family fun _ => elt 1 (draw (G := G) (.wide 13 28143753123))
  let w := keyValues x (ga 0)
  let σ : Var → Fp := Sum.elim (fun y => cell (ph y.1) y.2) 0
  let (r2, D) ← D.exchange j 2 { body.ring := keyMessage D x w (ga 1) (_root_.MoulinBlock.Engine.padOf r1.held)
                                 echo := some .one, dealing := D.dealing j σ x.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let u ← (Coin.unif (Fin 728 → Cell → Fp) : PartyProg G _)
  let pm : Fin 728 → O ← family fun _ => elt 1 (draw (G := G) (productMask D.L.block))
  let (r3, D') ← D.products j (productValues D w ph pm (hidden D u)) (x.ym + D.proj (ownValues x w ph))
  let (kept, D') ← D'.middle j (Sum.elim (σ ∘ .inl) fun y => D'.back j r3 y - cell (hidden D u y.1) y.2) r2.given x.loose r3
  pure ⟨D', kept, w, ownValues x w ph, square x, noiseTerm x, fun p => D.dot p ph ph, r3.body.pr⟩
def backBy (F : Front G) (m : Field G → O) (mw : Part G → O) (me : Relation G → O) (c : Steps G (Coins G)) : Steps G (Kept G) := do
  guard (OwnTerms F.D x F.ow)
  let cu : Fin 2 → Fin 1 → O ← family fun _ => family fun _ => elt 1 (_root_.MoulinBlock.Engine.interval (G := G) (3 * 2 ^ 47))
  let ga : Fin 2 → Fin 1 → O ← family fun _ => family fun _ => elt 1 (draw (G := G) (.wide 15 881438214802))
  let mw := keyMasks mw (cu 0 + ga 0)
  let m6 := commitMessage F.D x F.v F.w mw (errorMasks me (cu 1 + ga 1))
  let (_, D) ← F.D.exchange j 6 { body.ring := m6 }
  let γ := challenge (← opening .three (← c)).2.2
  guard (OwnKey γ (cu 0) (cu 1) F.os F.on)
  guard (D.Binds {j} 1 γ (m + m6) (mw + γ • F.w))
  let (_, D) ← D.exchange j 8 { body.ring := response (mw + γ • F.w) }
  guard (D.E5 γ ∧ D.E6 F.pr ∧ D.E7)
  pure F.kept

/-! ## The claim -/
/-- The model's party runs these functions on drawn values. -/
def OnDraws : Prop := ∀ (G : Setup) (j : Party G), drawn j true = drawnBy j ∧ ∀ x m, (∀ D : Scene G, D.front j x m = frontBy D j x m) ∧
  ∀ (F : Front G) mw me c, F.back j x m mw me c = backBy j x F m mw me c
/-- On a layout with the constants of a block, each step runs them on values read from the stream f and the toss t. The
elements of a reply lie in their subrings. -/
def OnStreams : Prop := ∀ (G : Setup) (H : Calls) (j : Party G) (s : Held G) l a t (f : Stream), s.D.L.block = true →
  let dk := f.first 64
  (∀ lo, let y := drawnOf H dk j lo; y = formed y.w y.e y.nz y.e0 y.e1 y.ym y.cu
    (fun i d => chain H dk 51 1642492255488433999629502841505270534891003 "lane" 0 (8 * i + d))
    (fun c => elem 128 (inTurn .Q1 4608 (stream H dk "gm" 0)) c) lo) ∧
  (∀ e y, In y.stride (got s.D l a e y)) ∧ (∀ s', s.projected l a = .ok s' ↔
    E2 s.D.L.block s.D.T (projectionsIn s.D l a) ∧ s' = { s with pr := projectionsIn s.D l a }) ∧
  (∀ z, s.jointKey H j l a f z =
    let D := took s.D l a 1 .upload; let g (v : String) (_ : Fin 1) := elem 1 (chain H dk 13 28143753123 v 0) 0
    let w := keyValues s.x (g "lk")
    ({ s with D, w }, sent D j (keyMessage D s.x w (g "fk") (poly 1 z)) 0 .jointKey)) ∧
  (s.multiply H j l a t f = do
    let D := { took s.D l a 2 .jointKey with c1 := coin1 s.D (t.stream H) }; let ph := s.D.phase s.x
    let hm := hidden D fun p c => 16384 * kept 44 Moulin.P (stream H dk "hm" (4 * p)) c
    let y := productValues D s.w ph (fun p => elem 1 (chain H dk 45 10561089071334944582554298238593092402 "pm" p) 0) hm
    let pr := s.x.ym + D.proj (ownValues s.x s.w ph)
    check .JointKey D.E1
    check .OwnProjection (E2 s.D.L.block 1 pr)
    pure ({ s with D }, sent D j (fun | .x p => D.third j y p | _ => 0) pr .multiply,
      slotted D.L.pairs.length fun p c => -cell (hm p) c)) ∧
  (∀ weigh, s.commit H j t f weigh = do
    let D := { s.D with c2 := (linkWeights (t.stream H), 0), lane := fun i => weigh (t.stream H (12 + i) 0) }
    let masks := secretsOf j fun v => chain H dk 3 0 v 1
    let cu (v : String) := elem 1 (MoulinUnaided.Engine.interval H dk (3 * 2 ^ 47) v 1) 0
    let ga (v : String) := elem 1 (chain H dk 15 881438214802 v 2) 0
    let mw := keyMasks masks.1 fun _ => cu "lk" + ga "lk"
    let m := commitMessage D s.x (ownValues s.x s.w (s.D.phase s.x)) s.w mw (errorMasks masks.2 fun _ => cu "fk" + ga "fk")
    check .OwnTerms (OwnTerms D s.x fun p => D.dot p (s.D.phase s.x) (s.D.phase s.x))
    pure ({ s with D, m := s.m + m, mw, cu }, sent D j m 0 .commit)) ∧
  (s.respond H j l a t = do
    let D := took s.D l a 6 .commit; let γ := challengeOf (t.stream H 0 0); let z := s.mw + γ • s.w
    check .OwnResponse (OwnKey γ (fun _ => s.cu "lk") (fun _ => s.cu "fk") (square s.x) (noiseTerm s.x) ∧ D.Binds {j} 1 γ s.m z)
    pure ({ s with D, γ }, sent D j (response z) 0 .respond)) ∧
  (s.finish l a = .ok () ↔ let D := took s.D l a 8 .respond; D.E5 s.γ ∧ D.E6 s.pr ∧ D.E7)
end Refine.MoulinBlock.Engine
