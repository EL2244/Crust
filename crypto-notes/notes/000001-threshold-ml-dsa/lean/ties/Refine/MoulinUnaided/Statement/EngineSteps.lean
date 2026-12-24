import Refine.MoulinUnaided.Statement.EngineText
/-! # The steps of the lattice engine

Each step sends the message of the model's party and makes its tests E1 to E7 (front, back and finish of the engine's model), on
draws and tosses read from streams. The pad on Ko may be any value. -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Finset Common _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Landed Abort check)
open _root_.Moulin (Fp)
variable {G : Setup}

/-- What a party holds: the scene and its draws, then its values with lk, the summed projections, its messages, its
masks, its interval masks by name, and the challenge. -/
structure Held (G : Setup) where
  (D : Scene G) (x : FirstDraws G) (w : Part G → O := 0) (pr : Fin 3 → Fin 256 → ℤ := 0) (m : Field G → O := 0)
  (mw : Part G → O := 0) (cu : String → O := 0) (γ : O := 0)
/-- The values at all slots of the first n ciphertexts or pairs. -/
def slotted {m : ℕ} (n : ℕ) (f : Fin m → Cell → Fp) : List Fp := (List.range n).flatMap fun k => List.ofFn (nth f k)
variable (H : Calls) (j : Party G) (s : Held G) (l : Landed) (a : ℕ) (t : Wire.Coin) (f : Stream)
namespace Held
/-- The party's own square and noise term, its own entries of the projected lists, and its own products. -/
def os : O := s.x.w .sk * s.x.w .sk
def on : O := s.x.e1 0 * s.x.w .sk + s.x.e0 0 * s.x.w .uk
def own : Slot G → O
  | .ph k => s.D.phase s.x k | .sk => s.x.w .sk | .uk => s.x.w .uk | .e0 r => s.x.e0 r | .e1 r => s.x.e1 r
  | .rk i e => s.w (.rk i e) | .e2 i e => s.x.e (.ua i e) | .e3 g => s.x.e (.ub g)
def ow (p : Fin 192) : O := s.D.dot p (s.D.phase s.x) (s.D.phase s.x)

def upload (D : Scene G) : Held G × List Bytes × List Fp :=
  let x := drawnOf H (f.first 64) j 0
  ({ D, x, m := D.first x }, sent D j (D.first x) 0 .upload, slotted D.L.cts fun k => cell (D.phase x k))
/-- The pad z is given by its coefficients. -/
def jointKey (z : ℕ → ℤ) : Held G × List Bytes :=
  let D := took s.D l a 1 .upload
  let ga (v : String) := elem 1 (chain H (f.first 64) 13 28143753123 v 0) 0
  let w : Part G → O | .lk _ => ga "lk" - s.os | y => s.x.w y
  ({ s with D, w },
    sent D j (fun | .line (.ko r) => cut 41 (D.plain w (.ko r) + ga "fk" - s.on + poly 1 z) | _ => 0) 0 .jointKey)
def multiply : Except Abort (Held G × List Bytes × List Fp) := do
  let D := { took s.D l a 2 .jointKey with c1 := coin1 s.D (t.stream H) }
  let dk := f.first 64
  let u (p : Fin 192) (c : Cell) : Fp := 16384 * kept 44 Moulin.P (stream H dk "hm" (4 * p)) c
  let hm (p : Fin 192) := uncell fun c => if D.L.Shown D.t p c then 0 else u p c
  let pm (p : Fin 192) := elem 1 (chain H dk 45 0 "pm" p) 0
  let y (p : Fin 192) := D.J (s.w .sk) (fun r => s.w (.lk r)) p - s.ow p + near (pm p) (s.ow p + hm p)
  let pr := s.x.ym + D.proj s.own
  check .JointKey D.E1
  check .OwnProjection (E2 1 pr)
  pure ({ s with D }, sent D j (fun | .x p => D.third j y p | _ => 0) pr .multiply,
    slotted D.L.pairs.length fun p c => -cell (hm p) c)
def projected : Except Abort (Held G) := do
  let pr := projectionsIn s.D l a
  check .Projection (E2 s.D.T pr)
  pure { s with pr }
/-- The function weigh gives the weighted sums of the opened forms and values, for a stream of weights. -/
def commit (weigh : Stream → Form × Fp) : Except Abort (Held G × List Bytes) := do
  let D := { s.D with c2 := (linkWeights (t.stream H), 0), lane := fun i => weigh (t.stream H (12 + i) 0) }
  let dk := f.first 64; let masks := secretsOf j fun v => chain H dk 3 0 v 1
  let cu (v : String) := elem 1 (interval H dk (3 * 2 ^ 47) v 1) 0
  let ga (v : String) := elem 1 (chain H dk 15 881438214802 v 2) 0
  let mw : Part G → O | .lk _ => cu "lk" + ga "lk" | y => masks.1 y
  let me : Relation G → O | .ko _ => cu "fk" + ga "fk" | y => masks.2 y
  let m : Field G → O
    | .line (.cl c) => pos (Relation.cl (G := G) c).mod (D.Ξ c (six s.x.ym) s.own (s.w .sk) (fun r => s.w (.lk r)) + s.x.gm c)
    | .tau y => tau (D.map mw + me) y | _ => 0
  check .OwnTerms (∀ i d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (s.x.cu i d + co (D.weigh i d s.ow 0) 0))
  pure ({ s with D, m := s.m + m, mw, cu }, sent D j m 0 .commit)
def respond : Except Abort (Held G × List Bytes) := do
  let D := took s.D l a 6 .commit
  let γ := challengeOf (t.stream H 0 0); let z := s.mw + γ • s.w
  check .OwnResponse ((∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (s.cu "lk" - γ * s.os) n) ∧
    Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (s.cu "fk" - γ * s.on) n)) ∧ D.Binds {j} 1 γ s.m z)
  pure ({ s with D, γ }, sent D j (fun | .z (.rk i e) => z (.rk i e) | .z .ck => z .ck | _ => 0) 0 .respond)
def finish : Except Abort Unit := do
  let D := took s.D l a 8 .respond
  let z := D.answer s.γ
  check .Response (D.Binds D.t.old D.T s.γ D.V z ∧
    ∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧ size (D.err s.γ D.V z (.ko r)) ≤ 27 * 2 ^ 45 * D.T)
  check .Claim (D.E5 s.γ)
  check .Link (D.E6 s.pr)
  check .Openings D.E7
end Held
/-- The pad on Ko: the values of each stream, added or taken away. -/
def padOf (pad : List (Stream × Bool)) (i : ℕ) : ℤ :=
  (pad.map fun p => (if p.2 then -1 else 1) * inTurn .Q2 16384 p.1 i).sum
/-- The coordinator's decoding of the summed products: the slots of -Q round(P sum / 2^bt), pair by pair. -/
def decoded (T : ℕ) (sums : List ℕ) : List Fp := slotted (sums.length / 16384) fun p : Fin 192 =>
  cell (elem 1 (fun i => -Q * rnd (Moulin.P * sums.getD i 0) (2 ^ bt T)) p)
/-- The engine of seat j for the task and the layout of D. The lists shown and held name the places of opened products
and of those that each place is handed. -/
def lattice (D : Scene G) (shown : List ℕ) (held : ℕ → ℕ → List ℕ) :
    Wire.Engine (Held G) (Stream → Form × Fp) where
  fields e n := shape D shown.length ((List.range n).map fun i => (held i n).length) e
  upload seed _ _ f := Held.upload H j f { D with s := strOf H seed }
  jointKey s l a f pad := s.jointKey H j l a f (padOf pad)
  multiply s l a t f := s.multiply H j l a t f
  projected s l a := s.projected l a
  commit s t weigh f := s.commit H j t f weigh
  respond s l a t := s.respond H j l a t
  check s l a := s.finish l a
  slots := decoded
  shown := shown
  held := held
end Refine.MoulinUnaided.Engine
