import Refine.Pingo.Statement.Engine
import Refine.Pingo.Statement.Apart
import Pingo.Statement.Engine
/-! # The engine on bytes has the functions of the engine in the design's game

The setting of Statement.Engine is mapped to Arith.own, on which the signer of the scheme whole runs and of which the model's bounds
on the engine speak. Under this map send, toward, shownCoins, and advance on readable replies agree.

**Limits.** No claim reaches Signer.step: its reads of pages and the hand-over to Roots are not joined, and there is one hash for each
layout. The map is not one to one (in each answer the coin of a level and the first weight are one value, names outside the pool copy draws, and
unreadable messages share answers), so its hash and table do not stand for the oracle and pages of whole. That coins of the chain and
streams of distinct groups or labels lie apart is not claimed, and cells of bits lie apart by Statement.Apart alone, under Agree. No
claim puts uniform values in the place of the streams, so no bound is carried. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Setting entry up)
open Engine.Setting (View last advance send toward shownCoins keep group pair)
open List (ofFn)
variable {Γ : Family}
namespace Rig
variable (R : Rig Γ) (le : Γ.row.active ≤ Γ.row.T) (P : Layout Γ) (L : R.G.Lay)

/-- The field, points, nodes and map to bits of the rig. -/
@[reducible] def arith : Arith Γ := { K := R.τ.E, place := R.π, node := R.τ.byte, bit := R.τ.bit, le := le }
/-- The number of attempt k of block b. -/
def att (a : Serial × Serial) : Att := .ofNat _ (a.1 * P.size + a.2)
def msgUp (m : R.G.Msg) : (R.arith le).Msg := (fun p a => if a.1 < P.blocks ∧ a.2 < P.size then m.1 p (att P a) else 0, m.2)
def msgDown (m : (R.arith le).Msg) : R.G.Msg := (fun p n => m.1 p (.ofNat _ (n / P.size), .ofNat _ (n % P.size)), m.2)
def coinsUp (c : R.G.Coins) : (R.arith le).own.Coins | none => c 0 | some (p, a) => c (R.G.spot L p (att P a))
def viewUp (v : R.G.View) : (R.arith le).own.View := ⟨v.pid, v.steps.map fun s => (R.msgUp le P s.1, R.coinsUp le P L s.2.1, s.2.2)⟩
def tableUp (t : R.G.Table) : (R.arith le).own.Table where
  draw g A := ⟨fun a => (t.draw g A).fair (att P a), fun a => (t.draw g A).mask (att P a), fun i => entry (t.draw g A).level i, (t.draw g A).last⟩
  bits g A a := t.bits g A (att P a)
  blind := t.blind
  pad r g A := R.msgUp le P (entry (fun r => t.pad r g A) r)
  verdict := t.verdict
def outUp : R.G.Out → (R.arith le).own.Out | .stop => .stop | .round m => .round (R.msgUp le P m) | .verdict m => .verdict m
/-- The hash of the model's engine: the name of the pool, and the chain on the bytes of a reply. -/
def chainUp : (z : (R.arith le).own.Hash) → Setting.Hash.Ans _ z
  | .name x => fix 64 (poolName R.K.kid (request (ofFn fun p => (x.1.S p).val) x.1.blocks x.1.size) (ofFn fun p => ofFn (x.2 p)).flatten)
  | .chain r g m => let a := R.chain (.chain r g (R.encode L.atts.length r (R.msgDown le P m))); (a.1, R.coinsUp le P L a.2)

/-- A drawn value: a fair bit or a mask of an attempt, or element m of level i, where the last mask follows the levels. -/
abbrev Drawn (Γ : Family) := (circuit Γ).Fair × Att ⊕ (circuit Γ).P × Att ⊕ ℕ × ℕ
def Drawn.Used (n : ℕ) : Drawn Γ → Prop
  | .inl x => x.2 < n
  | .inr (.inl x) => x.2 < n ∧ ¬ (circuit Γ).Open x.1
  | .inr (.inr x) => x.1 < Engine.levels (batch Γ n) ∧ x.2 < shown Γ n (x.1 + 1) ∨ x = (Engine.levels (batch Γ n), 0)
/-- Its first bit and count of bits in the stream coin-draw. -/
def Drawn.spot (n : ℕ) : Drawn Γ → ℕ × ℕ := let w := 64 * ((n + 63) / 64); fun
  | .inl x => (w * fairAt x.1 + x.2, 1)
  | .inr (.inl x) => (w * (94 + Γ.row.nE + (maskedPlaces Γ).idxOf x.1) + x.2, 1)
  | .inr (.inr x) => (w * (94 + Γ.row.nE + (maskedPlaces Γ).length) + 256 * (∑ k ∈ Finset.range x.1, shown Γ n (k + 1) + x.2), 256)
def value (d : R.G.Draw) (n : ℕ) : Drawn Γ → R.τ.E
  | .inl x => up _ (d.fair x.2 x.1)
  | .inr (.inl x) => up _ (d.mask x.2 x.1)
  | .inr (.inr x) => if x.1 = Engine.levels (batch Γ n) then d.last else entry (entry d.level x.1) x.2
/-- The bit or the element at a place of a stream. -/
def found (f : Flow) (s : ℕ × ℕ) : R.τ.E := if s.2 = 1 then (bitsOf f s.1).toNat else R.τ.get (read f (s.1 / 8) 32)
/-- The bytes of what the model's signer sends in round r. -/
def bytesOf (r : ℕ) : (R.arith le).own.Out → Bytes
  | .round m => R.encode L.atts.length r (R.msgDown le P m)
  | .verdict m => ((List.finRange _).filter (· ≠ R.K.j)).flatMap fun w => R.τ.put (m w)
  | .stop => []
/-- P is the layout of the pool of K, on a row. -/
def On : Prop := Γ.row ∈ Coin.rows.take 10 ∧ R.K.S = P.S.toEmbedding ∧ R.K.blocks = P.blocks ∧ R.K.size = P.size ∧ R.Lays L ∧
  0 < R.K.blocks * R.K.size
end Rig

/-- On a layout of the pool, the map keeps messages, kept values, coins and steps, each readable reply to a round has bytes
that it fixes, and the field meets the premise of the model's bounds. -/
def Owns : Prop := ∀ (Γ : Family) (R : Rig Γ) le (P : Layout Γ) L, R.On P L →
  let κ := R.arith le; let M := κ.lay P; let j := R.K.j
  κ.Fit ∧ last (G := κ.own) M = last L ∧
  (∀ v t, send (G := κ.own) M j (R.viewUp le P L v) (R.tableUp le P t) = R.outUp le P (send L j v t) ∧
    (∀ w, toward (G := κ.own) M (R.viewUp le P L v) (R.tableUp le P t) w j = toward L v t w j) ∧
    M.atts.map (shownCoins (R.viewUp le P L v).seen) = L.atts.map (shownCoins v.seen)) ∧
  (∀ v e, v.len < last L → ∀ m ∈ R.G.read L (v.len + 1) e,
    Common.fixed (R.chainUp le P L) (advance Common.call M (R.viewUp le P L v) (R.msgUp le P (keep L (v.len + 1) m))) =
      (Common.fixed R.chain (advance Common.call L v e)).map (Option.map (R.viewUp le P L))) ∧
  ∀ r, 1 ≤ r → r ≤ last L → (∀ y, keep (G := κ.own) M r y = y → ∃ e, ∃ m ∈ R.G.read L r e, R.msgUp le P (keep L r m) = y) ∧
    ∀ e, ∀ m ∈ R.G.read L r e, R.encode L.atts.length r (R.msgDown le P (R.msgUp le P (keep L r m))) = e

/-- Drawn values are the bits at their places, which lie apart, and the steps read no others. Draws, blinds, pads and bits come from
the named seeds, labels and inputs, which fix round, digest and target. A reply has one form. -/
def EngineApart : Prop := ∀ (Γ : Family) (R : Rig Γ) L, Γ.row ∈ Coin.rows.take 10 → R.Lays L → 0 < L.atts.length → let n := L.atts.length; let j := R.K.j
  (∀ x : Rig.Drawn Γ, x.Used n → (∀ f, R.value (R.drawn L f) n x = R.found f (x.spot n)) ∧
    ∀ y : Rig.Drawn Γ, y.Used n → x = y ∨ Clear (x.spot n) (y.spot n)) ∧
  (∀ v (t t' : R.G.Table), t.bits = t'.bits → t.blind = t'.blind → t.pad = t'.pad → t.verdict = t'.verdict →
    (∀ A (x : Rig.Drawn Γ), x.Used n → R.value (t.draw v.pid A) n x = R.value (t'.draw v.pid A) n x) →
    send L j v t = send L j v t' ∧ ∀ w, toward L v t w j = toward L v t' w j) ∧
  (∀ g U, (R.table L).draw g (group L U) = R.drawn L (R.K.ofSet "pingo/coin-draw" (ofFn g) U) ∧
    (∀ w, (R.table L).blind g (group L U) w = R.τ.get (read (R.K.ofSet "pingo/coin-blind" (ofFn g) U) (32 * w) 32)) ∧
    ∀ a s l, (R.table L).bits g (group L U) a s l = R.K.bit (ofFn g) (a / R.K.size) (a % R.K.size) s l U) ∧
  (∀ g p, (∀ r, (R.table L).pad r g (pair L j p) =
      R.decode n r (read (R.K.ofPair "pingo/coin-pad" (two r ++ ofFn g) p) 0 ((Rig.width Γ n r + 7) / 8))) ∧
    ∀ w, (R.table L).verdict g (pair L j p) w = R.τ.get (read (R.K.ofPair "pingo/coin-verdict" (ofFn g ++ two w) p) 0 32)) ∧
  (∀ (r r' : Fin (2 ^ 16)) (g g' : Dig), (two r ++ ofFn g = two r' ++ ofFn g' ∨ ofFn g ++ two r = ofFn g' ++ two r') → r = r' ∧ g = g') ∧
  (∀ r, 1 ≤ r → r ≤ last L → (∀ e, ∀ m ∈ R.G.read L r e, R.encode n r m = e) ∧
    ∀ m, ∃ y ∈ R.G.read L r (R.encode n r m), keep L r y = keep L r m) ∧
  ∀ y, ∃! e : Bytes, e.length = 32 ∧ R.τ.get e = y

/-- The code sends the bytes of what the signer of Arith.own sends, refuses where it stops or the bytes are unreadable, and passes
where its test passes, with its coins and digest. -/
def CodeOwns : Prop := Words64 → ∀ (Γ : Family) (R : Rig Γ) le (P : Layout Γ) L (key : key.Key), IsKey key R.K → R.On P L →
  let κ := R.arith le; let M := κ.lay P; let j := R.K.j; let T := R.tableUp le P (R.table L); let up := R.viewUp le P L
  ∃ Holds : engine.Engine → R.G.View → Prop,
    (∀ (pid : Digest) (ℓ : engine.Layout), ℓ.blocks.val = P.blocks → ℓ.attempts.val = P.size → engine.Engine.start key pid ℓ ⦃ e out =>
      Holds e ⟨dig pid, []⟩ ∧ bytes out.val = R.bytesOf le P L 1 (send (G := κ.own) M j ⟨dig pid, []⟩ T) ⦄) ∧
    ∀ e v, Holds e v → ∀ x : Slice U8, engine.Engine.step e key x ⦃ r =>
      if (up v).len < last (G := κ.own) M then match R.G.read L (v.len + 1) (bytes x.val) with
        | none => r = .Err .Malformed
        | some m => ∃ o, Common.fixed (R.chainUp le P L) (advance Common.call M (up v) (R.msgUp le P (keep L (v.len + 1) m))) = pure o ∧
          match o, r with
          | none, .Err a => a = .Test
          | some u, .Ok (.Send e' out) => (∃ v', u = up v' ∧ Holds e' v') ∧ bytes out.val = R.bytesOf le P L (u.len + 1) (send (G := κ.own) M j u T)
          | _, _ => False
      else if x.length ≠ 32 then r = .Err .Malformed
      else if R.τ.get (bytes x.val) = toward (G := κ.own) M (up v) T j j then ∃ c, r = .Ok (.Pass c) ∧
        nats c.masked.val = M.atts.map (shownCoins (up v).seen · |>.val) ∧ bytes c.digest.val = ofFn (up v).now
      else r = .Err .Test ⦄

/-- The bits and the name under the map are the cells and the point that the table of Statement.Plays gives to the model's party. -/
def SameCells : Prop := ∀ (Γ : Family) (W : World Γ) (R : Rig Γ) le L, R.K = W.K → R.On W.L L →
  (∀ pid U (b k : Serial), b < W.L.blocks → k < W.L.size → ∀ s l n r,
    (R.tableUp le W.L (R.table L)).bits pid (group (G := R.G) L U) (b, k) s l =
      W.table n r (.inr (.read (W.L.group U) (.bit pid b k ((R.arith le).seat b s) l)))) ∧
  ∀ x, R.chainUp le W.L L (.name x) = W.oracle (.other (.digest (.pool x.1 x.2)))

end Refine.Pingo
