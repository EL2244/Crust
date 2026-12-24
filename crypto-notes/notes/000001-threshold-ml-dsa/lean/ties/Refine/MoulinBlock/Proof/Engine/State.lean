import Refine.MoulinBlock.Proof.Engine.Relations
import Refine.MoulinBlock.Proof.Engine.Links
import Refine.MoulinBlock.Proof.Engine.Openings
/-! # The state of the lattice engine after each call -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable (H : Calls) (P : Signer G) (D : Scene G)
/-- The four errors e_2 to e_5, or their masks. -/
structure ErrorsAre (a : Array (alloc.vec.Vec I64) 4#usize) (j : Party G) (e : Relation G → O) (b : ℕ) : Prop where
  (e2 : Short a.val[0].val 16 6 (nth fun i => e (.ua j i)) b) (e3 : Short a.val[1].val 16 32 (nth fun g => e (.ub g)) b)
  (e4 : Short a.val[2].val 1 1 (fun _ => e .ca) b) (e5 : Short a.val[3].val 128 42 (nth fun g => e (.cb g)) b)
  others : ∀ i k, i ≠ j → e (.ua i k) = 0
/-- The masks of the errors, which the commit step draws and the model's state keeps only inside its message. -/
def Masked (s : Held G) (j : Party G) (me : Relation G → O) : Prop :=
  (∀ l : Relation G, (∀ c, l ≠ .cl c) → (∀ r, l ≠ .ko r) → s.m (.tau l) = pos Q0 (s.D.plain s.mw l + me l)) ∧
  ∀ l : Relation G, (∀ c, l ≠ .cl c) → (∀ r, l ≠ .ko r) → s.m (.line l) = pos Q0 (s.D.plain s.x.w l + s.x.e l)
variable (e : engine.long.lattice.Lattice) (s : Held G)
/-- What holds from the upload on. -/
structure Base : Prop where
  (setting : e.setting = P.s) (scene : s.D.s = D.s ∧ s.D.t = D.t ∧ s.D.L = D.L)
  (bits : e.own.bits.val = 6) (opened : OpenAre D {P.j} e.own s.x.w 48) (gap : GapAre e.own s.x.w 48)
  errors : ErrorsAre e.errors P.j s.x.e 48
  (e0 : Short e.e0.val 1 1 (fun _ => s.x.e0 0) 48) (e1 : Short e.e1.val 1 1 (fun _ => s.x.e1 0) 48)
  committed : Holds e.committed .Q1 128 42 (nth (Fin.append (six s.x.ym) s.x.gm))
  iv : Bigs e.iv.val 24 (fun c => nth (nth s.x.cu (c / 8)) (c % 8)) ∧ ∀ l d, |s.x.cu l d| ≤ 9 * 2 ^ 152
/-- What holds from the key step on. -/
structure Keyed' : Prop where
  (w : ∀ y, (∀ r, y ≠ .lk r) → s.w y = s.x.w y) (lk : Short e.own.lk.val 1 1 (fun _ => s.w (.lk 0)) (2 ^ 44))
  (os : Short e.os.val 1 1 (fun _ => s.os) (2 ^ 27)) (on : Short e.on.val 1 1 (fun _ => s.on) (2 ^ 27))
  (sums : FieldsAre D D.t.old e.sums s.D.V) (ct : CtsAre e.ct.val s.D)
/-- What holds from the multiply step on. -/
structure Opened : Prop where
  (ko : Holds e.ko .Q2 1 1 fun _ => s.D.V (.line (.ko 0))) (ms : Short e.ms.val 1 1 (fun _ => s.D.Ω 0) (2 ^ 50))
/-- What holds from the commit step on, for toss 1 t. -/
structure Committed (t : Wire.Coin) : Prop where
  links : ∃ k ∈ e.links, LinksAre k t s.pr (some fun c => s.D.η (.ofNat 36 c))
  openings : ∃ o ∈ e.openings, OpeningsAre o s.D
def Is : ℕ → engine.long.lattice.Lattice → Held G → Prop
  | 1, e, s => Base P D e s ∧ e.ct.val = [] ∧ s.m = s.D.first s.x ∧ PhasesAre e.phases.val D (s.D.phase s.x) ∧
      Ints e.ym.val 768 (rows s.x.ym) ∧ ∀ i r, |s.x.ym i r| < 2 ^ 67
  | 2, e, s => Base P D e s ∧ Keyed' D e s ∧ s.m = s.D.first s.x ∧ PhasesAre e.phases.val D (s.D.phase s.x) ∧
      Ints e.ym.val 768 (rows s.x.ym) ∧ ∀ i r, |s.x.ym i r| < 2 ^ 67
  | 3, e, s => Base P D e s ∧ Keyed' D e s ∧ Opened e s ∧ s.m = s.D.first s.x ∧ PhasesAre e.phases.val D (s.D.phase s.x) ∧
      ∃ t ∈ e.toss, s.D.c1 = coin1 D ((coinOf t).stream H)
  | 4, e, s => Base P D e s ∧ Keyed' D e s ∧ Opened e s ∧ s.m = s.D.first s.x ∧ PhasesAre e.phases.val D (s.D.phase s.x) ∧
      ∃ t, s.D.c1 = coin1 D (t.stream H) ∧ ∃ k ∈ e.links, LinksAre k t s.pr none
  | 5, e, s => Base P D e s ∧ Keyed' D e s ∧ Opened e s ∧ (∃ t, s.D.c1 = coin1 D (t.stream H) ∧ Committed e s t) ∧
      OpenAre D {P.j} e.masks s.mw 7440 ∧ GapAre e.masks s.mw 7440 ∧ (∃ me, ErrorsAre e.error_masks P.j me 7440 ∧ Masked s P.j me) ∧
      Bigs e.iv_lk.val 16384 (co (s.cu "lk")) ∧ Bigs e.iv_fk.val 16384 (co (s.cu "fk")) ∧
      size (s.cu "lk") ≤ 3 * 2 ^ 47 ∧ size (s.cu "fk") ≤ 3 * 2 ^ 47
  | 6, e, s => Base P D e s ∧ Keyed' D e s ∧ Opened e s ∧ (∃ t, s.D.c1 = coin1 D (t.stream H) ∧ Committed e s t) ∧
      (∃ c ∈ e.challenge, ChIs c s.γ) ∧
      (e.claims.val.length = 36 ∧ ∀ c : Fin 36, Holds e.claims.val[c.val]! (modOf c) 128 1 fun _ => s.D.V (.line (.cl c))) ∧
      (e.claim_moves.val.length = 36 ∧ ∀ c : Fin 36, Holds e.claim_moves.val[c.val]! (modOf c) 128 1 fun _ => s.D.V (.tau (.cl c))) ∧
      ∃ ua ub ca cb ko, e.moves.val = ua ++ [ub, ca, cb, ko] ∧
        List.Forall₂ (fun r i => Holds r .Q3 16 6 (nth fun k => s.D.V (.tau (.ua i k)))) ua (signers D) ∧
        Holds ub .Q3 16 32 (nth fun g => s.D.V (.tau (.ub g))) ∧ Holds ca .Q3 1 1 (fun _ => s.D.V (.tau .ca)) ∧
        Holds cb .Q3 128 42 (nth fun g => s.D.V (.tau (.cb g))) ∧ Holds ko .Q2 1 1 fun _ => s.D.V (.tau (.ko 0))
  | _, _, _ => False
end Refine.MoulinBlock.Engine
