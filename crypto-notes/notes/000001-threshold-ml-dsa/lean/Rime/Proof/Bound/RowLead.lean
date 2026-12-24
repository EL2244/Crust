import Rime.Proof.Bound.RowBase
import Rime.Proof.Bound.Statement.Rows
import Rime.Proof.Box.Built
import Rime.Proof.Box.Code
import Rime.Proof.KeyGeneration.EndCode
import Rime.Proof.KeyGeneration.EndShapeTop
import Rime.Proof.OpenSessions.Code
import Rime.Proof.OpenSessions.Shape
import Rime.Proof.OpenSessions.TriesShape
import Rime.Proof.Sessions.CountShape
import Rime.Proof.Sessions.Sort
open Common.Hop
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable (tl : Tools) (ls : Lasts)
theorem two_le_width (G : Setting) : 2 ≤ width G := le_max_left ..
include tl in
theorem leads_dealt {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) (adds : Prop) :
    ShapedAbove (toDealt T C' ld r) Call.isOra Dealt.Call.isOra (·.2.1.data) (·.Fits ld) (max · (width G))
      (work G w * (work G w + width G + 1)) 1 (width G) adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Shape.profiled tl G T C' ld w r h
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨Sort.coded T C' ld le_rfl, fun y hy => ?_⟩⟩
  cases y with
  | s x => exact ⟨.ora (.s x), rfl, rfl⟩
  | f y => exact ⟨.ora (.f y), rfl, rfl⟩
  | _ => cases hy
theorem leads_tries {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    ShapedAbove (Sess.toTries C') Dealt.Call.isOra Tries.Call.isOra (·.kept.cells) (Cells ((ℓ.K + 5) * W.qC)) (max · 2)
      (Sess.work ℓ) (2 ^ ℓ.n) j adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Sess.triesShape ℓ W C'
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨(Sess.codes_hold j hj).1 ℓ W, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
theorem leads_sums {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    ShapedAbove (Share.toSums C') Dealt.Call.isOra Sums.Call.isOra (·.cells) (Cells W.qC) (max · 2) (Share.work ρ) 2 j adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Share.shape ρ W C'
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨Share.coded ρ W j hj, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
theorem leads_single (ℓ : Line) (W : World ℓ.n) (mark) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    ShapedAbove (Core.Single.toIdeal ℓ W mark) Tries.Call.isOra Core.Call.isOra (fun _ => ()) (fun _ => True) id 0 (max 1 ℓ.K) j adds := by
  obtain ⟨a, c, d⟩ := Core.passing.1 ℓ W mark
  refine ⟨_, _, a, c, d, fun _ _ => trivial, fun _ => ⟨(Core.coded j (by omega)).1 ℓ, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
theorem leads_many {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    ShapedAbove (Core.Many.toIdeal C') Sums.Call.isOra Core.Call.isOra (fun _ => ()) (fun _ => True) id 0 (max 1 ρ.K) j adds := by
  obtain ⟨a, c, d⟩ := Core.passing.2 ρ W C'
  refine ⟨_, _, a, c, d, fun _ _ => trivial, fun _ => ⟨(Core.coded j (by omega)).2.1 ρ W, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
theorem written {F : Core.Frame} {k : ℕ} {s : Core.State} (h : Core.Small F k s) : Written (k * F.na) (s.g, s.set) :=
  ⟨h.1, h.2.1.trans (by exact_mod_cast Nat.mul_le_mul_left k h.2.2)⟩
include ls in
theorem made_key (F : Core.Frame) (w) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) : Shaped (Core.toKey F w) Core.Call.isOra (fun _ => false)
    (fun s => (s.g, s.set)) (Written (8 * F.na)) (fun _ => 1) (9 * (F.tries + 1)) j adds :=
  let ⟨a, b, _⟩ := Core.profiles F w
  ⟨_, _, a, by convert b using 1; funext y; rcases y with y | y; exacts [y.elim, rfl], fun _ => written,
    fun _ => added_of ls (by omega) ((Core.coded j (by omega)).2.2 F.t).1⟩
include ls in
theorem made_sis (F : Core.Frame) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) : Shaped (Core.toSis F) Core.Call.isOra (fun _ => true)
    (fun s => (s.g, s.set)) (Written F.na) id (16 * (F.tries + 1)) j adds :=
  let ⟨_, _, a, b⟩ := Core.profiles F .unset
  ⟨_, _, a, (show (Sum.elim (fun _ => true) fun _ => true) = fun _ : Bytes ⊕ Empty => true from funext fun | .inl _ | .inr _ => rfl) ▸ b,
    fun _ h => one_mul F.na ▸ written h,
    fun _ => added_of ls (by omega) ((Core.coded j (by omega)).2.2 F.t).2⟩
include ls in
theorem made_msis {G : Setting} (T : Signer G) (C' : PieceSet G) {w j : ℕ} (hj : 2 ≤ j)
    (h : ∀ g a room x s, Law.Calls (fun _ => true) (T.step g a room x s) w) (adds : Prop) :
    Shaped (Sess.toMsis T C') Dealt.Call.isOra (fun _ => true) (fun _ => ()) (fun _ => True) (max · 1) w j adds :=
  let ⟨a, b⟩ := Sess.otherShapes.2.2 G T C' w h
  ⟨_, _, a, b, fun _ _ => trivial, fun _ => added_of ls (by omega) ((Sess.codes_hold j hj).2 G T)⟩
theorem made_streams (ℓ : Line) (W : World ℓ.n) (weak : Bool) (j : ℕ) : Shaped (Sess.toStreams ℓ W weak) Tries.Call.isOra (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) (16 * ℓ.K + 7) j False :=
  let ⟨a, b, _⟩ := Sess.otherShapes.2.1 ℓ W weak
  ⟨_, _, a, b, fun _ _ => trivial, False.elim⟩
theorem leads_forge {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (j : ℕ) : ShapedAbove (Sess.toForge C') Dealt.Call.isOra
    (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) (Sess.work ℓ) 1 j False :=
  let ⟨a, b, c⟩ := Sess.otherShapes.1 ℓ W C'
  ⟨_, _, a, b, c, fun _ _ => trivial, False.elim⟩
theorem made_signer (L : Scheme) {ι : Type} [Fintype ι] (i : ι) (j : ℕ) : Shaped (toSigner L i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 j False := by
  refine ⟨fun _ _ => .ret none, fun _ => True, ⟨nofun, nofun⟩, ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩
  simp only [toSigner]
  split
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
end Rime.Bound
