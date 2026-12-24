import Rime.Mldsa87.Masked.Proof.Bound.RowBase
import Rime.Mldsa87.Masked.Proof.Box.Built
import Rime.Mldsa87.Masked.Proof.Box.Code
import Rime.Mldsa87.Masked.Proof.MsisShape
import Rime.Mldsa87.Masked.Proof.Sessions.CountShape
import Rime.Mldsa87.Masked.Proof.Sessions.Sort
import Rime.Mldsa87.Proof.KeyGeneration.EndCode
import Rime.Mldsa87.Proof.KeyGeneration.EndShapeTop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
variable (tl : Tools) (ls : Hop.Lasts)
theorem two_le_width (G : Setting) : 2 ≤ width G := le_max_left ..
include tl in
theorem leads_dealt {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) (adds : Prop) :
    Leads (toDealt T C' ld r) Call.isOra Dealt.Call.isOra (·.2.1.data) (·.Fits ld) (max · (width G))
      (work G w * (work G w + width G + 1)) 1 (width G) adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Shape.profiled tl G T C' ld w r h
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨Sort.coded T C' ld le_rfl, fun y hy => ?_⟩⟩
  cases y with
  | s x => exact ⟨.ora (.s x), rfl, rfl⟩
  | f y => exact ⟨.ora (.f y), rfl, rfl⟩
  | _ => cases hy
theorem leads_sums {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    Leads (Share.toSums C') Dealt.Call.isOra Sums.Call.isOra (·.cells) (Cells W.qC) (max · 2) (Share.work ρ) 2 j adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Share.shape ρ W C'
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨Share.coded ρ W j hj, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
theorem leads_many {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    Leads (Core.Many.toIdeal C') Sums.Call.isOra Core.Call.isOra (fun _ => ()) (fun _ => True) id 0 (max 1 ρ.K) j adds := by
  obtain ⟨a, c, d⟩ := Core.passing ρ W C'
  refine ⟨_, _, a, c, d, fun _ _ => trivial, fun _ => ⟨(Core.coded j (by omega)).1 ρ W, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
theorem written {F : Core.Frame} {k : ℕ} {s : Core.State} (h : Core.Small F k s) : Written (k * F.na) (s.g, s.set) :=
  ⟨h.1, h.2.1.trans (by exact_mod_cast Nat.mul_le_mul_left k h.2.2)⟩
include ls in
theorem made_key (F : Core.Frame) (w) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) : Made (Core.toKey F w) Core.Call.isOra (fun _ => false)
    (fun s => (s.g, s.set)) (Written (8 * F.na)) (fun _ => 1) (9 * (F.tries + 1)) j adds :=
  let ⟨a, b, _⟩ := Core.profiles F w
  ⟨_, _, a, by convert b using 1; funext y; rcases y with y | y; exacts [y.elim, rfl], fun _ => written,
    fun _ => added_of ls (by omega) ((Core.coded j (by omega)).2 F.t).1⟩
include ls in
theorem made_sis (F : Core.Frame) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) : Made (Core.toSis F) Core.Call.isOra (fun _ => true)
    (fun s => (s.g, s.set)) (Written F.na) id (16 * (F.tries + 1)) j adds :=
  let ⟨_, _, a, b⟩ := Core.profiles F .unset
  ⟨_, _, a, (show (Sum.elim (fun _ => true) fun _ => true) = fun _ : Bytes ⊕ Empty => true from funext fun | .inl _ | .inr _ => rfl) ▸ b,
    fun _ h => one_mul F.na ▸ written h,
    fun _ => added_of ls (by omega) ((Core.coded j (by omega)).2 F.t).2⟩
include ls in
theorem made_msis {G : Setting} (T : Signer G) (C' : PieceSet G) {w j : ℕ} (hj : 2 ≤ j)
    (h : ∀ g a room x s, Law.Calls (fun _ => true) (T.step g a room x s) w) (adds : Prop) :
    Made (Sess.toMsis T C') Dealt.Call.isOra (fun _ => true) (fun _ => ()) (fun _ => True) (max · 1) w j adds :=
  let ⟨a, b⟩ := Sess.msis_shape G T C' w h
  ⟨_, _, a, b, fun _ _ => trivial, fun _ => added_of ls (by omega) (Sess.msis_coded hj G T)⟩
theorem made_signer (L : Scheme) {ι : Type} [Fintype ι] (i : ι) (j : ℕ) : Made (toSigner L i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 j False := by
  refine ⟨fun _ _ => .ret none, fun _ => True, ⟨nofun, nofun⟩, ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩
  simp only [toSigner]
  split
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
end Rime.Mldsa87.MaskedForm.Bound
