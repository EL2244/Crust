import Rime.Estimates.Proof.Bound.RowLead
import Rime.Estimates.Repair.Proof.Bound.Route
import Rime.Estimates.Repair.Proof.MsisShape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
structure Shapes : Prop where
  shown : Shown.Shape
  profiles : Rest.Core.Profiles
  many : ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) j, 1 ≤ j → let L := Rest.Core.Many.toIdeal C'
    ∃ ans, L.Reads Rest.Sums.Call.isOra Rest.Core.Call.isOra (fun _ => ()) ans id ∧
      L.Steps Rest.Sums.Call.isOra (Sum.elim Rest.Core.Call.isOra fun _ => true) (fun _ => True) 0 ∧
      L.Steps Rest.Sums.Call.isOra (onBelow (!Rest.Core.Call.isOra ·)) (fun _ => True) (max 1 ρ.K) ∧
      Coded Rest.Sums.Call.isOra Rest.Core.Call.isOra ans j
  ends : ∀ t j, 1 ≤ j → Coded (Rest.Core.Call.isOra (t := t)) (fun _ => false) (fun d x => lower (Rest.Core.reading d x)) j ∧
    Coded (Rest.Core.Call.isOra (t := t)) (fun _ => true) (fun d x => Rest.Core.upper (Rest.Core.reading d x)) j
variable (ls : Lasts) (sh : Shapes) {ok : Clause}
theorem leads_dealt {p : Route} (hp : p.Holds) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) :
    Leads (p.S.toDealt T C' ld r) Call.isOra Dealt.Call.isOra (fun s => p.data T C' ld s.2.2) (p.fits ld) (max · (p.width G))
      (p.own G w) 1 (p.width G) True p.codes := by
  obtain ⟨-, _, Inv, a, b, c, -, d, e⟩ := hp.shape G T C' ld w r h
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨e, fun y hy => ?_⟩⟩
  cases y with
  | s x => exact ⟨.ora (.s x), rfl, rfl⟩
  | f y => exact ⟨.ora (.f y), rfl, rfl⟩
  | _ => cases hy
section
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {j : ℕ} (hj : 2 ≤ j)
include hj
include sh in
theorem leads_shown : Leads (Shown.toShown C') Dealt.Call.isOra Rest.Dealt.Call.isOra (fun _ => ()) (fun _ => True) (max · 1) 8
    (ρ.n + 1) j True ok :=
  let ⟨a, b, c, d, e⟩ := sh.shown ρ W C'
  ⟨_, _, a, b, c, fun _ _ => trivial, fun _ => ⟨coded_if (d j (by omega)), e⟩⟩
export Rime.Estimates.Bound (leads_sums)
include sh in
theorem leads_many : Leads (Rest.Core.Many.toIdeal C') Rest.Sums.Call.isOra Rest.Core.Call.isOra (fun _ => ()) (fun _ => True) id 0
    (max 1 ρ.K) j True ok := by
  obtain ⟨_, a, c, d, e⟩ := sh.many ρ W C' j (by omega)
  refine ⟨_, _, a, c, d, fun _ _ => trivial, fun _ => ⟨coded_if e, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
end
export Rime.Estimates.Bound (written)
include ls sh in
theorem made_grid (F : Rest.Core.Frame) (w) {j : ℕ} (hj : 2 ≤ j) : Made (Rest.Core.toGrid F w) Rest.Core.Call.isOra (fun _ => false)
    (fun s => (s.g, s.set)) (Written (8 * F.na)) (fun _ => 1) (9 * (F.tries + 1)) j True ok :=
  let ⟨a, b, _⟩ := sh.profiles F w
  ⟨_, _, a, by convert b using 1; funext y; rcases y with y | y; exacts [y.elim, rfl], fun _ => written,
    fun _ => added_of ls (by omega) (sh.ends F.t j (by omega)).1⟩
include ls sh in
theorem made_sis (F : Rest.Core.Frame) {j : ℕ} (hj : 2 ≤ j) : Made (Rest.Core.toSis F) Rest.Core.Call.isOra (fun _ => true)
    (fun s => (s.g, s.set)) (Written F.na) id (16 * (F.tries + 1)) j True ok :=
  let ⟨_, _, a, b⟩ := sh.profiles F .unset
  ⟨_, _, a, (show (Sum.elim (fun _ => true) fun _ => true) = fun _ : Bytes ⊕ Empty => true from funext fun | .inl _ | .inr _ => rfl) ▸ b,
    fun _ h => one_mul F.na ▸ written h, fun _ => added_of ls (by omega) (sh.ends F.t j (by omega)).2⟩
include ls in
theorem made_msis {G : Setting} (T : Signer G) (C' : PieceSet G) {w j : ℕ} (hj : 2 ≤ j)
    (h : ∀ g a room x s, Law.Calls (fun _ => true) (T.step g a room x s) w) :
    Made (Sess.toMsis T C') Dealt.Call.isOra (fun _ => true) (fun _ => ()) (fun _ => True) (max · 1) (max w (G.n * (G.n + 1))) j True ok :=
  let ⟨a, b⟩ := Sess.msisShape G T C' w h
  ⟨_, _, a, b, fun _ _ => trivial, fun _ => added_of ls (by omega) (Sess.msisCodes j hj G T)⟩
end Rime.Estimates.Repair.Bound
