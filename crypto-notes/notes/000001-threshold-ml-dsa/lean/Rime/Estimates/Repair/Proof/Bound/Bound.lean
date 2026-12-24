import Rime.Estimates.Proof.Bound.Bound
import Rime.Estimates.Proof.Bound.Mask
import Rime.Estimates.Proof.Sessions.Sort
import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Bound.Route
import Rime.Estimates.Repair.Proof.Statement
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
structure Layers : Prop where
  (tools : Tools) (two : Sess.Two) (shows : Shown.Shows) (passed : Shown.Passed) (masked : Rest.Share.Sessions)
  (sums : Rest.Share.Shape) (many : Rest.Core.Many.BoundFlags) (fig : Figs.HoldsFlags) (four : Recorded.Masked)
section
export Rime.Estimates.Bound (chance_nonneg pass)
end
variable (H : Layers) {r : Route} (K : r.Holds)
include H
include K in
theorem whole_le {G : Setting} {T : Signer G} {w C' ld} (f : Keygen.Fit T C' ld w) (c : Win) (A : Attacker T) {v : Gains} {N rest}
    (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N)
    (h : ∀ weak B v N, Pos v → v.Bounds Dealt.Call.isOra B → Sends Dealt.Call.isOra B N →
      (dealtGame T (if weak then .weak else .released) C').chance B ≤ rest weak B v N) :
    (game T c).chance A ≤ whole r T w c C' ld A v N rest := by
  refine (K.key G T c C' ld w A v N f p b n).trans (K.grows G T c C' ld w A v N _ _ p fun i _ => ?_)
  obtain ⟨ne, _, Inv, reads, -, -, s, s', -⟩ := K.shape G T C' ld w i f
  obtain ⟨b', n'⟩ := pass H.tools ne reads s s' b n
  rw [one_mul] at n'
  have k (weak : Bool) := h weak _ _ _ (pos_under p _ _) b' n'
  cases c with
  | weak => simpa using k true
  | released => simpa using k false
  | strong => exact (H.two G T C' _).trans (add_le_add (by simpa using k false) (by simp))
theorem masked_le {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Fit C' ld) {x : Choice} (ok : x.Ok)
    (weak : Bool) (B) (v : Gains) (N) (p : Pos v) (b : v.Bounds Rest.Dealt.Call.isOra B) (n : Sends Rest.Dealt.Call.isOra B N) :
    (Rest.dealtGame (Rest.Masked.signer ρ W) (if weak then .weak else .released) C').chance B ≤ masked C' x weak B v N := by
  obtain ⟨reads, Inv, -, -, s, s'⟩ := H.sums ρ W C'
  obtain ⟨b', -⟩ := pass H.tools
    ⟨(⟨0, 0, 0, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩ : Rest.Share.Above ρ W)⟩ reads s s' b n
  have z := row_sizes ρ hl
  have core := H.many ρ W C' _ _ _ ((Rest.Share.toSums C').run B) weak z.1 f.sub (H.fig ρ hl x.a ok.1) x.tries _ ok.2.2.2 b'
  have hb : (1 : ℝ) < x.b := by exact_mod_cast ok.2.1
  have hx := ((p 1 (Rest.Share.mine ρ N)).1 (W.qC / 2 ^ 384) (by positivity)).1
  refine (H.masked ρ W C' weak B z.1 (few hl f) v N b n x.b hb).trans
    ((Rest.Share.terms_mono ρ W v N hb hx (chance_nonneg _ _) core).trans ?_)
  have m := mask_le ok.2.1 ok.2.2.1 (Rest.Share.drawn ρ W)
  have y := Real.rpow_nonneg ((chance_nonneg _ _).trans core) (1 - 1 / x.b : ℝ)
  simp only [Rest.Share.terms, masked]
  exact add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hx) (add_le_add (Real.sqrt_le_sqrt (add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right m y) le_rfl) le_rfl) le_rfl)) le_rfl) 2)
include K
theorem bound : Bound r := fun ρ hl W C' ld x f ok A v N p b n => by
  have z := row_sizes ρ hl
  have k (c) : (game _ c).chance A ≤ termsFlags r C' x c ld A v N := whole_le H K (fitFlags hl f) c A p b n fun weak B v N p b n =>
    have s := H.passed ρ W C' B N n
    (H.shows ρ W C' _ B z.1 z.2.1 f.sub).trans (masked_le H hl f ok weak _ _ N (pos_under p _ _) (s.1 v b) s.2)
  exact ⟨k, (H.four ρ W A v N b n).trans (add_le_add (k .released) le_rfl)⟩
theorem counted_of : Counted r := fun ρ hl W C' ld x f ok A q N h n =>
  bound H K ρ hl W C' ld x f ok A _ N (pos_counted q) ((H.tools.meets _ _ _ _ _).1 A q h) n
theorem quantum_of : Quantum r := fun ρ hl W C' ld x f ok A q d h N c n =>
  bound H K ρ hl W C' ld x f ok _ _ N (pos_quantum q d h) ((H.tools.meets _ _ _ _ _).2 A q d h c) n
omit H K in
theorem host : Host := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
end Rime.Estimates.Repair.Bound
