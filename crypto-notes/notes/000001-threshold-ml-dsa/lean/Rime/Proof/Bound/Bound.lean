import Rime.Proof.Bound.Fit
import Rime.Proof.Bound.Mask
import Rime.Proof.Bound.Statement
import Rime.Proof.FewerAttempts.Numbers
import Rime.Proof.OpenSessions.Join
import Rime.Proof.Sessions.Sort
open Rime.Constants Rime.Recorded
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Keygen
structure Layers : Prop where
  (tools : Tools) (key : Keygen.Bound solvers) (grows : Grows solvers) (profiled : Profiled) (opened : Sess.Bound) (two : Sess.Two)
  (tries : Sess.TriesShape) (masked : Share.Sessions) (sums : Share.Shape) (one : Core.Single.BoundOpen) (many : Core.Many.BoundMasked)
  (figOpen : HoldsOpen) (figMasked : HoldsMasked) (fourOpen : Open) (fourMasked : Masked)
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem chance_nonneg (Γ : Game I R α) (A) : 0 ≤ Γ.chance A := ENNReal.toReal_nonneg
theorem pass (T : Tools) {L : Layer I R α I' R' α'} {o o' D Inv w m N A} {data : L.σ → D} {ans c} {v : Gains} (ne : Nonempty L.σ)
    (p : L.Reads o o' data ans c) (s : L.Steps o (onBelow o') Inv w) (s' : L.Steps o (onBelow (!o' ·)) Inv m) (b : v.Bounds o A)
    (n : Sends o A N) : (v.under c (w * (N + 2))).Bounds o' (L.run A) ∧ Sends o' (L.run A) (m * (N + 2)) :=
  have P := T.passes _ _ _ _ _ _ _ _ L o o' c (T.solves _ _ _ _ _ _ _ _ _ L o o' data ans c p).1
  ⟨P.1 ne A v _ ((T.owns _ _ _ _ _ _ _ _ L o _ A N n).1 Inv w s) b, P.2.1 A _ ((T.owns _ _ _ _ _ _ _ _ L o _ A N n).1 Inv m s')⟩
end
variable (H : Layers)
include H
theorem whole_le {G : Setting} {T : Signer G} {w C' ld} (f : Keygen.Fit T C' ld w) (c : Win) (A : Attacker T) {v : Gains} {N rest}
    (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N)
    (h : ∀ weak B v N, Pos v → v.Bounds Dealt.Call.isOra B → Sends Dealt.Call.isOra B N →
      (dealtGame T (if weak then .weak else .released) C').chance B ≤ rest weak B v N) :
    (game T c).chance A ≤ whole solvers T w c C' ld A v N rest := by
  refine (H.key G T c C' ld w A v N f p b n).trans (H.grows G T c C' ld w A v N _ _ p fun r _ => ?_)
  obtain ⟨reads, Inv, -, -, s, s'⟩ := H.profiled G T C' ld w r f
  obtain ⟨b', n'⟩ := pass H.tools ⟨(⟨fun _ => none, none, [], [], [], none, none, [], fun _ => T.empty, []⟩,
    Data.box T ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (G.W.identity.gen 0).1)⟩ reads s s' b n
  rw [one_mul] at n'
  have k (weak : Bool) := h weak _ _ _ (pos_under p _ _) b' n'
  change (dealtGame T c C').chance ((toDealt T C' ld r).run A) ≤ _
  cases c with
  | weak => simpa using k true
  | released => simpa using k false
  | strong => exact (H.two G T C' _).trans (add_le_add (by simpa using k false) (by simp))
theorem opened_le {ℓ : Line} (hl : ℓ ∈ lines) {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld} (f : Fit C' ld) {x : Choice} (ok : x.Ok)
    (weak : Bool) (B) (v : Gains) (N) (p : Pos v) (b : v.Bounds Dealt.Call.isOra B) (n : Sends Dealt.Call.isOra B N) :
    (dealtGame (Open.signer ℓ W) (if weak then .weak else .released) C').chance B ≤ opened C' x weak B v N := by
  obtain ⟨reads, Inv, -, -, s, s'⟩ := H.tries ℓ W C'
  obtain ⟨b', -⟩ := pass H.tools ⟨Sess.State.start 0 0 0 fun _ => (W.identity.gen 0).1⟩ reads s s' b n
  have z := line_sizes ℓ hl
  have e : decide ((if weak then Win.weak else .released) = .weak) = weak := by cases weak <;> simp
  have core := H.one ℓ W _ _ _ _ ((Sess.toTries C').run B) weak (H.figOpen ℓ hl x.a ok.1) x.tries _ ok.2.2.2 b'
  have hx := ((p 1 (Sess.work ℓ * (N + 2))).1 (Sess.seedCount W / 2 ^ 384) (by positivity)).1
  refine (H.opened ℓ W C' _ B ⟨f.sub, z.2.2.1, z.2.1⟩ (by cases weak <;> simp) v N b n).trans ?_
  rw [e]
  refine (Sess.rises ℓ W C' _ v N B _ _ hx core).trans ?_
  have vd := void_le hl
  simp only [Sess.terms, opened, e]
  refine add_le_add (le_of_eq (by cases weak <;> simp)) (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hx) ?_ 2)
  have : Sess.void ℓ ^ 2 ≤ void ^ 2 := pow_le_pow_left₀ vd.1 vd.2 2
  unfold mark
  gcongr
theorem masked_le {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Fit C' ld) {x : Choice} (ok : x.Ok)
    (weak : Bool) (B) (v : Gains) (N) (p : Pos v) (b : v.Bounds Dealt.Call.isOra B) (n : Sends Dealt.Call.isOra B N) :
    (dealtGame (Masked.signer ρ W) (if weak then .weak else .released) C').chance B ≤ masked C' x weak B v N := by
  obtain ⟨reads, Inv, -, -, s, s'⟩ := H.sums ρ W C'
  obtain ⟨b', -⟩ := pass H.tools ⟨(⟨0, 0, 0, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩ : Share.Above ρ W)⟩
    reads s s' b n
  have z := row_sizes ρ hl
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by have e : #C'.1 = ρ.t - 1 := C'.2; have := z.1; change #C'.1 < ρ.t; omega)
  have core := H.many ρ W C' _ _ _ ((Share.toSums C').run B) weak z.1 f.sub (H.figMasked.fewer ρ hl x.a ok.1) x.tries _ ok.2.2.2 b'
  have hb : (1 : ℝ) < x.b := by exact_mod_cast ok.2.1
  have hx := ((p 1 (Share.mine ρ N)).1 (W.qC / 2 ^ 384) (by positivity)).1
  refine (H.masked ρ W C' weak B z.1 few v N b n x.b hb).trans ((Share.terms_mono ρ W v N hb hx (chance_nonneg _ _) core).trans ?_)
  have m := mask_le ok.2.1 ok.2.2.1 (Share.drawn ρ W)
  have y := Real.rpow_nonneg ((chance_nonneg _ _).trans core) (1 - 1 / x.b : ℝ)
  simp only [Share.terms, masked]
  exact add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hx) (add_le_add (Real.sqrt_le_sqrt (add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right m y) le_rfl) le_rfl) le_rfl)) le_rfl) 2)
theorem bound : Bound := by
  refine ⟨fun ℓ hl W C' ld x f ok A v N p b n => ?_, fun ρ hl W C' ld x f ok A v N p b n => ?_⟩
  · have k (c) := whole_le H (fitOpen hl f) c A p b n (opened_le H hl f ok)
    exact ⟨k, (H.fourOpen ℓ W A).trans (k .released)⟩
  · have k (c) := whole_le H (fitMasked hl f) c A p b n (masked_le H hl f ok)
    exact ⟨k, (H.fourMasked ρ W A v N b n).trans (add_le_add (k .released) le_rfl)⟩
theorem counted_of : Counted :=
  ⟨fun ℓ hl W C' ld x f ok A q N h n => (bound H).1 ℓ hl W C' ld x f ok A _ N (pos_counted q) ((H.tools.meets _ _ _ _ _).1 A q h) n,
    fun ρ hl W C' ld x f ok A q N h n => (bound H).2 ρ hl W C' ld x f ok A _ N (pos_counted q) ((H.tools.meets _ _ _ _ _).1 A q h) n⟩
theorem quantum_of : Quantum :=
  ⟨fun ℓ hl W C' ld x f ok A q d h N c n =>
      (bound H).1 ℓ hl W C' ld x f ok _ _ N (pos_quantum q d h) ((H.tools.meets _ _ _ _ _).2 A q d h c) n,
    fun ρ hl W C' ld x f ok A q d h N c n =>
      (bound H).2 ρ hl W C' ld x f ok _ _ N (pos_quantum q d h) ((H.tools.meets _ _ _ _ _).2 A q d h c) n⟩
omit H in
theorem host : Host := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
end Rime.Bound
