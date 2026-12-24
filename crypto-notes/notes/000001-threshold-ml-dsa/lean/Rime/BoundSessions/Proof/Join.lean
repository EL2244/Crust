import Rime.BoundSessions.Proof.ByteLaws
import Rime.BoundSessions.Proof.ExpandA.Join
import Rime.BoundSessions.Proof.Four
import Rime.BoundSessions.Proof.Sessions.Join
import Rime.BoundSessions.Proof.Sessions.Plan
import Rime.BoundSessions.Proof.Sessions.ShareCountShape
import Rime.BoundSessions.Proof.Sessions.ShareSort
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Pos)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice Fit chance_nonneg mask_le pass pos_counted pos_quantum pos_under row_sizes)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (short)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Whole

end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.isOra)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
open Rime.BoundSessions.Bound (Layers)
open Rime.Bound (Choice pass pos_under pos_counted pos_quantum row_sizes mask_le chance_nonneg)
structure Steps : Prop where
  (held : Wide.Steps) (sessions : Share.Sessions) (loosens : Loosens) (passed : Passed)
variable (H : BoundSessions.Steps) {ρ : Rime.Row} (hl : ρ ∈ allowed) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld : Fin ρ.n}
  (f : Bound.Fit C' ld) {x : Choice} (ok : x.Ok)
include H hl f ok
theorem loose_le (weak : Bool) (B) (v : Gains) (N) (p : Pos v) (b : v.Bounds Dealt.Call.isOra B) (n : Sends Dealt.Call.isOra B N) :
    (dealtGame (Share.Sg ρ W) (if weak then .weak else .released) C').chance B ≤ Bound.loose C' x weak B v N := by
  have L := H.held.top
  obtain ⟨reads, Inv, -, -, s, s'⟩ := Share.shape ρ W C'
  obtain ⟨b', -⟩ := Bound.pass L.tools ⟨(⟨0, 0, 0, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩ : Share.Above ρ W)⟩
    reads s s' b n
  have z := row_sizes ρ hl
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by have e : #C'.1 = ρ.t - 1 := C'.2; have := z.1; change #C'.1 < ρ.t; omega)
  have core := L.many ρ W C' _ _ _ ((Share.toSums C').run B) weak z.1 f.sub (L.figMasked.fewer ρ hl x.a ok.1) x.tries _ ok.2.2.2 b'
  have hb : (1 : ℝ) < x.b := by exact_mod_cast ok.2.1
  have hx := ((p 1 (Share.mine ρ N)).1 (W.qC / 2 ^ 384) (by positivity)).1
  refine (H.sessions ρ W C' weak B z.1 few v N b n x.b hb).trans ((Share.terms_mono ρ W v N hb hx (chance_nonneg _ _) core).trans ?_)
  have m : Share.maskMoment x.b ^ (Share.drawn ρ W / x.b : ℝ) ≤ _ := mask_le ok.2.1 ok.2.2.1 (Share.drawn ρ W)
  have y := Real.rpow_nonneg ((chance_nonneg _ _).trans core) (1 - 1 / x.b : ℝ)
  simp only [Share.terms, Bound.loose]
  exact add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hx) (add_le_add (Real.sqrt_le_sqrt (add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right m y) le_rfl) le_rfl) le_rfl)) le_rfl) 2)
theorem masked_le (weak : Bool) (B) (v : Gains) (N) (p : Pos v) (b : v.Bounds Dealt.Call.isOra B) (n : Sends Dealt.Call.isOra B N) :
    (dealtGame (Sg ρ W) (if weak then .weak else .released) C').chance B ≤ Bound.masked C' x weak B v N :=
  (H.loosens ρ W _ C' B).trans (loose_le H hl f ok weak _ v N p ((H.passed ρ W B).1 v b) ((H.passed ρ W B).2 N n))
omit hl f ok
theorem Bound.bound : Bound := fun ρ hl W _ _ _ f ok A v N p b n =>
  have k (c) := whole_le H.held.top (fit hl f) c A p b n (masked_le H hl f ok)
  ⟨k, (four ρ W A v N b n).trans (add_le_add (k .released) le_rfl)⟩
theorem Bound.counted_of : Counted := fun ρ hl W C' ld x f ok A q N h n =>
  bound H ρ hl W C' ld x f ok A _ N (pos_counted q) ((H.held.top.tools.meets _ _ _ _ _).1 A q h) n
theorem Bound.quantum_of : Quantum := fun ρ hl W C' ld x f ok A q d h N c n =>
  bound H ρ hl W C' ld x f ok _ _ N (pos_quantum q d h) ((H.held.top.tools.meets _ _ _ _ _).2 A q d h c) n
theorem Whole.bound : Whole.Bound := fun ρ hl W C' ld x f ok w _ _ _ N i p n =>
  have a := rows_few ρ hl
  Whole.under H.held.bytes (Whole.sound hl w i.1 i.2.2) ⟨i.1, i.2.1, a.1, i.2.2.short⟩
    (cleanMasked w a.1 a.2.1 a.2.2 i.2.2.short) (fit hl f) (Whole.few ρ W) p.1 p.2 n
    fun B u p b n => Bound.bound H ρ hl W C' ld x f ok B u N p b n
theorem Whole.each_of {P : ∀ {G} {T : Signer G} {C : Whole.Coding T}, Whole.Attacker C → Gains → Prop}
    (h : ∀ G (T : Signer G) (C : Whole.Coding T) A v, P (C := C) A v → Pos v ∧ v.Bounds Whole.Ask.isOra A) : Whole.Each P :=
  fun ρ hl W C' ld x f ok w whole A v N i p => Whole.bound H ρ hl W C' ld x f ok w whole A v N i (h _ _ _ A v p)
theorem Whole.counted_of : Whole.Counted :=
  Whole.each_of H fun _ _ _ A _ ⟨q, e, c⟩ => e ▸ ⟨pos_counted q, (H.held.top.tools.meets _ _ _ _ _).1 A q c⟩
theorem Whole.quantum_of : Whole.Quantum := Whole.each_of H fun _ _ _ _ _ ⟨F, q, d, h, e, e', c⟩ =>
  e ▸ e' ▸ ⟨pos_quantum q d h, (H.held.top.tools.meets _ _ _ _ _).2 F q d h c⟩
theorem Wide.bound : Wide.Bound := fun ρ hl W _ _ _ f ok =>
  have a := rows_few ρ hl
  ⟨fun A _ _ p n => Wide.under H.held (fit hl f) (masked_le H hl f ok) (four ρ W) A p.1 p.2 n, fun w A _ _ i p n =>
    Wide.underBoth H.held (fit hl f) (masked_le H hl f ok) (four ρ W) (Whole.sound hl w i.1 i.2.2)
      ⟨i.1, i.2.1, a.1, i.2.2.short⟩ (Whole.cleanMasked w a.1 a.2.1 a.2.2 i.2.2.short) (Whole.few ρ W) A p.1 p.2 n⟩
theorem Wide.each_of {P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P o A v → Pos v ∧ v.Bounds o A) : Wide.Each P :=
  fun ρ hl W C' ld x f ok => let t := Wide.bound H ρ hl W C' ld x f ok
    ⟨fun A v N p => t.1 A v N (h _ _ _ _ _ A v p), fun w A v N i p => t.2 w A v N i (h _ _ _ _ _ A v p)⟩
theorem Wide.counted_of : Wide.Counted :=
  Wide.each_of H fun _ _ _ _ _ A _ ⟨q, e, c⟩ => e ▸ ⟨pos_counted q, (H.held.top.tools.meets _ _ _ _ _).1 A q c⟩
theorem Wide.quantum_of : Wide.Quantum := Wide.each_of H fun _ _ _ _ _ _ _ ⟨F, q, d, h, e, e', c⟩ =>
  e ▸ e' ▸ ⟨pos_quantum q d h, (H.held.top.tools.meets _ _ _ _ _).2 F q d h c⟩
end Rime.BoundSessions
