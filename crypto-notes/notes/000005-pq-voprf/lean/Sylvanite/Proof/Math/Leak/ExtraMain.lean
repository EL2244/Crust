import Sylvanite.Proof.Math.Leak.ExtraSim
import Sylvanite.Proof.Math.Leak.ExtraIdeal
import Sylvanite.Proof.Math.Final.AverageRom
/-! The claims carry over to `S.addLeak E`. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Tell

theorem told_addLeak {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {ok}
    {E : View → Comp Q R (Leak → Leak')} (S : Scheme Q R Leak) (hM : M.Pointwise ok)
    (hE : ∀ H, ok H → ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v)) (good) :
    Told E ((S.addLeak E).play good M) (S.addLeak E) (S.play good M) S :=
  ⟨told_servers hM hE good, told_omu hM hE good, told_popriv1 hM hE good, told_pw hM hE good,
    told_clients hM hE good, told_verif hM hE good, told_uniq hM hE good, told_key hM hE good,
    told_priv hM hE good, told_popriv2 hM hE good, told_batch hM hE good,
    fun lim m => told_unlink hM hE good lim _ m⟩

/-- The programs compute functions of the hash function, and hash on heavy views only. -/
structure Completes {Leak Leak' : Type} (E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')) (c : ℕ) :
    Prop where
  det : ∀ H, ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v)
  light : ∀ v, v.weight = 0 → ∃ f, E v = pure f
  cost : ∀ v, (E v).QBound (c * v.weight)

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Leak Leak' : Type}
  {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {c : ℕ} (hE : Completes E c)
  {S : Scheme Bytes (RB Bytes Block) Leak} {X : S.ClientSim} {L : S.Last} {Y C}
  {red : Reductions Z Leak} {k : Numbers} {good}
include hE

theorem Secure.addLeak (h : Secure (S.play good Rom) S X L Y C red k) :
    SecureAt c ((S.addLeak E).play good Rom) (S.addLeak E) (X.addLeak E) (L.addLeak E) (Y.addLeak E) C k
      (red.told S E) := by
  have M : Rom.Pointwise _ := Model.Pointwise.rom
  have d := fun H (_ : True) => hE.det H
  have t := told_addLeak S M d good
  exact {
    laws H := have ⟨_, e⟩ := hE.det H; have ⟨a, b, c, d, f⟩ := h.laws H
      ⟨a.addLeak e, b.addLeak e, c.addLeak e, d.addLeak e, fun sk t x => (snd_completed e _ _).trans (f sk.1 t x)⟩
    omu A n T a b c d e w := have := h.omu _ _ T (within_srv hE.cost a) b c d e w
      ⟨(t.omu A).trans_le this.1, this.2⟩
    poprf A n T a b w := by
      have := h.poprf _ (n.told c) T (within_first hE.cost a) b w
      refine ⟨le_of_eq_of_le ?_ this.1, this.2⟩
      rw [ideal_toldFirst Y hE.light]
      exact congrArg (fun x : PMF Bool => gap (x true) _) (real_toldFirst M d A)
    omuAll A n T a b w := have := h.omuAll _ (n.told c) T (within_srv hE.cost a) b w
      ⟨(t.omu A).trans_le this.1, this.2⟩
    password g p A n T a b w := have := h.password g p _ (n.told c) T (within_pw hE.cost a) b w
      ⟨(t.pw g p A).trans this.1, this.2⟩
    popriv1 A n T a w := by rw [t.popriv1, t.popriv1]; exact h.popriv1 _ (n.told c) T (within_pop1 hE.cost a) w
    priv A n T a w := by rw [t.priv, t.priv]; exact h.priv _ (n.told c) T (within_sides hE.cost a) w
    sim lim A n T a w := by
      rw [t.clients, simulated_told M d]; exact h.sim lim _ (n.told c) T (within_env hE.cost a) w
    key A n T a w := (t.key A).trans_le (h.key _ (n.told c) T (within_env hE.cost a) w) }

theorem Verifiable.addLeak (h : Verifiable (S.play good Rom) S X k) :
    VerifiableAt c ((S.addLeak E).play good Rom) (S.addLeak E) (X.addLeak E) k := by
  have M : Rom.Pointwise _ := Model.Pointwise.rom
  have d := fun H (_ : True) => hE.det H
  have t := told_addLeak S M d good
  exact {
    verif R A n T a w := (t.verif R A).trans_le (h.verif R _ (n.told c) T (within_env hE.cost a) w)
    uniq R A n T a w := (t.uniq R A).trans_le (h.uniq R _ (n.told c) T (within_env hE.cost a) w)
    exact R A n T a w := by
      rw [t.clients, simulated_told M d]; exact h.exact R _ (n.told c) T (within_env hE.cost a) w
    popriv2 R A n T a w := by rw [t.popriv2, t.popriv2]; exact h.popriv2 R _ (n.told c) T (within_pop2 hE.cost a) w
    batch R m b b' A n T x y a w := by
      rw [t.batch _ _ _ _ x, t.batch _ _ _ _ y]; exact h.batch R m b b' _ (n.told c) T x y (within_batch hE.cost a) w
    unlink R m D len A n T x a w :=
      (t.unlink R m D len A x).trans_le (h.unlink R m D len _ (n.told c) T x (within_unlink hE.cost a) w) }

end Sylvanite.Final
