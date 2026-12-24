import Rime.Proof.Bound.Fit
import Rime.Proof.Costs.Box
import Rime.Proof.Costs.Size
import Rime.Proof.Lists.Shape
import Rime.Proof.OpenSessions.Shape
import Rime.Proof.Sessions.CountShape
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
variable {I Q α I' Q' α' I'' Q'' α'' D : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem profile_of {L : Layer I R α I' R' α'} {o o'} {data : L.σ → D} {ans c} (h : L.Reads o o' data ans c) : L.Profile o o' c :=
  (tools.solves _ _ _ _ _ _ _ _ _ L o o' data ans c h).1
theorem profile_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o'' c c'} (h : L.Profile o o' c)
    (h' : L'.Profile o' o'' c') : (L.comp L').Profile o o'' fun k => c (c' k) :=
  (tools.passes _ _ _ _ _ _ _ _ L o o' c h).2.2 _ _ _ _ L' o'' c' h'
def Covered (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (c : ℕ → ℕ) (n : ℕ) : Prop :=
  L.Profile o o' c ∧ Free L o (every o') n
theorem Covered.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o'' c c' n n'} (h : Covered L o o' c n)
    (h' : Covered L' o' o'' c' n') (one : c' 1 ≤ 1) : Covered (L.comp L') o o'' (fun k => c (c' k)) (n + n') :=
  ⟨profile_comp h.1 h'.1, (free_comp h.2 (rate_of h'.1 one le_rfl) (by rw [low_every]; exact h'.2)).mono (by omega)⟩
theorem spent (key : KeyOwn) {G : Setting} {T : Signer G} {C' ld w r} {cost : T.Req → ℕ} (fit : Keygen.Fit T C' ld w)
    (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x))
    {L : Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output I' R' α'} {o' c k n₀ b v l} (h : Covered L Dealt.Call.isOra o' c n₀)
    (hk : c 1 ≤ k) (one : 1 ≤ k) (e : n₀ ≤ b * G.W.qOff + 3 * v * G.W.qC + l + 16) :
    Spent C' ld r cost ((toDealt T C' ld r).comp L) o' (total G k b v l) := by
  have u A n (a : Costs C' ld r cost A n) : ((toDealt T C' ld r).comp L).Own Call.isOra (every o') A (total G k b v l n) :=
    fun i => Pass.spends_up (own_comp (key G T C' ld w r cost fit hc A n a) (rate_of h.1 hk one) (by rw [low_every]; exact h.2) i)
      (by unfold total; omega) fun _ _ _ p q => Pass.mine_mono p (by omega)
  exact ⟨u, fun _ _ _ _ fits i A _ _ _ n rd hA a => live_of_own fits i A rd hA (u _ n a)⟩
theorem paid_key (F : Core.Frame) (w) : Covered (Core.toKey F w) Core.Call.isOra (fun _ => false) (fun _ => 1) (9 * ((F.tries + 1) * F.na) + 16) :=
  ⟨profile_of (Core.profiles F w).1, (boxFree.2.2 F).1 w⟩
theorem paid_sis (F : Core.Frame) : Covered (Core.toSis F) Core.Call.isOra (fun _ => true) id (16 * ((F.tries + 1) * F.na) + 16) :=
  ⟨profile_of (Core.profiles F .unset).2.2.1, (boxFree.2.2 F).2⟩
theorem claims_of (kinds : Kinds) (key : KeyOwn) (tries : TriesFree) (sums : SumsFree) (op : OpenSettles) (ma : MaskedSettles)
    (ms : MsisFree) : Claims := by
  refine ⟨kinds, fun ℓ h W C' ld x f _ r => ?_, fun ρ h W C' ld x f _ r => ?_, sizes, needed⟩
  · have fit := fitOpen h f; have hc g a room y l := (op ℓ W g a room y l).1
    have J : Covered (Core.Single.toIdeal ℓ W mark) _ _ id 0 := ⟨profile_of (Core.passing.1 ℓ W mark).1, boxFree.1 ℓ W mark⟩
    have E : Covered (Sess.toTries C') _ _ (max · 2) _ := ⟨profile_of (Sess.triesShape ℓ W C').1, (tries ℓ W C').1⟩
    have L : Covered (Lists.toTriesLate C') _ _ (max · 2) _ := ⟨profile_of (Lists.shape ℓ W C').1, (tries ℓ W C').2⟩
    have M : Covered (Sess.toMsis (Open.signer ℓ W) C') _ _ (max · 1) _ :=
      ⟨profile_of (Sess.otherShapes.2.2 _ _ C' _ fun g a x y l => (fit.work g a x y l).1).1,
        ms _ _ C' _ _ (rankOf ·.other) rfl fun g a room y l => (op ℓ W g a room y l).2.1⟩
    exact ⟨fun _ => spent key fit hc (E.comp (J.comp (paid_key ..) le_rfl) le_rfl) le_rfl one_le_two (by simp [Core.Single.frame]; omega),
      spent key fit hc (E.comp (J.comp (paid_sis ..) le_rfl) le_rfl) le_rfl one_le_two (by simp [Core.Single.frame]; omega),
      fun _ => spent key fit hc (L.comp (J.comp (paid_key ..) le_rfl) le_rfl) le_rfl one_le_two (by simp [Core.Single.frame]; omega),
      spent key fit hc (L.comp (J.comp (paid_sis ..) le_rfl) le_rfl) le_rfl one_le_two (by simp [Core.Single.frame]; omega),
      spent key fit hc M le_rfl le_rfl (by omega)⟩
  · have fit := fitMasked h f; have hc g a room y l := (ma ρ W g a room y l).1
    have J : Covered (Core.Many.toIdeal C') _ _ id 0 := ⟨profile_of (Core.passing.2 ρ W C').1, boxFree.2.1 ρ W C'⟩
    have E : Covered (Share.toSums C') _ _ (max · 2) _ := ⟨profile_of (Share.shape ρ W C').1, sums ρ W C'⟩
    have M : Covered (Sess.toMsis (Masked.signer ρ W) C') _ _ (max · 1) _ :=
      ⟨profile_of (Sess.otherShapes.2.2 _ _ C' _ fun g a x y l => (fit.work g a x y l).1).1,
        ms _ _ C' _ _ (rankOf ·.other) rfl fun g a room y l => (ma ρ W g a room y l).2.1⟩
    exact ⟨fun _ => spent key fit hc (E.comp (J.comp (paid_key ..) le_rfl) le_rfl) le_rfl one_le_two (by simp [Core.Many.frame]; omega),
      spent key fit hc (E.comp (J.comp (paid_sis ..) le_rfl) le_rfl) le_rfl one_le_two (by simp [Core.Many.frame]; omega),
      spent key fit hc M le_rfl le_rfl (by omega)⟩
end Rime.Costs
