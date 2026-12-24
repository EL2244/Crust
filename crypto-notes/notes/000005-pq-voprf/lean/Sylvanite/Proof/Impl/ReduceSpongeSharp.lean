import Sylvanite.Proof.Impl.ReduceSpongeClaims
import Sylvanite.Proof.Math.Cost.SharpLeak
import Sylvanite.Spec.Sponge.SharpClaims
/-! The claims with running time in the permutation model follow from those in the random-oracle model. -/
open ENNReal Aeneas Aeneas.Std
namespace Sylvanite.Cost
open Final Model Scheme Sim _root_.Sylvanite.Comp

variable {d : Usize} (hd : 136 * d.val < 2 ^ 30)
include hd

theorem WideP.adv {G α RG} {A : timedP.Adv G RG α} {nums strs out c n t l h} (e : WideP A nums strs out c n t l)
    (a : Model.Hashes A h) :
    Wide (coded d A) nums strs out c n (t + (330000 + 748 * d.val) * h) (l + (136 * d.val + 1) * h) :=
  ⟨e.effort.adv hd a, Emul.calls _ e.calls, e.requests⟩

theorem Says.asks {G α RG} {A : timedP.Adv G RG α} {strs spare s m} (z : Says A strs spare s m) {a b n}
    (w : Within (silent A) a b n) {nums out c t l} (e : WideP A nums strs out c n t l) :
    Asks (coded d A) strs spare ⟨n.hash, bytesP d n l, s⟩ m :=
  Asks.all (within_of w).hash (e.effort.adv hd (hashes_of w)) (Emul.calls _ z.spare) (Emul.calls _ z.calls)

variable {Z : Suite} {Leak : Type} {Γ : Play Rpm Leak} {S S' : Scheme Bytes (Bridge.RB Bytes Block) Leak}
  {good L Y} {M : Machines Z Leak} {k : Numbers} {ps : Srv → ℕ} {r : Rates}

theorem Sharp.perm (h : Carries Γ (S'.play good Rom) (Shake.sponge.emul d.val)
      (Shake.sponge.limited d.val) ps (Pw.price ps (2 ^ 57)) (2 ^ 57) slack)
    (hp : ∀ q, ps q + S.nOut * 2 ^ 22 * q.wEval ≤ q.limited d.val)
    (hc : ∀ i t x y, ps (.check i t x y) ≤ 2 ^ 22) (H : Sharp r (S'.play good Rom) S Y M k) :
    SharpP r d Γ S Y M k := by
  have ch : ∀ {G α RG} {A : timedP.Adv G RG α} {F n x t l m},
      Quick r M (coded d A) F n x (t + (330000 + 748 * d.val) * n.hash) (bytesP d n l) m →
      QuickP r d M A F n x t l m := fun x i hi => (x i hi).imp_right (· ∘ words_adv d)
  have hp' : ∀ q, ps q ≤ q.limited d.val := fun q => (Nat.le_add_right ..).trans (hp q)
  have omu : ∀ {A n N}, AtServersP d.val (silent A) n N → Γ.servers (S.omu (silent A)) ≤
      (S'.play good Rom).servers (S.omu (untimed ((emul d).adv A))) + slack (N + 2 ^ 22) := by
    intro A n N a
    have e : (S'.play good Rom).servers (S.omu (untimed ((emul d).adv A))) =
        (S'.play good Rom).servers (S.omu (viaSim d.val (silent A))) :=
      congrArg (· true) (((((twin hd).sim _ _).bind _).sim _ _).map _).run
    rw [e, viaSim, ← Emul.omu (Shake.sponge.emul d.val)]
    exact (h.servers _ _ (cost_omu S hc (cost_weaker a.weight (by simpa using hp)))).1
  refine ⟨fun A n x N T t l m a z e b j c f g i => ?_, fun A n N T t l s m a z e b j c => ?_,
    fun A n N T t l s m a z e b j c => ?_, fun g p A B n N T t l s m a o w z e b j c => ?_⟩
  · exact (H.omu _ n x T _ _ m (within_of a.toWithin) z (e.adv hd (hashes_of a.toWithin))
      b j c f g i).imp
      (fun x => (omu a).trans (by gcongr)) ch
  · refine (H.poprf _ n _ T _ _ m (within_of a.toWithin) (z.asks hd a.toWithin e)
      (e.adv hd (hashes_of a.toWithin)) b j c).imp
      (fun x => ?_) ch
    have e₁ : (S'.play good Rom).servers (untimed ((emul d).adv A)) =
        (S'.play good Rom).servers (viaSim d.val (silent A)) :=
      congrArg (· true) (((twin hd).sim _ _).map _).run
    have e₂ : S.ideal Y (untimed ((emul d).adv A)) = S.ideal Y (viaSim d.val (silent A)) :=
      (((twin hd).sim _ _).map _).run
    rw [e₁, e₂] at x
    rw [Emul.ideal]
    exact (h.servers _ N (cost_weaker a.weight (by simpa using hp'))).gap_left.trans (by gcongr)
  · exact (H.omuAll _ n _ T _ _ m (within_of a.toWithin) (z.asks hd a.toWithin e)
      (e.adv hd (hashes_of a.toWithin)) b j c).imp
      (fun x => (omu a).trans (by gcongr)) ch
  · have al : Alike (coded d B) (drawn (coded d A)) := fun τ g x => by
      rw [← coded_drawn, twin hd, twin hd]
      exact ((Twin.sim o _ _).map _) τ g x
    refine (H.password g p _ _ n _ T _ _ m (within_of a.toWithin) al (within_of w) (z.asks hd w e)
      (e.adv hd (hashes_of w)) b j c).imp (fun x => ?_) ch
    have e₁ : (S'.play good Rom).pw g p (untimed ((emul d).adv A)) =
        (S'.play good Rom).pw g p (viaSim d.val (silent A)) :=
      congrArg (· true) (((((twin hd).sim _ _).bind _).sim _ _).map _).run
    rw [e₁] at x
    refine (h.pw g p _ N (cost_weaker a.weight fun q => ?_)).1.trans (by gcongr)
    cases q <;> simp [Pw.price, Pw.srvCalls, Pw.cliCalls, Srv.limited, Srv.keccaks, Srv.long]
    exact hp' _

end Sylvanite.Cost
