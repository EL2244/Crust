import Sylvanite.Spec.Leak.QExtraClaims
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Leak.ExtraMain
import Sylvanite.Proof.Math.Final.SlimQ
import Sylvanite.Proof.Math.Quantum.PrfOuterSim
/-! The quantum claims carry over to `S.addLeak E`. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Tell Quantum
open Sylvanite.Comp hiding pure

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type}
  {E : View → Comp Q R (Leak → Leak')} {M : Reg Q} {X : QSim R R' M Leak}

theorem cost_hashedE {w : Q ⊕ SimQ → ℕ} {a n β} (h : ∀ q, w (.inl q) ≤ a) {c : Comp Q R β}
    (hc : c.QBound n) : (hashed c : Front R Leak β).Cost w (a * n) :=
  Cost.subst (fun q => (Cost.ask (Sum.inl q)).mono ((h q).trans (by simp))) (hc.smul a)

theorem qbound_views {c} (hc : ∀ v, (E v).QBound (c * v.weight)) (vs : List View) :
    (vs.mapM E).QBound (c * (vs.map View.weight).sum) := by
  induction vs with
  | nil => exact .pure ..
  | cons v vs ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons, mul_add]
    exact Cost.bind (hc v) fun _ => Cost.bind (m := 0) ih fun _ => Cost.pure ..

/-- One inner call, and hash calls for views of weight at most 9. -/
theorem cost_telling {c a} (hc : ∀ v, (E v).QBound (c * v.weight)) {w : Q ⊕ SimQ → ℕ}
    (h : ∀ q, w (.inl q) ≤ a) (q : SimQ) (s) :
    (telling E (.inr q) s).Cost w (w (.inr q) + a * (c * 9)) := by
  have hs : ∀ vs : List View, (vs.map View.weight).sum ≤ 9 →
      (hashed (vs.mapM E) : Front R Leak _).Cost w (a * (c * 9)) := fun vs hv =>
    (cost_hashedE h (qbound_views hc vs)).mono (by gcongr)
  cases q <;> simp only [telling]
  case corrupt => exact ((Cost.ask _).map _).mono le_self_add
  case respond => exact ((Cost.ask _).map _).mono le_self_add
  case accept => exact ((hs _ (by simp [View.weight])).bind fun _ => (Cost.ask _).map _).mono (add_comm ..).le
  all_goals exact (Cost.ask _).bind fun _ => (hs _ (by
    simp [View.weight, Tell.session, opening, closing])).map _

theorem QSim.Spends.addLeak {c a b} (hc : ∀ v, (E v).QBound (c * v.weight)) (h : X.Spends a b) :
    (X.addLeak E).Spends a (b + a * (c * 9)) :=
  have k : ∀ q s, (X.call q s).Cost (wSpent R') (Sum.elim (fun _ => a) (fun _ => b) q) := by
    rintro (q | q) s; exacts [h.hash .., h.call ..]
  ⟨fun _ => (h.wake _).map _, fun _ _ => (h.query ..).map _,
    fun q _ => (Cost.sim k ((Cost.ask (Sum.inl q)).map _) _).map _,
    fun q _ => (Cost.sim k (cost_telling hc (fun _ => le_rfl) q _) _).map _⟩

theorem steady_sim (h : X.Steady) {β} {c : Front R Leak β} (hc : c.Cost wCor 0) (s) :
    (c.sim X.call s).Ends fun o => X.corrupt o.2 = X.corrupt s := by
  generalize e : 0 = n at hc
  induction hc generalizing s with
  | pure a => exact .pure _ rfl
  | sample p f n _ ih => exact .sample _ _ fun b => ih b s e
  | query q f n _ ih =>
    refine Ends.bind (h q s ?_) fun o ho => ho ▸ ih _ _ (by omega)
    rintro i rfl; exact absurd (show 0 = 1 + n from e) (by omega)

theorem raise_hashed {M : Model Q R} {M' : Model Q' R'} (Y : Simulator M M' Leak) {β} (c : Comp Q R β) (s) :
    (raise (M := M) (hashed c : Front R Leak β)).sim Y.step s =
      c.sim (fun q => Y.step (.inl (.inr q))) s := by
  simp only [Scheme.raise, hashed, subst_subst, subst_ask, sim_subst, sim_ask]

theorem addLeak_step {M : Model Q R} {M' : Model Q' R'} (Y : Simulator M M' Leak) (q : SimQ) (y s) :
    (Y.addLeak E).step (.inr q) (y, s) =
      (fun o => (o.1.1, o.2, o.1.2)) <$> (raise (M := M) (telling E (.inr q) s)).sim Y.step y := by
  have a : ∀ q y, (raise (M := M) (inner q : Front R Leak _)).sim Y.step y = Y.step (.inr q) y :=
    fun q y => (congrArg (Comp.sim _ · _) (subst_ask ..)).trans (sim_ask ..)
  have b : ∀ {α β} (c : Front R Leak α) (k : α → Front R Leak β), raise (M := M) (c >>= k) =
    raise c >>= fun x => raise (k x) := fun _ _ => subst_bind ..
  have m : ∀ {α β} (f : α → β) (c : Front R Leak α), raise (M := M) (f <$> c) = f <$> raise c :=
    fun _ _ => subst_map ..
  cases q <;> simp only [Simulator.addLeak, Simulator.complete, telling, b, m, sim_bind, sim_map, a,
    raise_hashed, _root_.map_bind, Functor.map_map] <;> rfl

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q']
  [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

theorem ideal_addLeak (h : X.Steady) {c} (hc : ∀ v, (E v).QBound (c * v.weight))
    (S : Scheme Q R Leak') {α} (A : (qrom R M).Adv Srv (Srv.Ans Leak') α) :
    S.ideal (X.addLeak E).simulator A = S.ideal (X.simulator.addLeak E) A := by
  refine S.ideal_iso (X := X.simulator.addLeak E) (fun s => ((s.2, s.1.1), s.1.2)) rfl ?_ A
  rintro (((I | q) | q) | q) ⟨⟨y, ψ⟩, s⟩
  · refine (congrArg (· >>= _) (X.exec_map ..)).trans ((bind_map_left ..).trans (Eq.symm ?_))
    refine (Functor.map_map ..).trans ((_root_.map_bind ..).trans (congrArg _ (funext fun _ => ?_)))
    exact Functor.map_map ..
  · refine (congrArg (_ <$> ·) (X.exec_map ..)).trans ((Functor.map_map ..).trans (Eq.symm ?_))
    exact (Functor.map_map ..).trans (Functor.map_map ..)
  · refine (congrArg (_ <$> ·) ((X.exec_map ..).trans (congrArg (fun c => _ <$> X.exec _ c ψ)
      ((sim_map ..).trans (congrArg (_ <$> ·) (sim_ask ..)))))).trans ?_
    refine (congrArg (fun c => _ <$> _ <$> c) (X.exec_map ..)).trans ?_
    refine ((Functor.map_map ..).trans (Functor.map_map ..)).trans (Eq.symm ?_)
    refine (Functor.map_map ..).trans ((Functor.map_map ..).trans ?_); rfl
  have e : X.exec (X.corrupt y) ((telling E (.inr q) s).sim X.call y) ψ = (fun o => ((o.1, o.2.1), o.2.2)) <$>
      (Scheme.raise (M := qrom R M) (telling E (.inr q) s)).sim X.stp (y, ψ) := by
    by_cases hq : wCor (Q := Q) (.inr q) = 0
    · have := QSim.exec_sim h ((cost_telling (a := 0) hc (fun _ => le_rfl) q s).mono (by simp [hq]))
        .pure y ψ
      rwa [bind_pure'] at this
    obtain ⟨i, rfl⟩ : ∃ i, q = .corrupt i := by cases q <;> first | exact ⟨_, rfl⟩ | exact (hq rfl).elim
    simp only [telling, Scheme.raise, Scheme.inner, map_def, subst_bind, subst_ask, sim_bind, sim_ask,
      QSim.exec_bind, QSim.stp_call, bind_assoc', pure_bind']
    rfl
  refine (congrArg (_ <$> ·) ((X.exec_map ..).trans (congrArg (_ <$> ·) e))).trans ?_
  refine Eq.trans ?_ (congrArg (_ <$> ·) (addLeak_step X.simulator q (y, ψ) s)).symm
  refine ((Functor.map_map ..).trans (Functor.map_map ..)).trans (Eq.symm ?_)
  refine (Functor.map_map ..).trans ?_; rfl
end

theorem QSim.Steady.extend {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} {M : Reg Q}
    {X₀ : QSim R R' M Leak} (h : X₀.Steady) (S : Scheme Q R Leak) (L X E u) :
    (S.extend L X E u X₀).Steady := fun q s hq =>
  Ends.bind (steady_sim h (Cost.bind (m := 0) (cor_boot ..) fun _ => (S.cor_front L X E _ q _ (by
    rcases q with q | q
    · rfl
    cases q <;> first | rfl | exact absurd rfl (hq _))).map _) _) fun _ e => .pure _ e

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Leak Leak' : Type}
  {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {c : ℕ} (hE : Completes E c)
  {S : Scheme Bytes (RB Bytes Block) Leak} {X : S.ClientSim} {k : Numbers} {w : ℕ} {good}
  {M : Reg Bytes}

theorem qpointwise (M : Reg Bytes) : (Qrom M).Pointwise fun _ => True := Model.Pointwise.rom.extend ..

include hE

theorem Completes.qtold (S : Scheme Bytes (RB Bytes Block) Leak) (good M) :
    Told E ((S.addLeak E).play good (Qrom M)) (S.addLeak E) (S.play good (Qrom M)) S :=
  told_addLeak S (qpointwise M) (fun H _ => hE.det H) good

theorem QUnforgeable.addLeak {R : Type 1} [QRed R Z] {red : _ → _ → R} {g}
    (h : QUnforgeable (Z := Z) (S.play good (Qrom M)) S k red g) :
    QUnforgeableAt c ((S.addLeak E).play good (Qrom M)) (S.addLeak E) k
      (fun u A => red u (srv.told E A)) g := fun A _ T a b c d e w =>
  have := h _ _ T (within_srv hE.cost a) b c d e w
  ⟨((hE.qtold S good M).omu A).trans_le this.1, this.2⟩

theorem QPrivate.addLeak (h : QPrivate (S.play good (Qrom M)) S X k w) :
    QPrivateAt c ((S.addLeak E).play good (Qrom M)) (S.addLeak E) (X.addLeak E) k w := by
  have d := fun H (_ : True) => hE.det H
  have t := hE.qtold S good M
  exact {
    laws H := have ⟨_, e⟩ := hE.det H; have ⟨a, b, c, d⟩ := h.laws H
      ⟨a.addLeak e, b.addLeak e, c.addLeak e, d.addLeak e⟩
    popriv1 A n T a w := by rw [t.popriv1, t.popriv1]; exact h.popriv1 _ (n.told c) T (within_pop1 hE.cost a) w
    priv A n T a w := by rw [t.priv, t.priv]; exact h.priv _ (n.told c) T (within_sides hE.cost a) w
    sim lim A n T a w := by
      rw [t.clients, simulated_told (qpointwise M) d]; exact h.sim lim _ (n.told c) T (within_env hE.cost a) w
    key A n T a w := (t.key A).trans_le (h.key _ (n.told c) T (within_env hE.cost a) w) }

theorem QVerifiable.addLeak (h : QVerifiable (S.play good (Qrom M)) S X k w) :
    QVerifiableAt c ((S.addLeak E).play good (Qrom M)) (S.addLeak E) (X.addLeak E) k w := by
  have d := fun H (_ : True) => hE.det H
  have t := hE.qtold S good M
  exact {
    verif R A n T a w := (t.verif R A).trans_le (h.verif R _ (n.told c) T (within_env hE.cost a) w)
    uniq R A n T a w := (t.uniq R A).trans_le (h.uniq R _ (n.told c) T (within_env hE.cost a) w)
    exact R A n T a w := by
      rw [t.clients, simulated_told (qpointwise M) d]; exact h.exact R _ (n.told c) T (within_env hE.cost a) w
    popriv2 R A n T a w := by rw [t.popriv2, t.popriv2]; exact h.popriv2 R _ (n.told c) T (within_pop2 hE.cost a) w
    batch R m b b' A n T x y a w := by
      rw [t.batch _ _ _ _ x, t.batch _ _ _ _ y]; exact h.batch R m b b' _ (n.told c) T x y (within_batch hE.cost a) w
    unlink R m D len A n T x a w :=
      (t.unlink R m D len A x).trans_le (h.unlink R m D len _ (n.told c) T x (within_unlink hE.cost a) w) }

end Sylvanite.Final
