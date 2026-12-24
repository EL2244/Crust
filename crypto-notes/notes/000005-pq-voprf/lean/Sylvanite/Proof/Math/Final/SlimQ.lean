import Sylvanite.Proof.Math.Final.SlimIdeal
/-! The extended simulator on `A` is the inner one on the slim form of `A`, for physical simulators `QSim`. -/
open ENNReal
namespace Sylvanite.Final
open Model Quantum
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak α β : Type}

theorem Scheme.ideal_iso (S : Scheme Q R Leak) {M : Model Q R} {M' : Model Q' R'}
    {X X' : Simulator M M' Leak} (φ : X.σ → X'.σ) (h0 : φ X.init = X'.init)
    (h : ∀ q s, X'.step q (φ s) = (fun o => (o.1, φ o.2)) <$> X.step q s)
    (A : M.Adv Srv (Srv.Ans Leak) α) : S.ideal X' A = S.ideal X A := by
  refine S.ideal_congr _ _ fun F m => ?_
  rw [S.fix_idealO, S.fix_idealO, ← h0]
  have := sim_map_state (h := S.back X' F) (h' := S.back X F) (Prod.map φ id) (fun x s => by
    simp only [Scheme.back, Scheme.simStepO, Prod.map, h, wrap_map, Scheme.fix, subst_map]
    simp only [map_def, bind_assoc', pure_bind', id]) (Prod.fst <$> A.sim (S.absStep F) {})
    (X.init, {})
  rw [show (φ X.init, ({} : Fn)) = Prod.map φ id (X.init, {}) from rfl, this]
  simp only [map_def, bind_assoc', pure_bind']

theorem bind_congr_ends {G : Type} {RG : G → Type} {c : Comp G RG α} {P} (h : c.Ends P)
    {k k' : α → Comp G RG β} (e : ∀ a, P a → k a = k' a) : c >>= k = c >>= k' := by
  induction h with
  | pure a ha => exact e a ha
  | query q _ _ ih => exact congrArg (Comp.query q) (funext ih)
  | sample p _ _ ih => exact congrArg (Comp.sample p) (funext ih)

theorem bind_three {G γ δ ε : Type} {RG : G → Type} (c : Comp G RG α) {k : α → Comp G RG β}
    {f : β → Comp G RG γ} {k' : α → Comp G RG δ} {g : δ → Comp G RG ε} {h : ε → Comp G RG γ}
    (e : ∀ a, k a >>= f = (k' a >>= g) >>= h) : (c >>= k) >>= f = ((c >>= k') >>= g) >>= h := by
  simp only [bind_assoc'] at e ⊢; simp only [e]

theorem ends_sim {G G' σ : Type} {RG : G → Type} {RG' : G' → Type} {c : Comp G RG α} {P}
    (h : c.Ends P) (g : ∀ q, σ → Comp G' RG' (RG q × σ)) (s) : (c.sim g s).Ends (P ·.1) := by
  induction h generalizing s with
  | pure a ha => exact .pure _ ha
  | query q _ _ ih => exact Ends.bind' _ fun o => ih _ _
  | sample p _ _ ih => exact .sample _ _ fun b => ih b s

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q']
  [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {M : Reg Q} {X₀ : QSim R R' M Leak}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem QSim.exec_bind (cs) (c : Prog (SimR R') X₀.reg (Q' ⊕ Triple) (SimR R') α)
    (k : α → Prog (SimR R') X₀.reg (Q' ⊕ Triple) (SimR R') β) (ψ) :
    X₀.exec cs (c >>= k) ψ = X₀.exec cs c ψ >>= fun o => X₀.exec cs (k o.1) o.2 := by
  simp [QSim.exec]

noncomputable def QSim.stp (X₀ : QSim R R' M Leak) (q : Scheme.SI (qrom R M))
    (s : X₀.σ × Ket X₀.reg.W) : (rom Q' R').Adv Triple (fun _ => Option Bytes)
      (Scheme.SA Leak (qrom R M) q × (X₀.σ × Ket X₀.reg.W)) := X₀.simulator.step q s

theorem QSim.stp_hash (q s) : X₀.stp (.inl (.inr q)) s = X₀.exec (X₀.corrupt s.1)
    (X₀.call (.inl q) s.1) s.2 >>= fun o => .pure (o.1.1, o.1.2, o.2) := rfl
theorem QSim.stp_call (q s) : X₀.stp (.inr q) s = X₀.exec (X₀.corrupt s.1)
    (X₀.call (.inr q) s.1) s.2 >>= fun o => .pure (o.1.1, o.1.2, o.2) := rfl

def wCor : Q ⊕ SimQ → ℕ | .inr (.corrupt _) => 1 | _ => 0

open Scheme in
theorem QSim.exec_sim (h : X₀.Steady) {c : Front R Leak α} (hc : c.Cost wCor 0)
    (k : α × X₀.σ → Prog (SimR R') X₀.reg (Q' ⊕ Triple) (SimR R') β) (s ψ) :
    X₀.exec (X₀.corrupt s) (c.sim X₀.call s >>= k) ψ =
      (raise (M := qrom R M) c).sim X₀.stp (s, ψ) >>= fun o =>
        X₀.exec (X₀.corrupt o.2.1) (k (o.1, o.2.1)) o.2.2 := by
  generalize e : 0 = n at hc
  induction hc generalizing s ψ with
  | pure a => rfl
  | sample p f n _ ih => exact congrArg (Comp.sample p) (funext fun b => ih b s ψ e)
  | query q f n _ ih =>
    have hq : ∀ i, q ≠ .inr (.corrupt i) := by
      rintro i rfl; exact absurd (show 0 = 1 + n from e) (by omega)
    have en : (X₀.exec (X₀.corrupt s) (X₀.call q s) ψ).Ends fun o =>
        X₀.corrupt o.1.2 = X₀.corrupt s := (ends_sim (h q s hq) _ ψ).subst simAsk
    rw [sim_query, bind_assoc', exec_bind, bind_congr_ends en fun o ho =>
      ho ▸ ih o.1.1 o.1.2 o.2 (by omega)]
    rcases q with q | q <;>
      simp only [raise, subst_query, sim_bind, sim_ask, stp_hash, stp_call, bind_assoc', pure_bind']

namespace Scheme
variable (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim) (E : S.Echo X)

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem cor_boot (u mo) : (boot u mo : Front R Leak _).Cost wCor 0 := by
  cases mo with
  | some => exact .pure ..
  | none =>
    induction u with
    | zero => exact .pure ..
    | succ u ih => exact Cost.bind (m := 0) ih fun _ => (Cost.ask _).map _

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem cor_front (made q s) (hq : wCor q = 0) : (S.front L X E made q s).Cost wCor 0 := by
  have hs : ∀ {γ} (c : Comp Q R γ), (hashed c : Front R Leak γ).Cost wCor 0 := fun c =>
    Cost.subst (w := fun _ => 0) (w' := wCor) (fun q => Cost.ask (Sum.inl q)) (Cost.zero c)
  have pm : ∀ i t l, (permits i t l : Front R Leak _).Cost wCor 0 := fun i t l => by
    induction l with
    | nil => exact .pure ..
    | cons n l ih => exact Cost.bind (m := 0) (Cost.ask _) fun _ => ih.map _
  rcases q with q | q
  · exact (Cost.ask _).map _
  cases q <;> simp only [front]
  case key => exact .pure ..
  case corrupt => cases hq
  case respond => rcases s.2 with _ | r; exacts [(Cost.ask _).map _, .pure ..]
  case start => exact (hs _).map _
  case finish => exact (hs _).map _
  all_goals rcases s.1.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (Cost.ask _).map _
  case permit.some => exact (Cost.ask _).map _
  case verdict.some => exact (hs _).map _
  case accept.some =>
    dsimp only [Option.elim]
    rcases s.1.replies.lookup _ with _ | r
    exacts [(Cost.ask _).map _, (hs _).map _]
  case session.some =>
    refine Cost.bind (m := 0) (hs _) ?_
    rintro ⟨⟨l, req, resp, ok⟩, s⟩
    dsimp only; split
    exacts [.pure .., (pm ..).map _]

theorem exec_fronted (h : X₀.Steady) (u q a s ψ) :
    X₀.exec (X₀.corrupt s) ((S.fronted L X E u q a).sim X₀.call s) ψ =
      (fun o => ((o.1, o.2.1), o.2.2)) <$>
        (raise (M := qrom R M) (S.fronted L X E u q a)).sim X₀.stp (s, ψ) := by
  have one : ∀ made s ψ, X₀.exec (X₀.corrupt s) ((S.front L X E made q a.2).sim X₀.call s) ψ =
      (fun o => ((o.1, o.2.1), o.2.2)) <$>
        (raise (M := qrom R M) (S.front L X E made q a.2)).sim X₀.stp (s, ψ) := by
    intro made s ψ
    by_cases hq : wCor q = 0
    · have := QSim.exec_sim h (S.cor_front L X E made q a.2 hq) .pure s ψ
      rwa [bind_pure'] at this
    obtain ⟨i, rfl⟩ : ∃ i, q = .inr (.corrupt i) := by
      rcases q with q | q
      · exact (hq rfl).elim
      cases q <;> first | exact ⟨_, rfl⟩ | exact (hq rfl).elim
    simp only [front]; split
    · simp only [raise, inner, map_def, subst_bind, subst_ask, sim_bind, sim_ask, QSim.exec_bind,
        QSim.stp_call, bind_assoc', pure_bind']
      rfl
    · rfl
  rw [fronted, sim_bind, QSim.exec_sim h (cor_boot ..)]
  simp only [raise, map_def, subst_bind, sim_bind, bind_assoc', QSim.exec_bind] at one ⊢
  simp only [one, bind_assoc', pure_bind']
  rfl

/-- **The extended simulator on `A` is the inner one on the slim form of `A`.** -/
theorem ideal_extend (h : X₀.Steady) {u} {A : (qrom R M).Adv Srv (Srv.Ans Leak) α}
    (hA : Calls A Srv.wKey u) :
    S.ideal (S.extend L X E u X₀).simulator A = S.ideal X₀.simulator (S.slim L X E u A) := by
  rw [← S.ideal_fronting L X E _ hA]
  refine S.ideal_iso (X := S.fronting L X E u X₀.simulator)
    (fun s => ((s.1, s.2.1), s.2.2)) rfl ?_ A
  rintro (((I | q) | q) | q) ⟨a, s, ψ⟩
  · refine (congrArg (· >>= _) (QSim.exec_sim h (cor_boot ..) _ s ψ)).trans ?_
    refine Eq.trans ?_ (congrArg (fun c => (c >>= _) >>= _) (sim_bind X₀.stp _ _ (s, ψ))).symm
    refine bind_three _ fun o => ?_
    refine (congrArg (· >>= _) (QSim.exec_bind (X₀ := X₀) ..)).trans ?_
    refine Eq.trans ?_ (congrArg (fun c => (c >>= _) >>= _) ((sim_map X₀.stp ..).trans
      (congrArg (_ <$> ·) (sim_ask X₀.stp ..)))).symm
    refine (bind_assoc' ..).trans (Eq.symm ?_)
    iterate 3 refine (bind_assoc' ..).trans ?_
    refine congrArg (_ >>= ·) (funext fun o => ?_)
    exact (bind_assoc' ..).trans rfl
  · refine (congrArg (· >>= _) (QSim.exec_sim h (cor_boot ..) _ s ψ)).trans ?_
    refine Eq.trans ?_ (congrArg (fun c => (c >>= _) >>= _) (sim_bind X₀.stp _ _ (s, ψ))).symm
    refine bind_three _ fun o => ?_
    refine (congrArg (· >>= _) (QSim.exec_bind (X₀ := X₀) ..)).trans ?_
    refine Eq.trans ?_ (congrArg (fun c => (c >>= _) >>= _) ((sim_map X₀.stp ..).trans
      (congrArg (_ <$> ·) (sim_ask X₀.stp ..)))).symm
    refine (bind_assoc' ..).trans (Eq.symm ?_)
    iterate 3 refine (bind_assoc' ..).trans ?_
    rfl
  all_goals
    refine (congrArg (· >>= _) ((QSim.exec_bind (X₀ := X₀) ..).trans
      (congrArg (· >>= _) (S.exec_fronted L X E h u _ a s ψ)))).trans ?_
    iterate 2 refine (bind_assoc' ..).trans ?_
    refine Eq.symm ((bind_assoc' ..).trans ?_)
    rfl

end Scheme
end Sylvanite.Final
