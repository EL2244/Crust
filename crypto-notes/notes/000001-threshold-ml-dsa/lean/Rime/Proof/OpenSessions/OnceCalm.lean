import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Proof.OpenSessions.Plan
import Shared.Games.Base.MeanRime
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q Z α : Type} {R : Q → Type} {V : Z → Type} (C' : PieceSet (setting ℓ W))
def quiet (ℓ : Line) (W : World ℓ.n) : Sim ℓ W Nothing := drawn (fun x _ => sample x.law) fun _ => sample (unif Out)
def Sim.Whole (m : Sim ℓ W R) : Prop := m.tries = sample (pieceLaw (setting ℓ W) (List.finRange 64)) ∧
  (∀ A x e, m.deal A x e = pure (Common.image A x)) ∧ ∀ j x e, m.check j x e = pure (checkAt ℓ (ℓ.place j) (scaled (x + e)))
def calm : Dealt.Call (Sig ℓ W) → Prop | .tries | .deal _ | .load .. | .name .. => True | _ => False
def lift (p : Prog Empty Nothing α) : Prog Q R α := p.via fun e => e.elim
theorem mapM_pure {ι β : Type} (l : List ι) (f : ι → β) : l.mapM (fun i => (pure (f i) : Prog Q R β)) = pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl
theorem answer_calm {m : Sim ℓ W R} (hm : m.Whole) {x} (hx : calm x) (s : State ℓ W) :
    answer m C' x s = lift (answer (quiet ℓ W) C' x s) := by
  cases x with
  | tries => simp only [answer, hm.1]; split <;> rfl
  | deal img => simp only [answer, hm.2.1]; split <;> rfl
  | load i E k =>
    have e (S : Set ℓ W) (b : Bool) {Q : Type} {R : Q → Type} : (S, ·) <$> (pure b : Prog Q R Bool) = pure (S, b) := rfl
    simp only [answer, hm.2.2, quiet, drawn, e, mapM_pure]
    split
    · split
      · rename_i x _ _ _ _; generalize (if i ∈ C'.1 then E else update E C' x.2) = E'; split <;> rfl
      · rfl
    · rfl
  | name => rfl
  | _ => exact hx.elim
theorem fixed_lift (g : (z : Z) → V z) (p : Prog Empty Nothing α) : fixed g (lift p) = fixed (fun _ => ()) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask e => exact e.elim
theorem serve_lift {σ : Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Empty Nothing α) (t : σ) :
    (lift p : Prog Q R α).serve h t = (·, t) <$> lift p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask e => exact e.elim
theorem leaves_fixed {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (g : (z : Z) → V z) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
def Calmly (s t : State ℓ W) : Prop := t.links = s.links ∧ t.log = s.log ∧ t.kept.log = s.kept.log ∧
  t.kept.passed = s.kept.passed ∧ t.ks = s.ks ∧ t.vs = s.vs ∧
  (∀ i, (t.shares i).isSome → (s.shares i).isSome ∨ Honest (G := setting ℓ W) i) ∧
  (t.group = s.group ∨ s.group = none ∧ ∀ g ∈ t.group, ∀ j, Honest (G := setting ℓ W) j → g.vs j = some (s.vs j))
theorem Calmly.refl (s : State ℓ W) : Calmly s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .inl, .inl rfl⟩
theorem calm_keeps {x} (hx : calm x) (s : State ℓ W) : Leaves (fun r => Calmly s r.2) (answer (quiet ℓ W) C' x s) := by
  cases x with
  | tries => simp only [answer]; split <;> [exact leaves_map _ fun _ => Calmly.refl s; exact Calmly.refl s]
  | deal img => simp only [answer]; split <;> [exact leaves_map _ fun _ => Calmly.refl s; exact Calmly.refl s]
  | load i E k =>
    simp only [answer]
    split
    · split
      · rename_i x _ _ _ h; generalize (if i ∈ C'.1 then E else update E C' x.2) = E'
        split
        · refine leaves_bind (leaves_true _) fun ok _ => ?_
          split
          · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, .inl rfl⟩
            by_cases e : j = i
            · exact .inr (e ▸ h.1)
            · exact .inl (by simpa [update_of_ne e] using hj)
          · exact Calmly.refl s
        · exact Calmly.refl s
      · exact Calmly.refl s
    · exact Calmly.refl s
  | name gid vs =>
    simp only [answer]
    split
    · split
      · rename_i h
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .inl, .inr ⟨h.1, fun g hg j hj => ?_⟩⟩
        obtain rfl := Option.some.inj hg; exact if_pos hj
      · exact Calmly.refl s
    · exact Calmly.refl s
  | _ => exact hx.elim
def State.re (s : State ℓ W) (l : List ((Pt ℓ W ⊕ Bytes) × Dig)) (ks : Parties ℓ → Key) : State ℓ W :=
  { s with ks := ks, kept := { s.kept with log := l } }
theorem calm_re {x} (hx : calm x) (s : State ℓ W) (l ks) :
    answer (quiet ℓ W) C' x (s.re l ks) = (fun r => (r.1, r.2.re l ks)) <$> answer (quiet ℓ W) C' x s := by
  cases x with
  | tries =>
    simp only [answer]
    by_cases h : s.star = none
    · rw [if_pos h, if_pos (show (s.re l ks).star = none from h)]; rfl
    · rw [if_neg h, if_neg (show ¬ (s.re l ks).star = none from h)]; rfl
  | deal img => simp only [answer, State.re]; split <;> rfl
  | load i E k =>
    have e (S : Set ℓ W) (b : Bool) : (S, ·) <$> (pure b : Prog Empty Nothing Bool) = pure (S, b) := rfl
    simp only [answer, State.re, quiet, drawn, e, mapM_pure]
    split
    · split
      · rename_i x _ _ _ _; generalize (if i ∈ C'.1 then E else update E C' x.2) = E'
        split
        · simp only [pure_bind]; split <;> rfl
        · rfl
      · rfl
    · rfl
  | name =>
    obtain ⟨_, _, _, _, _, _ | img, sh, _, gr, _⟩ := s
    · rfl
    · simp only [answer, map_pure]
      rw [apply_ite (State.re · l ks)]; rfl
  | _ => exact hx.elim
def made (l : List (Parties ℓ × Note (setting ℓ W))) : ℕ := l.countP fun y => decide (y.2 = .offer)
theorem made_lt {s : State ℓ W} {gid : Dig} (h : (room (G := setting ℓ W) (s.log.map (gid, ·)) gid).offer) :
    made s.log < W.qOff := by
  simp only [room, List.countP_map, decide_eq_true_eq] at h
  refine lt_of_eq_of_lt (congrArg (List.countP · s.log) (funext fun y => ?_)) h
  obtain ⟨i, n⟩ := y; cases n <;> simp
end Rime.Sess
