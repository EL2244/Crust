import Potluck.BlackBox.Start
/-! If `a` is hashed before its presignature is finished, the predictor wins. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig play)
open Single.Detach (Det)
variable {C : Ctx} {α β ι : Type} {N : Nat} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat}

theorem expect_vec_map {p : Prog Sig.empty α} {p' : Prog Sig.empty β} {g : β → α}
    (h : ∀ f, p.expect f = p'.expect fun x => f (g x)) (n) (f) : (vec p n).expect f = (vec p' n).expect fun v => f (v.map g) := by
  induction n with
  | zero => simp [vec]
  | succ n ih => simp only [vec, expect_bind, expect_pure, ih, h, Vector.map_push]

theorem expect_vec_avg [Enum β] {p : Prog Sig.empty α} {g : β → α}
    (h : ∀ f, p.expect f = avg fun x => f (g x)) (n) (f) : (vec p n).expect f = avg fun v : Vector β n => f (v.map g) := by
  induction n with
  | zero => simp [vec, avg_vec_zero]
  | succ n ih => rw [avg_vec_succ]; simp only [vec, expect_bind, expect_pure, ih, h, Vector.map_push]

def wonAt (a : Fin N → Vector C.K 7) : Log C N → Bool
  | [] => false
  | .ro _ _ :: l => wonAt a l
  | .fin j _ :: l => wonAt a l || (j ∉ (fins l).map (·.1) ∧ a j ∈ seen a l)

theorem wonAt_of {a : Fin N → Vector C.K 7} {l} (h : Early a l) (ho : Once l) : wonAt a l = true := by
  induction l with
  | nil => exact h.elim
  | cons e l ih =>
    cases e with
    | ro => exact ih h ho
    | fin j mu =>
      have := List.nodup_cons.1 ho
      exact Bool.or_eq_true_iff.2 (h.symm.imp (ih · this.2) fun h => decide_eq_true ⟨this.1, h⟩)

def stateAt (a : Fin N → Vector C.K 7) (l : Log C N) : PredState C N := ⟨seen a l, (fins l).map (·.1), wonAt a l⟩

section
variable (H : Hash C.P.M) (ps : Vector (C.Key × C.Presig) N)

def pv (p : Prog (PredSig C N) α) (s : PredState C N) (f : α → PredState C N → Rat) : Rat :=
  val H (p.simulate (predOracles C ps) s) fun r => f r.1 r.2

theorem pv_pure (a : α) (s f) : pv H ps (.pure a) s f = f a s := rfl
theorem pv_bind (p : Prog (PredSig C N) α) (g : α → Prog (PredSig C N) β) (s f) :
    pv H ps (p.bind g) s f = pv H ps p s fun a s => pv H ps (g a) s f := by simp only [pv, simulate_bind, val_bind]
theorem pv_guess (a s f) : pv H ps (askGuess C a) s f = f () { s with guesses := a :: s.guesses } := rfl
theorem pv_reveal (j s f) : pv H ps (askReveal C j) s f = f ps[j].1
    { s with revealed := j :: s.revealed, won := s.won || (j ∉ s.revealed ∧ ps[j].2.a ∈ s.guesses) } := rfl
theorem pv_det {P} {p : Prog C.O α} (h : Det P p) (s f) : pv H ps (p.lift (S := C.O) (askRO C)) s f = f (ev H p) s := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact False.elim h
  | query q k ih => exact ih _ (h.2 _)

theorem pv_pool [NeZero N] {a : Fin N → Vector C.K 7} {fin' fin} (pub)
    (hf : ∀ j mu l f, pv H ps (fin' j mu) (stateAt a l) f = f (fin j mu) (stateAt a (.fin j mu :: l)))
    (X : Prog (SignerSig C (Fin N)) α) (f) (s : Nat × Log C N) :
    pv H ps (X.simulate (pool C pub (fun _ => guessingRO C) fin') s) (stateAt a s.2) f =
      (X.simulate (purePool pub (fun _ => H) fin) s).expect fun r => f r (stateAt a r.2.2) := by
  induction X generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, expect_unif, ← ih]; exact val_unif ..
  | query q k ih =>
    cases q with
    | pre => exact ih _ (_, s.2)
    | ro q =>
      refine Eq.trans ?_ (ih (H q) (s.1, .ro q (H q) :: s.2))
      have e f : pv H ps (guessingRO C q) (stateAt a s.2) f = f (H q) (stateAt a (.ro q (H q) :: s.2)) := by
        simp only [guessingRO, stateAt, seen]; split <;> rfl
      exact (pv_bind H ps (pool C pub (fun _ => guessingRO C) fin' (.ro q) s) _ _ _).trans ((pv_bind H ps (guessingRO C q) _ _ _).trans (e _))
    | fin j mu =>
      refine Eq.trans ?_ (ih (fin j mu) (s.1, .fin j mu :: s.2))
      exact (pv_bind H ps (pool C pub (fun _ => guessingRO C) fin' (.fin j mu) s) _ _ _).trans ((pv_bind H ps (fin' j mu) _ _ _).trans (hf ..))
end

def predBody (P : Predictor C N) (k : C.Key) (pk : PK C.P) : Prog C.O Bool :=
  (vec (seededPresig C k pk) N).bind fun ps =>
    ((P k pk (ps.map (·.2.pub))).simulate (predOracles C ps) {}).bind fun r => .pure r.2.won

theorem predGame_eq (P : Predictor C N) : predGame C N P = C.keyGen.bind fun kp => predBody P kp.1 kp.2 := by
  simp only [predGame, predBody, bind_eq, pure_eq]

theorem early_le [NeZero N] (hA : C.PreBounded A q qs qp) (hN : qs + qp ≤ N) (H₀ strong k pk) :
    (avg fun v : Fin N → Seeds C => ex (pooled H₀ strong A k pk v) fun r => ind (Early (fun j => (presigOf H₀ k pk (v j)).a) r.2.2)) ≤
      ex (mixed H₀ (predBody (predictor C N strong A) k pk)) fun b => ind (b = true) := by
  refine (Mean.avg fun _ => mean_ex _ _).le (mean_mixed ..) fun H => ?_
  simp only [val_pooled, ← presigOf_merge H₀ H]
  generalize merge H₀ H = H
  rw [predBody, val_bind, val, fix_vec, expect_vec_avg (g := fun x : Seeds C => (x.1, presigOf H k pk x)) (fun f => by
    rw [avg_prod, ← val]
    simp only [seededPresig, bind_eq, pure_eq, val_bind, val_bits, val_det H (fixed_preSign ..), val_pure, presigOf]),
    ← Reg.ofFn]
  refine avg_mono fun v => ?_
  generalize hps : (Vector.ofFn v).map _ = ps
  have e (j : Fin N) : ps[j] = ((v j).1, presigOf H k pk (v j)) := by subst hps; simp
  generalize hpubs : ps.map _ = pubs
  have e' (j : Fin N) : pubs[j] = (presigOf H k pk (v j)).pub := by subst hpubs hps; simp
  simp only [predictor, bind_eq, pure_eq, simulate_bind, simulate_pure, val_bind, val_pure, e']
  refine Rat.le_trans ?_ (Single.Detach.le_of_eq_le (pv_pool H ps (a := fun j => (presigOf H k pk (v j)).a)
    (fin := fun j mu => finAt H (presigOf H k pk (v j)) mu mu) (fin' := revealingFin C k pk pubs)
    (fun j => (presigOf H k pk (v j)).pub) (fun j mu l f => ?_) (play C (Fin N) strong A pk)
    (fun _ s => ind (s.won = true)) (0, [])).symm Rat.le_refl)
  · exact expect_mono_on ((play_inv (fun _ _ _ => rfl) strong A pk).and (pool_next (Single.play_pre hA strong pk) _ _ _))
      fun r h => ind_mono fun he => wonAt_of he (h.1.2.1 (Nat.le_trans h.2 hN))
  · simp only [revealingFin, bind_eq, pure_eq, pv_bind, pv_pure, pv_reveal, pv_guess, pv_det H ps (fixed_preSign ..),
      pv_det H ps (Single.Detach.det_finish ..), e, e']
    simp only [presigOf, ev_ivpre, finish_eq, ev_bind, ev_pure, finAt, stateAt, seen, fins, wonAt, List.map_cons]
    exact congrArg (f _) (congrArg (PredState.mk _ _) (congrArg _ (decide_eq_decide.2 Iff.rfl)))

end Faest.BlackBox
