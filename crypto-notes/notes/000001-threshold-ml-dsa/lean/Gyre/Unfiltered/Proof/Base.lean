import Gyre.Unfiltered.Proof.Base4
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

variable {Q Q' α β γ σ : Type} {R : Q → Type} {n : ℕ}

theorem whole_fresh (H : Bytes → Coin.P Out) (f : (Fin n → Fq) → Circ Fq β) :
    whole H (fresh n >>= f) = Coin.unif (Fin n → Fq) >>= fun v => whole H (f v) := rfl
theorem whole_reveal (H : Bytes → Coin.P Out) (v : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    whole H (reveal v >>= f) = (fun r => (List.ofFn v :: r.1, r.2)) <$> whole H (f v) := rfl
theorem whole_multiply (H : Bytes → Coin.P Out) (x y l : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    whole H (multiply x y l >>= f) = (fun r => (List.ofFn (x * y - l) :: r.1, r.2)) <$> whole H (f (x * y - l)) := rfl
theorem whole_product (H : Bytes → Coin.P Out) (x y : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    Eqv (whole H (product x y >>= f))
      (Coin.unif (Fin n → Fq) >>= fun g => (fun r => (List.ofFn g :: r.1, r.2)) <$> whole H (f (x * y))) := by
  refine Eqv.trans (Eqv.of_eq ?_) (Eqv.unif_equiv (Equiv.subLeft (x * y)) _).symm
  show (Coin.unif _ >>= fun l => _ <$> whole H (f fun i => (x * y - l) i • (1 : Fq) + l i)) = _
  refine congrArg _ (funext fun l => ?_)
  rw [show (fun i => (x * y - l) i • (1 : Fq) + l i) = x * y from funext fun i => by simp]
  rfl
theorem passing_spec {m : ℕ} {p : Fin n → Prop} {place : ℕ → ℕ} (h : passing m p = some place) :
    (∀ i < m, ∃ hi : place i < n, p ⟨place i, hi⟩) ∧ ∀ i j, i < j → j < m → place i < place j := by
  unfold passing at h
  simp only at h
  generalize hl : ((List.finRange n).filter fun i => decide (p i)).map Fin.val = l at h
  split at h
  · rename_i hm
    obtain rfl := Option.some.inj h
    have hs : l.Pairwise (· < ·) := by
      rw [← hl, List.pairwise_map]
      exact (List.sortedLT_finRange n).pairwise.filter _
    beta_reduce
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · have : l.getD i 0 ∈ l := by rw [List.getD_eq_getElem _ _ (hi.trans_le hm)]; exact List.getElem_mem _
      generalize l.getD i 0 = a at this
      rw [← hl, List.mem_map] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a.isLt, of_decide_eq_true (List.mem_filter.1 ha).2⟩
    · rw [List.getD_eq_getElem _ _ (hij.trans (hj.trans_le hm)), List.getD_eq_getElem _ _ (hj.trans_le hm)]
      exact List.pairwise_iff_getElem.1 hs _ _ _ _ hij
  · cases h
theorem game_eq (𝒜 : Attacker) (A : Mat) (use : Vec 5 Fq → Vec 6 Fq → Vec 6 Fq × Finisher) (void : α)
    (last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St → Coin.P α) :
    game 𝒜 A use void last = Coin.unif (Fin 32 → Fin 256) >>= fun rho => setup A >>= fun r => r.2.elim (pure void) fun key =>
      play (𝒜 rho A (use key.1 key.2).1 r.1) A rho (use key.1 key.2).1 (use key.1 key.2).2
        (last rho (use key.1 key.2).1) := by
  unfold game setup
  generalize keygen (S := Fq) A = c
  simp only [bind_assoc]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun ⟨squares, c1⟩ => congrArg _ (funext fun ⟨cubes, c2⟩ =>
    congrArg _ (funext fun ⟨_, c3⟩ => ?_))))
  rcases c3 with (_ | ⟨s1, t₀⟩) | _ | _ <;> rfl
theorem Base.ite_bind (c : Prop) [Decidable c] (p p' : Coin.Prog Q R α) (f : α → Coin.Prog Q R β) :
    (if c then p else p') >>= f = if c then p >>= f else p' >>= f := by split <;> rfl
theorem draw_eq (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop)
    (s : St) (r : Ready Fq) (mu : Bytes) : draw A s1 s2 t b swap s r mu =
    Coin.unif Out >>= fun out => s.hash (take 48 out) >>= fun o => masks >>= fun (lam, lam', xi, u) =>
      let c := sampleInBall o
      let x := xOf A xi ((b s.msgs.length).getD (A.app lam - lam') + scale c t) u
      let v : View := (w1Of r.d x u, xi + 8 • scale c s1, x - 16 • scale c s2)
      let ok := accepts r.d v.2.1 v.2.2
      (if ¬ ok ∧ swap s.msgs.length then Subtype.val <$> Coin.unif {v : View // ¬ accepts r.d v.2.1 v.2.2} else pure v)
        >>= fun v => pure (shown r.d v lam ok, { s with set := Function.update s.set (mu ++ w1Encode v.1) out }) := by
  unfold draw masks xOf
  simp only [bind_assoc, pure_bind, ← sub_sub]
  refine congrArg _ (funext fun out => congrArg _ (funext fun o => congrArg _ (funext fun lam =>
    congrArg _ (funext fun lam' => congrArg _ (funext fun xi => congrArg _ (funext fun u => ?_))))))
  rw [Base.ite_bind]
  unfold shown digits w1Of yOf
  rfl

end Gyre.Unfiltered
