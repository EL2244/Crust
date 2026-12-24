import Fips204.Proof.Derived.Respond
import Fips204.Proof.Derived.Laws
import Common.Tools.Encoding
/-! # Reads of one lazily sampled table by two programs side by side -/
noncomputable section
namespace Fips204.Derived
open Common Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {α β : Type} {n : ℕ} {G : Bytes → ℕ → Fin 256} {b : Bound} {T : Table}

abbrev LongProg := Prog Bytes fun _ => Long
/-- The run of a program on the lazily sampled oracle, from the table T. -/
abbrev run (p : LongProg α) (T : Table) : PMF (α × Table) := lawWith (ro longs) p T
/-- The games' hash, and a secret read of Game 1. -/
def short (y : Bytes) : LongProg Out := head <$> call y
abbrev fresh (_ : Bytes) : LongProg Long := sample (unif Long)
def ballRate (b : Bound) : ℝ≥0∞ := mean (unif Long) fun o => ind (ballOf b o = none)
theorem ballFails_eq : ballFails b = (ballRate b).toReal := by rw [ballFails, ← mean_ind]; rfl
/-- SampleInBall ends on each answer that the table holds at a point of 48 bytes. -/
def Good (b : Bound) (T : Table) : Prop := ∀ y o, y.length = 48 → T y = some o → ballOf b o ≠ none
def Grows (T T' : Table) : Prop := ∀ y o, T y = some o → T' y = some o
theorem Grows.trans {T T' T'' : Table} (a : Grows T T') (c : Grows T' T'') : Grows T T'' := fun y o h => c y o (a y o h)

theorem read_step (hT : Good b T) (y : Bytes) :
    Both (fun r r' => r = r' ∧ Good b r.2 ∧ Grows T r.2 ∧ r.2 y = some r.1) (if y.length = 48 then ballRate b else 0)
      (ro longs y T) (ro longs y T) := by
  refine (Both.off (Bad := fun r => ¬ Good b r.2) _ ?_).supp.mono (fun r r' ⟨⟨e, g⟩, s, _⟩ => ⟨e, not_not.1 g, ?_⟩) le_rfl
  · rcases e : T y with _ | o
    · rw [ro_none _ e, mean_map]
      have key (o : Long) : ¬ Good b (upd T y o) → y.length = 48 ∧ ballOf b o = none := fun h => by
        by_contra c
        refine h fun z o' hz e' f => ?_
        by_cases x : z = y
        · subst x; rw [upd_self] at e'; cases e'; exact c ⟨hz, f⟩
        · rw [upd_ne _ x] at e'; exact hT z o' hz e' f
      split_ifs with l
      · exact mean_ind_mono _ fun o _ h => (key o h).2
      · exact mean_le _ fun o _ => (ind_neg fun h => l (key o h).1).le
    · rw [ro_some _ e, mean_pure, ind_neg (not_not.2 hT)]; exact zero_le
  · obtain ⟨u, v⟩ := mem_ro _ s
    have u' : r.2 = upd T y r.1 := u
    rw [u']
    refine ⟨fun z o h => ?_, upd_self ..⟩
    by_cases x : z = y
    · subst x; rw [upd_self, v o h]
    · rw [upd_ne _ x, h]
theorem read_bind (hT : Good b T) (y : Bytes) {f : Long → LongProg α} {f' : Out → LongProg β} {Rel ε}
    (h : ∀ o T', Good b T' → Grows T T' → T' y = some o → Both Rel ε (run (f o) T') (run (f' (head o)) T')) :
    Both Rel ((if y.length = 48 then ballRate b else 0) + ε) (run (call y >>= f) T) (run (short y >>= f') T) := by
  rw [short, bind_map_left]
  exact (read_step hT y).bind fun r r' ⟨e, g, w, v⟩ => e ▸ h r.1 r.2 g w v
theorem run_readAll (pt : Fin n → Bytes) (f : List (Bytes × Long) → LongProg α) (T : Table) :
    run (readAll fresh (List.ofFn pt) >>= f) T =
      (each n fun _ => unif Long).bind fun os => run (f (List.ofFn fun i => (pt i, os i))) T := by
  induction n generalizing f with
  | zero => simp only [List.ofFn_zero, readAll, pure_bind, each_zero]; exact (PMF.pure_bind (Fin.elim0 : Fin 0 → Long) fun _ => run (f []) T).symm
  | succ n ih =>
    simp only [List.ofFn_succ, readAll, bind_assoc, pure_bind, each_succ]
    rw [run, lawWith_sample_seq]
    refine Eq.trans ?_ (PMF.bind_bind ..).symm
    refine congrArg (PMF.bind _) (funext fun o => ?_)
    refine (ih _ _).trans (Eq.trans ?_ (PMF.bind_bind ..).symm)
    refine congrArg (PMF.bind _) (funext fun os => ?_)
    exact (PMF.pure_bind (Fin.cons o os : Fin (n + 1) → Long) fun os' : Fin (n + 1) → Long => run (f ((pt 0, os' 0) :: List.ofFn fun i => (pt i.succ, os' i.succ))) T).symm
theorem counter_inj (rho : Bytes) (kappa : ℕ) (hn : n ≤ 256) :
    Function.Injective fun r : Fin n => rho ++ integerToBytes (kappa + r) 2 := fun r s e => by
  have := congrArg Fin.val (List.cons.inj (by simpa only [integerToBytes_two] using List.append_cancel_left e)).1
  have := r.isLt; have := s.isLt
  simp only [Fin.val_ofNat] at *
  exact Fin.ext (by omega)
theorem range_ofFn (f : ℕ → α) (n : ℕ) : (List.range n).map f = List.ofFn fun i : Fin n => f i :=
  List.ext_getElem (by simp) fun i _ _ => by simp

end Fips204.Derived
