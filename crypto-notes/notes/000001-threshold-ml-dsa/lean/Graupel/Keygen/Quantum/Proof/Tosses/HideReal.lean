import Graupel.Keygen.Quantum.Proof.Tosses.HideBox
import Common.Tools.Law
import Common.Tools.Prog
/-! # The real form, with the openings of late holders in private cells -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical Function Finset
open scoped ENNReal
variable {P : Plan} {Φ : Strings P} {A : Player P}

def toBasic : Hash P → Spot P ⊕ Pt P | .commit s j r => .inr ((s, j), r) | .toss s m => .inl (.inl (s, m)) | .crs m => .inl (.inr m)
def fromBasic : (x : Hash P) → Basic Φ (toBasic x) → x.Ans | .commit .. => id | .toss .. => Φ.a | .crs _ => Φ.b
def reading (Φ : Strings P) (x : Hash P) : Prog _ (Basic Φ) x.Ans := fromBasic x <$> call (toBasic x)
theorem real_eq : realChance A = (lazy (basicLaw Φ) (((fun r => decide r.1) <$> A.serve real (.init P)).via (reading Φ)) (fun _ => none) true).toReal := by
  unfold reading
  rw [tables.1 _ _ _ _ _ law _ toBasic fromBasic _ ?_ ?_, realChance, Env.Pr, Env.law_random, lazy_map, lazy_map, PMF.map_apply,
    PMF.map_apply]
  · exact congrArg _ (tsum_congr fun r => by simp)
  · rintro (_ | _ | _) (_ | _ | _) e <;> simp_all [toBasic]
  · rintro (_ | _ | _)
    exacts [PMF.map_id _, Φ.ha, Φ.hb]
theorem avg_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (f : β → ℝ≥0∞) :
    avg (unif α) (fun a => f (e a)) = avg (unif β) f := by
  unfold avg; simp only [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq fun b => (Fintype.card β : ℝ≥0∞)⁻¹ * f b
variable (g : (z : Spot P ⊕ Pt P) → Basic Φ z)
def plainValues (x : Hash P) : x.Ans := fromBasic x (g (toBasic x))
def still (x : Hash P) (_ : Unit) : PMF (x.Ans × Unit) := .pure (plainValues g x, ())
theorem fixed_reading {β : Type} (p : Prog (Hash P) (Hash.Ans P) β) :
    fixed g (p.via (reading Φ)) = (lawWith (still g) p ()).map Prod.fst := by
  induction p with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (ih _).trans (congrArg _ (PMF.pure_bind (plainValues g x, ()) fun r => lawWith (still g) (k r.1) r.2).symm)
theorem gives_real : Gives (still g) () call (plainValues g) := fun _ => lawWith_call ..
/-- What the two games hold for one label. -/
def Link (l : Lab P) (o₀ o : Option ((P.Fp × P.W) × Option P.Rnd)) (n : Option P.Rnd) : Prop := match o with
  | none => o₀ = none ∧ n = none
  | some (c, some r) => o₀ = some (c, some r)
  | some (c, none) => ∃ r, o₀ = some (c, some r) ∧ n = some r ∧ c.1 = (g (.inr (l, r))).1
def Linked (z₀ : State P) (u : (State P × Prop) × Tab (Names P)) : Prop :=
  (∀ l, Link g l (z₀.vowed l) (u.1.1.vowed l) (u.2 l)) ∧ ∀ s j r y, u.1.1.com (s, j, r) = some y → y = g (.inr ((s, j), r))
variable {g}
theorem gives_named {z₀ u} (h : Linked g z₀ u) :
    Gives (onFixed g (keeps fun _ => unif P.Rnd)) u.2 ((named Φ).look u.1.1) (plainValues g) := by
  have : values u.1.1 (fun p => g (.inr p)) (fun x => g (.inl x)) = plainValues g := by
    funext x
    rcases x with ⟨s, j, r⟩ | _ | _
    · rcases e : u.1.1.com (s, j, r) with _ | y <;> simp only [values, e, Option.getD]
      exacts [rfl, h.2 s j r y e]
    all_goals rfl
  exact this ▸ gives_look (fun _ _ => PMF.bind_pure _) fun _ => PMF.bind_pure _
theorem Linked.set {z₀ z : State P} {b T} (h : Linked g z₀ ((z, b), T)) (l : Lab P) {o₀ o n} (e : Link g l o₀ o n) (l' : Lab P) :
    Link g l' (update z₀.vowed l o₀ l') (update z.vowed l o l') (update T l n l') := by
  by_cases c : l' = l
  · subst c; simpa only [update_self] using e
  · simpa only [update_of_ne c] using h.1 l'
theorem real_step (x : Call P) (z₀ : State P) (u : (State P × Prop) × Tab (Names P)) (F F') (h : Linked g z₀ u)
    (e : ∀ r s' t', Linked g s' t' → F (r, s') ≤ F' (r, t')) : avg (fixed g ((real x z₀).via (reading Φ))) F ≤
    avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((named Φ).host x u.1).serve (keeps fun _ => unif P.Rnd) u.2)) F' := by
  obtain ⟨⟨z, b⟩, T⟩ := u
  have a := gives_real g; have a' := gives_named h
  rw [fixed_reading, fixed_map, fixed_served, Key.avg_map, Key.avg_map]
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · simp only [real, Ops.host, lawWith_map, a x, a' x, PMF.pure_map, avg_pure]
    exact e _ _ _ h
  · have l := h.1 (s, j)
    simp only [real, Ops.host]
    rcases v : z.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> simp only [v, Link] at l
    · rw [l.1]
      dsimp only
      split_ifs with late
      · rw [a.vow, lawWith_seq]
        have : lawWith (onFixed g (keeps fun _ => unif P.Rnd)) ((named Φ).first (s, j)) T =
            (unif P.Rnd).map fun r => ((g (.inr ((s, j), r))).1, update T (s, j) (some r)) := by
          simp only [named, lawWith, onFixed, keeps, l.2, fixed_map]
          change PMF.bind (PMF.map _ ((unif P.Rnd).bind .pure)) _ = _
          rw [PMF.bind_pure, PMF.bind_map]
          refine congrArg _ (funext fun r => ?_)
          change PMF.bind (PMF.map _ (.pure (g (.inr ((s, j), r))))) _ = _
          rw [PMF.pure_map, PMF.pure_bind]
          dsimp only [Function.comp]
          congr!
        simp only [this, Key.avg_bind', Key.avg_map, lawWith_map, lawWith_sample]
        rw [Key.avg_comm]
        refine avg_le_avg fun r _ => ?_
        let y := g (.inr ((s, j), r))
        refine le_of_le_of_eq (avg_le_avg fun x _ => e _ _ ((vowing z s j (y.1, y.2 + P.enc x) none, b), update T (s, j) (some r))
          ⟨fun l' => ?_, h.2⟩) ?_
        · exact h.set (s, j) (o₀ := some ((y.1, y.2 + P.enc x), some r)) (o := some (_, none)) ⟨r, rfl, rfl, rfl⟩ l'
        · exact avg_equiv (P.enc.trans (Equiv.addLeft y.2)) fun w => F' ((y.1, w), (vowing z s j (y.1, w) none, b), update T (s, j) (some r))
      · simp only [lawWith_map, a.vow, a'.vow, Key.avg_bind', Key.avg_map]
        refine avg_le_avg fun x _ => avg_le_avg fun r _ => e _ _ _ ⟨fun l' => ?_, h.2⟩
        have := h.set (s, j) (o := some (((plainValues g (.commit s j r)).1, (plainValues g (.commit s j r)).2 + P.enc x), some r)) (n := T (s, j)) rfl l'
        rwa [update_eq_self] at this
    · obtain ⟨r, l, -⟩ := l
      simp only [l, lawWith_pure, avg_pure]; exact e _ _ _ h
    · simp only [l, lawWith_pure, avg_pure]; exact e _ _ _ h
  · have l := h.1 (s, j)
    simp only [real, Ops.host]
    rcases v : z.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> simp only [v, Link] at l
    · simp only [l.1, lawWith_pure, avg_pure]; exact e _ _ _ h
    · obtain ⟨r, l, n, f⟩ := l
      have : lawWith (onFixed g (keeps fun _ => unif P.Rnd)) ((named Φ).opens s j k c z) T = .pure ((r, (g (.inr ((s, j), r))).2), T) := by
        simp only [named, lawWith, onFixed, keeps, n]
        exact (PMF.pure_bind ..).trans (PMF.pure_bind ..)
      simp only [l, lawWith_map, this, PMF.pure_map, avg_pure, lawWith_pure]
      refine e _ _ _ ⟨fun l' => ?_, fun s' j' r' y w => ?_⟩
      · have := h.set (s, j) (o₀ := z₀.vowed (s, j)) (o := some (c, some r)) (n := T (s, j)) l l'
        rwa [update_eq_self, update_eq_self] at this
      · by_cases c' : (s', j', r') = (s, j, r)
        · cases c'
          cases (update_self ..).symm.trans w
          exact Prod.ext f rfl
        · exact h.2 _ _ _ _ ((update_of_ne c' ..).symm.trans w)
    · simp only [l, lawWith_pure, avg_pure]; exact e _ _ _ h
  · simp only [real, Ops.host, lawWith_seq, a.total, a'.total, PMF.pure_bind]
    rcases sums (plainValues g) s k r ((P.who s).sort (· ≤ ·)) 0 with _ | m
    · simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map, avg_pure]
      exact e _ _ _ h
    · simp only [Option.elim, lawWith_map, a.expand, a'.expand, PMF.pure_map, avg_pure]
      exact e _ _ _ h
theorem real_le : realChance A ≤ plain (laws (basicLaw Φ) fun _ => unif P.Rnd) (named Φ) False A := by
  rw [real_eq (Φ := Φ), plain_keeps, served]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have : ∀ z, Countable (Basic Φ z) := fun | .inl _ | .inr _ => inferInstance
  generalize e : (fun r => verdict False r.1) <$> ((named Φ).run A).serve (keeps fun _ => unif P.Rnd) (fun _ => none) = p
  refine (lazy_le _ _ p (pure false) 1 0 fun g => le_trans ?_ (le_self_add.trans le_self_add)).trans_eq (by simp [lazy_pure])
  rw [one_mul, ← e, Ops.run, serve_serve_pair, Functor.map_map, Hop.via_map, Hop.via_serve]
  refine le_of_eq_of_le (fixed_run g _ (fun a _ => pure (decide a)) A _) (le_of_le_of_eq ?_
    (fixed_run g _ (fun a (u : (State P × Prop) × Tab (Names P)) => pure (verdict False (a, u.1))) A _).symm)
  exact val_le_rel (Linked g) (fun a s t _ => by simp [verdict]) real_step A _ _ ⟨fun _ => ⟨rfl, rfl⟩, nofun⟩
end MoulinUnaided.EngineWire.Tosses.Lifted
