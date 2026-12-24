import Graupel.Keygen.Quantum.Proof.Tosses.SettleOpen
/-! # From the box to the ideal form -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical Function Finset
open scoped ENNReal
namespace Settle
variable {P : Plan} {Φ : Strings P} {g : Tables Φ} {n₀ : ℕ}

theorem leaves_law {Q α τ : Type} {R : Q → Type} (h : (y : Q) → τ → PMF (R y × τ)) {E : α → Prop} {p : Prog Q R α} (l : Leaves E p) (t : τ) :
    ∀ r ∈ (lawWith h p t).support, E r.1 := by
  induction p generalizing t with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact l
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) t r hb
  | ask x k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (l b.1) b.2 r hb
theorem flag_stays {Q : Type} {R : Q → Type} (o : Ops Φ R) (x : Call P) (u : State P × Prop) (lost : u.2) : Leaves (·.2.2) (o.host x u) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩ <;> simp only [Ops.host]
  · exact leaves_map _ fun _ => lost
  · split
    · exact lost
    · split_ifs
      exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => lost, leaves_map _ fun _ => lost]
  · split
    exacts [lost, leaves_map _ fun _ => lost, lost]
  · refine leaves_bind (leaves_true _) ?_
    rintro (_ | m) -
    exacts [lost, leaves_map _ fun _ => .inl lost]
def Rel (g : Tables Φ) (n₀ n : ℕ) (s : (State P × Prop) × Box Φ) (t : State P × Unit) : Prop := ¬ s.1.2 ∧ Good g n₀ n s.1.1 s.2 t.1
theorem step (n : ℕ) (x : Call P) (s : (State P × Prop) × Box Φ) (t : State P × Unit) (F : x.Ans × (State P × Prop) × Box Φ → ℝ≥0∞)
    (F' : x.Ans × State P × Unit → ℝ≥0∞) (l : (isStep x).toNat ≤ n) (e : Rel g n₀ n s t) (one : ∀ r, F r ≤ 1) (dead : ∀ r, r.2.1.2 → F r = 0)
    (next : ∀ r s' t', Rel g n₀ (n - (isStep x).toNat) s' t' → F (r, s') ≤ F' (r, t')) :
    mean (Common.under (inBox g n₀) (setting Φ).host x s) F ≤
      mean (Common.under (onCells g) ideal x t) F' + (isStep x).toNat * (n₀ / Fintype.card P.M : ℝ≥0∞) := by
  obtain ⟨⟨z, lost⟩, t₀⟩ := s
  obtain ⟨z', ⟨⟩⟩ := t
  obtain ⟨safe, e⟩ : ¬ lost ∧ Good g n₀ n z t₀ z' := e
  have left := gives_left g (m := n₀) e.com e.toss e.crs
  have right := gives_right g z'
  have less := e.less (Nat.sub_le n (isStep x).toNat)
  have same (r) := next r ((z, lost), t₀) (z', ()) ⟨safe, less⟩
  simp only [Common.under, mean_map]
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩ <;> simp only [Ops.host, ideal, e.vowed]
  · simp only [mean_lawWith_map, left x, right x, mean_pure]
    exact le_add_right (same _)
  · refine le_add_right ?_
    rcases h : z'.vowed (s, j) with _ | c
    swap
    · simp only [lawWith_pure, mean_pure]; exact same _
    by_cases late : j ∈ P.late s
    · simp only [late, not_true, if_false, setting, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_unif_prod]
      exact mean_mono _ fun f _ => mean_mono _ fun w _ => next _ _ (vowing z' s j (f, w) none, ()) ⟨safe, less.vowing h (by simp [late])⟩
    · simp only [late, not_false_eq_true, if_true, mean_lawWith_map, left.vow, right.vow, mean_bind, mean_map]
      exact mean_mono _ fun y _ => mean_mono _ fun r _ => next _ _ _ ⟨safe, less.vowing h (by simp [late])⟩
  · rcases h : z'.vowed (s, j) with _ | ⟨c, _ | r⟩
    · simp only [lawWith_pure, mean_pure]; exact le_add_right (same _)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
      simp only [mean_lawWith_map, mean_lawWith_seq, mean_lawWith_sample]
      rw [Nat.add_sub_cancel] at next
      refine (opens_le (k := k) (F := fun r => F (r.1.1, (wrote z s j k c r.1, lost), r.2)) (F' := fun r => F' (r.1.1, r.1.2, r.2)) e h
        (fun _ => one _) fun y t' w' good => next y.1 ((wrote z s j k c y, lost), t') (w', ()) ⟨safe, good⟩).trans_eq ?_
      simp
    · simp only [lawWith_pure, mean_pure]; exact le_add_right (same _)
  · refine le_add_right ?_
    simp only [mean_lawWith_seq, left.total, right.total, mean_pure]
    rcases h : sums (vals g z') s k r ((P.who s).sort (· ≤ ·)) 0 with _ | m
    · simp only [lawWith_pure, mean_pure]; exact same _
    simp only [mean_lawWith_map, left.expand, mean_pure]
    by_cases twice : Twice z s k r
    · exact (dead (_, (z, lost ∨ Twice z s k r), t₀) (Or.inr twice)).trans_le zero_le
    have kept (y) := next y ((z, lost ∨ Twice z s k r), t₀) (z', ()) ⟨fun x => x.elim safe twice, less⟩
    rcases d : z'.done s with _ | ⟨k', v⟩
    · simp only [mean_lawWith_map, right.expand, mean_pure]; exact kept _
    by_cases a : k' = k
    · subst a
      simp only [if_true, lawWith_pure, mean_pure, e.read h d twice]; exact kept _
    · simp only [if_neg a, mean_lawWith_map, right.expand, mean_pure]; exact kept _
theorem start : Rel g n₀ n₀ ((.init P, False), 0, fun _ => none) (.init P, ()) :=
  ⟨id, (zero_add _).le, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, by simp, nofun, fun _ _ _ _ => rfl, nofun, nofun, nofun⟩

/-! ## The ideal form on the tables of the box -/
def place : Cell P → Fac P ⊕ Spot P
  | .print s j r => .inl (.inl ((s, j), r)) | .pad s j f => .inl (.inr ((s, j), f)) | .toss s m => .inr (.inl (s, m)) | .crs m => .inr (.inr m)
variable (Φ) in
def reading : (c : Cell P) → Two (Fac.Ans P) (Strs Φ) (place c) → c.Ans
  | .print .. => id | .pad .. => id | .toss .. => Φ.a | .crs _ => Φ.b
theorem place_injective : Injective (place (P := P)) := by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) e <;> simp_all [place]
theorem fixed_place {α : Type} (p : Prog (Cell P) Cell.Ans α) :
    fixed g (p.via fun z => reading Φ z <$> call (place z)) = (lawWith (onCells g) p ()).map Prod.fst := by
  induction p with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have : reading Φ z (g (place z)) = cells g z := by cases z <;> rfl
    rw [lawWith, onCells, PMF.pure_bind, ← ih, ← this]; rfl
theorem ideal_eq (A : Player P) : idealChance A = (lazy (laws (facLaw P) fun _ : Spot P => unif Φ.Y)
    ((((fun r => decide r.1) <$> A.serve ideal (.init P) : Prog _ _ Bool)).via fun z => reading Φ z <$> call (place z)) (fun _ => none) true).toReal := by
  rw [Hop.tables.1 _ _ _ _ _ Cell.law _ place (reading Φ) _ place_injective (by rintro (_ | _ | _ | _); exacts [PMF.map_id _, PMF.map_id _, Φ.ha, Φ.hb]),
    idealChance, Env.Pr, Env.law_random, lazy_map, lazy_map, ← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
  simp
end Settle
open Settle in
theorem settles : Settles := fun P Φ A n few => by
  rw [redrawn, game_eq, box_served, served, ideal_eq (Φ := Φ)]
  have top : ((n : ℝ≥0∞) * (n / Fintype.card P.M)).toReal = n ^ 2 / Fintype.card P.M := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; ring
  rw [← top]
  refine toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))) ?_
  have : ∀ z, Countable (Two (Fac.Ans P) (Strs Φ) z) := by rintro ((_ | _) | _) <;> infer_instance
  refine (lazy_le _ _ _ (pure false) 1 _ fun g => ?_).trans_eq (congrArg (· + _) ((congrArg₂ _ (one_mul _) (by simp [lazy_pure])).trans (add_zero _)))
  rw [fixed_place, fixed_map, fixed_served, ← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, Ops.run, mean_lawWith_serve, mean_lawWith_map,
    mean_lawWith_serve, one_mul]
  refine le_trans ?_ (add_le_add_left le_self_add _)
  refine counted (Rel g n) (·.1.2) (fun _ => ind_le_one _) (fun x s b r hr => ?_) (fun a s b => ind_neg ?_) (fun _ a s t e => ind_mono ?_)
    step few start
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact leaves_law _ (flag_stays _ x _ b) _ y hy
  · simp [verdict, b]
  · simp only [verdict, decide_eq_true_eq]; exact fun x => x.1
end MoulinUnaided.EngineWire.Tosses.Lifted
