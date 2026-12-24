import MoulinTables.Proof.Wire.Locks.Defs
import MoulinTables.Proof.Wire.Locks.Both

/-! # The secrets of a coin or a kit, read cell by cell -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {K K' : Cells R}

theorem run_cell (c : Cell p) (K : Cells R) : lawWith (ro (Cell.law R)) (cell c) K = ro (Cell.law R) c K := lawWith_call _ _ _
/-- The cells of one owner on a coin or a kit. -/
def OfCoin (n : Name) (l : p.Party) (c : Cell p) : Prop := c = .key (.gate n l) ∨ c = .blind n l
def OfKit (κ : Name) (l : p.Party) (c : Cell p) : Prop := c = .key (.rej κ l) ∨ c = .key (.acc κ l) ∨ c = .key (.guard κ l) ∨ c = .shade κ l
/-- The cells hold these values. -/
def CoinAt (K : Cells R) (n : Name) (l : p.Party) (a : R.K × R.K × R.K) : Prop := K (.key (.gate n l)) = some a.1 ∧ K (.blind n l) = some a.2
def KitAt (K : Cells R) (κ : Name) (l : p.Party) (a : (R.K × R.K) × R.L × R.L) : Prop :=
  K (.key (.rej κ l)) = some a.1.1 ∧ K (.key (.acc κ l)) = some (a.1.1 + a.1.2) ∧ K (.key (.guard κ l)) = some a.2.1 ∧ K (.shade κ l) = some a.2.2

theorem coin_drawn {n : Name} {s : CoinKeys R} (h : ∀ l, CoinAt K n l (s l)) : lawWith (ro (Cell.law R)) (coinCells n) K = .pure (s, K) :=
  each_drawn _ s K fun l => by
    rw [lawWith_seq, run_cell, ro_some _ (h l).1, PMF.pure_bind, lawWith_seq, run_cell, ro_some _ (h l).2, PMF.pure_bind]; rfl
theorem kit_drawn {κ : Name} {s : KitKeys R} (h : ∀ l, KitAt K κ l (s l)) : lawWith (ro (Cell.law R)) (kitCells κ) K = .pure (s, K) :=
  each_drawn _ s K fun l => by
    obtain ⟨a, b, c, d⟩ := h l
    rw [lawWith_seq, run_cell, ro_some _ a, PMF.pure_bind, lawWith_seq, run_cell, ro_some _ b, PMF.pure_bind, lawWith_seq, run_cell, ro_some _ c,
      PMF.pure_bind, lawWith_seq, run_cell, ro_some _ d, PMF.pure_bind, add_sub_cancel_left]; rfl

/-- A read of a new cell. -/
theorem fresh_cell (c : Cell p) (h : K c = none) : Both (fun a r => r.1 = a ∧ r.2 c = some a ∧ ∀ c', c' ≠ c → r.2 c' = K c') (Cell.law R c)
    (lawWith (ro (Cell.law R)) (cell c) K) := by
  rw [run_cell, ro_none _ h]
  have := Both.maps (Rel := fun a (r : c.Val R × Cells R) => r.1 = a ∧ r.2 c = some a ∧ ∀ c', c' ≠ c → r.2 c' = K c') (Cell.law R c) (f := id)
    (g := fun v => (v, update K c (some v))) fun v => ⟨rfl, update_self c (some v) K, fun _ e => update_of_ne e (some v) K⟩
  rwa [PMF.map_id] at this
theorem coin_fresh {n : Name} (h : ∀ l c, OfCoin n l c → K c = none) :
    Both (fun s r => r.1 = s ∧ (∀ l, CoinAt r.2 n l (s l)) ∧ ∀ c, (∀ l, ¬ OfCoin n l c) → r.2 c = K c) (unif (CoinKeys R))
      (lawWith (ro (Cell.law R)) (coinCells n) K) := by
  rw [unif_pi]
  refine each_fresh _ _ (OfCoin n) (fun l a K => CoinAt K n l a) (fun l K h => ?_) ?_ ?_ K h
  · rw [unif_prod, lawWith_seq]
    refine (fresh_cell (.key (.gate n l)) (h _ (.inl rfl))).seq ?_
    rintro a ⟨_, K₁⟩ ⟨rfl, s₁, o₁⟩
    rw [lawWith_seq, PMF.map]
    refine (fresh_cell (K := K₁) (.blind n l) ((o₁ (.blind n l) nofun).trans (h _ (.inr rfl)))).seq ?_
    rintro b ⟨_, K₂⟩ ⟨rfl, s₂, o₂⟩
    exact Both.pure ⟨rfl, ⟨(o₂ (.key (.gate n l)) nofun).trans s₁, s₂⟩, fun c hc => (o₂ c fun e => hc (.inr e)).trans (o₁ c fun e => hc (.inl e))⟩
  · rintro i j c (rfl | rfl) (e | e) <;> cases e <;> rfl
  · exact fun l a K K' e h => ⟨(e _ (.inl rfl)).trans h.1, (e _ (.inr rfl)).trans h.2⟩
theorem unif_seeds : unif ((R.K × R.K) × R.L × R.L) = (unif R.K).bind fun a => (unif R.K).bind fun b => (unif R.L).bind fun x =>
    (unif R.L).bind fun y => .pure ((a, b - a), x, y) := by
  have e (a : R.K) : unif R.K = (unif R.K).map (· - a) := (unif_map_equiv (Equiv.subRight a)).symm
  refine ext_mean fun φ => ?_
  rw [unif_prod, unif_prod]
  simp only [mean_bind, mean_map, mean_pure]
  refine congrArg _ (funext fun a => ?_)
  conv_lhs => rw [e a, mean_map]
  refine congrArg _ (funext fun b => ?_)
  rw [unif_prod]; simp only [mean_bind, mean_map]
theorem kit_fresh {κ : Name} (h : ∀ l c, OfKit κ l c → K c = none) :
    Both (fun s r => r.1 = s ∧ (∀ l, KitAt r.2 κ l (s l)) ∧ ∀ c, (∀ l, ¬ OfKit κ l c) → r.2 c = K c) (unif (KitKeys R))
      (lawWith (ro (Cell.law R)) (kitCells κ) K) := by
  rw [unif_pi]
  refine each_fresh _ _ (OfKit κ) (fun l a K => KitAt K κ l a) (fun l K h => ?_) ?_ ?_ K h
  · rw [unif_seeds, lawWith_seq]
    refine (fresh_cell (.key (.rej κ l)) (h _ (.inl rfl))).seq ?_
    rintro a ⟨_, K₁⟩ ⟨rfl, s₁, o₁⟩
    rw [lawWith_seq]
    refine (fresh_cell (K := K₁) (.key (.acc κ l)) ((o₁ (.key (.acc κ l)) nofun).trans (h _ (.inr (.inl rfl))))).seq ?_
    rintro b ⟨_, K₂⟩ ⟨rfl, s₂, o₂⟩
    rw [lawWith_seq]
    refine (fresh_cell (K := K₂) (.key (.guard κ l)) ((o₂ (.key (.guard κ l)) nofun).trans ((o₁ (.key (.guard κ l)) nofun).trans
      (h _ (.inr (.inr (.inl rfl))))))).seq ?_
    rintro x ⟨_, K₃⟩ ⟨rfl, s₃, o₃⟩
    rw [lawWith_seq]
    refine (fresh_cell (K := K₃) (.shade κ l) ((o₃ (.shade κ l) nofun).trans ((o₂ (.shade κ l) nofun).trans ((o₁ (.shade κ l) nofun).trans
      (h _ (.inr (.inr (.inr rfl)))))))).seq ?_
    rintro y ⟨_, K₄⟩ ⟨rfl, s₄, o₄⟩
    refine Both.pure ⟨rfl, ⟨?_, ?_, (o₄ (.key (.guard κ l)) nofun).trans s₃, s₄⟩, fun c hc => ?_⟩
    · exact (o₄ (.key (.rej κ l)) nofun).trans ((o₃ (.key (.rej κ l)) nofun).trans ((o₂ (.key (.rej κ l)) nofun).trans s₁))
    · exact (o₄ (.key (.acc κ l)) nofun).trans ((o₃ (.key (.acc κ l)) nofun).trans (s₂.trans (congrArg some (add_sub_cancel _ _).symm)))
    · simp only [OfKit, not_or] at hc
      exact (o₄ c hc.2.2.2).trans ((o₃ c hc.2.2.1).trans ((o₂ c hc.2.1).trans (o₁ c hc.1)))
  · rintro i j c (rfl | rfl | rfl | rfl) (e | e | e | e) <;> cases e <;> rfl
  · exact fun l a K K' e h => ⟨(e _ (.inl rfl)).trans h.1, (e _ (.inr (.inl rfl))).trans h.2.1, (e _ (.inr (.inr (.inl rfl)))).trans h.2.2.1,
      (e _ (.inr (.inr (.inr rfl)))).trans h.2.2.2⟩

end MoulinTables.Wire.Locks
