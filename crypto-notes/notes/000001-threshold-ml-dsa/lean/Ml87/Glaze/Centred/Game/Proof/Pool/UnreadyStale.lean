import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadySeats
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyOk
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyFresh
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyStale` at the constants of ML-DSA-87.
/-! # Calls are rarely stale -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))

theorem full_noted (Qa Qr : ℕ) (x : Mid Γ) (s : (St Γ × Ghost Γ) × Prop) :
    (full C Qa Qr x s).map (fun r => (r.1, r.2.1)) = noted C Qa Qr x s.1 := by
  have e := lawWith_abs (h := watched C (Listed s.1.1.1)) (h' := low C) Prod.fst
    (fun y t => by rw [watched, PMF.map_comp]; exact PMF.map_id _) (upper C Qa Qr x s.1.1.1) (s.1.1.2, s.2)
  rw [full, noted, lateFlat_eq, ← e, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
variable {C} in
theorem mem_full {Qa Qr : ℕ} {x : Mid Γ} {s : (St Γ × Ghost Γ) × Prop} {r : x.Ans × (St Γ × Ghost Γ) × Prop}
    (hr : r ∈ (full C Qa Qr x s).support) : (r.1, r.2.1.1) ∈ (lateFlat C Qa Qr true true true x s.1.1).support := by
  have : (r.1, r.2.1) ∈ (noted C Qa Qr x s.1).support := full_noted C Qa Qr x s ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  obtain ⟨w, hw, e⟩ := (PMF.mem_support_map_iff ..).1 this
  rwa [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]
/-- A step with no stale call keeps the digests apart and avoids the listed ones. -/
theorem full_avoids (N : Γ.ρ.N ≤ 25) {Qa Qr : ℕ} {x : Mid Γ} {s : (St Γ × Ghost Γ) × Prop} (hs : Seated C s.1.1)
    {r : x.Ans × (St Γ × Ghost Γ) × Prop} (hr : r ∈ (full C Qa Qr x s).support) (fresh : ¬ r.2.2) :
    ¬ s.2 ∧ (Apart s.1.1.2 → Apart r.2.1.1.2 ∧ Avoids (Listed s.1.1.1) s.1.1.2 r.2.1.1.2) := by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (ok_upper C N Qa Qr x hs).fresh w hw fresh

variable {C} {K : Set Dig} {t t' : LowSt Γ} {y : LowOp Γ} {p : PMF (LowSt Γ × Prop)}
/-- The secrets that were tried for names that have none yet. -/
def Open (t : LowSt Γ) : Set (Name Γ × B32) := {q | t.sec.names q.1 = none ∧ q.2 ∈ Tried t q.1}
theorem Is.open {N Tb M T} (h : Is t N Tb M T) {q : Name Γ × B32} : q ∈ Open t ↔ N q.1 = none ∧ ((∃ x, Tb (q.1, x, q.2) ≠ none) ∨
    q.1.1 = 1 ∧ ∃ seed L d, L q.1.2.2 = some (d, q.2) ∧ T (.checkSeed q.1.2.1 seed L) ≠ none) := by
  simp only [Open, Tried, h.names, h.table, h.toss, Set.mem_ofPred_eq]
theorem open_le (f : Party Γ.ρ → Name Γ × B32) (h : ∀ q ∈ Open t', q ∈ Open t ∨ ∃ l, f l = q) :
    ((Open t').ncard : ℝ≥0∞) ≤ (Open t).ncard + Γ.ρ.N := by
  have : (Set.range f).ncard ≤ Γ.ρ.N := by
    rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
  exact_mod_cast (Set.ncard_le_ncard (t := Open t ∪ Set.range f) h (Set.toFinite _)).trans
    ((Set.ncard_union_le ..).trans (Nat.add_le_add_left this _))
theorem open_same (h : Open t' ⊆ Open t) : ((Open t').ncard : ℝ≥0∞) ≤ (Open t).ncard := by
  exact_mod_cast Set.ncard_le_ncard h (Set.toFinite _)
theorem Is.open_toss {z v} (h : Is t' t.sec.names t.sec.table t.sec.made (update t.toss.table z (some v))) :
    ∀ q ∈ Open t', q ∈ Open t ∨ ∃ seed L d, L q.1.2.2 = some (d, q.2) ∧ q.1.1 = 1 ∧ z = .checkSeed q.1.2.1 seed L := fun q m => by
  obtain ⟨a, m | ⟨b, seed, L, d, c, m⟩⟩ := h.open.1 m
  · exact .inl ⟨a, .inl m⟩
  · by_cases e : .checkSeed q.1.2.1 seed L = z
    · exact .inr ⟨seed, L, d, c, b, e.symm⟩
    · exact .inl ⟨a, .inr ⟨b, seed, L, d, c, by rwa [update_of_ne e] at m⟩⟩
theorem mean_digest {g : Dig → LowSt Γ × Prop} {S : Set Dig} {M : ℕ} {U : ℝ≥0∞} (hS : S.ncard ≤ M) (a : ∀ d, (g d).2 → d ∈ S)
    (b : ∀ d, ((Open (g d).1).ncard : ℝ≥0∞) ≤ U + Γ.ρ.N) :
    mean ((Common.unif Dig).map g) (fun r => ind r.2 + (Open r.1).ncard / 2 ^ 256) ≤ U / 2 ^ 256 + (1 : ℕ) * (M / 2 ^ 512 + Γ.ρ.N / 2 ^ 256) := by
  rw [mean_map, mean_add, Nat.cast_one, one_mul, add_left_comm, ← ENNReal.add_div, ← card_Dig]
  exact add_le_add ((mean_ind_mono _ fun d _ => a d).trans (mean_unif_set S M (by rw [← S.toFinite.cast_ncard_eq]; exact_mod_cast hS)))
    (mean_le _ fun d _ => ENNReal.div_le_div_right (b d) _)
theorem mean_still {n : ℕ} {δ : ℝ≥0∞} (a : ∀ r ∈ p.support, ¬ r.2 ∧ Open r.1 ⊆ Open t) :
    mean p (fun r => ind r.2 + (Open r.1).ncard / 2 ^ 256) ≤ (Open t).ncard / 2 ^ 256 + n * δ :=
  (mean_le _ fun r hr => by rw [ind_neg (a r hr).1, zero_add]; exact ENNReal.div_le_div_right (open_same (a r hr).2) _).trans le_self_add
theorem Shape.rare (h : Shape K t y p) {M : ℕ} (hM : (K ∪ Digs t).ncard ≤ M) : mean p (fun r => ind r.2 + (Open r.1).ncard / 2 ^ 256) ≤
    (Open t).ncard / 2 ^ 256 + price y t * (M / 2 ^ 512 + Γ.ρ.N / 2 ^ 256) := by
  cases h with
  | still a => exact mean_still fun r hr => ⟨(a r hr).2, fun q m => (a r hr).1.open.1 m⟩
  | @ask z g e a =>
    refine mean_digest hM (fun d => (a d).2.1) fun d => open_le (fun l => ((z.1.1, z.1.2.1, l), z.2.2)) fun q m => ?_
    obtain ⟨b, ⟨x, m⟩ | m⟩ := (a d).1.open.1 m
    · by_cases e : (q.1, x, q.2) = z
      · subst e; exact .inr ⟨_, rfl⟩
      · exact .inl ⟨b, .inl ⟨x, by rwa [update_of_ne e] at m⟩⟩
    · exact .inl ⟨b, .inr m⟩
  | make a => exact mean_digest hM (fun d => (a d).2.1) fun d => (open_same fun q m => (a d).1.open.1 m).trans le_self_add
  | @shows k x d g e m a =>
    have this (s : B32) : ((Tried t k).ncard : ℝ≥0∞) + (Open (g s).1).ncard ≤ (Open t).ncard := by
      have ne {q} (m : q ∈ Open (g s).1) : q.1 ≠ k := fun e => by simpa [e] using ((a s).1.open.1 m).1
      have dis : Disjoint (Prod.mk k '' Tried t k) (Open (g s).1) := Set.disjoint_left.2 fun q ⟨_, _, e⟩ m => ne m (e ▸ rfl)
      rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective k), ← Nat.cast_add,
        ← Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)]
      refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro q (⟨b, hb, rfl⟩ | m)
      · exact ⟨e, hb⟩
      · have := (a s).1.open.1 m
        simpa [update_of_ne, ne m, Open, Tried] using this
    rw [mean_map]
    refine le_trans ?_ le_self_add
    calc _ ≤ mean (Common.unif B32) (fun s => ind (s ∈ Tried t k) + ((Open t).ncard - (Tried t k).ncard) / 2 ^ 256) :=
          mean_mono _ fun s _ => add_le_add (ind_mono (a s).2.1)
            (ENNReal.div_le_div_right (ENNReal.le_sub_of_add_le_left (by simp) (this s)) _)
      _ ≤ _ := by
          rw [mean_add_const]
          refine (add_le_add_left (mean_unif_set _ _ (Set.toFinite _).cast_ncard_eq.ge) _).trans (le_of_eq ?_)
          rw [Late.card_B32, ← ENNReal.add_div, add_tsub_cancel_of_le (le_self_add.trans (this 0))]
  | @read z g e a =>
    have b v := (a v).1.open_toss
    cases z
    case checkSeed id seed L =>
      refine mean_digest hM (fun d c => by simpa [digestOf] using (a d).2.1 c) fun d =>
        open_le (fun l => ((1, id, l), (L l).elim 0 (·.2))) fun q m => (b d q m).imp_right ?_
      rintro ⟨_, _, _, c, one, ⟨⟩⟩
      exact ⟨q.1.2.2, by rw [c, ← one]; rfl⟩
    case toss | view =>
      exact mean_digest hM (fun d c => by simpa [digestOf] using (a d).2.1 c) fun d =>
        (open_same fun q m => (b d q m).resolve_right (by simp)).trans le_self_add
    all_goals
      refine mean_still fun r hr => ?_
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨by simp [(a v).2, digestOf], fun q m => (b v q m).resolve_right (by simp)⟩
  | fix a =>
    exact mean_digest hM (fun d => (a d).2.1) fun d =>
      (open_same fun q m => ((a d).1.open_toss q m).resolve_right (by simp)).trans le_self_add
theorem Ok.rare {q : Low Γ α} {n k M : ℕ} {f : Prop} (h : Ok C q t n) (hk : K.ncard ≤ k) (hM : (Digs t).ncard + n ≤ M) :
    mean (lawWith (watched C K) q (t, f)) (fun r => ind r.2.2 + (Open r.2.1).ncard / 2 ^ 256) ≤
      ind f + (Open t).ncard / 2 ^ 256 + n * ((k + M : ℕ) / 2 ^ 512 + Γ.ρ.N / 2 ^ 256) :=
  h.potential (Inv := fun m t _ => (Digs t).ncard + m ≤ M) (Ψ := fun t f => ind f + (Open t).ncard / 2 ^ 256)
    (fun _ _ _ _ _ sh le i r hr => by have := sh.digs r hr; omega) (fun _ _ f _ p sh _ i => by
      refine (mean_mono p (g' := fun r => ind f + (ind r.2 + (Open r.1).ncard / 2 ^ 256)) fun r _ => ?_).trans ?_
      · rw [← add_assoc]; exact add_le_add_left (ind_or_le ..) _
      · rw [mean_add, mean_const, add_assoc]
        exact add_le_add_right (sh.rare ((Set.ncard_union_le ..).trans (by omega))) _) hM

/-! ## The lists grow slowly -/
theorem listed_sit {u u' : Up Γ} {i id q} (h : u'.seats = (u.sit i id q).seats) {d : Dig} (m : d ∈ Listed u') :
    d ∈ Listed u ∨ ∃ l, 2 ≤ q.step ∧ (d = (q.lines l).2.1 ∨ d = (q.lines l).2.2) ∨ 6 ≤ q.step ∧ d = q.commits l := by
  obtain ⟨j, id', p, hp, m⟩ := m
  by_cases e : id' = id ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    rw [h, sit_self] at hp; cases hp; exact .inr m
  · rw [h, sit_ne _ _ e] at hp; exact .inl ⟨j, id', p, hp, m⟩
theorem Step.listed (N : Γ.ρ.N ≤ 25) {Qr : ℕ} {x : Mid Γ} {s s' : St Γ} (h : Step C Qr x s s') :
    (Listed s'.1).ncard ≤ (Listed s.1).ncard + cost x := by
  have zero {u u' : Up Γ} {n} (s : Listed u' ⊆ Listed u) : (Listed u').ncard ≤ (Listed u).ncard + n :=
    (Set.ncard_le_ncard s (Set.toFinite _)).trans le_self_add
  have range (f : Party Γ.ρ → Dig) : (Set.range f).ncard ≤ 25 := by
    rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simpa [Set.ncard_univ])
  cases h
  case idle a _ => exact zero fun d ⟨i, id, m⟩ => ⟨i, id, a.seats ▸ m⟩
  case make | take => exact le_self_add
  case join => exact zero fun d m => (listed_sit rfl m).resolve_right (by simp)
  case enter a => exact zero fun d m => (listed_sit a.seats m).resolve_right (by simp)
  case pool2 u _ _ _ _ _ lines _ _ _ _ _ _ a =>
    refine (Set.ncard_le_ncard (t := Listed u ∪ (.range (fun l => (lines l).2.1) ∪ .range fun l => (lines l).2.2))
      (fun d m => (listed_sit a.seats m).imp_right ?_) (Set.toFinite _)).trans ((Set.ncard_union_le ..).trans (Nat.add_le_add_left
        ((Set.ncard_union_le ..).trans ((add_le_add (range _) (range _)).trans (by simp [cost]))) _))
    rintro ⟨l, ⟨-, rfl | rfl⟩ | ⟨c, -⟩⟩
    exacts [.inl ⟨l, rfl⟩, .inr ⟨l, rfl⟩, by simp at c]
  case pool6 u _ i _ id _ commits p _ _ hp st _ a =>
    refine (Set.ncard_le_ncard (t := Listed u ∪ .range commits) (fun d m => ?_) (Set.toFinite _)).trans
      ((Set.ncard_union_le ..).trans (Nat.add_le_add_left ((range _).trans (by simp [cost])) _))
    rcases listed_sit a.seats m with m | ⟨l, ⟨-, m⟩ | ⟨-, rfl⟩⟩
    exacts [.inl m, .inl ⟨i, id, p, hp, l, .inl ⟨by omega, m⟩⟩, .inr ⟨l, rfl⟩]
  case pool3 hp st _ a _ _ _ _ _ | pool4 hp st a | pool5 hp st a _ _ _ _ _ | pool7 hp st _ a _ _ =>
    refine zero fun d m => (listed_sit a.seats m).elim id fun ⟨l, m⟩ => ⟨_, _, _, hp, l, m.imp (fun m => ⟨by omega, m.2⟩) fun m => ⟨?_, m.2⟩⟩
    have := m.1; dsimp only at this; omega
theorem Closes.seats {x : Mid Γ} {s s' : St Γ} (h : Closes C x s s') : s'.1.seats = s.1.seats := by cases h <;> rfl
variable (C)
theorem stale_le (N : Γ.ρ.N ≤ 25) (Qa Qr : ℕ) {D : Prog (Mid Γ) Mid.Ans α} {m : ℕ} (paid : Paid cost D m)
    (K : Party Γ.ρ → Party Γ.ρ → B32) :
    mean (lawWith (full C Qa Qr) D ((start K, {}), False)) (fun r => ind r.2.2) ≤ m * (2 * m / 2 ^ 512 + Γ.ρ.N / 2 ^ 256) := by
  have d : Digs (start K).2 = ∅ := by ext; simp [Digs, start, LowSt.sec, LowSt.toss]
  have l : Listed (start K).1 = ∅ := by ext; simp [Listed, start]
  have o : Open (start K).2 = ∅ := by ext; simp [Open, Tried, start, LowSt.sec, LowSt.toss]
  refine (Paid.potential (h := full C Qa Qr)
    (Inv := fun n s => Seated C s.1.1 ∧ (Digs s.1.1.2).ncard + n ≤ m ∧ (Listed s.1.1.1).ncard + n ≤ m)
    (Ψ := fun n s => ind s.2 + (Open s.1.1.2).ncard / 2 ^ 256 + n * (2 * m / 2 ^ 512 + Γ.ρ.N / 2 ^ 256))
    (fun x s n le ⟨hs, a, b⟩ r hr => ?_) (fun x s n le ⟨hs, a, b⟩ => ?_) (fun _ _ _ _ => le_self_add.trans le_self_add) paid
    ⟨seated_start C K, by simp [d], by simp [l]⟩).trans (by simp [o])
  · obtain ⟨s₁, c, e⟩ := step_of_mem C hs (mem_full hr)
    have c' := c.listed N
    have e' : Listed r.2.1.1.1 = Listed s₁.1 := by simp only [Listed]; rw [show r.2.1.1.1.seats = _ from e.seats]
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := (ok_upper C N Qa Qr x hs).digs w hw
    exact ⟨(hs.step c).closes e, by dsimp only; omega, by rw [e']; omega⟩
  · rw [mean_add_const, full, mean_map]
    refine (add_le_add_left ((ok_upper C N Qa Qr x hs).rare (k := m) (M := m) (by omega) (by omega)) _).trans (le_of_eq ?_)
    rw [add_assoc, Nat.cast_add, ← two_mul, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]

end Glaze.Game.Hybrid.Links
