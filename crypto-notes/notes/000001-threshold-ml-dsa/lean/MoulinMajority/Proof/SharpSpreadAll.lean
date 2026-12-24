import MoulinMajority.Proof.KemRinged
import MoulinMajority.Proof.SharpPlan
import MoulinMajority.Proof.SharpSpreadBase
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Spread
open Classical Finset Function Shared.Games Common MoulinMajority.KemHyb Shared.Gauss Shared.Gauss.Tool
open scoped ENNReal
variable {G : Setup} (k : Kit G) {Q Z β : Type} {R : Q → Type} {V : Z → Type}

theorem leaves_via {P : β → Prop} {p : Prog Q R β} (r : (x : Q) → Prog Z V (R x)) (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact leaves_bind (p := r x) (leaves_true _) fun y _ => ih y (h y)
def Same (s : HiddenStore G) (r : β × HiddenStore G) : Prop := r.2.seeds = s.seeds ∧ r.2.cts = s.cts
theorem draws_same (s : HiddenStore G) (x : Place) (h : Bool) : Leaves (Same s) (s.draws x h) := by
  unfold HiddenStore.draws; split
  · exact ⟨rfl, rfl⟩
  · split_ifs <;> exact leaves_map _ fun _ => ⟨rfl, rfl⟩
theorem answer_same (s : HiddenStore G) (x : SecretCall G) (hx : ∀ h, x ≠ .enc (.inl h)) : Leaves (Same s) (s.answer k x) := by
  cases x with
  | enc h => cases h with
    | inl h => exact (hx h rfl).elim
    | inr key => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | pair h ct n x y =>
    simp only [HiddenStore.answer]; split
    · exact leaves_bind (p := _ >>= _) (P := fun t : HiddenStore G => t.seeds = s.seeds ∧ t.cts = s.cts)
        (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩) fun _ h => h
    · show Same s _; split_ifs <;> exact ⟨rfl, rfl⟩
  | run n y =>
    simp only [HiddenStore.answer]; split
    · exact leaves_bind (p := _ <$> _) (P := fun t : HiddenStore G => t.seeds = s.seeds ∧ t.cts = s.cts) (leaves_map _ fun _ => ⟨rfl, rfl⟩) fun _ h => h
    · exact ⟨rfl, rfl⟩
  | check n y τ => simp only [HiddenStore.answer]; split_ifs; exacts [⟨rfl, rfl⟩, leaves_map _ fun _ => ⟨rfl, rfl⟩]
  | onlinePad n y h =>
    simp only [HiddenStore.answer]; cases s.pairs.getD n (.inr [])
    exacts [draws_same .., leaves_map _ fun _ => ⟨rfl, rfl⟩]
  | draws n x =>
    simp only [HiddenStore.answer]; cases x.input; · exact ⟨rfl, rfl⟩
    cases s.names.getD n (.inr [])
    exacts [draws_same .., leaves_map _ fun _ => ⟨rfl, rfl⟩]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [HiddenStore.answer]; cases x.input; exacts [⟨rfl, rfl⟩, leaves_map _ fun _ => ⟨rfl, rfl⟩]
    · exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | dither n y r => simp only [HiddenStore.answer]; split_ifs <;> exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | disclose n l => simp only [HiddenStore.answer]; split; exacts [⟨rfl, rfl⟩, leaves_map _ fun _ => ⟨rfl, rfl⟩]
  | hedge | source | seed => exact ⟨rfl, rfl⟩
  | _ => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
theorem level_same (L : ℕ) (s : HiddenStore G) (x : SecretCall G) (hx : ∀ h, x ≠ .enc (.inl h)) : Leaves (Same s) (level k L s x) := by
  have a := leaves_via (Z := Cell ⊕ Names) (V := Two Cell.Ans Names.Ans) (fun c => .ask (.inl c) .ret) (answer_same k s x hx)
  cases x with
  | pair h ct n x y =>
    simp only [level]; split
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩, a]
  | check n y τ => simp only [level]; split_ifs; exacts [leaves_map _ fun _ => ⟨rfl, rfl⟩, a]
  | draws n x => simp only [level]; cases x.input; exacts [⟨rfl, rfl⟩, leaves_map _ fun _ => ⟨rfl, rfl⟩]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [level]; cases x.input; exacts [⟨rfl, rfl⟩, leaves_map _ fun _ => ⟨rfl, rfl⟩]
    · exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | wideMask => simp only [level]; split_ifs; exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl⟩, a]
  | disclose n l =>
    simp only [level]; split_ifs
    exacts [leaves_map _ fun _ => ⟨rfl, rfl⟩, leaves_via _ (answer_same k s (.disclose n []) nofun)]
  | outside | tag | commitHash | onlinePad | dither => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | _ => exact a
def potAt (s : HiddenStore G) : ℝ≥0∞ := pot k s.seeds (s.cts.map (·.2))
theorem step (L : ℕ) (x : SecretCall G) (s : HiddenStore G × Log) (T) :
    avg (lazyT (laws Cell.law Names.law) (noted k (level k L) x s) T) (fun r => potAt k r.1.2.1) ≤ potAt k s.1 := by
  by_cases hx : ∀ h, x ≠ .enc (.inl h)
  · have u : Leaves (fun r => potAt k r.2.1 = potAt k s.1) (noted k (level k L) x s) :=
      leaves_bind (level_same k L s.1 x hx) fun r e => by show potAt k r.2 = _; rw [potAt, e.1, e.2]; rfl
    exact (avg_le_avg fun r m => (leaves_of_path u r m).le).trans_eq (avg_const ..)
  · push Not at hx; obtain ⟨h, rfl⟩ := hx
    simp only [noted, level, HiddenStore.answer]
    split_ifs with c
    · refine le_trans ?_ (falls (x := s.1.seeds) c.2 (l := s.1.cts.map (·.2)) (by simpa using c.1))
      refine ((congrArg (avg · _) (lazyT_draw ..)).trans (avg_bind ..)).trans_le (avg_le_avg fun m _ => ?_)
      refine ((congrArg (avg · _) (lazyT_ret ..)).trans (avg_pure ..)).trans_le ?_
      simp only [potAt, List.map_append, List.map_singleton, le_refl]
    · exact (avg_pure ..).le
end MoulinMajority.Linking.Spread
namespace MoulinMajority.Linking
open Classical Finset Function Shared.Games Common MoulinMajority.KemHyb Shared.Gauss Shared.Gauss.Tool MoulinMajority.Linking.Spread
theorem distinct : Distinct := fun G k C => by
  have top : avg (unif Common.Dig) (col k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Hyb.avg_le_one _ fun _ => Hyb.avg_le_one _ fun _ => Hyb.avg_le_one _ fun _ => Hyb.ind_le _)
  have e : (k.m * #{h | k.host h = h} : ℝ) ^ 2 * k.K.clash =
      (((k.m : ENNReal) * (#(hosts k) : ℕ)) ^ 2 * avg (unif Common.Dig) (col k)).toReal := by
    rw [Kem.clash, ← col_mean, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]; rfl
  rw [lvlBy, chance_on, e]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp))) top) ?_
  rw [← Spread.start, play, lazy_bind, bind_true]
  refine le_of_eq_of_le ((congrArg (avg · _) (lazyT_draw ..)).trans (avg_bind ..)) (avg_le_avg fun x _ => ?_)
  refine (avg_pure ..).trans_le ((lazy_run _ _ (fun _ (s : HiddenStore G × Log) => pure (@decide (¬ Shut.Spread s.1) (propDecidable _))) _ _ _).trans_le ?_)
  refine (val_le_falls (fun s : (HiddenStore G × Log) × Tab _ => potAt k s.1.1) (fun a s => ?_) (fun y s => ?_) _ _).trans le_rfl
  · refine le_trans ?_ le_self_add
    by_cases n : Shut.Spread s.1.1
    · simp [lazy_pure, n]
    · exact (PMF.coe_le_one _ _).trans (by simp [indB, show ¬ (s.1.1.cts.map (·.2)).Nodup from n])
  · rw [avg_map]; exact step k 1 y s.1 s.2
end MoulinMajority.Linking
