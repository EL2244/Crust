-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FirstBase`.
import MoulinMajority.Adaptive.Static.Proof.AlgPad
import MoulinMajority.Adaptive.Static.Proof.Simulation.Lin
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkPlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G}

def midOwn (t : Task G) (u : Fin 1301 → ℤ) (j : Party G) : OutputShares :=
  Pi.single .wideMask (if t matches .keygen _ ∧ t.IsLeader j then wideVals u else 0)
theorem mid_first (sd : w.Sound Task.plan a.transcript) (ix : ∃ n ∈ w.index a.transcript, n < G.maxRuns) (z : State G × Bool)
    (F : (Party G → OutputShares) → ℝ≥0∞) : avg ((midMode g).firstCommit w a κ z) (fun r => F r.1) = avg (w.idealOn Task.blurred a κ) fun aim =>
      avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW) fun u => F (w.added a κ aim π + midOwn a.transcript.task u) := by
  have e : (mode' Task.plan (laterOn G g midWide) true (fun w => w.idealOn Task.blurred) G.maxRuns).firstCommit w a κ z =
      ((w.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π => PMF.pure (w.added a κ aim π)).map (·, z) := by
    show (if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (laterOn G g midWide) _) z = _
    rw [if_neg fun c => c.2 sd, if_pos ix]; rfl
  refine (Up.mean_bind ..).trans ((congrArg (avg · _) e).trans ((Up.mean_map ..).trans ((Up.mean_bind ..).trans ?_)))
  refine congrArg _ (funext fun aim => (Up.mean_bind ..).trans (congrArg _ (funext fun π => (Up.mean_pure ..).trans ?_)))
  exact (Up.mean_bind ..).trans ((Up.mean_map ..).trans (congrArg _ (funext fun u => Up.mean_pure ..)))

theorem mean_shear {A : Type} [Fintype A] [AddCommGroup A] (c : A → A) (h : ∀ x y, c (x + c y) = c x) (F : A → ℝ≥0∞) :
    avg (unif A) (fun x => F (x + c x)) = avg (unif A) F := by
  have inj : Injective fun x => x + c x := fun x y e => by
    have : c x = c y := by rw [← h x x, ← h y y]; exact congrArg c e
    have e' : x + c x = y + c y := e
    rw [this] at e'; exact add_right_cancel e'
  exact Up.mean_unif_equiv (.ofBijective _ (Finite.injective_iff_bijective.1 inj)) F

def latePad (t : Task G) (π : Table G) (j : Party G) : Vals := padOver j (t.parties \ G.corrupt) (fun i => (π j i, π i j)) .online
theorem pads_shift (t : Task G) {h : Party G} (hh : h ∈ t.parties \ G.corrupt) (v : Party G → Vals) : ∃ c : Table G, ∀ π, ∀ j ∈ t.parties \ G.corrupt,
    latePad t (π + c) j = latePad t π j + cut (2 ^ 21, 2 ^ 21) (if j = h then -∑ i ∈ (t.parties \ G.corrupt).erase h, v i else v j) := by
  have e : (t.parties \ G.corrupt) \ G.corrupt = t.parties \ G.corrupt := sdiff_idem
  obtain ⟨move, -, H⟩ := padsMove G (t.parties \ G.corrupt) .online h (e.symm ▸ hh)
  let S : SessionView G := ⟨t, t.plan, fun _ => (⟨fun _ => none, 0, ∅⟩, 0)⟩
  have p (T : Table G) (j) : padOver j (t.parties \ G.corrupt) (S.holds T j).streams .online = latePad t T j := by
    unfold latePad padOver
    refine if_congr Iff.rfl (sum_congr rfl fun i hi => ?_) rfl
    simp only [S, SessionView.holds, Option.getD_none, if_neg (mem_sdiff.1 (mem_of_mem_erase hi)).2]
  refine ⟨move v, fun π j hj => ?_⟩
  have := H S (fun _ _ _ _ _ => ⟨rfl, rfl⟩) π v j (e.symm ▸ hj)
  rwa [p, p, e] at this
theorem pads_shift_zero (hG : G.Ok) {t : Task G} (ht : t.Ok) (v : Party G → Vals) (hv : ∑ i ∈ t.parties \ G.corrupt, v i = 0) :
    ∃ c : Table G, ∀ π, ∀ j ∈ t.parties \ G.corrupt, latePad t (π + c) j = latePad t π j + cut (2 ^ 21, 2 ^ 21) (v j) := by
  obtain ⟨h, hh⟩ := honest_nonempty hG ht
  obtain ⟨c, H⟩ := pads_shift t hh v
  refine ⟨c, fun π j hj => (H π j hj).trans ?_⟩
  split_ifs with e
  · subst e; rw [← add_sum_erase _ _ hh] at hv; rw [neg_eq_of_add_eq_zero_left hv]
  · rfl
theorem sum_weightIn_Z (hG : G.Ok) {t : Task G} (ht : t.Ok) {D : Finset (Party G)} (hD : D ⊆ t.parties) (hf : t.f + 1 ≤ #D) :
    ∑ j ∈ t.parties \ G.corrupt, weightIn D j * vanishing t.committee j = 1 := by
  rw [sum_subset sdiff_subset fun j hj hc => by
    rw [Z_corrupt hG (mem_inter.2 ⟨ht.1 hj, by simpa [hj] using hc⟩), mul_zero], ← sum_subset hD fun j _ hj => by
    rw [weightIn, if_neg hj, zero_mul], ← sum_weight_Z hG (hD.trans ht.1) hf]
  exact sum_congr rfl fun j hj => by rw [weightIn, if_pos hj]

theorem due_t : (w.due a κ s).base.task = a.transcript.task := rfl
def Due.plain (D : Due G) (no of : ℕ) (v : Party G → OutputShares) : Crowd G :=
  ⟨no, of, D.base, D.told, fun j => fill D.base.task j (D.key j) (D.raw j + v j)⟩
theorem drew_of_plain (hk : a.transcript.task.slots = 0) {l l' : List Box.KeyState} {v v' : Party G → OutputShares}
    (h : let D := w.due a κ s; let no := w.committed.length; let C := D.plain no (w.of no) v
      (∃ aim π, ∃ u : Party G → Vals, v = w.added a κ aim π + fun j => Pi.single .wideMask (u j)) ∧ Widens a.transcript.task no l l' ∧
        ∃ γ, Hides g w s C γ l' ∧ ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt,
          fill C.t j (D.key j - vanishing C.t.committee j • C.t.boxKey l') (D.raw j + v' j) = C.E j - γ j) : Drew g w s a κ l l' v v' := by
  have e : (w.due a κ s).crowd = (w.due a κ s).plain := by
    funext no of v; rw [Due.crowd, Transcript.after_plain (d := (w.due a κ s).base) hk]; rfl
  unfold Drew
  dsimp only
  rw [e]
  exact h
theorem fill_after (t : Task G) : fill t.afterCommit = fill t := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> rfl
theorem boxKey_after (t : Task G) : t.afterCommit.boxKey = t.boxKey := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> rfl
theorem batch_tries {t : Task G} (ok : t.Ok) {S key K} (ht : t = .batch S key K) : K.attempts ≤ 32 ∧ 4 ∣ K.attempts := by
  subst ht
  obtain ⟨K, k, w⟩ := K
  exact ⟨ok.2.2.2.2.1, ok.2.2.2.2.2.1⟩
theorem total_raw {x : Output} (hx : x ≠ .pad) (S : Finset (Party G)) (f : ℕ) : secretOf S f (w.due a κ s).raw x =
    secretOf S f (fun j => (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b)) x :=
  total_congr fun j _ => by
    show ((w.peerRun a.transcript j).elim 0 _ : OutputShares) x = _
    cases w.peerRun a.transcript j with
    | none => rfl
    | some b => simp only [Option.elim, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
theorem total_aimed (hG : G.Ok) (ht : a.transcript.task.Ok) {E : Party G → OutputShares} {aim : OutputShares} {x : Output} (hx : x ≠ .pad)
    (hm : x = .keyMask → a.transcript.task.receivers = ∅)
    (hE : ∀ j ∈ a.transcript.task.parties \ G.corrupt, E j x = (w.due a κ s).raw j x + vanishing a.transcript.task.committee j • (aim x - w.secrets a κ x)) :
    secretOf a.transcript.task.parties a.transcript.task.f E x = aim x := by
  have h1 : w.secrets a κ x = secretOf a.transcript.task.parties a.transcript.task.f (w.due a κ s).raw x := by
    rw [total_raw hx]; exact if_neg fun c => c.2 (hm c.1)
  have h2 := total_Z hG ht.1 (honest_count hG ht.1 (f_bounds hG ht).2) (aim - w.secrets a κ)
  rw [total_congr (v' := (w.due a κ s).raw + fun j => vanishing a.transcript.task.committee j • (aim - w.secrets a κ)) (x' := x) hE, total_add]
  show _ + secretOf _ (G.f a.transcript.task.committee) _ x = _
  rw [h2, Pi.sub_apply, h1, add_sub_cancel]
end MoulinMajority.Adaptive
