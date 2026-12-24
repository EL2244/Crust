import Ogive.Proof.Core.FreshRead
/-! # One call of the core, with old values or new ones at a placing -/
noncomputable section
namespace Ogive.Core.Fresh
open Classical Function Common Common.Hop
open scoped ENNReal
variable {β : Type} {C T T' : Cover} {D : Finset Bytes} {e e' : ℝ≥0∞} {ρ : Row} {M : Model ρ}

def closed (a : M.Kind × M.Known × Stage) : Bool := match a.2.2 with | .passed _ | .done => true | _ => false
/-- The number of attempts that were placed. -/
def spent (σ : State M) : ℕ := σ.attempts.countP closed
theorem countP_set' {p : β → Bool} {l : List β} {j : ℕ} {a : β} (h : l[j]? = some a) (no : p a = false) (b : β) :
    (l.set j b).countP p = l.countP p + (p b).toNat := by
  induction l generalizing j with
  | nil => cases h
  | cons c l ih =>
    cases j with
    | zero => cases h; cases hb : p b <;> simp [no, hb]
    | succ j => have := ih (j := j) h; simp only [List.set_cons_succ, List.countP_cons, this]; omega
theorem sample_le (q : PMF β) {K K' : β → P Bool} (H : ∀ b, worth (K b) T ≤ worth (K' b) T' + e) :
    worth (sample q >>= K) T ≤ worth (sample q >>= K') T' + e := by
  rw [worth_sample, worth_sample, ← mean_add_const]; exact mean_mono _ fun b _ => H b

variable (Λ : Laws M) (w : Start) (σ : State M)
/-- Calls that read no hash. -/
theorem quiet_le (c : Call M) (h₁ : c.isHash = false) (h₂ : ∀ j mu, c ≠ .place j mu) (inv : σ.attempts.length ≤ M.cap)
    {K K' : c.Reply × State M → P Bool}
    (H : ∀ y, y.2.attempts.length ≤ M.cap → spent σ ≤ spent y.2 → worth (K y) T ≤ worth (K' y) T' + e) :
    worth ((answer Λ w.a.2 w.s c σ).via (base w.g) >>= K) T ≤ worth ((answer Λ w.a.2 w.s c σ).via (base w.g) >>= K') T' + e := by
  cases c with
  | hash y => cases h₁
  | place j mu => exact absurd rfl (h₂ j mu)
  | deal r => simp only [answer, Common.via_pure, pure_bind]; split_ifs <;> exact H _ inv le_rfl
  | release j => exact H _ inv le_rfl
  | toss k =>
    simp only [answer]; split_ifs with h
    · simp only [Common.via_map, Common.via_sample, bind_map_left]
      exact sample_le _ fun x => H _ (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [spent, List.countP_append]; omega)
    · exact H _ inv le_rfl
  | complete j off =>
    simp only [answer]; split
    · rename_i k x h
      simp only [Common.via_bind, Common.via_sample, Common.via_pure, LawfulMonad.bind_assoc, pure_bind]
      exact sample_le _ fun y => H _ (by simpa only [List.length_set] using inv) (by simp only [spent]; rw [countP_set' h rfl]; omega)
    · exact H _ inv le_rfl
/-- A placing reads new points, but for the chance that an input is old. -/
theorem place_le {out : PMF Bool} {μ : ℝ≥0∞} (hs : M.shift = unless' out (boxInt 5 (-4) 8))
    (hμ : ∀ v w1, (boxInt 5 (-4) 8).toOuterMeasure {y | ∃ j, (Rime.cells w.a.2 ρ.hid (v + w.a.2.app (modq y))).w1 j = w1} ≤ μ)
    (hC : Long C) (hD : Held D (atop C T)) (inv : σ.attempts.length ≤ M.cap) (j : ℕ) (mu : Bytes)
    {K : (Call.place j mu : Call M).Reply × State M → P Bool} {K' : (Call.place j mu : Call M).Reply × State M × Cover → P Bool}
    (same : worth (K (none, σ)) (atop C T) ≤ worth (K' (none, σ, C)) T + e)
    (H : ∀ r σ' C' D', σ'.attempts.length ≤ M.cap → spent σ' = spent σ + 1 → spent σ' ≤ M.cap → Long C' → Held D' (atop C' T) →
      D'.card ≤ D.card + 8 → worth (K (r, σ')) (atop C' T) ≤ worth (K' (r, σ', C')) T + e')
    (he : spent σ < M.cap → e' + D.card * μ ≤ e) :
    worth ((answer Λ w.a.2 w.s (.place j mu) σ).via (base w.g) >>= K) (atop C T) ≤ worth (freshAnswer Λ w (.place j mu) (σ, C) >>= K') T + e := by
  simp only [answer, freshAnswer]
  rcases σ.key with _ | r
  · exact same
  rcases ha : σ.attempts[j]? with _ | ⟨k, x, _ | ⟨y, v⟩ | z | _⟩
  · exact same
  · exact same
  rotate_left
  · exact same
  · exact same
  dsimp only
  split_ifs with hmu
  swap
  · exact same
  have grow (s : Stage) (hs : closed ((k, x, s) : M.Kind × M.Known × Stage) = true) :
      (σ.attempts.set j (k, x, s)).countP closed = spent σ + 1 := by rw [countP_set' ha rfl, hs]; rfl
  have len (s : Stage) : (σ.attempts.set j (k, x, s)).length ≤ M.cap := by simpa only [List.length_set] using inv
  have room : spent σ < M.cap := (grow .done rfl).ge.trans (List.countP_le_length.trans (len _))
  have next (p : Option Pick) (b : Bool) : closed ((k, x, match p, b with
      | some p, true => .passed ((∑ i, y i).1 + scale p.c w.s.1) | _, _ => .done) : M.Kind × M.Known × Stage) = true := by
    cases p <;> cases b <;> rfl
  simp only [Common.via_bind, Common.via_sample, Common.via_pure, LawfulMonad.bind_assoc, pure_bind]
  rw [worth_sample, worth_sample]
  refine (mean_le_add_bad _ (B := fun u => ∃ u' ∈ u, ∃ j, inputs mu (Sim.cellsAt (ρ := ρ) w.a.2 v u') j ∈ D) (fun _ => worth_le_one _ _)
    fun u _ good => ?_).trans ((add_le_add (mean_add_const _ _ e').le (hs ▸ old_le out hμ mu v)).trans
      ((add_assoc ..).trans_le (add_le_add_right (he room) _)))
  rw [worth_sample, ← mean_add_const]
  cases u with
  | none =>
    refine le_mean _ fun o _ => sample_le _ fun b => ?_
    exact H _ _ _ D (len _) (grow _ rfl) ((grow _ rfl).trans_le room) hC hD (Nat.le_add_right ..)
  | some u =>
    have new (j) : atop C T (inputs mu (Sim.cellsAt (ρ := ρ) w.a.2 v u) j) = none := by
      by_contra h; exact good ⟨u, rfl, j, hD _ h⟩
    simp only [Option.elim, steer_via, bind_map_left]
    rw [worth_each 8 _ _ _ (inputs_injective mu _ v u) (length_inputs hmu _) new, ← unif_pi]
    refine mean_mono _ fun o _ => ?_
    rw [atop_writes]
    refine sample_le _ fun b => H _ _ _ (D ∪ Finset.univ.image (inputs mu (Sim.cellsAt (ρ := ρ) w.a.2 v u))) (len _) (grow _ (next ..))
      ((grow _ (next ..)).trans_le room) (fun z hz => ?_) (fun z hz => ?_) ?_
    · exact (writes_off C o fun ⟨i, e⟩ => length_inputs hmu _ i (e ▸ hz)).trans (hC z hz)
    · by_cases h : ∃ i, inputs mu (Sim.cellsAt (ρ := ρ) w.a.2 v u) i = z
      · exact Finset.mem_union_right _ (by simpa using h)
      · rw [← atop_writes, writes_off _ _ h] at hz; exact Finset.mem_union_left _ (hD z hz)
    · exact (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)
end Ogive.Core.Fresh
