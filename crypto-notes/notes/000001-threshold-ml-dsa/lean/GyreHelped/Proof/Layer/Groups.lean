import GyreHelped.Proof.Layer.Fill
import GyreHelped.Proof.Layer.Lists
import GyreHelped.Proof.Layer.Uniform
/-! # One more message under a digest

In one round of one nonce, the honest signers `P` that have sent are grouped by the digest under which they sent. Given what
they sent, the pads under each digest are the sent pads and, for the other members, uniform values that make all pads sum to
zero, drawn once for each group and kept at its least member. When one more member sends under a digest, its pad is read from
that group's pads, or from fresh ones if it is the first. Its message is then uniform and the rest of the pads are as before
but for one more sent pad, unless it is the last member, whose message is what the sum lacks. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi pi_map)
open scoped ENNReal

/-- Independent draws give one mean to a test that reads only the indices where their laws agree. -/
theorem mean_pi_ignore {κ β : Type} [Fintype κ] {P P' : κ → PMF β} (S : κ → Prop) (b₀ : β)
    (hP : ∀ k, ¬ S k → P k = P' k) {Φ : (κ → β) → ℝ≥0∞} (hΦ : ∀ y y', (∀ k, ¬ S k → y k = y' k) → Φ y = Φ y') :
    mean (pi P) Φ = mean (pi P') Φ := by
  have key (P : κ → PMF β) : mean (pi P) Φ = mean (pi fun k => (P k).map fun b => if S k then b₀ else b) Φ := by
    rw [pi_map, mean_map]
    exact congrArg _ (funext fun y => hΦ _ _ fun k hk => by simp [hk])
  rw [key P, key P']
  congr 2; funext k
  by_cases hk : S k
  · simp only [if_pos hk]; exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  · rw [hP k hk]

variable {N : ℕ} {D Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ]

/-- The pads with those under the digest `d` set to `p`. -/
def putAt {β : Type} (pads : D → Option β) (d : D) (p : β) : D → Option β := fun d' => if d' = d then some p else pads d'
theorem putAt_self {β : Type} (pads : D → Option β) (d : D) (p : β) : putAt pads d p d = some p := if_pos rfl
theorem putAt_ne {β : Type} (pads : D → Option β) {d d' : D} (h : d' ≠ d) (p : β) : putAt pads d p d' = pads d' := if_neg h
theorem putAt_of_some {β : Type} {pads : D → Option β} {d : D} {p : β} (h : pads d = some p) : putAt pads d p = pads := by
  funext d'; by_cases e : d' = d
  · rw [e, putAt_self, h]
  · exact putAt_ne _ e _
theorem putAt_congr {β : Type} {pads pads' : D → Option β} {d : D} (h : ∀ d' ≠ d, pads d' = pads' d') (p : β) :
    putAt pads d p = putAt pads' d p := by
  funext d'; by_cases e : d' = d
  · rw [e, putAt_self, putAt_self]
  · rw [putAt_ne _ e, putAt_ne _ e, h d' e]

/-- The pads under a digest: those already drawn, or fresh ones that sum to zero over `P`. -/
def padLaw (P : Finset (Fin N)) : Option (Fin N → Γ) → PMF (Fin N → Γ)
  | some p => PMF.pure p
  | none => fill P 0

section Defs
variable (P : Finset (Fin N)) (dg : Fin N → Option D) (sent : Fin N → Γ) (known : D → Fin N → Γ)
/-- The members that have sent under the digest `d`. -/
def gGrp (d : D) : Finset (Fin N) := P.filter fun i => dg i = some d
/-- The pads sent under `d`: what was sent less what the sender adds. -/
def gRev (d : D) : Fin N → Γ := fun j => if j ∈ gGrp P dg d then sent j - known d j else 0
/-- The law of the pads not yet sent under a digest, kept at the least member of its group. -/
def gComp (j : Fin N) : PMF (Fin N → Γ) :=
  match dg j with
  | some d => if j ∈ P ∧ (gGrp P dg d).min = (j : WithTop (Fin N)) then
      fill (P \ gGrp P dg d) (-(∑ i ∈ gGrp P dg d, gRev P dg sent known d i)) else PMF.pure 0
  | none => PMF.pure 0
/-- The pads under each digest that has a sender. -/
def gPads (c : Fin N → Fin N → Γ) (d : D) : Option (Fin N → Γ) :=
  if h : (gGrp P dg d).Nonempty then some (gRev P dg sent known d + c ((gGrp P dg d).min' h)) else none
/-- The law of all pads under `d`, given the sent ones. -/
def gPadLaw (d : D) : PMF (Fin N → Γ) :=
  (fill (P \ gGrp P dg d) (-(∑ i ∈ gGrp P dg d, gRev P dg sent known d i))).map (gRev P dg sent known d + ·)
end Defs

variable {P : Finset (Fin N)} {dg : Fin N → Option D} {sent : Fin N → Γ} {known : D → Fin N → Γ}

theorem mem_gGrp {d : D} {i : Fin N} : i ∈ gGrp P dg d ↔ i ∈ P ∧ dg i = some d := mem_filter

omit [Fintype Γ] [Nonempty Γ] in
/-- The pads under other digests do not read the draw kept in the group of `d`. -/
theorem gPads_apart {d d' : D} (h : d' ≠ d) {c c' : Fin N → Fin N → Γ} (hc : ∀ k, dg k ≠ some d → c k = c' k) :
    gPads P dg sent known c d' = gPads P dg sent known c' d' := by
  unfold gPads
  split
  · rename_i hne
    rw [hc _ fun e => h (Option.some.inj ((mem_gGrp.1 (min'_mem _ hne)).2.symm.trans e))]
  · rfl

theorem gComp_min {d : D} (h : (gGrp P dg d).Nonempty) : gComp P dg sent known ((gGrp P dg d).min' h) =
    fill (P \ gGrp P dg d) (-(∑ i ∈ gGrp P dg d, gRev P dg sent known d i)) := by
  have hm := mem_gGrp.1 (min'_mem _ h)
  unfold gComp
  rw [hm.2]
  exact if_pos ⟨hm.1, (coe_min' h).symm⟩

/-- The pads under `d` may be drawn anew, apart from those under other digests. -/
theorem mean_redraw (d : D) (G : (Fin N → Γ) → (D → Option (Fin N → Γ)) → ℝ≥0∞) :
    mean (pi (gComp P dg sent known)) (fun c => mean (padLaw P (gPads P dg sent known c d)) fun p =>
      G p (putAt (gPads P dg sent known c) d p)) =
    mean (pi (gComp P dg sent known)) fun c => mean (gPadLaw P dg sent known d) fun p =>
      G p (putAt (gPads P dg sent known c) d p) := by
  by_cases h : (gGrp P dg d).Nonempty
  · conv_lhs => rw [← pi_redraw (gComp P dg sent known) ((gGrp P dg d).min' h)]
    rw [mean_bind]
    refine congrArg _ (funext fun c => ?_)
    rw [mean_map, gComp_min h, gPadLaw, mean_map]
    refine congrArg _ (funext fun b => ?_)
    have e : gPads P dg sent known (update c ((gGrp P dg d).min' h) b) d = some (gRev P dg sent known d + b) := by
      rw [gPads, dif_pos h, update_self]
    rw [e, padLaw, mean_pure]
    congr 1
    refine putAt_congr (fun d' hd' => gPads_apart hd' fun k hk => update_of_ne ?_ _ _) _
    rintro rfl
    exact hk (mem_gGrp.1 (min'_mem _ h)).2
  · have h0 : gGrp P dg d = ∅ := not_nonempty_iff_eq_empty.1 h
    have hr : gRev P dg sent known d = 0 := by funext k; simp [gRev, h0]
    refine congrArg _ (funext fun c => ?_)
    have e : gPads P dg sent known c d = none := by rw [gPads, dif_neg h]
    rw [e, padLaw, gPadLaw, hr, h0, mean_map]
    simp

/-! ## One more sender -/

section Send
variable {j : Fin N} (hj : j ∈ P) (hd : dg j = none) (d : D)
include hj hd

omit hd in
theorem gGrp_send : gGrp P (update dg j (some d)) d = insert j (gGrp P dg d) := by
  ext i; by_cases e : i = j
  · subst e; simp [mem_gGrp, hj]
  · simp [mem_gGrp, e]
omit hj in
theorem not_mem_gGrp (d' : D) : j ∉ gGrp P dg d' := fun h => by simpa [hd] using (mem_gGrp.1 h).2
omit hj in
theorem gGrp_send_ne {d' : D} (h : d' ≠ d) : gGrp P (update dg j (some d)) d' = gGrp P dg d' := by
  ext i; by_cases e : i = j
  · subst e; simp [mem_gGrp, hd, h.symm]
  · simp [mem_gGrp, update_of_ne e]
omit [Fintype Γ] [Nonempty Γ] in
theorem gRev_send (out : Γ) : gRev P (update dg j (some d)) (update sent j out) known d =
    gRev P dg sent known d + Pi.single j (out - known d j) := by
  funext i
  unfold gRev
  rw [gGrp_send hj]
  by_cases e : i = j
  · subst e; simp [not_mem_gGrp hd d]
  · simp [e]
omit [Fintype Γ] [Nonempty Γ] hj in
theorem gRev_send_ne (out : Γ) {d' : D} (h : d' ≠ d) :
    gRev P (update dg j (some d)) (update sent j out) known d' = gRev P dg sent known d' := by
  funext i
  unfold gRev
  rw [gGrp_send_ne hd d h]
  by_cases e : i = j
  · subst e; simp [not_mem_gGrp hd d']
  · rw [update_of_ne e]
omit [Fintype Γ] [Nonempty Γ] hj in
theorem gPads_send_ne (out : Γ) (c : Fin N → Fin N → Γ) {d' : D} (h : d' ≠ d) :
    gPads P (update dg j (some d)) (update sent j out) known c d' = gPads P dg sent known c d' := by
  unfold gPads
  simp only [gGrp_send_ne hd d h, gRev_send_ne hd d out h]
omit hj in
theorem gComp_send_ne (out : Γ) {k : Fin N} (hk : update dg j (some d) k ≠ some d) :
    gComp P (update dg j (some d)) (update sent j out) known k = gComp P dg sent known k := by
  have e : k ≠ j := fun e => hk (by rw [e, update_self])
  rw [update_of_ne e] at hk
  unfold gComp
  rw [update_of_ne e]
  rcases h : dg k with _ | d'
  · rfl
  · have h' : d' ≠ d := fun e' => hk (by rw [h, e'])
    simp only [gGrp_send_ne hd d h', gRev_send_ne hd d out h']

/-- After the send, the pads under `d` are drawn from their new law, and the others as before. -/
theorem mean_after (out : Γ) (F : (D → Option (Fin N → Γ)) → ℝ≥0∞) :
    mean (pi (gComp P (update dg j (some d)) (update sent j out) known))
      (fun c => F (gPads P (update dg j (some d)) (update sent j out) known c)) =
    mean (pi (gComp P dg sent known)) fun c => mean (gPadLaw P (update dg j (some d)) (update sent j out) known d)
      fun p => F (putAt (gPads P dg sent known c) d p) := by
  have hne : (gGrp P (update dg j (some d)) d).Nonempty := by rw [gGrp_send hj]; exact insert_nonempty _ _
  have e1 := mean_redraw (P := P) (dg := update dg j (some d)) (sent := update sent j out) (known := known) d
    fun _ t => F t
  have e2 : ∀ c, mean (padLaw P (gPads P (update dg j (some d)) (update sent j out) known c d))
      (fun p => F (putAt (gPads P (update dg j (some d)) (update sent j out) known c) d p)) =
      F (gPads P (update dg j (some d)) (update sent j out) known c) := fun c => by
    have e : gPads P (update dg j (some d)) (update sent j out) known c d = some _ := dif_pos hne
    rw [e, padLaw, mean_pure, putAt_of_some e]
  simp only [e2] at e1
  rw [e1, mean_pi_ignore (P' := gComp P dg sent known) (fun k => update dg j (some d) k = some d) 0
    (fun k hk => gComp_send_ne hd d out hk)
    (fun y y' hy => congrArg _ (funext fun p => congrArg F (putAt_congr (fun d' hd' => gPads_apart hd' hy) p)))]
  exact congrArg _ (funext fun c => congrArg _ (funext fun p =>
    congrArg F (putAt_congr (fun d' hd' => gPads_send_ne hd d out c hd') p)))

/-- A member that is not the last of its group sends a uniform value. -/
theorem mean_gPadLaw_open (hc : ¬ ∀ i ∈ P.erase j, dg i = some d) (G : Γ → (Fin N → Γ) → ℝ≥0∞) :
    mean (gPadLaw P dg sent known d) (fun p => G (known d j + p j) p) =
    mean (unif Γ) fun out => mean (gPadLaw P (update dg j (some d)) (update sent j out) known d) fun p => G out p := by
  have hA := not_mem_gGrp (P := P) hd d
  have hjA : j ∈ P \ gGrp P dg d := mem_sdiff.2 ⟨hj, hA⟩
  have hne : ((P \ gGrp P dg d).erase j).Nonempty := by
    simp only [not_forall] at hc
    obtain ⟨i, hi, hi'⟩ := hc
    exact ⟨i, mem_erase.2 ⟨ne_of_mem_erase hi, mem_sdiff.2 ⟨mem_of_mem_erase hi, fun h => hi' (mem_gGrp.1 h).2⟩⟩⟩
  have hr : gRev P dg sent known d j = 0 := if_neg hA
  rw [gPadLaw, fill_split_add hjA hne, mean_map, mean_bind, ← mean_unif_sub (known d j)]
  refine congrArg _ (funext fun out => ?_)
  rw [gPadLaw, gGrp_send hj, gRev_send hj hd, sdiff_insert, sum_insert hA, mean_map, mean_map]
  have hs : ∑ i ∈ gGrp P dg d, (gRev P dg sent known d + (Pi.single j (out - known d j) : Fin N → Γ)) i =
      ∑ i ∈ gGrp P dg d, gRev P dg sent known d i :=
    sum_congr rfl fun i hi => by rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hA), add_zero]
  rw [hs, Pi.add_apply, hr, Pi.single_eq_same, zero_add, show -(out - known d j + ∑ i ∈ gGrp P dg d, gRev P dg sent known d i)
    = -(∑ i ∈ gGrp P dg d, gRev P dg sent known d i) - (out - known d j) by abel]
  refine mean_congr _ fun c hc' => ?_
  have h0 : c j = 0 := fill_off hc' (notMem_erase _ _)
  congr 1
  · simp [hr, h0]
  · abel

/-- The last member of its group sends what the sum lacks. -/
theorem mean_gPadLaw_close (hc : ∀ i ∈ P.erase j, dg i = some d) (G : Γ → (Fin N → Γ) → ℝ≥0∞) :
    mean (gPadLaw P dg sent known d) (fun p => G (known d j + p j) p) =
    mean (gPadLaw P (update dg j (some d)) (update sent j (∑ i ∈ P, known d i - ∑ i ∈ P.erase j, sent i)) known d)
      fun p => G (∑ i ∈ P, known d i - ∑ i ∈ P.erase j, sent i) p := by
  have hA := not_mem_gGrp (P := P) hd d
  have hG : gGrp P dg d = P.erase j := by
    ext i; rw [mem_gGrp]
    exact ⟨fun h => mem_erase.2 ⟨fun e => by simp [e, hd] at h, h.1⟩, fun h => ⟨mem_of_mem_erase h, hc i h⟩⟩
  have hr : gRev P dg sent known d j = 0 := if_neg hA
  have hs : ∑ i ∈ gGrp P dg d, gRev P dg sent known d i = ∑ i ∈ P.erase j, sent i - ∑ i ∈ P.erase j, known d i := by
    rw [← sum_sub_distrib, hG]
    exact sum_congr rfl fun i hi => if_pos (hG ▸ hi)
  have hP : ∑ i ∈ P, known d i = known d j + ∑ i ∈ P.erase j, known d i := (add_sum_erase _ _ hj).symm
  rw [gPadLaw, gPadLaw, gGrp_send hj, gRev_send hj hd, hs, hG, insert_erase hj, sdiff_self, sdiff_erase_self hj,
    fill_singleton, bot_eq_empty, fill_empty, PMF.pure_map, PMF.pure_map, mean_pure, mean_pure, hP]
  congr 1
  · simp only [Pi.add_apply, hr, Pi.single_eq_same]; abel
  · rw [add_zero]; congr 2; abel

/-- **A message that does not close its group.** Reading the sender's pad from the group's pads, or drawing fresh ones, gives
a uniform message and the pads of the groups after it. -/
theorem mean_send_open (hc : ¬ ∀ i ∈ P.erase j, dg i = some d) (F : Γ → (D → Option (Fin N → Γ)) → ℝ≥0∞) :
    mean (pi (gComp P dg sent known)) (fun c => mean (padLaw P (gPads P dg sent known c d)) fun p =>
      F (known d j + p j) (putAt (gPads P dg sent known c) d p)) =
    mean (unif Γ) fun out => mean (pi (gComp P (update dg j (some d)) (update sent j out) known)) fun c =>
      F out (gPads P (update dg j (some d)) (update sent j out) known c) := by
  rw [mean_redraw d fun p t => F (known d j + p j) t]
  simp only [mean_after hj hd d]
  rw [mean_comm (unif Γ)]
  exact congrArg _ (funext fun c => mean_gPadLaw_open hj hd d hc fun o p => F o (putAt (gPads P dg sent known c) d p))

/-- **A message that closes its group** is what the sum of the members' parts lacks. -/
theorem mean_send_close (hc : ∀ i ∈ P.erase j, dg i = some d) (F : Γ → (D → Option (Fin N → Γ)) → ℝ≥0∞) :
    mean (pi (gComp P dg sent known)) (fun c => mean (padLaw P (gPads P dg sent known c d)) fun p =>
      F (known d j + p j) (putAt (gPads P dg sent known c) d p)) =
    mean (pi (gComp P (update dg j (some d)) (update sent j (∑ i ∈ P, known d i - ∑ i ∈ P.erase j, sent i)) known))
      fun c => F (∑ i ∈ P, known d i - ∑ i ∈ P.erase j, sent i)
        (gPads P (update dg j (some d)) (update sent j (∑ i ∈ P, known d i - ∑ i ∈ P.erase j, sent i)) known c) := by
  rw [mean_redraw d fun p t => F (known d j + p j) t, mean_after hj hd d]
  exact congrArg _ (funext fun c => mean_gPadLaw_close hj hd d hc fun o p => F o (putAt (gPads P dg sent known c) d p))

end Send

end GyreHelped.Layer
