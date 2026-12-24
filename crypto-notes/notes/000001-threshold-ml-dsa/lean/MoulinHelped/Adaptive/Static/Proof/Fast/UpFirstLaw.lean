-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpFirstLaw`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstAlg
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Fast.First
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G}

def midOwn (t : Task G) (u : Fin 1301 → ℤ) (j : Party G) : OutputShares :=
  Pi.single .wideMask (if t matches .keygen _ ∧ t.IsLeader j then wideVals u else 0)
theorem mid_first (sd : w.Sound Task.plan a.transcript) (ix : ∃ n ∈ w.index a.transcript, n < G.maxRuns) (z : State G × Bool)
    (F : (Party G → OutputShares) → ℝ≥0∞) : avg ((midMode g).firstCommit w a κ z) (fun r => F r.1) = avg (w.idealOn Task.blurred a κ) fun aim =>
      avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW) fun u =>
        F (w.added a κ (a.transcript.task.untagged (a.transcript.task.unguarded aim)) π + midOwn a.transcript.task u) := by
  have e : (modeOn g midHooks midAim).firstCommit w a κ z =
      ((midAim w a κ).bind fun aim => (unif (Table G)).bind fun π => PMF.pure (w.added a κ aim π)).map (·, z) := by
    show (if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (laterOn G g midHooks) _) z = _
    rw [if_neg fun c => c.2 sd, if_pos ix]; rfl
  refine (Up.mean_bind ..).trans ((congrArg (avg · _) e).trans ((Up.mean_map ..).trans ((Up.mean_bind ..).trans ?_)))
  refine (Up.mean_map ..).trans ((Up.mean_map ..).trans ?_)
  refine congrArg _ (funext fun aim => (Up.mean_bind ..).trans (congrArg _ (funext fun π => (Up.mean_pure ..).trans ?_)))
  exact (Up.mean_bind ..).trans ((Up.mean_map ..).trans (congrArg _ (funext fun u => Up.mean_pure ..)))

def latePad (t : Task G) (π : Table G) (j : Party G) : Vals := padOn (t.holders \ G.corrupt) π j
theorem added_old {j : Party G} (h : j ∉ a.transcript.task.receivers) (aim : OutputShares) (π : Table G) :
    w.added a κ aim π j = shiftTo a.transcript.task (w.secrets a κ) aim j + Pi.single .pad (latePad a.transcript.task π j) := by
  rw [World.added, World.pads_old w h]; rfl
theorem sum_weightIn_Z (hG : G.Ok) {t : Task G} (ht : t.Ok) {D : Finset (Party G)} (hD : D ⊆ t.parties) (hf : t.f + 1 ≤ #D) :
    ∑ j ∈ t.parties \ G.corrupt, weightIn D j * vanishing t.committee j = 1 := by
  rw [sum_subset sdiff_subset fun j hj hc => by
    rw [Z_corrupt hG (mem_inter.2 ⟨ht.1 hj, by simpa [hj] using hc⟩), mul_zero], ← sum_subset hD fun j _ hj => by
    rw [weightIn, if_neg hj, zero_mul], ← sum_weight_Z hG (hD.trans ht.1) hf]
  exact sum_congr rfl fun j hj => by rw [weightIn, if_pos hj]
theorem sum_leads (hG : G.Ok) {t : Task G} (ht : t.Ok) (x : Vals) : ∑ j ∈ t.parties \ G.corrupt, (if t.IsLeader j then x else 0) = x := by
  obtain ⟨h, hh⟩ := leads_exists hG ht
  rw [sum_eq_single h (fun j _ e => if_neg fun c => e (leads_unique c hh)) fun c => absurd (leads_mem hG ht hh).1 c, if_pos hh]
theorem split_sum (hG : G.Ok) {t : Task G} (ht : t.Ok) {D : Finset (Party G)} (hD : D ⊆ t.parties) (hf : t.f + 1 ≤ #D) (c : Twin) (x : Vals) :
    ∑ j ∈ t.parties \ G.corrupt, c • ((if t.IsLeader j then x else 0) - weightIn D j • vanishing t.committee j • x) = 0 := by
  rw [← smul_sum, sum_sub_distrib, sum_leads hG ht]
  simp only [smul_smul]
  rw [← sum_smul, sum_weightIn_Z hG ht hD hf, one_smul, sub_self, smul_zero]
theorem cut_big {m : ℕ × ℕ} (h1 : m.1 ≤ 2 ^ 21) (h2 : m.2 ≤ 2 ^ 21) (x : Vals) : cut m (cut (2 ^ 21, 2 ^ 21) x) = cut m x := by
  rw [cut_cut, min_eq_left h1, min_eq_left h2]

theorem due_t : (w.due a κ s).base.task = a.transcript.task := rfl
theorem fill_after (t : Task G) : fill t.afterCommit = fill t := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> rfl
theorem batch_tries {t : Task G} (ok : t.Ok) {S key K} (ht : t = .batch S key K) : K.attempts ≤ 32 ∧ 4 ∣ K.attempts := by
  subst ht
  obtain ⟨K, k, w, T⟩ := K
  exact ⟨ok.2.2.2.2.1, ok.2.2.2.2.2.1⟩
theorem fill_sub (t : Task G) (j : Party G) (k k' : Vals) (o v v' : OutputShares) :
    fill t j (k - k') (o + v') = fill t j k (o + v) - fill t j k' (v - v') := by
  have e : o + v' = o + v - (v - v') := by abel
  rw [e]
  generalize o + v = y, v - v' = z
  funext x
  cases t with
  | keygen => rfl
  | batch =>
    by_cases e : x = .key
    · subst e; simp only [fill, Pi.sub_apply, update_self, ← cutL_apply, map_sub]
    · simp only [fill, Pi.sub_apply, update_of_ne e]
  | reshare S =>
    by_cases e : j ∈ S <;> cases x <;>
      simp only [fill, e, decide_true, decide_false, Pi.sub_apply, sub_zero, ← cutL_apply, ← skipL_apply, map_sub]
    abel
theorem total_raw {x : Output} (hx : x ≠ .pad) (S : Finset (Party G)) (f : ℕ) : secretOf S f (w.due a κ s).raw x =
    secretOf S f (fun j => (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b)) x :=
  total_congr fun j _ => by
    show ((w.peerRun a.transcript j).elim 0 _ : OutputShares) x = _
    cases w.peerRun a.transcript j with
    | none => rfl
    | some b => simp only [Option.elim, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
theorem total_on (hG : G.Ok) {ρ : ℕ} {S : Finset (Party G)} (hs : S ⊆ G.members ρ) (hf : G.f ρ + 1 ≤ #(S \ G.corrupt)) {v : Party G → OutputShares} {x : Output}
    {c : ℕ → Vals} (h : ∀ j ∈ S \ G.corrupt, v j x = curve (G.f ρ) c (G.point j)) : secretOf S (G.f ρ) v x = c 0 := by
  have sub := leastOf_subset S (G.f ρ)
  rw [← curve_zero (G.f ρ) c, ← through_curve ((point_injOn hG ρ).mono fun a ha => hs (mem_sdiff.1 (sub ha)).1)
    (fun a _ => (point_le hG a).2) (leastOf_card hf).ge c 0]
  show (∑ a ∈ leastOf S (G.f ρ), _ • v a) x = ∑ a ∈ leastOf S (G.f ρ), _
  rw [Finset.sum_apply]
  exact sum_congr rfl fun j hj => by rw [Pi.smul_apply, h j (sub hj)]; rfl
theorem curve_at (f : ℕ) (c : ℕ → OutputShares) (e : ℕ) (x : Output) : curve f c e x = curve f (c · x) e := by
  simp only [curve, Finset.sum_apply, Pi.smul_apply]
def pointAt (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : State G) (aim : OutputShares) (j : Party G) : OutputShares :=
  (w.due a κ s).raw j + vanishing a.transcript.task.committee j • (aim - w.secrets a κ)
theorem keySum_gap (t : Task G) (j : Party G) (o γ : OutputShares) : keySum t j o - keySum t j (o - γ) = let L := weightIn t.dealers.toFinset j
    cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (L • movedValues γ - γ .wideMask)) (L • (tagRelations o - tagRelations (o - γ))) + γ .pad) := by
  have cs (a b a' b' : Vals) : cat (1301, 1301) a b - cat (1301, 1301) a' b' = cat (1301, 1301) (a - a') (b - b') :=
    ((catA (1301, 1301)).map_sub (a, b) (a', b')).symm
  simp only [keySum, ← cutL_apply, ← map_sub]
  rw [add_sub_add_comm, cs, lin_moved.map_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_cancel, ← smul_sub, ← smul_sub, smul_sub _ (movedValues o)]
  congr 4
  abel
theorem term_less {t : Task G} {j : Party G} {p : ReadyBatch} {o o' σ : OutputShares} {z : Twin} (hn : t.attempts ≤ 32 ∧ #t.signers ≤ 128) (hσ : σ .pad = 0)
    (h : SameOn o o') : depositShare t j p (o - (z • σ + Pi.single .pad (cut (2 ^ 21, 2 ^ 21)
      (-(weightIn t.dealers.toFinset j • (depositProducts t p o' - depositProducts t p (o' - z • σ))))))) = depositShare t j p o := by
  generalize hy : -(weightIn t.dealers.toFinset j • (depositProducts t p o' - depositProducts t p (o' - z • σ))) = y
  have e {x : Output} (hx : x ≠ .pad) (h : o x = o' x) : (o - (z • σ + Pi.single .pad (cut (2 ^ 21, 2 ^ 21) y)) : OutputShares) x = (o' - z • σ : OutputShares) x := by
    rw [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero, h]; rfl
  have less : SameOn (o - (z • σ + Pi.single .pad (cut (2 ^ 21, 2 ^ 21) y))) (o' - z • σ) :=
    ⟨e nofun h.1, e nofun h.2.1, fun τ => ⟨e nofun (h.2.2 τ).1, e nofun (h.2.2 τ).2.1, e nofun (h.2.2 τ).2.2⟩⟩
  have pad : (o - (z • σ + Pi.single .pad (cut (2 ^ 21, 2 ^ 21) y)) : OutputShares) .pad = o .pad - cut (2 ^ 21, 2 ^ 21) y := by
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hσ, smul_zero, zero_add, Pi.single_eq_same]
  have b1 : 512 + 2788 * t.attempts ≤ 2 ^ 21 := by omega
  have b2 : (8 + 8 * #t.signers) * t.attempts ≤ 2 ^ 21 := (Nat.mul_le_mul (by omega : _ ≤ 1032) hn.1).trans (by norm_num)
  have c (n : ℕ × ℕ) (x y : Vals) : cut n (x - y) = cut n x - cut n y := (cutL n).map_sub x y
  rw [depositShare, depositShare, deposited_congr _ less, deposited_congr _ h, pad, cut_plus, c, cut_big b1 b2, ← c, ← cut_plus, ← hy, smul_sub]
  exact congrArg _ (by abel)
theorem terms_shift (hG : G.Ok) {t : Task G} (ok : t.Ok) {S key K} (hb : t = .batch S key K) (tr : t.attempts ≤ 32) (p : ReadyBatch) {E : Party G → OutputShares}
    {c : ℕ → OutputShares} (fit : ∀ j ∈ t.parties \ G.corrupt, SameOn (E j) (curve t.f c (G.point j))) (c0 : c 0 .macKeys = 0) {σ : OutputShares}
    (hσ : σ .macKeys = 0 ∧ σ .pad = 0) : ∃ y : Table G, ∀ π, ∀ j ∈ t.parties \ G.corrupt, ∀ o, SameOn o (E j) → depositShare t j p (o - (vanishing t.committee j • σ +
      Pi.single .pad (padOn (t.parties \ G.corrupt) (π + y) j - padOn (t.parties \ G.corrupt) π j))) = depositShare t j p o := by
  have hn : t.receivers = ∅ := by rw [hb]; rfl
  have sub : t.dealers.toFinset \ G.corrupt ⊆ t.parties \ G.corrupt := sdiff_subset_sdiff (dealers_subset _) subset_rfl
  have sum := terms_gap p hG ok hn sub sdiff_disjoint (fun j hj => fit j (sub hj)) σ
  rw [deposited_zero _ c0, deposited_zero _ (by rw [Pi.sub_apply, c0, hσ.1, sub_zero]), sub_zero, ← neg_eq_zero, ← sum_neg_distrib] at sum
  obtain ⟨y, -, hy⟩ := padOn_zero sdiff_disjoint (honest_nonempty hG ok) _ sum
  refine ⟨y, fun π j hj o h => ?_⟩
  rw [hy π j hj, add_sub_cancel_left]
  exact term_less ⟨tr, (keepers_card hG ok hb).2.2.1⟩ hσ.2 h
theorem total_aimed (hG : G.Ok) (ht : a.transcript.task.Ok) (hn : a.transcript.task.receivers = ∅) {E : Party G → OutputShares} {aim : OutputShares} {x : Output} (hx : x ≠ .pad)
    (hE : ∀ j ∈ a.transcript.task.holders \ G.corrupt, E j x = (w.due a κ s).raw j x + vanishing a.transcript.task.committee j • (aim x - w.secrets a κ x)) :
    secretOf a.transcript.task.holders a.transcript.task.f E x = aim x := by
  have h1 : w.secrets a κ x = secretOf a.transcript.task.holders a.transcript.task.f (w.due a κ s).raw x := by
    rw [total_raw hx]; exact if_neg fun c => c.2 hn
  have h2 := total_Z hG (a.transcript.task.holders_subset.trans ht.1) (holders_honest hG ht hn) (aim - w.secrets a κ)
  rw [total_congr (v' := (w.due a κ s).raw + fun j => vanishing a.transcript.task.committee j • (aim - w.secrets a κ)) (x' := x) hE, total_add]
  show _ + secretOf _ (G.f a.transcript.task.committee) _ x = _
  rw [h2, Pi.sub_apply, h1, add_sub_cancel]
end MoulinHelped.Adaptive.Fast.First
