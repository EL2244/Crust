-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FirstHand`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstHandBase
open Moulin.Proof.Box MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField MoulinMajority.Adaptive.Sim
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {l : List KeyState}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

abbrev Three := Fin 3 → Fin 2960 → Twin
def handAim (u : Three) (m : Vals) : OutputShares := fun
  | .checkCoin => cut (16, 32) (nth (u 0)) | .blind => cut (16, 32) (nth (u 1)) | .keyMask => m | _ => 0
def maskOf (u : Three) : Vals := cut (2960, 1312) (nth (u 2))
def simHand (w : World G) (a : PrepRun G) (κ : PrepResult G) (x : Table G × Three) : Party G → OutputShares :=
  w.added a κ (handAim x.2 (maskOf x.2)) x.1
theorem ideal_hand (ht : a.transcript.task = .reshare S key ρ) {law} : w.idealOn law a κ =
    (unif Three).map fun u => handAim u (if w.Doomed a.transcript then w.secrets a κ .keyMask else maskOf u) := by
  have : w.idealOn law a κ = w.handed a κ := by unfold World.idealOn; rw [ht]
  rw [this, World.handed]
  congr 1
theorem first_hand (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (p) :
    onBox G g (firstCommit { w with committed := p } a κ) l = (unif (Table G × Three)).map fun x => (simHand w a κ x, l) := by
  obtain ⟨h, hh⟩ := leads_exists hG ok
  unfold Task.IsLeader at hh
  unfold firstCommit
  simp only [hh, onBox_bind, onBox_sample, PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  simp only [ht, comp]
  refine congrArg (fun v => PMF.pure (v, l)) (funext fun j => ?_)
  unfold simHand World.added; rw [ht]
  show _ + _ + Pi.single Output.wideMask (if j = h then 0 else 0) = _
  rw [ite_self, Pi.single_zero, add_zero]
  rfl

def veiled (r : KP × ResharingField.Kq) (K : Vals) : Vals := cat (2944, 1280) K (-ResharingField.fitSum (2944, 1280) r (cat (2944, 1280) K 0))
theorem fitSum_blind (r : KP × ResharingField.Kq) (β : Vals) : ResharingField.fitSum (2944, 1280) r (cat (2944, 1280) 0 β) = cut (16, 32) β := by
  rw [ResharingField.fitSum, skip_cat, sum_eq_zero fun k hk => by simp [cat, mem_range.1 hk], sum_eq_zero fun k hk => by simp [cat, mem_range.1 hk],
    ← ResharingField.narrow_wide]
  exact congrArg ResharingField.narrow (add_zero _)
theorem fitSum_veiled (r : KP × ResharingField.Kq) (K : Vals) : ResharingField.fitSum (2944, 1280) r (veiled r K) = 0 := by
  have e (β : Vals) : cat (2944, 1280) K β = cat (2944, 1280) K 0 + cat (2944, 1280) 0 β := by rw [← cat_add, add_zero, zero_add]
  rw [veiled, e, ← ResharingField.fitSumL_apply, map_add, ResharingField.fitSumL_apply, ResharingField.fitSumL_apply, fitSum_blind, ← cutL_apply, map_neg, cutL_apply,
    ResharingField.cut_fitSum le_rfl le_rfl, add_neg_cancel]
theorem fitSum_cut_add (n : ℕ × ℕ) (r : KP × ResharingField.Kq) (x : Vals) : ResharingField.fitSum n r (cut (n.1 + 16, n.2 + 32) x) = ResharingField.fitSum n r x := by
  have h : skip n (cut (n.1 + 16, n.2 + 32) x) = cut (16, 32) (skip n x) := by
    funext k; simp only [skip, cut, add_lt_add_iff_left]
  have h1 : ∑ k ∈ range n.1, (cut (n.1 + 16, n.2 + 32) x k).1 • r.1 ^ (k + 1) = ∑ k ∈ range n.1, (x k).1 • r.1 ^ (k + 1) :=
    sum_congr rfl fun k hk => by simp only [cut, if_pos (Nat.lt_add_right 16 (mem_range.1 hk))]
  have h2 : ∑ k ∈ range n.2, (cut (n.1 + 16, n.2 + 32) x k).2 • r.2 ^ (k + 1) = ∑ k ∈ range n.2, (x k).2 • r.2 ^ (k + 1) :=
    sum_congr rfl fun k hk => by simp only [cut, if_pos (Nat.lt_add_right 32 (mem_range.1 hk))]
  rw [ResharingField.fitSum, ResharingField.fitSum, h, ResharingField.wide_cut le_rfl le_rfl, h1, h2]
theorem fitSum_cut (r : KP × ResharingField.Kq) (x : Vals) : ResharingField.fitSum (2944, 1280) r (cut (2960, 1312) x) = ResharingField.fitSum (2944, 1280) r x :=
  fitSum_cut_add (2944, 1280) r x

theorem added_hand (ht : a.transcript.task = .reshare S key ρ) (aim : OutputShares) (π : Table G) (j : Party G) :
    let v := w.added a κ aim π j; let tot := w.secrets a κ; let t := a.transcript.task
    v .checkCoin = vanishing t.committee j • (aim .checkCoin - tot .checkCoin) ∧ v .blind = vanishing t.committee j • (aim .blind - tot .blind) ∧
      v .pad = vanishing t.committee j • (aim .pad - tot .pad) + latePad t π j ∧ v .part = (if t.IsLeader j then aim .keyMask - tot .keyMask else 0) ∧
      v .keyMask = vanishing ρ j • (aim .keyMask - tot .keyMask) := by
  unfold World.added latePad
  generalize w.secrets a κ = tot
  generalize a.transcript.task = t at ht
  subst ht
  simp [shiftTo]
theorem fill_in {t : Task G} (ht : t = .reshare S key ρ) {j : Party G} (hj : j ∈ S) (k : Vals) (o : OutputShares) : fill t j k o .key = k ∧
    fill t j k o .checkCoin = o .checkCoin ∧ fill t j k o .blind = o .blind ∧ fill t j k o .pad = o .pad - o .part := by
  subst ht; exact ⟨if_neg (not_not_intro hj), if_neg (not_not_intro hj), if_neg (not_not_intro hj), if_neg (not_not_intro hj)⟩
theorem fill_out {t : Task G} (ht : t = .reshare S key ρ) {j : Party G} (hj : j ∉ S) (k : Vals) (o : OutputShares) :
    fill t j k o .keyMask = o .keyMask ∧ fill t j k o .checkCoin = 0 := by
  subst ht; simp [fill, hj]
theorem own_hand (ht : a.transcript.task = .reshare S key ρ) (n : Fin 1301 → ℤ) : midOwn a.transcript.task n = 0 := by
  funext j
  unfold midOwn
  rw [ht, if_neg fun c => Bool.false_ne_true c.1, Pi.single_zero, Pi.zero_apply]
theorem smul_less (c : Twin) (x y t : Vals) : c • (x - t) - c • (y - t) = c • (x - y) := by
  rw [← smul_sub, sub_sub_sub_cancel_right]
variable {u u' : Three} {m m' : Vals} {π π' : Table G} {j : Party G} (K : Vals)
def handGap (w : World G) (a : PrepRun G) (κ : PrepResult G) (K : Vals) (aim aim' : OutputShares) (π π' : Table G) (j : Party G) : OutputShares :=
  fill a.transcript.task j (vanishing a.transcript.task.committee j • K) (w.added a κ aim π j - w.added a κ aim' π' j)
theorem gap_in (ht : a.transcript.task = .reshare S key ρ) (h0 : u 0 = u' 0) (hj : j ∈ S) :
    let γ := handGap w a κ K (handAim u m) (handAim u' m') π π' j
    γ .checkCoin = 0 ∧ handHeld a.transcript.task j γ = vanishing a.transcript.task.committee j • cat (2944, 1280) K (cut (16, 32) (nth (u 1)) - cut (16, 32) (nth (u' 1))) ∧
      γ .pad = latePad a.transcript.task π j - latePad a.transcript.task π' j - if a.transcript.task.IsLeader j then m - m' else 0 := by
  obtain ⟨a1, a2, a3, a4, -⟩ := added_hand (w := w) (κ := κ) ht (handAim u m) π j
  obtain ⟨b1, b2, b3, b4, -⟩ := added_hand (w := w) (κ := κ) ht (handAim u' m') π' j
  obtain ⟨f1, f2, f3, f4⟩ := fill_in ht hj (vanishing a.transcript.task.committee j • K) (w.added a κ (handAim u m) π j - w.added a κ (handAim u' m') π' j)
  have old : j ∈ a.transcript.task.parties := by rw [ht]; exact hj
  refine ⟨?_, ?_, ?_⟩
  · rw [handGap, f2, Pi.sub_apply, a1, b1, smul_less, handAim, handAim, h0, sub_self, smul_zero]
  · rw [handHeld, if_pos old, handGap, f1, f3, Pi.sub_apply, a2, b2, smul_less, cat_smul]; rfl
  · rw [handGap, f4, Pi.sub_apply, Pi.sub_apply, a3, b3, a4, b4]
    rw [show handAim u' m' .pad = handAim u m .pad from rfl, show handAim u m .keyMask = m from rfl, show handAim u' m' .keyMask = m' from rfl,
      add_sub_add_left_eq_sub]
    split_ifs
    · rw [sub_sub_sub_cancel_right]
    · rw [sub_zero 0]
theorem gap_out (ht : a.transcript.task = .reshare S key ρ) (hj : j ∉ S) : let γ := handGap w a κ K (handAim u m) (handAim u' m') π π' j
    γ .checkCoin = 0 ∧ γ .keyMask = vanishing ρ j • (m - m') := by
  obtain ⟨f1, f2⟩ := fill_out ht hj (vanishing a.transcript.task.committee j • K) (w.added a κ (handAim u m) π j - w.added a κ (handAim u' m') π' j)
  refine ⟨f2, ?_⟩
  rw [handGap, f1, Pi.sub_apply, (added_hand ht _ π j).2.2.2.2, (added_hand ht _ π' j).2.2.2.2, smul_less]; rfl
theorem coin_hand (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (no of : ℕ) :
    ((w.due a κ s).plain no of (w.added a κ (handAim u m) π)).r = ResharingField.wide (cut (16, 32) (nth (u 0))) :=
  congrArg ResharingField.wide (total_aimed (w := w) (κ := κ) (s := s) (aim := handAim u m) (x := .checkCoin) hG ok nofun nofun fun j hj => by
    have hj' : j ∈ S := by have := (mem_sdiff.1 hj).1; rwa [ht] at this
    exact (fill_in ht hj' _ _).2.1.trans (congrArg (_ + ·) (added_hand ht _ π j).1))
theorem cut_boxKey (l : List KeyState) (of : ℕ) : cut (2944, 1280) (boxKey l of) = boxKey l of := by
  unfold boxKey
  cases l[of]? with
  | none => exact map_zero (cutL _)
  | some k => exact cut_cut ..
theorem hides_hand {C : Crowd G} {γ : Party G → OutputShares} (ht : C.t = .reshare S key ρ) (h : HidesHand w C γ key ρ l) : Hides g w s C γ l := by
  unfold Hides; rwa [ht]

theorem drew_hand (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (n : Fin 1301 → ℤ) (h0 : u 0 = u' 0)
    (rest : let t := a.transcript.task; let K := boxKey l key.keyNo; let β := cut (16, 32) (nth (u 1)) - cut (16, 32) (nth (u' 1))
      let sums (j : Party G) := cut (2960, 1312) (weightIn t.parties j • vanishing t.committee j • cat (2944, 1280) K β +
        (latePad t π j - latePad t π' j - if t.IsLeader j then m - m' else 0)) = 0
      (∃ i ∈ t.parties \ G.corrupt, w.Barred (w.due a κ s).base i ∧ ∀ j ∈ t.parties \ G.corrupt, j ≠ i → sums j) ∨
      (∀ j ∈ t.parties \ G.corrupt, sums j) ∧ cat (2944, 1280) K β = veiled (ResharingField.wide (cut (16, 32) (nth (u 0)))) K ∧
        m - m' = cut (2960, 1312) (veiled (ResharingField.wide (cut (16, 32) (nth (u 0)))) K)) :
    Drew g w s a κ l l (w.added a κ (handAim u m) π + midOwn a.transcript.task n) (w.added a κ (handAim u' m') π') := by
  refine drew_of_plain (Task.plain_of_hand ht) ⟨⟨_, _, _, rfl⟩, by unfold Widens; rw [ht], handGap w a κ (boxKey l key.keyNo) (handAim u m) (handAim u' m') π π', ?_,
    fun j _ => ?_⟩
  · rw [own_hand ht, add_zero]
    have old {j} (hj : j ∈ a.transcript.task.parties) : j ∈ S := by rwa [ht] at hj
    have old' {j} (hj : j ∈ S) : j ∈ a.transcript.task.parties := by rwa [ht]
    refine hides_hand ht ⟨fun j => ?_, ?_⟩
    · by_cases c : j ∈ S
      exacts [(gap_in _ ht h0 c).1, (gap_out _ ht c).1]
    have sums (j) (hj : j ∈ a.transcript.task.parties \ G.corrupt) := congrArg₂ (fun x y => cut (2960, 1312) (weightIn a.transcript.task.parties j • x + y))
      (gap_in (w := w) (κ := κ) (m := m) (m' := m') (π := π) (π' := π') (boxKey l key.keyNo) ht h0 (old (mem_sdiff.1 hj).1)).2.1
      (gap_in (w := w) (κ := κ) (m := m) (m' := m') (π := π) (π' := π') (boxKey l key.keyNo) ht h0 (old (mem_sdiff.1 hj).1)).2.2
    rcases rest with ⟨i, hi, hb, H⟩ | ⟨H, h1, h2⟩
    · exact .inl ⟨i, hi, hb, fun j hj e => (sums j hj).trans (H j hj e)⟩
    · refine .inr ⟨fun j hj => (sums j hj).trans (H j hj), fun j => ?_, fun j hj => ?_⟩
      · rw [coin_hand hG ok ht]
        show ResharingField.fitSum _ _ (handHeld a.transcript.task j _) = 0
        by_cases c : j ∈ S
        · rw [(gap_in _ ht h0 c).2.1, h1, ← ResharingField.fitSumL_apply, map_smul, ResharingField.fitSumL_apply, fitSum_veiled, smul_zero]
        · rw [handHeld, if_neg fun e => c (old e), (gap_out _ ht c).2, h2, ← ResharingField.fitSumL_apply, map_smul, ResharingField.fitSumL_apply, fitSum_cut,
            fitSum_veiled, smul_zero]
      · have c : j ∉ S := fun c => disjoint_left.1 (disjoint_old_new ok) (old' c) hj
        rw [(gap_out _ ht c).2, h2, ← cutL_apply, map_smul, cutL_apply, cut_cut, veiled]
        exact congrArg _ ((cut_cat (2944, 1280) _ _).trans (cut_boxKey l _))
  · rw [own_hand ht, add_zero]
    show fill a.transcript.task j (_ - vanishing a.transcript.task.committee j • a.transcript.task.boxKey l) _ = fill a.transcript.task j _ _ - _
    rw [show a.transcript.task.boxKey l = boxKey l key.keyNo by rw [ht]; rfl]
    exact fill_sub ..

theorem _root_.MoulinMajority.Adaptive.firstHand : FirstHand := by
  intro firsts G g hG w₀ w s ds p γ l a κ I W _ _ ps hn sd kind _ F F' h
  obtain ⟨ok, rid, ix, -⟩ := first_facts firsts hG W ps hn
  obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, a.transcript.task = .reshare S key ρ := by
    rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at kind
    · cases kind
    · cases kind
    · exact ⟨_, _, _, rfl⟩
  rw [mid_first sd ix, ideal_hand ht, first_hand hG ok ht, Up.mean_map, Up.mean_map]
  by_cases dm : w.Doomed a.transcript
  · obtain ⟨i, hi, j, hj, b, hb, ap⟩ := id dm
    choose c hc using fun u : Three => pads_shift a.transcript.task hi fun j =>
      (if a.transcript.task.IsLeader j then w.secrets a κ .keyMask - maskOf u else 0) - weightIn a.transcript.task.parties j • vanishing a.transcript.task.committee j • cat (2944, 1280) (boxKey l key.keyNo) 0
    rw [mean_lift (fun _ => 0) c (fun _ _ => rfl) fun u _ => by rw [add_zero]]
    refine Up.mean_mono _ fun x _ => Up.mean_le _ fun n _ => h _ _ _ ?_
    rw [add_zero, if_pos dm]
    refine drew_hand hG ok ht n rfl (.inl ⟨i, hi, ⟨j, hj, b, (mate_congr (rid.trans ps.run.2.2.symm)).trans hb, ap⟩,
      fun j hj e => ?_⟩)
    dsimp only
    rw [hc x.2 x.1 j hj, if_neg e, sub_self, add_sub_cancel_left, ← cutL_apply, map_add, map_sub, cutL_apply, cutL_apply,
      cut_big (by decide) (by decide), ← cutL_apply, ← cutL_apply, ← map_sub, ← map_add]
    exact (congrArg _ (by abel)).trans (map_zero _)
  · let M (u : Three) := veiled (ResharingField.wide (cut (16, 32) (nth (u 0)))) (boxKey l key.keyNo)
    let δ (u : Three) : Three := ![0, toFin 2960 (skip (2944, 1280) (M u)), toFin 2960 (M u)]
    have fix (u u' : Three) : M (u + δ u') = M u := by simp only [M, δ, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    choose c hc using fun x : Vals => pads_shift_zero hG ok _ (sum_split hG ok subset_rfl (by have := (f_bounds hG ok).2; omega) 1 x)
    rw [mean_lift δ (fun u => c (M u)) (fun u u' => by simp only [δ, fix]) fun u u' => by rw [fix]]
    refine Up.mean_mono _ fun x _ => Up.mean_le _ fun n _ => h _ _ _ ?_
    rw [if_neg dm]
    have e0 : (x.2 + δ x.2) 0 = x.2 0 := add_zero _
    have e1 : cat (2944, 1280) (boxKey l key.keyNo) (cut (16, 32) (nth ((x.2 + δ x.2) 1)) - cut (16, 32) (nth (x.2 1))) = M x.2 := by
      rw [show (x.2 + δ x.2) 1 = x.2 1 + toFin 2960 (skip (2944, 1280) (M x.2)) from rfl, cut_nth_add (by decide) (by decide)]
      simp only [M, veiled]
      rw [skip_cat, ← cutL_apply, map_neg, cutL_apply, ResharingField.cut_fitSum le_rfl le_rfl]
    have e2 : maskOf (x.2 + δ x.2) - maskOf x.2 = cut (2960, 1312) (M x.2) := cut_nth_add (by decide) (by decide) _ _
    refine drew_hand hG ok ht n e0 (.inr ⟨fun j hj => ?_, by rw [e0]; exact e1, by rw [e0]; exact e2⟩)
    dsimp only
    rw [hc (M x.2) x.1 j hj, e1, e2, add_sub_cancel_left, one_smul, ← cutL_apply, map_add, map_sub, cutL_apply, cutL_apply,
      cut_big (by decide) (by decide), cutL_apply, show cut (2960, 1312) (if a.transcript.task.IsLeader j then cut (2960, 1312) (M x.2) else 0) =
        cut (2960, 1312) (if a.transcript.task.IsLeader j then M x.2 else 0) by split_ifs; exacts [cut_cut .., rfl],
      ← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_sub, ← map_add]
    exact (congrArg _ (by abel)).trans (map_zero _)
end MoulinMajority.Adaptive.Up
