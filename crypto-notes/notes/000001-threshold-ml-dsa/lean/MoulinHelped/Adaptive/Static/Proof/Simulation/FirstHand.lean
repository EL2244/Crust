-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstHand`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstLaw
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstHandBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {l : List Box.KeyState}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {m m' : Vals} {π π' : Table G} {j : Party G}

theorem aimed_hand {t : Task G} (ht : t = .reshare S key ρ) (tot aim : OutputShares) (j : Party G) : let v := shiftTo t tot aim j
    v .pad = vanishing t.committee j • (aim .pad - tot .pad) ∧ v .part = (if t.IsLeader j then aim .keyMask - tot .keyMask else 0) ∧
      v .keyMask = vanishing ρ j • (aim .keyMask - tot .keyMask) := by
  subst ht; exact ⟨rfl, rfl, rfl⟩
theorem fill_in {t : Task G} (ht : t = .reshare S key ρ) (hj : j ∈ S) (k : Vals) (o : OutputShares) :
    fill t j k o .key = k ∧ fill t j k o .pad = cut (5912, 2608) (o .pad - o .part) := by
  subst ht; simp [fill, hj]
theorem fill_out {t : Task G} (ht : t = .reshare S key ρ) (hj : j ∉ S) (k : Vals) (o : OutputShares) : fill t j k o .keyMask = cut (5912, 2608) (o .keyMask) ∧
    fill t j k o .tagTest = skip (5912, 2608) (o .keyMask) ∧ fill t j k o .pad = o .pad := by
  subst ht; simp [fill, hj]
theorem own_hand (ht : a.transcript.task = .reshare S key ρ) (n : Fin 1301 → ℤ) : midOwn a.transcript.task n = 0 := by
  funext j
  unfold midOwn
  rw [ht, if_neg fun c => Bool.false_ne_true c.1, Pi.single_zero, Pi.zero_apply]
theorem smul_less (c : Twin) (x y t : Vals) : c • (x - t) - c • (y - t) = c • (x - y) := by
  rw [← smul_sub, sub_sub_sub_cancel_right]
theorem adds_hand (ht : a.transcript.task = .reshare S key ρ) (j : Party G) : let v := w.added a κ (handAim m) π j - simHand w a κ m' π' j
    v .keyMask = vanishing ρ j • (m - m') ∧ v .part = (if a.transcript.task.IsLeader j then m - m' else 0) ∧
      v .pad = padOn (w.pads a.transcript j) π j - padOn (a.transcript.task.padSet j \ G.corrupt) π' j := by
  obtain ⟨a1, a2, a3⟩ := aimed_hand ht (w.secrets a κ) (handAim m) j
  obtain ⟨b1, b2, b3⟩ := aimed_hand ht (w.secrets a κ) (handAim m') j
  simp only [World.added, simHand, Pi.sub_apply, Pi.add_apply, a1, a2, a3, b1, b2, b3, Pi.single_eq_same,
    Pi.single_eq_of_ne (show Output.keyMask ≠ .pad from nofun), Pi.single_eq_of_ne (show Output.part ≠ .pad from nofun), add_zero]
  refine ⟨smul_less .., ?_, add_sub_add_left_eq_sub ..⟩
  split_ifs
  exacts [sub_sub_sub_cancel_right .., sub_zero _]
theorem hides_hand {C : Crowd G} {γ : Party G → OutputShares} (ht : C.t = .reshare S key ρ) (h : HidesHand w s C γ key ρ l) : Hides g w s C γ 0 l := by
  unfold Hides; rwa [ht]

theorem drew_hand (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (rid : (w.due a κ s).base.sid = a.transcript.sid) (n : Fin 1301 → ℤ)
    (fresh : ∀ n ≠ 0, ¬ s.Drawn w.committed.length n) (quiet : ∀ j d, s.Tagged j d → ¬ ((w.due a κ s).plain w.committed.length
      (w.of w.committed.length) (w.added a κ (handAim m) π + midOwn a.transcript.task n)).Under d)
    (same : ∀ i j, ¬ (i ∈ a.transcript.task.parties \ G.corrupt ∧ j ∈ a.transcript.task.parties \ G.corrupt) → π i j = π' i j) (test : skip (5912, 2608) (m - m') = 0)
    (rest : let t := a.transcript.task; let K := boxKey l key.keyNo
      let sums (j : Party G) := cut (5912, 2608) (weightIn t.parties j • vanishing t.committee j • K +
        (latePad t π j - latePad t π' j - if t.IsLeader j then m - m' else 0)) = 0
      (∃ i ∈ t.parties \ G.corrupt, ∃ i' ∈ t.receivers \ G.corrupt, w.Parted a.transcript i i' ∧ ∀ j ∈ t.parties \ G.corrupt, j ≠ i → sums j) ∨
        (∀ j ∈ t.parties \ G.corrupt, sums j) ∧ m - m' = K) :
    Drew g w s a κ l l (w.added a κ (handAim m) π + midOwn a.transcript.task n) (simHand w a κ m' π') := by
  refine drew_of_plain (Task.plain_of_hand ht) ⟨⟨_, _, _, rfl⟩, by unfold Widens; rw [ht],
    fun j => fill a.transcript.task j (vanishing a.transcript.task.committee j • boxKey l key.keyNo) (w.added a κ (handAim m) π j - simHand w a κ m' π' j), ?_, fun j _ => ?_⟩
  swap
  · rw [own_hand ht, add_zero]
    show fill a.transcript.task j (_ - vanishing a.transcript.task.committee j • a.transcript.task.boxKey l) _ = fill a.transcript.task j _ _ - _
    rw [show a.transcript.task.boxKey l = boxKey l key.keyNo by rw [ht]; rfl]
    exact fill_sub ..
  have old : a.transcript.task.parties = S := by rw [ht]; rfl
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  have out {j} (hj : j ∈ a.transcript.task.receivers) : j ∉ S := fun c => disjoint_left.1 (disjoint_old_new ok) (old ▸ c) hj
  have part {i j} (h : w.Parted a.transcript i j) : w.Parted (w.due a κ s).base i j := let ⟨b, hb, ap⟩ := h; ⟨b, (mate_congr rid).trans hb, ap⟩
  have sums (j) (hj : j ∈ a.transcript.task.parties \ G.corrupt) {γ : OutputShares} (e : γ = fill a.transcript.task j (vanishing a.transcript.task.committee j • boxKey l key.keyNo)
      (w.added a κ (handAim m) π j - simHand w a κ m' π' j)) : cut (5912, 2608) (weightIn a.transcript.task.parties j • γ .key + γ .pad) =
      cut (5912, 2608) (weightIn a.transcript.task.parties j • vanishing a.transcript.task.committee j • boxKey l key.keyNo +
        (latePad a.transcript.task π j - latePad a.transcript.task π' j - if a.transcript.task.IsLeader j then m - m' else 0)) := by
    have hS : j ∈ S := old ▸ (mem_sdiff.1 hj).1
    have nn : j ∉ a.transcript.task.receivers := fun c => out c hS
    obtain ⟨-, e1, e2⟩ := adds_hand (w := w) (κ := κ) (m := m) (m' := m') (π := π) (π' := π') ht j
    rw [e, (fill_in ht hS _ _).1, (fill_in ht hS _ _).2, e1, e2, World.pads_old w nn, Task.side_old nn, cut_plus, cut_cut, min_self,
      min_self, ← cut_plus]
    rfl
  refine hides_hand ht ⟨⟨0, hidesTest_new fresh quiet (fun j hj => ?_) (fun _ _ => element_zero _) (element_zero _)⟩, fun j hj => ?_, ?_⟩
  · replace hj : j ∈ a.transcript.task.receivers := by
      have : a.transcript.task.receivers ≠ ∅ := new_of_hand ok ht
      exact (if_neg this : a.transcript.task.testers = _) ▸ hj
    rw [(fill_out ht (out hj) _ _).2.1, (adds_hand ht j).1, ← skipL_apply, map_smul, skipL_apply, test, smul_zero, smul_zero]
  · replace hj : j ∈ a.transcript.task.receivers \ G.corrupt := hj
    have hn := (mem_sdiff.1 hj).1
    refine (Classical.em _).imp (fun ⟨i, hi, h⟩ => ⟨i, hi, h.1, part h.2⟩)
      fun (h : ¬ ∃ i ∈ a.transcript.task.receivers \ G.corrupt, i ≠ j ∧ w.Parted a.transcript j i) => ?_
    have side : a.transcript.task.padSet j = a.transcript.task.receivers := if_pos hn
    have all : w.pads a.transcript j = a.transcript.task.receivers \ G.corrupt := by
      rw [World.pads, side]
      refine filter_true_of_mem fun i hi _ => or_iff_not_imp_left.2 fun e b hb => by_contra fun c => h ⟨i, hi, e, b, hb, .inl c⟩
    rw [(fill_out ht (out hn) _ _).2.2, (adds_hand ht j).2.2, all, side]
    refine sub_eq_zero.2 (padOn_congr fun _ i _ => ⟨same _ _ fun c => ?_, same _ _ fun c => ?_⟩)
    exacts [out hn (old ▸ (mem_sdiff.1 c.1).1), out hn (old ▸ (mem_sdiff.1 c.2).1)]
  · rcases rest with ⟨i, hi, i', hi', hb, H⟩ | ⟨H, h1⟩
    · exact .inl ⟨i, hi, i', hi', part hb, fun j hj e => (sums j hj rfl).trans (H j hj e)⟩
    · refine .inr ⟨fun j hj => (sums j hj rfl).trans (H j hj), fun j (hj : j ∈ a.transcript.task.receivers) => ?_⟩
      rw [(fill_out ht (out hj) _ _).1, (adds_hand ht j).1, h1, cut_cut, ← cutL_apply, map_smul, cutL_apply, ← cut_boxKey, cut_cut]
      rfl

theorem _root_.MoulinHelped.Adaptive.firstHand : FirstHand := by
  intro firsts G g hG w₀ w s ds p γ l a κ I W _ fresh _ ps hn sd kind ready F F' h
  obtain ⟨ok, rid, ix, -⟩ := first_facts firsts hG W ps hn
  obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, a.transcript.task = .reshare S key ρ := by
    rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at kind
    · cases kind
    · cases kind
    · exact ⟨_, _, _, rfl⟩
  have hp := ps.grows.passed
  have hh := Task.holders_plain (Task.plain_of_hand ht)
  have quiet (aim π n) := quiet_of W (ready aim π fun j => if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals n else 0).well
    (crowd_plain (w := w) (κ := κ) (s := s) (Task.plain_of_hand ht) ▸ crowd_mem (I := I) (a := a) (κ := κ) W hp _) (hp ▸ W.owes.length.symm)
  have K : cut (5912, 2608) (boxKey l key.keyNo) = boxKey l key.keyNo := by rw [← cut_boxKey, cut_cut]; rfl
  refine (mid_first sd ix _ F).trans_le ((ideal_hand ht fun aim => avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW)
    fun u => F (w.added a κ aim π + midOwn a.transcript.task u)).trans_le ?_)
  rw [first_hand hG ok ht, Up.mean_map, Up.mean_unif_prod]
  by_cases dm : w.Doomed a.transcript
  · obtain ⟨i, hi, j, hj, pt⟩ := id dm
    obtain ⟨c, c0, hc⟩ := padOn_shift sdiff_disjoint hi fun j => -(weightIn a.transcript.task.parties j • vanishing a.transcript.task.committee j • boxKey l key.keyNo)
    simp only [if_pos dm, Up.mean_const]
    rw [← Up.mean_unif_add c]
    refine Up.mean_mono _ fun π _ => Up.mean_le _ fun n _ => h _ _ _ ?_
    refine drew_hand ok ht (rid.trans ps.run.2.2.symm) n (hp ▸ fresh) (quiet _ _ n) (fun i j e => by rw [Pi.add_apply, Pi.add_apply, c0 i j e, add_zero])
      (by rw [sub_self]; exact map_zero (skipL _)) (.inl ⟨i, hi, j, hj, pt, fun j hj e => ?_⟩)
    dsimp only
    rw [latePad, latePad, hh, hc π j hj, if_neg e, sub_self, ite_self, sub_zero, add_sub_cancel_left, cut_plus,
      cut_big (by decide) (by decide), ← cut_plus, add_neg_cancel]
    exact map_zero (cutL _)
  · obtain ⟨c, c0, hc⟩ := padOn_zero sdiff_disjoint (honest_nonempty hG ok) _
      (split_sum hG ok subset_rfl (f_lt hG ok).2 1 (boxKey l key.keyNo))
    simp only [if_neg dm]
    rw [mean_masks fun m => avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW) fun u =>
      F (w.added a κ (handAim m) π + midOwn a.transcript.task u), Up.mean_comm (unif (Table G)),
      ← Up.mean_unif_add (![upTo 5912 (boxKey l key.keyNo), 0, 0] : Three)]
    refine Up.mean_mono _ fun u _ => ?_
    rw [← Up.mean_unif_add c]
    refine Up.mean_mono _ fun π _ => Up.mean_le _ fun n _ => h _ _ _ ?_
    have e := mask_shift u K
    refine drew_hand ok ht (rid.trans ps.run.2.2.symm) n (hp ▸ fresh) (quiet _ _ n) (fun i j e => by rw [Pi.add_apply, Pi.add_apply, c0 i j e, add_zero])
      (by rw [e, ← K, skip_cut_self]) (.inr ⟨fun j hj => ?_, e⟩)
    dsimp only
    rw [latePad, latePad, hh, hc π j hj, e, add_sub_cancel_left, one_smul, ← cutL_apply, map_add, map_sub, cutL_apply _ (cut _ _),
      cut_big (by decide) (by decide), ← cutL_apply, ← map_sub, ← map_add]
    exact (congrArg _ (by abel)).trans (map_zero _)
end MoulinHelped.Adaptive.Up
