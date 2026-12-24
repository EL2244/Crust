import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallDefs
/-! # The set of a record -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
theorem corrupt_at {F : List (Party G)} {i : Party G} : i ∈ @Setup.corrupt (at' F) G ↔ i ∈ F := by rw [at', corrupt_of, List.mem_toFinset]
theorem ok_bears {F : Finset (Party G)} (fit : G.Fit) (b : G.Bears F) : @Setup.Ok (Bad.of F) G :=
  ⟨fit.1, fun ρ => ⟨(fit.2 ρ).1, by rw [corrupt_of]; exact b ρ, (fit.2 ρ).2.2⟩⟩
theorem lookup_of_mem {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} (nd : (L.map (·.1)).Nodup) {y} (h : y ∈ L) : L.lookup y.1 = some y.2 := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    obtain ⟨n, nd'⟩ := List.nodup_cons.1 nd
    rcases List.mem_cons.1 h with rfl | h'
    · obtain ⟨a, c⟩ := y; simp
    · obtain ⟨a, c⟩ := a; rw [List.lookup_cons, beq_false_of_ne fun e : y.1 = a => n (List.mem_map.2 ⟨y, h', e⟩)]; exact ih nd' h'
namespace Both
section
variable [Bad]
theorem depth_of {t x H} {f : Formed G} (ad : Admits x.i (mine w.S.recs x.i) t) (s : w.Sent t x H) (sh : Shade (w.A t x H).2 f.1.memory)
    (past : f.1.past = H.map (·.1)) : f.1.depth = H.length + 1 := by
  have := (s.stage ad).2.2.2.2.1
  have b : f.1.memory.batch.isSome := by
    rcases sh.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · rw [e] at this; cases this
    · rw [e]; rfl
  simp [Proc.depth, b, past]
/-- The record of a standing party holds its seal among the set that the books compute. -/
theorem Inv.among (h : w.Inv m) {l v k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (l, v, k) = some f) : ∃ y, w.Held l v k (among f l) y := by
  cases l with
  | view =>
    obtain ⟨t, x, r, H, a, -, -, sn, -, -, ft, -, -, fp, sh, hd, -⟩ := h.records.view v k f hk e
    exact ⟨_, by rw [OnBytes.among, ft, depth_of (a.1 ▸ a.2.2.1) sn sh fp]; exact hd⟩
  | failed =>
    obtain ⟨t, x, u, H, -, -, -, -, -, -, ft, -, -, hd, -⟩ := h.records.fail v k f hk e
    exact ⟨_, by rw [OnBytes.among, ft]; exact hd⟩
/-- A record whose hash is not whole is held. -/
theorem Inv.shut_held (h : w.Inv m) {l v k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (l, v, k) = some f) (n : ¬ w.B.Whole l v (OnBytes.among f l)) :
    (w.s.held.lookup (l, v, k)).isSome := by
  obtain ⟨y, -, u | u⟩ := h.among hk e
  · rw [u]; rfl
  · refine (n fun i mi => ?_).elim
    by_cases c : i = k
    · rw [c, Books.Gave, e]; rfl
    · exact (h.seals.gave ..).1 (u.2 i (by simp only [mem_sdiff, mem_erase] at mi ⊢; exact ⟨⟨c, mi.1⟩, mi.2⟩))
end
theorem Falls.vault (h : w.Falls m j) : w.B.vault = w.s.vault := @Static.vault (at' w.s.vault.fallen) G V D w m (@Inv.static (at' _) G V D w m h.inv)
theorem Falls.mem_shut (h : w.Falls m j) {y} : y ∈ shutIn w.B ↔ w.B.formed.lookup y.1 = some y.2 ∧
    ¬ @Books.Whole G V D w.B (at' w.s.vault.fallen) y.1.1 y.1.2.1 (among y.2 y.1.1) := by
  let _ := at' w.s.vault.fallen
  rw [shutIn, List.mem_filter, decide_eq_true_eq, h.vault]
  exact and_congr_left' ⟨lookup_of_mem h.inv.seals.once, lookup_mem⟩
theorem Falls.mem_ripe (h : w.Falls m j) {y} : y ∈ ripeIn w.B j ↔ y ∈ shutIn w.B ∧ y.1.2.2 ∉ w.s.vault.fallen ++ [j] ∧
    @Books.Whole G V D w.B (at' (w.s.vault.fallen ++ [j])) y.1.1 y.1.2.1 (among y.2 y.1.1) := by
  rw [ripeIn, List.mem_filter, decide_eq_true_eq, h.vault]
theorem Falls.ripe_nodup (h : w.Falls m j) : ((ripeIn w.B j).map (·.1)).Nodup := by
  let _ := at' w.s.vault.fallen
  exact h.inv.seals.once.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
