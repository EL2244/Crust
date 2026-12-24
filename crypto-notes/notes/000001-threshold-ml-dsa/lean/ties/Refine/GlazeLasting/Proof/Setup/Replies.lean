import Refine.GlazeLasting.Statement.SetupJoins
import Refine.GlazeLasting.Proof.Setup.DeskTake
import Refine.GlazeLasting.Proof.Setup.Party.Lengths
/-! # The lengths of the coordinator's replies -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Rust Classical Finset
open Common (Bytes)
open _root_.Moulin (P)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire

theorem partner_ne (i k : ℕ) : partner i k ≠ i := by unfold partner; split <;> omega
theorem partner_inj {i j k : ℕ} (h : partner i j = partner i k) : j = k := by unfold partner at h; split_ifs at h <;> omega
theorem partner_onto {N i h : ℕ} (hi : i < N) (hh : h < N) (ne : h ≠ i) : ∃ k < N - 1, partner i k = h := by
  by_cases c : h < i
  · exact ⟨h, by omega, if_pos c⟩
  · exact ⟨h - 1, by omega, by rw [partner, if_neg (by omega)]; omega⟩
theorem sum_partner {N h : ℕ} (hh : h < N) (f : ℕ → ℕ) : ∑ i ∈ range N, (if i ≠ h then f i else 0) = ∑ k ∈ range (N - 1), f (partner h k) := by
  rw [← sum_filter]
  refine (sum_bij (fun k _ => partner h k) (fun k hk => ?_) (fun _ _ _ _ e => partner_inj e) (fun j hj => ?_) fun _ _ => rfl).symm
  · exact mem_filter.2 ⟨mem_range.2 (partner_lt (mem_range.1 hk)), partner_ne h k⟩
  · obtain ⟨k, hk, e⟩ := partner_onto hh (mem_range.1 (mem_filter.1 hj).1) (mem_filter.1 hj).2
    exact ⟨k, mem_range.2 hk, e⟩
theorem each_get {α : Type} [Inhabited α] {i N : ℕ} {s : List α} (f) (hs : s.length = N) (n : ℕ) (hn : n ≤ N - 1) : (each i n s f).length = N ∧
    (∀ k < n, (each i n s f)[partner i k]! = f k s[partner i k]!) ∧ ∀ j, (∀ k < n, partner i k ≠ j) → (each i n s f)[j]! = s[j]! := by
  induction n with
  | zero => exact ⟨hs, nofun, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨l, a, b⟩ := ih (by omega)
    have lt : partner i n < (each i n s f).length := l ▸ partner_lt (by omega)
    have other (j) (c : partner i n ≠ j) : (each i (n + 1) s f)[j]! = (each i n s f)[j]! := by rw [each_succ]; simp [List.getElem!_eq_getElem?_getD, c]
    refine ⟨by simp [each_succ, l], fun k hk => ?_, fun j hj => by rw [other j (hj n (by omega)), b j fun k hk => hj k (by omega)]⟩
    by_cases c : k = n
    · rw [c, each_succ, getElem!_pos (List.set _ _ _) _ (by simpa using lt), List.getElem_set_self, b _ fun k hk e => by have := partner_inj e; omega]
    · rw [other _ fun e => c (partner_inj e).symm, a k (by omega)]
theorem each_at {α : Type} [Inhabited α] {i N : ℕ} {s : List α} (f) (hs : s.length = N) (hi : i < N) (Q : ℕ → α → Prop) (own : Q i s[i]!)
    (h : ∀ k < N - 1, Q (partner i k) (f k s[partner i k]!)) : ∀ j < N, Q j (each i (N - 1) s f)[j]! := by
  obtain ⟨-, a, b⟩ := each_get (i := i) f hs (N - 1) le_rfl
  intro j hj
  by_cases c : j = i
  · rw [b j fun k _ => c ▸ partner_ne i k, c]; exact own
  · obtain ⟨k, hk, rfl⟩ := partner_onto hi hj c
    rw [a k hk]; exact h k hk
theorem need_ok' {p : Prop} {e} {α} {f : Unit → Except glaze_lasting.error.Abort α} {x} (h : need p e >>= f = .ok x) : p ∧ f () = .ok x := by
  by_cases c : p
  · exact ⟨c, by rwa [need_pos c] at h⟩
  · rw [need_neg c] at h; cases h

theorem replies : Replies := by
  refine fun ε ω O En => ⟨fun a round ch => ⟨by simp [Desk.opened], by simp [Desk.opened], by simp [Desk.opened], fun h hh => ?_⟩, fun d i y d' fits F e => ?_,
    fun d g x F eg all e h hh => ?_⟩
  · replace hh : h < a.N := hh
    simp only [Desk.opened]
    rw [getElem!_pos (List.map _ _) h (by simpa using hh), getElem!_pos (List.replicate _ _) h (by simpa using hh), getElem!_pos (List.replicate _ _) h (by simpa using hh)]
    refine ⟨by split <;> simp [*], by split <;> simp [*], by simp, fun i hi => ?_⟩
    rw [List.getElem_replicate, getElem!_pos (List.replicate _ _) i (by simpa using hi)]
    simp
  · unfold Desk.take at e
    cases eg : d.gather with
    | none => simp [eg] at e
    | some g =>
    simp only [eg] at e
    obtain ⟨hi, e⟩ := need_ok' e
    obtain ⟨ly, e⟩ := need_ok' e
    obtain ⟨fit, e⟩ := need_ok' e
    obtain ⟨-, e⟩ := need_ok' e
    obtain ⟨-, e⟩ := need_ok' e
    generalize len (g.fields.flatMap (·.sent g.parties i)) = c at *
    cases et : g.take i (y.take c) with
    | error _ => rw [et] at e; cases e
    | ok g' =>
    rw [et] at e
    cases e
    have came : g'.came = Function.update g.came i (some (y.take c)) ∧ g.came i = none := by
      unfold Gather.take check at et
      split at et
      · next q => cases et; exact ⟨rfl, by simpa using (List.mem_filter.1 q.1).2⟩
      · cases et
    have piece (k) (hk : k < 2 * (d.ask.N - 1)) : (d.piece i c y k).length = d.size i k := by
      have := sum_le_sum_of_subset (f := d.size i) (range_mono (show k + 1 ≤ 2 * (d.ask.N - 1) by omega))
      rw [sum_range_succ] at this
      simp only [Desk.piece, List.length_take, List.length_drop]; omega
    obtain ⟨l1, l2, l3, F⟩ := F
    let f1 (k : ℕ) (v : List Glaze.F) := List.zipWith (· + ·) v (readMod P (d.piece i c y k))
    let f2 (k : ℕ) (v : List ZQ) := addAt v (d.ask.dealtBy i) ((unpackZ (if d.piece i c y k = [] then 0 else (d.ask.dealtBy i).length) (d.piece i c y k)).getD [])
    let f3 (k : ℕ) (v : List Bytes) := v.set i (d.piece i c y (d.ask.N - 1 + k))
    refine ⟨?_, ?_, (each_get (i := i) f3 l3 _ le_rfl).1, fun h hh => ⟨?_, ?_, ?_⟩⟩
    · dsimp only; split; exacts [(each_get (i := i) f1 l1 _ le_rfl).1, l1]
    · dsimp only; split; exacts [l2, (each_get (i := i) f2 l2 _ le_rfl).1]
    · dsimp only
      split
      · next r =>
        refine each_at f1 l1 hi (fun h (v : List Glaze.F) => v.length = d.ask.handed h) (by rw [(F i hi).1, if_pos r]) (fun k hk => ?_) h hh
        have := fit k hk
        rw [if_pos r] at this
        simp only [f1]
        rw [List.length_zipWith, (pack_read count_P this).1, (F _ (partner_lt hk)).1, if_pos r, min_self]
      · next r => rw [(F h hh).1, if_neg r]
    · dsimp only
      by_cases r : d.round = 10
      · rw [if_pos r]; exact (F h hh).2.1
      · rw [if_neg r]
        exact each_at f2 l2 hi (fun _ (v : List ZQ) => v.length = if d.round = 11 then d.ask.sums else 0) (F i hi).2.1
          (fun k hk => by simp only [f2]; rw [addAt_length]; exact (F _ (partner_lt hk)).2.1) h hh
    · refine each_at f3 l3 hi (fun h (v : List Bytes) => v.length = d.ask.N ∧ ∀ j < d.ask.N, v[j]!.length =
        if j ≠ h ∧ ∃ g ∈ some g', g.came j ≠ none then linked d.round j h else 0) ⟨(F i hi).2.2.1, fun j hj => ?_⟩ (fun k hk => ⟨?_, fun j hj => ?_⟩) h hh
      · rw [(F i hi).2.2.2 j hj, eg]
        refine if_congr (and_congr_right fun ne => ?_) rfl rfl
        simp [came.1, Function.update_of_ne ne]
      · simp only [f3]; rw [List.length_set]; exact (F _ (partner_lt hk)).2.2.1
      · obtain ⟨-, -, q1, q2⟩ := F _ (partner_lt hk)
        simp only [f3]
        by_cases e : j = i
        · rw [e, getElem!_pos (List.set _ _ _) i (by rw [List.length_set, q1]; exact hi), List.getElem_set_self, piece _ (by omega), Desk.size, if_neg (by omega), Nat.add_sub_cancel_left,
            if_pos ⟨(partner_ne i k).symm, g', rfl, by simp [came.1]⟩]
        · rw [show (List.set _ i _)[j]! = (d.links[partner i k]!)[j]! by simp [List.getElem!_eq_getElem?_getD, Ne.symm e], q2 j hj, eg]
          refine if_congr (and_congr_right fun _ => ?_) rfl rfl
          simp [came.1, Function.update_of_ne e]
  · unfold Desk.close at e
    simp only [eg] at e
    obtain ⟨-, e⟩ := need_ok' e
    obtain ⟨-, -, -, F⟩ := F
    obtain ⟨f1, f2, f3, f4⟩ := F h hh
    have links : d.links[h]!.flatten.length = ∑ k ∈ range (d.ask.N - 1), linked d.round (partner h k) h := by
      rw [← sum_partner hh fun i => linked d.round i h, List.length_flatten, sum_range, ← f3, ← Fin.sum_univ_fun_getElem]
      refine sum_congr rfl fun i _ => ?_
      have := f4 i (f3 ▸ i.isLt)
      rw [getElem!_pos (d.links[h]!) i.val i.isLt] at this
      rw [this, eg]
      exact if_congr (and_iff_left ⟨g, rfl, all _ (f3 ▸ i.isLt)⟩) rfl rfl
    have : x.1.1 = (List.range d.ask.N).map fun h => g.reply (En.handOut d.ask.N g.products) O h ++ packMod d.small[h]! ++ packZ d.large[h]! ++ d.links[h]!.flatten := by
      cases e; split <;> rfl
    rw [this, getElem!_pos (List.map _ _) h (by simpa using hh), List.getElem_map, List.getElem_range]
    simp only [List.length_append, packMod_length, packZ_length, links, f1, f2, Ask.awaited, Ask.summed]
    split_ifs <;> omega

end Refine.GlazeLasting.Setup
