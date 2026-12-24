import MoulinMajority.Witness.PackedCoordinator.RunEarly
import MoulinMajority.Witness.PackedCoordinator.ShowAlike
import MoulinMajority.Witness.PackedCoordinator.ShowWfive
import MoulinMajority.Witness.PackedCoordinator.ShowWfour
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G} {Δ : Vals}
  {Vw : ℕ → View G}

theorem runK_handed_fold (n : ℕ) (j : Party G) :
    (runK t T δ Vw n j).own.1.received = (List.range n).foldl (fun x m => t.receives m x ((Vw m).priv j).received) 0 := by
  induction n with
  | zero => simp only [runK, List.range_zero, List.foldl_nil]; split <;> rfl
  | succ n ih =>
    rw [runK_own_succ]
    have hd := runK_dg t T δ Vw n j
    have hl : (runK t T δ Vw n j).transcript.past.length = n := by rw [hd]; simp [DK, LK_length]
    simp only [Witness.heard, hl, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    rw [hd]; rfl

theorem runK_log (hb : t.Batch) (ht : Ok t) (hh : Wit.HubOk rH) (hiC : i ∈ G.corrupt) (hg : Goes t (γW t rH T δ i Δ) 16)
    {j : Party G} (hj : j ∉ G.corrupt) : ∀ n ≤ 16, (runK t T δ (hvW t rH T δ i Δ) n j).log.reverse.map (·.2) =
      (List.range (n + 1)).map fun e => sW t rH T δ i Δ (e + 1) j
  | 0, _ => by
    obtain ⟨k, hk, hr⟩ := runK_zero t T δ (hvW t rH T δ i Δ) j
    rw [hr]
    have : sW t rH T δ i Δ 1 j = {} := by
      simp only [sW, saidM, show (1 : ℕ) ≠ 11 by decide, false_and, if_false, said, sentAt_one (show 1 ≤ 1 by omega)]
    simp [fresh, this]
  | n + 1, hn => by
    have h0 : γW t rH T δ i Δ 0 = γW t rH T δ i Δ 1 := by
      show γM t rH T (dithOf t δ) i Δ 0 = γM t rH T (dithOf t δ) i Δ 1
      rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
    obtain ⟨k, hk⟩ := after_runG ht (hvW_alike (t := t) (rH := rH) (T := T) (δ := δ) (i := i) (Δ := Δ)).r h0
      (show n + 1 < 18 by omega) (hg.mono hn) j
    have hrun : runK t T δ (hvW t rH T δ i Δ) (n + 1) j = { Witness.heard (runK t T δ (hvW t rH T δ i Δ) n j)
        (hvW t rH T δ i Δ n).broadcast ((hvW t rH T δ i Δ n).priv j) (dithAfter δ (runK t T δ (hvW t rH T δ i Δ) n j)) with
        wait := some k, log := (sentAt t (γW t rH T δ i Δ) j (n + 1 + 1), (sentAt t (γW t rH T δ i Δ) j (n + 1 + 1)).body
          (ownT T (Witness.heard (runK t T δ (hvW t rH T δ i Δ) n j) (hvW t rH T δ i Δ n).broadcast ((hvW t rH T δ i Δ n).priv j)
          (dithAfter δ (runK t T δ (hvW t rH T δ i Δ) n j))))) :: (runK t T δ (hvW t rH T δ i Δ) n j).log } := by
      simp only [runK, hk]; rfl
    have hbody := body_hvW hb ht hh hiC hg (n := n + 1) hn hj hk
    rw [hrun] at hbody ⊢
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, runK_log hb ht hh hiC hg hj n (by omega),
      List.range_succ]
    simp only [Witness.heard] at hbody ⊢
    rw [← hbody]
    rfl
theorem StageW.take {n m : ℕ} {h : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ n h v) (hm : m ≤ n) (hm1 : 1 ≤ m) :
    StageW t rH T δ i Δ m { h with rounds := h.rounds.take m } ((h.rounds.take m).getLast?.elim {} (·.2)) := by
  obtain ⟨y, hy, hyr, hyp⟩ := hs.get (m - 1) (by omega)
  have hl : (h.rounds.take m).getLast? = some (sW t rH T δ i Δ (m - 1 + 1), y) := by
    rw [List.getLast?_eq_getElem?, List.length_take, hs.len, min_eq_left hm, List.getElem?_take_of_lt (by omega), hy]
  refine ⟨by simp [hs.len, hm], fun m' hm' => ?_, ?_, rfl⟩
  · obtain ⟨y', hy', h2, h3⟩ := hs.get m' (by omega)
    exact ⟨y', by simp only [List.getElem?_take_of_lt hm', hy'], h2, h3⟩
  · rw [hl]
    exact ⟨hyr, hyp⟩

theorem formed_self (ht : Ok t) (hold : t.parties = univ) {n : ℕ} (hn : n + 1 ≤ 17) (hg : Goes t (γW t rH T δ i Δ) n)
    (a : CorruptReply G) : (formReply t false a (sW t rH T δ i Δ (n + 1)) (γW t rH T δ i Δ (n + 1))).broadcast = γW t rH T δ i Δ (n + 1) := by
  have hfin : γW t rH T δ i Δ (n + 1) =
      replyM t rH i Δ (buildM t rH T (dithOf t δ) i Δ n).1 (buildM t rH T (dithOf t δ) i Δ n).2 (n + 1) := by
    show γM t rH T (dithOf t δ) i Δ (n + 1) = _
    rw [γM_fin (by omega) hn, Nat.add_sub_cancel]
  have hs : sW t rH T δ i Δ (n + 1) =
      saidM t (buildM t rH T (dithOf t δ) i Δ n).1 (buildM t rH T (dithOf t δ) i Δ n).2 i 11 Δ (n + 1) :=
    funext fun j => by
      have := saidM_stage (r := rH) (T := T) (δ := dithOf t δ) (i := i) (Δ := Δ) ht causal (show 1 ≤ n + 1 by omega)
        hn (by simpa using hg) j
      simpa using this
  rw [hfin]
  simp only [formReply, replyM, hs, hold, if_neg ht.packed, mem_univ, true_and, Bool.false_eq_true, not_false_eq_true, if_true]

theorem formedW (ht : Ok t) (hold : t.parties = univ) (hg : Goes t (γW t rH T δ i Δ) 16) (key₀ : KeyInfo) {h : RoundLog G}
    {v : View G} (hs : StageW t rH T δ i Δ 17 h v) {n : ℕ} {y : (Party G → Message G) × View G} (hy : h.rounds[n]? = some y) :
    Formed t { h with rounds := h.rounds.take n } y := by
  have hn : n < 17 := by rw [← hs.len]; exact (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨y', hy', hyr, hyp⟩ := hs.get n hn
  rw [hy] at hy'; cases hy'
  have hlen : ({ h with rounds := h.rounds.take n } : RoundLog G).rounds.length = n := by simp [hs.len]; omega
  have hgv : ({ h with rounds := h.rounds.take n } : RoundLog G).gives t (n + 1) (sW t rH T δ i Δ (n + 1)) =
      (pastW t rH T δ i Δ n).gives t (n + 1) (sW t rH T δ i Δ (n + 1)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [gives_congr (t := t) (h := { h with rounds := h.rounds.take 0 }) (h' := pastW t rH T δ i Δ 0)
        (by simp [pastW]) (by simp [pastW])]
    · exact ((hs.take (m := n) (by omega) hn0).alike hn0 _).2
  refine ⟨Run.quietAct key₀, ?_, ?_, fun _ h10 => ?_⟩
  · dsimp only
    rw [hyr, formed_self ht hold (by omega) (hg.mono (by omega))]
  · funext j
    dsimp only
    rw [if_neg ht.packed, hyp, hlen, hgv]
    simp only [hvW, formReply, Run.quietAct, More.saying]
    congr 1
    all_goals simp
  · rw [hlen] at h10
    subst h10
    dsimp only
    rw [hyr, clearW ht (hg.mono (by omega)) (hs.take (m := 10) (by omega) (by omega))]
theorem fold_hvW {l : List ((Party G → Message G) × View G)} (hl : ∀ m < l.length, ∀ y, l[m]? = some y → y.2.priv = (hvW t rH T δ i Δ m).priv)
    (j : Party G) : ∀ n ≤ l.length, (l.take n).zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0 =
      (List.range n).foldl (fun x m => t.receives m x (((hvW t rH T δ i Δ) m).priv j).received) 0
  | 0, _ => by simp
  | n + 1, hn => by
    rw [List.take_add_one, List.zipIdx_append, List.foldl_append, fold_hvW hl j n (by omega), List.range_succ, List.foldl_append]
    have hget : l[n]? = some l[n] := List.getElem?_eq_getElem (by omega)
    rw [hget]
    simp only [Option.toList_some, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, List.length_take, min_eq_left (by omega : n ≤ l.length)]
    rw [hl n (by omega) _ hget, Nat.zero_add]
end MoulinMajority.Packed.CoordinatorWitness.Show
