import MoulinMajority.Witness.PackedCoordinator.PairRound
import MoulinMajority.Witness.PackedCoordinator.PairSim
import MoulinMajority.Witness.PackedCoordinator.PairStart
import MoulinMajority.Witness.PackedCoordinator.PairTurn
import MoulinMajority.Witness.PackedCoordinator.RunFly
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit MoulinMajority.Witness MoulinMajority.Witness.More Shared.Games Moulin.Proof _root_.Common
open MoulinMajority.Packed.CoordinatorWitness.Run (FieldP viewP early_flyP)
variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem halfK_zero {T : Table nine} {δ : Row → ℕ → Pair} {Vw Vw' : ℕ → View nine} {c : Party nine → ℕ} {w : World nine}
    (hw : HalfK (tn key) T δ Vw c 0 ∅ w) (hun : w.tables.lookup (ridK (tn key) Vw') = none) :
    HalfK (tn key) T δ Vw' c 0 ∅ w :=
  ⟨fun j hj => hw.runs j hj, hw.named, fun h => by simp at h, fun _ => hun,
    fun i hi m hm s k hs hie => by
      simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      exact hw.tags i hi 0 (by simp) s k hs hie⟩

theorem actAt_low_said {n : ℕ} (hn : n ≠ 4) (prev now : Party nine → Response nine) (j : Party nine) :
    (actAt key n prev now).said j = .sent {} := by simp [actAt, hn, saying]

theorem actAt_low_bad {n : ℕ} (hn : n ≠ 4) (prev now : Party nine → Response nine) (j : Party nine) :
    {i ∈ nine.corrupt | j ∈ (actAt key n prev now).spoil i} = ∅ := by simp [actAt, hn, saying]

theorem early_pair (T : Table nine) (δ : Row → ℕ → Pair)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hok : (tn key).Ok)
    (w₀ : World nine) (s : State nine) (hs : ∀ j ∈ hon (tn key), (later nine g).takes (tn key) j (s, false) = true)
    (hnb : w₀.runs.length + nine.n ≤ nine.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tn key).cap.1) < (tn key).cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ nine.corrupt, b.own.1.named i = none) (htab : ∀ p ∈ w₀.tables, p.1.1 ≠ tn key)
    (m : CoordRuns nine) :
    ∃ y m' z', More.Goes g (pairLiars xs key) (coordBeforeCommit (tn key) key ((tn key).plan.party (tn key) s0) {} {} 0) m
      (((1 + 1 : ℕ), fun _ => .quiet), (w₀, s)) (.inl y) m' z' ∧ {s0, seat8} ∈ y.disputes ∧ y.misfit = none ∧ z'.2.2 = s := by
  have ht : Ok (tn key) := ⟨nine_ok, hok, by show (2 : ℕ) ≠ 0; decide⟩
  have hold : (tn key).parties = univ := S9_all
  have hhon : ∀ j, j ∈ hon (tn key) ↔ j ∉ nine.corrupt := fun j => by simp [hon, hold]
  have hne : (hon (tn key)).Nonempty := ⟨s0, (hhon s0).2 (by rw [nine_C]; decide)⟩
  have hun : ∀ Vw : ℕ → View nine, w₀.tables.lookup (ridK (tn key) Vw) = none :=
    fun Vw => lookup_none_of fun p hp he => htab p hp (by rw [he]; rfl)
  obtain ⟨w1, at1, m1, W1, sd1, hsd1, hg0, hC0, hH0, hK0, hpa0, hlen0, hkeep0, htb0⟩ := gather_startK (g := g) (xs := xs)
    (key := key) T δ hδ (fun _ => {}) (tn key) hok w₀ s hs hnb hcap hnamed (hun _) 1 (fun _ => .quiet) {} (decide (0 = 0)) m
  have hw1 : ∀ j, w1 j = .sent {} := fun j => by
    by_cases hj : j ∈ hon (tn key)
    · exact (hH0 j hj).1
    · rw [hC0 j ((not_congr (hhon j)).1 hj |> not_not.1), actAt_low_said (by decide)]
  have hinj0 : Set.InjOn (More.slot (tn key) w₀.runs.length) (hon (tn key)) := fun i hi j hj e => by
    have h1 := hK0.runs i hi; have h2 := hK0.runs j hj
    simp only [notMem_empty, if_false] at h1 h2
    rw [e, h2, Option.some_inj] at h1
    have := congrArg Run.party h1; simpa [runK_seat] using this.symm
  let c1 : Party nine → ℕ := fun j => (at1 j).1
  have hc1 : ∀ j ∈ hon (tn key), More.slot (tn key) w₀.runs.length j = c1 j := fun j hj => (hH0 j hj).2.symm
  have hci1 : Set.InjOn c1 (hon (tn key)) := injOn_seats (tn key) hc1 hinj0
  let b0 : Party nine → Message nine := fun j => (w1 j).body
  let r0 : Broadcast nine := { nonces := fun j => if j ∈ (tn key).parties \ nine.corrupt then .inl (c1 j) else .inr 0 }
  let a0 := actAt key (1 + 1) (fun _ => .quiet) sd1
  let V0 := viewP (tn key) {} 0 a0 b0 r0
  have hvA : HonestViews (fun _ : ℕ => V0) :=
    ⟨fun _ j => by simp [V0, viewP, formReply, a0, actAt_low_bad], fun _ j i hi => by simp [V0, viewP, formReply, hi]⟩
  have hK1 : HalfK (tn key) T δ (fun _ => V0) c1 0 ∅ W1 :=
    halfK_seats (tn key) hc1 (halfK_zero hK0 (by rw [htb0]; exact hun _))
  obtain ⟨w2, at2, m2, W2, sd2, hsd2, hg1, hC1, hH1, hK2, hpa1, hlen1, hkeep1⟩ := gather_replyK (g := g) (xs := xs)
    (key := key) T δ hδ (fun _ => V0) hvA (tn key) ht c1 hci1 (N := 2) (e := 0) (by norm_num) (by norm_num)
    (calm_low (tn key) T δ ht _) W1 s hK1 hne (fun _ j hj => ⟨by simp [V0, viewP, formReply, r0, hold, (hhon j).1 hj], fun j' i hi => by
      simp only [V0, viewP, formReply, r0] at hi
      split_ifs at hi with hj'
      · cases hi
        rw [hlen0, ← hc1 j' (by simpa [hon] using hj')]
        have : #(More.below (tn key) j') < #(hon (tn key)) :=
          card_lt_card ⟨filter_subset _ _, fun h => More.not_below (tn key) j' (h (by simpa [hon] using hj'))⟩
        simp only [More.slot]; omega⟩) 2 sd1 (decide (1 = 0)) m1
  obtain ⟨d, hd, hdd⟩ := (PMF.mem_support_map_iff _ _ _).1 (hδ (tn key).roundingRow)
  let hP1 : RoundLog nine := { ({} : RoundLog nine) with rounds := ({} : RoundLog nine).rounds ++ [(b0, V0)] }
  let a1 := actAt key (2 + 1) sd1 sd2
  let hP1' : RoundLog nine := { hP1 with streams := a1.streams, dither := fun _ => nth d }
  let b1 : Party nine → Message nine := fun j => (w2 j).body
  let V1 := viewP (tn key) hP1' 1 a1 b1 {}
  let VwB : ℕ → View nine := fun n => if n = 0 then V0 else V1
  have hvB : HonestViews VwB :=
    ⟨fun n j => by by_cases h : n = 0 <;> simp [VwB, h, V0, V1, viewP, formReply, a0, a1, actAt_low_bad],
      fun n j i hi => by by_cases h : n = 0 <;> simp [VwB, h, V0, V1, viewP, formReply, hi]⟩
  have hK2' : HalfK (tn key) T δ VwB c1 1 ∅ W2 :=
    halfK_congr (tn key) T δ (fun m hm => by obtain rfl : m = 0 := by omega
                                             simp [VwB]) hK2
  obtain ⟨w3, at3, m3, W3, sd3, hsd3, hg2, hC2, hH2, hK3, hpa2, hlen2, hkeep2⟩ := gather_replyK (g := g) (xs := xs)
    (key := key) T δ hδ VwB hvB (tn key) ht c1 hci1 (N := 2) (e := 1) (by norm_num) le_rfl
    (calm_low (tn key) T δ ht _) W2 s hK2' hne (fun h => absurd h (by norm_num)) 3 sd2 (decide (2 = 0)) m2
  let hP2 : RoundLog nine := { hP1' with rounds := hP1'.rounds ++ [(b1, V1)] }
  let b2 : Party nine → Message nine := fun j => (w3 j).body
  let a2 := actAt key (3 + 1) sd2 sd3
  let u : Finset (Fin 64) := {0, 1, 2, 3}
  let rows : Fin 40 → Fin 90112 → Bool := fun _ _ => false
  let r2 : Broadcast nine := { audited := u.image (·.val), rows := fun i n => rows (.ofNat 40 i) (.ofNat 90112 n) }
  let V2 := viewP (tn key) hP2 2 a2 b2 r2
  have hb1 : (fun i => (sd2 i).body) = b1 := funext fun j => by
    rw [hsd2]
    by_cases hj : j ∈ hon (tn key)
    · simp [b1, hj]
    · have hjC : j ∈ nine.corrupt := not_not.1 ((not_congr (hhon j)).1 hj)
      simp only [b1, if_neg hj, hC1 j hjC, actAt_low_said (show 2 + 1 ≠ 4 by decide)]; rfl
  have hsq : hP2.SquaresOk (tn key) b2 := squared_of key hP2 b1 V1 (by simp [hP2, hP1', hP1]) (by simp [hP2, hP1', hP1]) sd3
    b2 (fun i hi => by rw [hsd3]; simp [b2, (hhon i).2 hi])
    (fun i hi => by
      have e : (b2 i).covered = shows key sd3 (fun i => (sd2 i).body) i := by
        show ((w3 i).body).covered = _
        rw [hC2 i hi]; rfl
      rw [e, hb1])
  have hsp : a2.spoil = fun i => if i = seat8 then univ else ∅ := rfl
  have hbad : ∀ j ∈ hon (tn key), (V2.priv j).spoiled = {seat8} := fun j hj => by
    ext i
    simp only [V2, viewP, formReply, hsp, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hiC, hj'⟩
      by_contra h
      rw [if_neg h] at hj'
      exact notMem_empty _ hj'
    · rintro rfl; exact ⟨seat8_C, by rw [if_pos rfl]; exact mem_univ _⟩
  have hlist : ∀ i ∈ hon (tn key), V2.broadcast.list i = 0 := fun i hi => by
    obtain ⟨o, ho⟩ := hH2 i hi
    simp only [V2, viewP, formReply, hold, mem_univ, true_and, Bool.false_eq_true, not_false_eq_true, if_true, b2, ho, Response.body]
    exact sentAt_three_entry _ _ _ _
  obtain ⟨w4, at4, m4, W4, sd4, hsd4, hg3, hC3, hB3, htg3⟩ := gather_blameK (g := g) (xs := xs) (key := key) T δ VwB ht
    c1 hci1 W3 s hK3 V2 hbad hlist 4 sd3 false m3
  have hkt : (tn key).slots ≠ 0 := ht.packed
  have e1 : (tn key).audits = 4 := by simp [Task.audits, Task.slots, Task.attempts]
  have e2 : (tn key).candidates = 8 := by simp [Task.candidates, e1, Task.attempts, tn]
  have hr2 : V2.broadcast.audited = u.image (·.val) := rfl
  have hA : #V2.broadcast.audited = (tn key).audits ∧ V2.broadcast.audited ⊆ range (tn key).candidates := by
    rw [e1, e2, hr2]
    exact ⟨by decide, by decide⟩
  obtain ⟨k₀, s₁, k₁, s₂, k₂, s₃, k₃, hk₀, hk₁, hk₂, hk₃⟩ := sim_chain (tn key) ht V0 V1 V2 hA s0
  have hs0 : s0 ∈ hon (tn key) := (hhon s0).2 (by rw [nine_C]; decide)
  have hmem : {s0, seat8} ∈ (sortMessages (tn key) w4 fun _ => True).disputes := by
    simp only [sortMessages]
    rw [List.mem_filterMap]
    refine ⟨s0, by simp [Task.sortedParties, hold], ?_⟩
    rw [hB3 s0 hs0]
    simp only [hold]
    rw [if_pos (by rw [mem_erase]; exact ⟨by decide, mem_univ _⟩)]
  obtain ⟨y, hgy, hpy, hmy⟩ := early_some (tn key) (h := { hP2 with rounds := hP2.rounds ++ [(b2, V2)] }) (v := V2)
    (c := c1) (s := s₃) (k := k₃) (n := 3) (by simp [hP2, hP1', hP1]) (by norm_num) key hg3 (List.ne_nil_of_mem hmem)
  have hw3 : ∀ j ∈ (tn key).parties, ∃ b, w3 j = .sent b := fun j _ => by
    by_cases hj : j ∈ hon (tn key)
    · obtain ⟨o, ho⟩ := hH2 j hj; exact ⟨_, ho⟩
    · exact ⟨_, hC2 j (not_not.1 ((not_congr (hhon j)).1 hj))⟩
  have hw2 : ∀ j ∈ (tn key).parties, ∃ b, w2 j = .sent b := fun j _ => by
    by_cases hj : j ∈ hon (tn key)
    · obtain ⟨o, ho⟩ := hH1 j hj; exact ⟨_, ho⟩
    · exact ⟨_, (hC1 j (not_not.1 ((not_congr (hhon j)).1 hj))).trans (actAt_low_said (by decide) _ _ _)⟩
  have hE2 := early_flyP (tn key) key hkt (s := s₂) (k := k₂) (h := hP2) (h₁ := hP2) (v := V1) (c := c1) (n := 2)
    (by simp [hP2, hP1', hP1]) (hg := by
      have e : (fun j => if (2 : ℕ) = 0 then move (.start j (tn key)) else move (.reply (c1 j) V1.broadcast (V1.priv j))) =
          fun j => move (.reply (c1 j) (VwB 1).broadcast ((VwB 1).priv j)) := funext fun j => by simp [VwB]
      rw [e]; exact hg2) hw3 (by simp) c1 (by simp) b2 rfl ⟨u, ⟨by rw [e1]; decide, by rw [e2]; decide⟩, rows, rfl⟩
    (fun h => absurd h (by norm_num)) (fun _ => hsq) (by rw [hk₃]; exact hgy)
  have hE1 := early_flyP (tn key) key hkt (s := s₁) (k := k₁) (h := hP1) (h₁ := hP1') (v := V0) (c := c1) (n := 1)
    (by simp [hP1]) (hg := by
      have e : (fun j => if (1 : ℕ) = 0 then move (.start j (tn key)) else move (.reply (c1 j) V0.broadcast (V0.priv j))) =
          fun j => move (.reply (c1 j) V0.broadcast (V0.priv j)) := funext fun j => if_neg (by norm_num)
      rw [e]; exact hg1) hw2 (by rw [if_pos rfl]; exact ⟨fun _ => d, Chain.mem_each fun _ => hd, rfl⟩) c1 (by simp) b1 rfl
    rfl (fun h => absurd h (by norm_num)) (fun h => absurd h (by norm_num)) (by rw [hk₂]; exact hE2)
  have hE0 := early_flyP (tn key) key hkt (s := {}) (k := k₀) (h := {}) (h₁ := {}) (v := {}) (c := 0) (n := 0) rfl
    (hg := by
      have e : (fun j => if (0 : ℕ) = 0 then move (.start j (tn key)) else
          move (.reply ((0 : Party nine → ℕ) j) ({} : View nine).broadcast (({} : View nine).priv j))) =
          fun j => move (.start j (tn key)) := funext fun j => if_pos rfl
      rw [e]; exact hg0) (fun j _ => ⟨_, hw1 j⟩) (by simp) c1 (by simp [c1]) b0 rfl rfl
    (fun h => absurd h (by norm_num)) (fun h => absurd h (by norm_num)) (by rw [hk₁]; exact hE1)
  rw [hk₀]
  exact ⟨y, _, _, hE0, hpy ▸ hmem, hmy, rfl⟩
end MoulinMajority.Packed.CoordinatorWitness.Pair
