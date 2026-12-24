import MoulinMajority.Witness.PackedCoordinator.CoinHolds
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Coin
open Classical Finset MoulinMajority Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.CoordinatorWitness.Show
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {δ : Party G → ℕ → Pair} {i : Party G} {Δ : Vals}

theorem entry_out (γ : ℕ → Broadcast G) {j : Party G} (hj : j ∉ t.parties) (m : ℕ) (o : PartyState G) :
    ((sentAt t γ j m).body o).entry j = 0 := by
  have hD : j ∉ t.dealers.toFinset := fun h => hj (by
    rw [List.mem_toFinset] at h
    cases t with
    | reshare S key ρ => exact (mem_sort _).1 h
    | keygen ρ => exact (mem_sort _).1 (List.mem_of_mem_take h)
    | batch S key K => exact (mem_sort _).1 (List.mem_of_mem_take h))
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases m
  · rw [sentAt_one l]; rfl
  · rfl
  · rfl
  · rw [sentAt_show l l']; dsimp only; split_ifs <;> rfl
  · rfl
  · rw [sentAt_twelve]; simp [listSent, hD]
  · rfl
  · rw [sentAt_fourteen]; simp [listSent, hD]
  · rfl
  · rw [sentAt_sixteen]; simp [listSent, hD]
  · rw [sentAt_seventeen]; simp [listSent, hj]
  · rw [sentAt_lock l]; rfl

theorem buildM_audited (U : Table G) : ∀ (n m : ℕ), ((buildM t r U δ i Δ n).1 m).audited = (r m).audited
  | 0, _ => rfl
  | n + 1, m => by
    simp only [buildM, Function.update]
    split
    · rename_i h; subst h; rfl
    · exact buildM_audited U n m

theorem buildM_fst_le (U : Table G) {m n : ℕ} (hm : m ≤ n) :
    ∀ n', n ≤ n' → (buildM t r U δ i Δ n').1 m = (buildM t r U δ i Δ n).1 m := by
  intro n' hn
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ n' hn ih =>
    rw [← ih]
    simp only [buildM, Function.update]
    rw [dif_neg (by omega)]

theorem buildM_keys (U : Table G) (n : ℕ) (j : Party G) : ((buildM t r U δ i Δ n).2 j).streams = (Wit.own₀ U δ j).streams := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [buildM, Wit.fillOf] using ih
theorem buildM_dith (U : Table G) (n : ℕ) (j : Party G) : ((buildM t r U δ i Δ n).2 j).dither = δ j := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [buildM, Wit.fillOf] using ih

theorem buildM_eq (U : Table G) (n : ℕ) {j : Party G} (hj : j ∉ G.corrupt) :
    (buildM t r U δ i Δ n).2 j = (crewH t (fun i' => ((buildM t r U δ i Δ n).2 i').received) δ).holds U j := by
  refine own_eq ?_ rfl (buildM_dith U n j)
  rw [buildM_keys]
  funext i'
  by_cases hi : i' ∈ G.corrupt <;> simp [Wit.own₀, Wit.honestT, SessionView.holds, crewH, hi, hj]

theorem buildM_corrupt (U U' : Table G) (n : ℕ) {j : Party G} (hj : j ∈ G.corrupt)
    (hh : ((buildM t r U' δ i Δ n).2 j).received = ((buildM t r U δ i Δ n).2 j).received) :
    (buildM t r U' δ i Δ n).2 j = (buildM t r U δ i Δ n).2 j := by
  refine own_eq ?_ hh (by rw [buildM_dith, buildM_dith])
  rw [buildM_keys, buildM_keys]
  funext i'
  simp [Wit.own₀, Wit.honestT, hj]

theorem saidM_entry (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (m : ℕ) (j : Party G) :
    (saidM t γ o i 11 Δ m j).entry = (said t γ o m j).entry := by
  simp only [saidM]; split_ifs <;> rfl

section Shift
variable {shift : Vals →ₗ[Twin] Table G} (hs : Halt.KeptShift t shift) (fly : Halt.BlindFly) (ht : Ok t)
  {T : Table G} {v : ℕ} {E : Vals} (he : Halt.Hidden t v E)
include hs fly ht he

theorem saidM_shift {n : ℕ} (hh : ∀ j, ((buildM t r (T + shift E) δ i Δ n).2 j).received = ((buildM t r T δ i Δ n).2 j).received)
    (γ : ℕ → Broadcast G) {N : ℕ} (hN : N + 1 ≤ 11 + Stop.place v) (hg : Goes t γ N) :
    ∀ m ≤ N + 1, ∀ j ∈ t.parties, said t γ (buildM t r (T + shift E) δ i Δ n).2 m j = said t γ (buildM t r T δ i Δ n).2 m j := by
  intro m hm j hj
  simp only [said]
  by_cases hc : j ∈ G.corrupt
  · rw [buildM_corrupt T (T + shift E) n hc (hh j)]
  · have hS : (fun i' => ((buildM t r (T + shift E) δ i Δ n).2 i').received) =
        fun i' => ((buildM t r T δ i Δ n).2 i').received := funext hh
    rw [buildM_eq (T + shift E) n hc, buildM_eq T n hc, hS]
    exact fly G t ht γ j v E _ _ m he (hs.2 (crewH t (fun i' => ((buildM t r T δ i Δ n).2 i').received) δ) (crewH_keyed _) T v E
      he j (mem_sdiff.2 ⟨hj, hc⟩)) (hg.mono (by omega)) (fun _ => by omega)

theorem readsM_shift {n : ℕ} (hh : ∀ j, ((buildM t r (T + shift E) δ i Δ n).2 j).received = ((buildM t r T δ i Δ n).2 j).received)
    (γ : ℕ → Broadcast G) {N : ℕ} (hN : N + 1 ≤ 11 + Stop.place v) (hg : Goes t γ N) {m : ℕ} (hm : m ≤ N + 1) (hm2 : 2 ≤ m)
    (mv : Bool) :
    let o' := (buildM t r (T + shift E) δ i Δ n).2; let o := (buildM t r T δ i Δ n).2
    let b' := if mv then saidM t γ o' i 11 Δ else said t γ o'; let b := if mv then saidM t γ o i 11 Δ else said t γ o
    let p' : RoundLog G := { rounds := [1, 2, 3].map fun e => (b' e, { broadcast := γ e }) }
    let p : RoundLog G := { rounds := [1, 2, 3].map fun e => (b e, { broadcast := γ e }) }
    (3 ≤ m → p'.read t m (b' m) = p.read t m (b m)) ∧ p'.gives t m (b' m) = p.gives t m (b m) := by
  intro o' o b' b p' p
  have hs' := saidM_shift hs fly ht he hh γ hN hg
  have hb : ∀ e ≤ N + 1, ∀ j ∈ t.parties, b' e j = b e j := fun e he' j hj => by
    have h : said t γ o' e j = said t γ o e j := hs' e he' j hj
    simp only [b', b]; split_ifs
    · simp only [saidM]; rw [h]
    · exact h
  refine readsAlike G t p' p m (b' m) (b m) hm2 (fun h3 j hj => ?_) (fun _ => by
    simp only [p', p, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim]) (fun j hj => ?_)
  · simp only [p', p, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim]
    rw [hb 2 (by omega) j hj]
  · rw [hb m hm j hj]; exact ⟨rfl, rfl⟩

theorem replyM_shift {n : ℕ} (hh : ∀ j, ((buildM t r (T + shift E) δ i Δ n).2 j).received = ((buildM t r T δ i Δ n).2 j).received)
    (γ : ℕ → Broadcast G) {N : ℕ} (hN : N + 1 ≤ 11 + Stop.place v) (hg : Goes t γ N) {m : ℕ} (hm : m ≤ N + 1) :
    replyM t r i Δ γ (buildM t r (T + shift E) δ i Δ n).2 m = replyM t r i Δ γ (buildM t r T δ i Δ n).2 m := by
  have hs' := saidM_shift hs fly ht he hh γ hN hg
  have hsum : ∑ j ∈ t.parties, (saidM t γ (buildM t r (T + shift E) δ i Δ n).2 i 11 Δ m j).sum =
      ∑ j ∈ t.parties, (saidM t γ (buildM t r T δ i Δ n).2 i 11 Δ m j).sum :=
    sum_congr rfl fun j hj => by simp only [saidM, hs' m hm j hj]
  have hlist : (fun j => (saidM t γ (buildM t r (T + shift E) δ i Δ n).2 i 11 Δ m j).entry j) =
      fun j => (saidM t γ (buildM t r T δ i Δ n).2 i 11 Δ m j).entry j := funext fun j => by
    rw [saidM_entry, saidM_entry]
    by_cases hj : j ∈ t.parties
    · rw [hs' m hm j hj]
    · simp only [said, entry_out γ hj]
  simp only [replyM, hsum, hlist]
  split_ifs with h11
  · subst h11
    have := (readsM_shift hs fly ht he hh γ hN hg hm (by norm_num) true).1 (by norm_num)
    simp only [if_true] at this
    simp only [pastM, RoundLog.clear, this]
  · rfl

theorem buildM_shift (hg : Goes t (γM t r T δ i Δ) (10 + Stop.place v)) :
    ∀ n ≤ 11 + Stop.place v, (buildM t r (T + shift E) δ i Δ n).1 = (buildM t r T δ i Δ n).1 ∧
      ∀ j, ((buildM t r (T + shift E) δ i Δ n).2 j).received = ((buildM t r T δ i Δ n).2 j).received
  | 0, _ => ⟨rfl, fun _ => rfl⟩
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := buildM_shift hg n (by omega)
    have hp : Stop.place v ≤ 4 := by unfold Stop.place; split_ifs <;> omega
    have hγn : ∀ e ≤ n, (buildM t r T δ i Δ n).1 e = γM t r T δ i Δ e := fun e he' =>
      (buildM_fst_le T he' 17 (by omega)).symm
    have hgn : Goes t (buildM t r T δ i Δ n).1 n := (goes_congr hγn).2 (hg.mono (by omega))
    have hrep := replyM_shift hs fly ht he h2 (buildM t r T δ i Δ n).1 hn hgn le_rfl
    have hγ : (buildM t r (T + shift E) δ i Δ (n + 1)).1 = (buildM t r T δ i Δ (n + 1)).1 := by
      simp only [buildM, h1, hrep]
    refine ⟨hγ, fun j => ?_⟩
    show (Wit.fillOf t (buildM t r (T + shift E) δ i Δ (n + 1)).1 (buildM t r (T + shift E) δ i Δ n).2 (n + 1) j).received =
      (Wit.fillOf t (buildM t r T δ i Δ (n + 1)).1 (buildM t r T δ i Δ n).2 (n + 1) j).received
    simp only [Wit.fillOf, hγ, h2 j, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Task.hands_zero, Task.hands_zero]
    · by_cases h11 : n + 1 ≤ 11
      · have hγ1 : ∀ e ≤ n, (buildM t r T δ i Δ (n + 1)).1 e = γM t r T δ i Δ e := fun e he' =>
          (buildM_fst_le T (show e ≤ n + 1 by omega) 17 (by omega)).symm
        have hg1 : Goes t (buildM t r T δ i Δ (n + 1)).1 n := (goes_congr hγ1).2 (hg.mono (by omega))
        have hdue : ∀ b, due t (buildM t r T δ i Δ (n + 1)).1 (buildM t r (T + shift E) δ i Δ n).2 (n + 1) b j =
            due t (buildM t r T δ i Δ (n + 1)).1 (buildM t r T δ i Δ n).2 (n + 1) b j := fun b => by
          have := (readsM_shift hs fly ht he h2 (buildM t r T δ i Δ (n + 1)).1 hn hg1 le_rfl (by omega) false).2
          simp only [Bool.false_eq_true, if_false] at this
          simp only [due, past]
          exact congrFun (congrFun this b) j
        simp only [hdue]
      · funext b i' x
        have hx : x < place t b (n + 1) ∨ place t b 11 ≤ x := by
          rw [place_high (by omega : 11 ≤ n + 1)]; exact lt_or_ge x _
        rw [hands_keep ht.packed hx, hands_keep ht.packed hx]
end Shift

theorem repliesShift : RepliesShift := by
  intro G t shift ht hs fly r T δ i Δ v E hr he hg e he'
  have hp : Stop.place v ≤ 4 := by unfold Stop.place; split_ifs <;> omega
  have h := (buildM_shift hs fly ht he hg (11 + Stop.place v) le_rfl).1
  simp only [γM]
  rw [buildM_fst_le (T + shift E) he' 17 (by omega), buildM_fst_le T he' 17 (by omega), h]
end MoulinMajority.Packed.CoordinatorWitness.Coin
