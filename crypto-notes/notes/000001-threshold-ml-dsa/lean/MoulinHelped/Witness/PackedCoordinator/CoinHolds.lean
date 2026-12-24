import MoulinHelped.Proof.Packed.FindRunDeal
import MoulinHelped.Witness.PackedCoordinator.CoinPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Coin
open Classical Finset MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.CoordinatorWitness.Show
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {δ : Party G → ℕ → Pair}

def crewH (t : Task G) (h : Party G → Bool → Party G → Vals) (δ : Party G → ℕ → Pair) : SessionView G :=
  ⟨t, t.plan, fun j => (⟨fun _ => none, h j, ∅⟩, δ j)⟩

theorem crewH_keyed (h : Party G → Bool → Party G → Vals) : (crewH t h δ).Keyed t.parties t.parties := fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem own_eq {o o' : PartyState G} (hk : o.streams = o'.streams) (hh : o.received = o'.received) (hd : o.dither = o'.dither) : o = o' := by
  cases o; cases o'; simp_all

theorem build_eq (U : Table G) (n : ℕ) {j : Party G} (hj : j ∉ G.corrupt) :
    (Wit.build t r U δ n).2 j = (crewH t (fun i => ((Wit.build t r U δ n).2 i).received) δ).holds U j := by
  refine own_eq ?_ rfl (Wit.build_dith t r U δ n j)
  rw [Wit.build_keys]
  funext i
  by_cases hi : i ∈ G.corrupt <;> simp [Wit.own₀, Wit.honestT, SessionView.holds, crewH, hi, hj]

theorem build_corrupt (U U' : Table G) (n : ℕ) {j : Party G} (hj : j ∈ G.corrupt)
    (hh : ((Wit.build t r U' δ n).2 j).received = ((Wit.build t r U δ n).2 j).received) :
    (Wit.build t r U' δ n).2 j = (Wit.build t r U δ n).2 j := by
  refine own_eq ?_ hh (by rw [Wit.build_dith, Wit.build_dith])
  rw [Wit.build_keys, Wit.build_keys]
  funext i
  simp [Wit.own₀, Wit.honestT, hj]

theorem build_audited (U : Table G) : ∀ (n m : ℕ), ((Wit.build t r U δ n).1 m).audited = (r m).audited
  | 0, _ => rfl
  | n + 1, m => by
    simp only [Wit.build, Function.update]
    split
    · rename_i h; subst h; rfl
    · exact build_audited U n m

theorem goes_ten (hr : FieldsOk t r) {γ : ℕ → Broadcast G} (h3 : (γ 3).audited = (r 3).audited) : Goes t γ 10 := by
  intro e he
  by_cases e3 : e = 3
  · subst e3; rw [test_three, h3]; exact hr.2.1
  · exact test_other ⟨e3, by omega, by omega, by omega, by omega, by omega⟩

theorem entry_low (γ : ℕ → Broadcast G) (j : Party G) {m : ℕ} (hm : m ≤ 11) (o : PartyState G) : ((sentAt t γ j m).body o).entry = 0 := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | l := (show m ≤ 1 ∨ m = 2 ∨ m = 3 ∨ (4 ≤ m ∧ m < 11) ∨ m = 11 ∨ 12 ≤ m by omega)
  · rw [sentAt_one l]
  · rfl
  · rfl
  · rw [sentAt_show l l']; dsimp only; split_ifs <;> rfl
  · rfl
  · omega

section Shift
variable {shift : Vals →ₗ[Twin] Table G} (hs : Halt.KeptShift t shift) (fly : Halt.BlindFly) (ht : Ok t) (hr : FieldsOk t r)
  {T : Table G} {v : ℕ} {E : Vals} (he : Halt.Hidden t v E)
include hs fly ht hr he

theorem said_shift {n : ℕ} (hh : ∀ j, ((Wit.build t r (T + shift E) δ n).2 j).received = ((Wit.build t r T δ n).2 j).received)
    (γ : ℕ → Broadcast G) (h3 : (γ 3).audited = (r 3).audited) :
    ∀ m ≤ 11, ∀ j ∈ t.parties, said t γ (Wit.build t r (T + shift E) δ n).2 m j = said t γ (Wit.build t r T δ n).2 m j := by
  intro m hm j hj
  simp only [said]
  by_cases hc : j ∈ G.corrupt
  · rw [build_corrupt T (T + shift E) n hc (hh j)]
  · have hS : (fun i => ((Wit.build t r (T + shift E) δ n).2 i).received) = fun i => ((Wit.build t r T δ n).2 i).received :=
      funext hh
    rw [build_eq (T + shift E) n hc, build_eq T n hc, hS]
    exact fly G t ht γ j v E _ _ m he (hs.2 (crewH t (fun i => ((Wit.build t r T δ n).2 i).received) δ) (crewH_keyed _) T v E he j
      (mem_sdiff.2 ⟨hj, hc⟩))
      ((goes_ten hr h3).mono (by omega)) (fun _ => by omega)

theorem reads_shift {n : ℕ} (hh : ∀ j, ((Wit.build t r (T + shift E) δ n).2 j).received = ((Wit.build t r T δ n).2 j).received)
    (γ : ℕ → Broadcast G) (h3 : (γ 3).audited = (r 3).audited) {m : ℕ} (hm : m ≤ 11) (hm2 : 2 ≤ m) :
    (3 ≤ m → (past t γ (Wit.build t r (T + shift E) δ n).2).read t m (said t γ (Wit.build t r (T + shift E) δ n).2 m) =
      (past t γ (Wit.build t r T δ n).2).read t m (said t γ (Wit.build t r T δ n).2 m)) ∧
    (past t γ (Wit.build t r (T + shift E) δ n).2).gives t m (said t γ (Wit.build t r (T + shift E) δ n).2 m) =
      (past t γ (Wit.build t r T δ n).2).gives t m (said t γ (Wit.build t r T δ n).2 m) := by
  have hs' := said_shift hs fly ht hr he hh γ h3
  refine readsAlike G t _ _ m _ _ hm2 (fun _ i hi => ?_) (fun _ => by
    simp only [past, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim]) (fun i hi => ?_)
  · simp only [past, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim]
    rw [hs' 2 (by norm_num) i hi]
  · rw [hs' m hm i hi]; exact ⟨rfl, rfl⟩

theorem reply_shift {n : ℕ} (hh : ∀ j, ((Wit.build t r (T + shift E) δ n).2 j).received = ((Wit.build t r T δ n).2 j).received)
    (γ : ℕ → Broadcast G) (h3 : (γ 3).audited = (r 3).audited) {m : ℕ} (hm : m ≤ 11) :
    Wit.replyOf t r γ (Wit.build t r (T + shift E) δ n).2 m = Wit.replyOf t r γ (Wit.build t r T δ n).2 m := by
  have hs' := said_shift hs fly ht hr he hh γ h3
  have hsum : ∑ j ∈ t.parties, (said t γ (Wit.build t r (T + shift E) δ n).2 m j).sum =
      ∑ j ∈ t.parties, (said t γ (Wit.build t r T δ n).2 m j).sum := sum_congr rfl fun j hj => by rw [hs' m hm j hj]
  have hlist : (fun j => (said t γ (Wit.build t r (T + shift E) δ n).2 m j).entry j) =
      fun j => (said t γ (Wit.build t r T δ n).2 m j).entry j := funext fun j => by simp only [said, entry_low γ j hm]
  simp only [Wit.replyOf, hsum, hlist]
  split_ifs with h11
  · subst h11
    have := (reads_shift hs fly ht hr he hh γ h3 (m := 11) le_rfl (by norm_num)).1 (by norm_num)
    simp only [RoundLog.clear, this]
  · rfl

theorem build_shift : ∀ n ≤ 11, (Wit.build t r (T + shift E) δ n).1 = (Wit.build t r T δ n).1 ∧
    ∀ j, ((Wit.build t r (T + shift E) δ n).2 j).received = ((Wit.build t r T δ n).2 j).received
  | 0, _ => ⟨rfl, fun _ => rfl⟩
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := build_shift n (by omega)
    have hrep := reply_shift hs fly ht hr he h2 (Wit.build t r T δ n).1 (build_audited T n 3) hn
    have hγ : (Wit.build t r (T + shift E) δ (n + 1)).1 = (Wit.build t r T δ (n + 1)).1 := by
      simp only [Wit.build, h1, hrep]
    refine ⟨hγ, fun j => ?_⟩
    show (Wit.fillOf t (Wit.build t r (T + shift E) δ (n + 1)).1 (Wit.build t r (T + shift E) δ n).2 (n + 1) j).received =
      (Wit.fillOf t (Wit.build t r T δ (n + 1)).1 (Wit.build t r T δ n).2 (n + 1) j).received
    simp only [Wit.fillOf, hγ, h2 j, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Task.hands_zero, Task.hands_zero]
    · have hdue : ∀ b, due t (Wit.build t r T δ (n + 1)).1 (Wit.build t r (T + shift E) δ n).2 (n + 1) b j =
          due t (Wit.build t r T δ (n + 1)).1 (Wit.build t r T δ n).2 (n + 1) b j := fun b => by
        simp only [due]
        exact congrFun (congrFun ((reads_shift hs fly ht hr he h2 _ (build_audited T (n + 1) 3) hn (by omega)).2) b) j
      simp only [hdue]
end Shift

theorem build_late (U : Table G) (hk : t.slots ≠ 0) (j : Party G) :
    ∀ n, 11 ≤ n → ((Wit.build t r U δ n).2 j).received = ((Wit.build t r U δ 11).2 j).received := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    show t.receives (n + 1 - 1) _ _ = _
    rw [Nat.add_sub_cancel]
    funext b i x
    exact hands_keep hk (by rw [place_high (by omega : 11 ≤ n + 1)]; exact lt_or_ge x _) _ _ i

theorem holdsShift : HoldsShift := by
  intro G t shift ht hs fly r T δ v E hr he b j hj
  have hold : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 hj)
  have hh : ∀ i, (Wit.oOf t r (T + shift E) δ i).received = (Wit.oOf t r T δ i).received := fun i => by
    simp only [Wit.oOf]
    rw [build_late _ ht.packed i 17 (by norm_num), build_late _ ht.packed i 17 (by norm_num)]
    exact (build_shift hs fly ht hr he 11 le_rfl).2 i
  simp only [pointsOf, Halt.moved]
  by_cases hc : j ∈ G.corrupt
  · have hz : vanishing t.committee j = 0 := Z_corrupt ht.setup (mem_inter.2 ⟨ht.task.1 hold, hc⟩)
    rw [show Wit.oOf t r (T + shift E) δ j = Wit.oOf t r T δ j from build_corrupt T (T + shift E) 17 hc (hh j), hz, zero_smul,
      add_zero, ite_self]
  · have hS : (fun i => (Wit.oOf t r (T + shift E) δ i).received) = fun i => (Wit.oOf t r T δ i).received := funext hh
    have e' : Wit.oOf t r (T + shift E) δ j = (crewH t (fun i => (Wit.oOf t r T δ i).received) δ).holds (T + shift E) j := by
      rw [Wit.oOf, build_eq (T + shift E) 17 hc]; exact congrArg (fun h => (crewH t h δ).holds (T + shift E) j) hS
    have e : Wit.oOf t r T δ j = (crewH t (fun i => (Wit.oOf t r T δ i).received) δ).holds T j := build_eq T 17 hc
    have B := hs.2 (crewH t (fun i => (Wit.oOf t r T δ i).received) δ) (crewH_keyed _) T v E he j (mem_sdiff.2 ⟨hold, hc⟩)
    rw [e', e]
    cases b
    · simp [B.plain]
    · have hk : j ∈ t.holders := by simpa [dealtTo] using hj
      simp [B.kept, hk]
end MoulinHelped.Packed.CoordinatorWitness.Coin
