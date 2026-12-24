import MoulinHelped.Sealed.Keys.RealKem.Stored.Statement
import MoulinHelped.LateNames.Stored.Proof
import MoulinMajority.Proof.Packed.AlgFit
import MoulinHelped.Sealed.Proof.CountsPay
/-! # The test is exact but for keys with no full sharing -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem
open MoulinMajority Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {l : Kept G} {key : KeyInfo}

theorem mem_holders {j} : j ∈ holders l key ↔ j ∈ G.members key.committee ∧ ∃ v, (j, key, v) ∈ l := by
  rw [holders, mem_filter]
  exact and_congr_right fun _ => ⟨fun ⟨y, m, a, b⟩ => ⟨y.2.2, by rw [← a, ← b]; exact m⟩, fun ⟨v, m⟩ => ⟨_, m, rfl, rfl⟩⟩
theorem share_mem {j} (h : j ∈ holders l key) : (j, key, shareOf l key j) ∈ l := by
  obtain ⟨-, v, m⟩ := mem_holders.1 h
  rw [shareOf]
  cases e : l.find? fun y => y.1 = j ∧ y.2.1 = key with
  | none => exact absurd (by simp) (List.find?_eq_none.1 e _ m)
  | some y =>
    have u := List.find?_some e
    obtain ⟨a, b⟩ := of_decide_eq_true u
    rw [← a, ← b]; exact List.mem_of_find?_eq_some e
theorem base_sub : base l key ⊆ holders l key := fun _ m => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 m))
theorem base_card : #(base l key) = min (G.f key.committee) #(holders l key) := by
  rw [base, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist ..)), List.length_take, length_sort]
theorem holders_sub : holders l key ⊆ G.members key.committee := filter_subset ..
theorem points_inj (ok : G.Ok) : Set.InjOn (fun a : Option (Party G) => a.elim 0 G.point) (insertNone (base l key)) := fun a ma b mb e => by
  have at' {a : Party G} (m : some a ∈ (insertNone (base l key) : Set _)) : a ∈ G.members key.committee := holders_sub (base_sub (some_mem_insertNone.1 m))
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exact absurd ((ok.1 b).1.trans_eq e.symm) (show ¬ 1 ≤ 0 by decide)
  · exact absurd ((ok.1 a).1.trans_eq e) (show ¬ 1 ≤ 0 by decide)
  · exact congrArg some ((ok.2 key.committee).1.injOn (at' ma) (at' mb) e)
theorem points_le (ok : G.Ok) : ∀ a ∈ insertNone (base l key), (a.elim 0 G.point : ℕ) ≤ 128 := fun a _ => by
  cases a; exacts [Nat.zero_le _, (ok.1 _).2]
theorem line_zero (ok : G.Ok) (y) : line l key y 0 = y := through_at (points_inj ok) (points_le ok) _ (a := none) none_mem_insertNone
theorem line_base (ok : G.Ok) (y) {j} (m : j ∈ base l key) : line l key y (G.point j) = shareOf l key j :=
  through_at (points_inj ok) (points_le ok) _ (a := some j) (some_mem_insertNone.2 m)
theorem base_all (h : #(holders l key) ≤ G.f key.committee) : base l key = holders l key :=
  eq_of_subset_of_card_le base_sub (by rw [base_card]; omega)
theorem at_zero (f : ℕ) (c : ℕ → Vals) : curve f c 0 = c 0 := by simp [curve, sum_range_succ']
theorem lies_iff (ok : G.Ok) (u) : Lies l key u ↔ ∃ c, c 0 = u ∧
    ∀ j ∈ G.members key.committee, ∀ v, (j, key, v) ∈ l → v = curve (G.f key.committee) c (G.point j) := by
  refine ⟨fun h => ?_, fun ⟨c, c0, q⟩ x mx e mem => ?_⟩
  · obtain ⟨c, hc⟩ := (deg_through (x := fun a : Option (Party G) => a.elim 0 G.point) (s := insertNone (base l key))
      (·.elim u (shareOf l key))).mono (F' := G.f key.committee) (by rw [card_insertNone, base_card]; omega)
    exact ⟨c, by rw [← at_zero (G.f key.committee) c, ← hc]; exact line_zero ok _, fun j mj v mv => (h _ mv rfl mj).trans (hc _)⟩
  obtain ⟨j, key', v⟩ := x
  obtain rfl : key' = key := e
  rename' key' => key
  have sh {i} (m : i ∈ holders l key) := q i (holders_sub m) _ (share_mem m)
  rw [show v = _ from q j mem v mx]
  by_cases few : #(holders l key) ≤ G.f key.committee
  · have m : j ∈ holders l key := mem_holders.2 ⟨mem, v, mx⟩
    exact ((line_base ok _ (base_all few ▸ m)).trans (sh m)).symm
  refine (through_curve (f := G.f key.committee) (points_inj (l := l) (key := key) ok) (points_le ok) (by rw [card_insertNone, base_card]; omega) c (G.point j)).symm.trans ?_
  rw [line, MoulinMajority.through, MoulinMajority.through]
  refine Finset.sum_congr rfl (fun a ma => ?_)
  congr 1
  cases a with
  | none => exact (at_zero ..).trans c0
  | some a => exact (sh (base_sub (some_mem_insertNone.1 ma))).symm
theorem fits_iff (ok : G.Ok) (A k u) : l.Fits A key k u ↔ Valid G key A k u ∧ Lies l key u := by
  rw [lies_iff ok]; simp only [Valid, Kept.Fits, and_assoc]
theorem centre_small {z : ℤ} (h : z.natAbs ≤ 15) : (z : Fp).valMinAbs = z :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by simp only [Moulin.P]; omega, by simp only [Moulin.P]; omega⟩
theorem lifted_key (r : Row) {x : Pair} (h : InRange x) : (both fun i => (keyAndGram r x i).1.valMinAbs) = x := by
  have small {n : ℕ} {x : Fin n → ℤ} {b : ℕ} (h : size x ≤ b) (i : Fin n) : (x i).natAbs ≤ b := (le_sup (f := fun i => (x i).natAbs) (mem_univ i)).trans h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := i.isLt
    simp only [both, keyAndGram, cut, flat, nth, if_pos (show i.val < 2944 by omega), if_pos (show i.val < 2816 by omega),
      if_pos (show i.val < 1280 by omega), dif_pos i.isLt, Prod.fst_intCast]
    exact centre_small ((small h.1 i).trans (by omega))
  · have := i.isLt
    simp only [both, keyAndGram, cut, flat, nth, if_pos (show 1280 + i.val < 2944 by omega),
      if_pos (show 1280 + i.val < 2816 by omega), if_neg (show ¬ 1280 + i.val < 1280 by omega), Nat.add_sub_cancel_left, dif_pos i.isLt,
      Prod.fst_intCast]
    exact centre_small ((small h.2 i).trans (by omega))
theorem opened_eq (ok : G.Ok) {A k u} (h : l.Fits A key k u) (full : Full l key) : opened l key = u ∧ keyIn u = k := by
  obtain ⟨a, -, -, e, -, c, c0, q⟩ := h
  refine ⟨?_, Eq.trans ?_ (lifted_key (G.params key.committee).row a)⟩
  · rw [opened, show through G.point (holders l key) (shareOf l key) 0 = through G.point (holders l key) (fun j => curve (G.f key.committee) c (G.point j)) 0 from
      sum_congr rfl fun j m => congrArg _ (q j (holders_sub m) _ (share_mem m)),
      through_curve ((ok.2 key.committee).1.injOn.mono holders_sub) (fun j _ => (ok.1 j).2) full, at_zero, c0]
  rw [← e]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.isLt
  · simp only [keyIn, both, cut, if_pos (show i.val < 2944 by omega)]
  · simp only [keyIn, both, cut, if_pos (show 1280 + i.val < 2944 by omega)]
theorem torn_of_caught (ok : G.Ok) {A} (h : Caught l A) : l.Torn A := by
  obtain ⟨x, mx, y, my, e, h⟩ := h
  refine ⟨x, mx, fun ⟨k, z, u⟩ => ?_⟩
  have ux := (u x mx rfl).2; have uy := u y my e
  rcases h with n | ⟨a, b, m, n⟩ | ⟨full, n⟩
  · exact n (Prod.ext uy.1 (uy.2.2.2.1.symm.trans ux.2.2.1))
  · obtain ⟨-, -, -, -, -, c, -, q⟩ := ux
    exact n ((q _ m _ (by rw [← a, ← b]; exact my)).trans (q _ m _ mx).symm)
  · rw [(opened_eq ok ux full).1, (opened_eq ok ux full).2] at n; exact n ((fits_iff ok ..).1 uy.2)
theorem testIsExact : TestIsExact := fun G l A ok => by
  refine ⟨fun ⟨x, mx, n⟩ => by_contra fun w => n ?_, fun h => h.elim (torn_of_caught ok) fun ⟨x, mx, _, n⟩ => ⟨x, mx, fun ⟨k, z, u⟩ => n ⟨k, z, fun y my e => ((fits_iff ok ..).1 (u y my e).2).1⟩⟩⟩
  rw [not_or] at w
  have pass {x} (mx : x ∈ l) {y} (my : y ∈ l) (e : y.2.1.keyNo = x.2.1.keyNo) := not_or.1 fun v => w.1 ⟨x, mx, y, my, e, v⟩
  have seed {y} (my : y ∈ l) (e : y.2.1.keyNo = x.2.1.keyNo) : y.2.1.rho = x.2.1.rho := congrArg Prod.fst (not_not.1 (pass mx my e).1)
  by_cases full : ∃ z ∈ l, z.2.1.keyNo = x.2.1.keyNo ∧ Full l z.2.1
  · obtain ⟨z, mz, e, full⟩ := full
    exact ⟨keyIn (opened l z.2.1), opened l z.2.1, fun y my e' => ⟨seed my e', seed mz e ▸ (fits_iff ok ..).2 (not_not.1 fun v => (pass mz my (e'.trans e.symm)).2 (.inr ⟨full, v⟩))⟩⟩
  have none (y) (my : y ∈ l) (e : y.2.1.keyNo = x.2.1.keyNo) : ¬ Full l y.2.1 := fun v => full ⟨y, my, e, v⟩
  obtain ⟨k, z, u⟩ := not_not.1 fun v => w.2 ⟨x, mx, none, v⟩
  refine ⟨k, z, fun y my e => ⟨seed my e, (fits_iff ok ..).2 ⟨u y my e, fun z mz ez mem => ?_⟩⟩⟩
  have m : z.1 ∈ holders l y.2.1 := mem_holders.2 ⟨mem, z.2.2, ez ▸ mz⟩
  rw [line_base ok _ (base_all (not_lt.1 (none y my e)) ▸ m)]
  exact not_not.1 fun v => (pass (share_mem m) mz (congrArg _ ez)).2 (.inl ⟨rfl, ez, mem, v⟩)
theorem oneSuffices : OneSuffices := fun G l A ok z _ _ all x mx e full y my e' => by
  have u := all x mx e
  beta_reduce
  rw [(opened_eq ok ((fits_iff ok ..).2 u.2) full).1, u.1]
  exact (all y my (e'.trans e)).2
theorem fullWhenHeld : FullWhenHeld := fun G l key ok s sub big held => by
  have a := card_le_card (s := s \ G.corrupt) (t := holders l key) fun j m => mem_holders.2 ⟨sub (mem_sdiff.1 m).1, held j m⟩
  have b := (card_le_card (inter_subset_inter_right (u := G.corrupt) sub)).trans (ok.2 key.committee).2.1
  have c := card_sdiff_add_card_inter s G.corrupt
  unfold Full; omega
theorem taskFull : TaskFull := fun G l S key K ok h held => by
  have e : G.minBatch key.committee ≤ #S := h.2.2.1.1
  exact fullWhenHeld G l key ok S h.1 (by unfold Setup.minBatch at e; omega) held
theorem caught_congr {A A'} (h : ∀ x ∈ l, A x.2.1.rho = A' x.2.1.rho) : Caught l A ↔ Caught l A' :=
  exists_congr fun x => and_congr_right fun m => by rw [h x m]
theorem fixed_test (g : (z : Ora) → z.Ans) (l : Kept G) : fixed g (test l) = PMF.pure (decide (Caught l fun ρ => g (.a ρ))) := by
  rw [test, fixed_bind, LateNames.fixed_seeds, PMF.pure_bind, fixed_pure]
  exact congrArg _ (decide_eq_decide.2 (caught_congr fun x m =>
    congrArg (Option.getD · 0) (LateNames.lookup_seed (fun ρ => g (.a ρ)) (List.mem_map_of_mem (f := (·.2.1.rho)) m))))
theorem test_calls (l : Kept G) : Law.Calls (fun _ => true) (test l) l.length := by
  have all {β : Type} (r : List Shared.Gauss.Key) (f : _ → β) :
      Sealed.Pay (fun _ => (true : Bool).toNat) ((r.mapM fun ρ => (ρ, ·) <$> call (Ora.a ρ) : X _) >>= fun m => pure (f m)) r.length fun _ => True := by
    refine Sealed.Pay.bind (m := 0) (P := fun _ => True) ?_ fun _ _ => .ret trivial
    induction r with
    | nil => trivial
    | cons x r ih =>
      rw [List.mapM_cons, List.length_cons, Nat.add_comm]
      exact Sealed.Pay.bind (P := fun _ => True) (.map _ (.ask _ id le_rfl fun _ => trivial)) fun _ _ => Sealed.Pay.bind (m := 0) ih fun _ _ => trivial
  rw [test, ← List.length_map (f := (·.2.1.rho))]
  exact (all _ _).calls
end MoulinHelped.Sealed.Keys.RealKem
