import MoulinHelped.Witness.Runs.MoreKeyAll
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G}

theorem log_grows (j : Party G) {m : ℕ} : ∀ n, (runAt t T δ r m j).log <:+ (runAt t T δ r (m + n) j).log
  | 0 => List.suffix_refl _
  | n + 1 => (log_grows j n).trans (by
      rw [← Nat.add_assoc]; simp only [runAt]
      split
      · exact List.suffix_cons _ _
      · exact List.suffix_refl _
      · exact List.suffix_refl _)

theorem second_flight (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) {n : ℕ} (hn : 1 ≤ n) (i : Party G)
    (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ y ∈ (runAt t T δ r n i).log.reverse[1]?, ∀ b, y.2.deal b = t.plan.entry t i (own' t T δ i) b := by
  obtain ⟨k, hk1⟩ := after_one t T δ r i
  have hhead := (runAt_wait t T δ r hk1 fun h => absurd h (by omega)).2
  have hlen : (runAt t T δ r 1 i).log.length = 2 := by
    have e : (runAt t T δ r 0 i).log.length = 1 := rfl
    simp only [runAt] at e ⊢
    simp only [show after t i (L t T δ r (0 + 1)) = _ from hk1, List.length_cons, heard, e]
  have hkeys : (ownT T (runAt t T δ r 1 i)).streams = (own' t T δ i).streams := by
    rw [← own_ge_twoC t T δ r hT le_rfl i]
    simp only [ownT, runAt_own_oneG t T δ r i hk, runAt_own_twoG t T δ r i hk, runAt_seat]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨l, hl⟩ := log_grows (t := t) (T := T) (δ := δ) (r := r) (m := 1) i n
  generalize (runAt t T δ r 1 i).log = l₁ at hhead hlen hl
  match l₁, hlen with
  | [x, y], _ =>
    obtain rfl := Option.some.inj hhead
    exact ⟨_, by rw [← hl, List.reverse_append]; rfl, fun b => entry_congr t t.plan i hkeys b⟩

def repad (T : Table G) (i j : Party G) (v : Fin (2 ^ 21) → Twin) : Table G :=
  fun a b u => if a = i ∧ b = j ∧ u = .deal true then v else T a b u

theorem repad_other (i j : Party G) (v : Fin (2 ^ 21) → Twin) (a b : Party G) {u : Use} (hu : u ≠ .deal true) :
    repad T i j v a b u = T a b u := if_neg fun h => hu h.2.2

theorem Fit.repad (h : Fit t δ T) {i j : Party G} (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) (hw : 0 < t.width) (hc : 5665 ≤ (t.plan.count t true).1)
    (v : Fin (2 ^ 21) → Twin) : Fit t δ (More.repad T i j v) := by
  have hp := fun a b => repad_other (T := T) i j v a b (u := .point false) (by simp)
  have hd := fun a b => repad_other (T := T) i j v a b (u := .deal false) (by simp)
  refine ⟨fun a c hc => ⟨funext fun u => ?_, funext fun u => ?_⟩, fun a b => ?_, fun n hn => ?_, fun c l => ?_⟩
  · rw [More.repad, if_neg fun e : _ ∧ c = j ∧ _ => hj (e.2.1 ▸ hc), (h.apart a c hc).1]
  · rw [More.repad, if_neg fun e : c = i ∧ _ => hi (e.1 ▸ hc), (h.apart a c hc).2]
  · rw [repad_other i j v a b (by simp), h.late]
  · rw [← h.signs n hn]
    simp only [Find.totals, Plan.points, Plan.entry, PartyState.curve, own', ownOf, hp, hd]
  · have hq := fun a b => repad_other (T := T) i j v a b (u := .point true) (by simp)
    have hn : 33 + c < (t.plan.count t true).1 := by omega
    have hm : (33 + c) / t.width < ceilDiv (t.plan.count t true).1 t.width :=
      (Nat.div_lt_iff_lt_mul hw).2 (by
        have := Nat.div_add_mod ((t.plan.count t true).1 + t.width - 1) t.width
        have := Nat.mod_lt ((t.plan.count t true).1 + t.width - 1) hw
        rw [Nat.mul_comm]; unfold ceilDiv; omega)
    have hpt (x : Party G) : (t.plan.points t x (own' t (More.repad T i j v) δ x) true (33 + c)).1 =
        (t.plan.points t x (own' t T δ x) true (33 + c)).1 := by
      unfold Plan.points
      split_ifs
      · simp only [Plan.outputs, cut, hn, if_true, Prod.fst_sum, Prod.fst_mul]
        refine sum_congr rfl fun y _ => congrArg _ ?_
        split_ifs with h1 h2
        · simp only [PartyState.curve, own', ownOf, hq]
        · simp [own', ownOf, Plan.entry, h2, cut, hm, PartyState.curve, hq]
        · simp only [own', ownOf, hq]
      · rfl
    rw [← h.cubes c l]
    simp only [Find.totals, MoulinMajority.through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, hpt]

theorem repad_entry {i j : Party G} (hU : t.Unseeded true i j)
    (hn : 0 < ceilDiv (t.plan.count t true).1 t.width) :
    ∃ v, t.plan.entry t i (own' t (repad T i j v) δ i) true j ≠ 0 := by
  refine ⟨fun k => 1 - (own' t T δ i).curve t i true (G.point j) k, fun h => ?_⟩
  have hc : ∀ v, (own' t (repad T i j v) δ i).curve t i true (G.point j) = (own' t T δ i).curve t i true (G.point j) :=
    fun v => by simp only [PartyState.curve, own', ownOf, repad_other i j v _ _ (show Use.point true ≠ .deal true by simp)]
  have := congrArg (fun x => (x 0).1) h
  rw [Plan.entry, if_pos hU, hc] at this
  simp [cut, hn, own', ownOf, repad, Moulin.Engine.nth] at this

theorem dealt_to : DealtTo := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := key_table quad_ok mkq quad_make_ok rfl δ
  let i : Party quad := ⟨1, by decide⟩
  let j : Party quad := ⟨3, by decide⟩
  have hi : i ∉ quad.corrupt := by decide
  have hj : j ∉ quad.corrupt := by decide
  have hs : mkq.parties.sort (· ≤ ·) = List.finRange 4 := by rw [quad_old]; exact Fin.sort_univ 4
  have hdeal : mkq.dealers = [⟨0, by decide⟩, i, ⟨2, by decide⟩] := congrArg (List.take 3) hs
  have hseats : mkq.dealtTo true = List.finRange 4 := hs
  have hnd : j ∉ mkq.dealers := by rw [hdeal]; simp [i, j]
  have hU : mkq.Unseeded true i j := by
    refine ⟨by rw [hdeal]; simp, by rw [hseats]; exact List.mem_finRange _, by simp [i, j], fun h => hnd ?_⟩
    rw [Task.seeded, if_pos (by rw [hseats]; exact List.mem_finRange _)] at h
    exact List.mem_rotate.1 (List.mem_of_mem_take h)
  obtain ⟨v, hv⟩ := repad_entry (T := T) (δ := δ) hU (by rw [Task.width, hdeal]; decide)
  have hT' := hT.repad hi hj (by rw [Task.width, hdeal]; decide) (by show 5665 ≤ 13171 + _; omega) v
  obtain ⟨n, key, w, s, hz, hk⟩ := key_reached quad_ok mkq rfl quad_make_ok (card_pos.1 (by rw [quad_hon_card]; norm_num))
    (by rw [quad_hon_card]; decide) (by decide) hδ hT'
  have hon' : ∀ a ∉ quad.corrupt, a ∈ hon mkq := fun a ha => mem_sdiff.2 ⟨by rw [quad_old]; exact mem_univ _, ha⟩
  have hlong := hk.long
  obtain ⟨y, hy, hdl⟩ := second_flight (t := mkq) (δ := δ) (r := firstReplies mkq) hT'.apart (n := n + 1) (by omega) i
  have hhome : key.committee = 0 := hk.home
  refine ⟨quad, Chain.table, (w, (s, false)), key, i, j, ?_⟩
  rw [hhome]
  refine ⟨quad_ok, hz, hk.made, hk.holds, hi, hj, hnd, hU, _,
    List.mem_of_getElem? (by simpa [hon' j hj] using hk.half.runs j (hon' j hj)), runAt_seat .., hk.names j (hon' j hj), _,
    (mate_at hk.half hk.count (by omega) (rid_at (by omega) j) (hon' i hi)).trans (by rw [if_pos (hon' i hi)]), y, hy,
    by rw [hdl]; exact hv, ?_⟩
  rw [hdl]
  exact congrArg (fun o => o.received true i) (own_ge_twoC mkq _ δ _ hT'.apart (n := n + 1) (by omega) j)
end MoulinHelped.Witness.More
