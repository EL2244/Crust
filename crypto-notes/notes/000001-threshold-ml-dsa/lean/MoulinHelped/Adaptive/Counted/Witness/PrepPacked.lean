import MoulinHelped.Adaptive.Counted.Witness.PrepPlain
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeCoins
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeProg
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeSized
/-! # The packed engine sends short messages -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Front More MoulinHelped.Adaptive.Packed
open MoulinMajority.Check (ceilDiv)
local instance : Bad := ⟨fun _ => False⟩
variable {G : Setup} {β : Type} {t : Task G} (hs : (participants t).length ≤ 256) (i : Party G)

theorem ceil_le (n c : ℕ) : ceilDiv n c ≤ n := (Nat.eq_zero_or_pos c).elim (fun e => by simp [ceilDiv, e]) (per_le_self n c)
theorem short_covered (r n o) {l : List SlotRelation} (h : l.length ≤ 2 ^ 22) : Short (covered t i r n l o) :=
  past_ofP fun _ e => by rw [List.getElem?_eq_none (h.trans e)]; rfl
theorem short_told (F : Facts t) (o) : Short (toldCovers t i o) := by
  refine past_cut _ ?_ (Nat.zero_le _)
  have hw := F.width_le; have hB := F.B_le; have hT := F.T_le; have h12 := start_12 t; have p := F.prods.1
  have a : (t.slots - 1) * mixing t ≤ t.slots * (polysPerUnit t * (Packed.width t * ceilDiv (11 * t.attempts) (Packed.width t))) :=
    Nat.mul_le_mul (Nat.sub_le ..) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hw.1))
  have b : (t.slots - 1) * tied t ≤ rest t true := F.rests.2.2.2.1 ▸ Nat.mul_le_mul (Nat.sub_le ..) (Nat.le_mul_of_pos_left _ hw.1)
  have b' : rest t true ≤ 2 ^ 21 := le_trans (by simp only [count, if_true]; omega) F.counts.2.1
  have c : (t.slots - 1) * ceilDiv (start t 12) (Packed.width t) ≤ start t 12 + Packed.width t - 1 :=
    (Nat.mul_le_mul_right _ (by omega)).trans (mul_per_le ..)
  show (t.slots - 1) * (_ + _ + _) ≤ _
  rw [mul_add, mul_add]; omega
include hs
theorem said_deal {d : Bool → Party G → Vals} {v : Vals} (hv : Short v) (hd : ∀ j b, Short (d b j)) (h0 : ∀ j ∉ participants t, ∀ b, d b j = 0) :
    Said t (.sent { deal := d, toCoordinator := v }) :=
  ⟨hs, ⟨past_zero, hv, past_zero, fun _ _ => rfl⟩, fun j => ⟨past_zero, hd j⟩, fun _ _ => .inl rfl, h0⟩
theorem fine_slots (F : Facts t) {r : Broadcast G} (hr : r.audited ⊆ range 64) {Q : β → Prop} : ∀ (p : Program Affine β) s f n seen u,
    p.Prof (fun _ => True) s f → (∀ j, (f j).1.length ≤ 2 ^ 21) → Yields Q p → FinePre t (fun y => ∀ s x, y.1 s = some x → Q x) (openings t i r p n seen u)
  | .done _, _, _, _, _, _, _, _, _ | .fail, _, _, _, _, _, _, _, _ => trivial
  | .step _ _, 0, _, _, _, _, h, _, _ => h.elim
  | .step c k, s + 1, f, n, _, _, h, hf, h' => by
    have e : c.length ≤ 2 ^ 21 := by simpa [← h.1] using hf 0
    have hB := F.B_le; have hK := F.K32
    rw [openings]
    by_cases hn : n < 11
    · rw [if_pos hn]
      refine ⟨fun o _ => ?_, trivial, fun _ _ => fine_slots F hr _ _ _ _ _ _ (h.2.2 _ (by simp)) (fun j => hf _) (h' _ (by simp))⟩
      have a (v w : Vals) (hv : Short v) (hw : Short w) : Said t (.sent { (if n = 4 then t.plan.audit t i o r else {}) with covered := w, sum := v }) := by
        split_ifs
        exacts [said_audit hs i hr o hv hw, said_plain hs hv past_zero hw fun _ _ => rfl]
      refine a _ _ (.ite (past_cut _ (show 256 * t.attempts ≤ _ by omega) (Nat.zero_le _)) past_zero) (short_covered i _ _ _ ?_)
      simp only [leading, ahead, List.length_append, List.length_map, List.length_range, List.length_zipIdx]
      split_ifs <;> omega
    · rw [if_neg hn]
      refine ⟨fun o _ => said_plain hs past_zero past_zero (short_covered i _ _ _ (by rw [List.length_map]; omega)) fun _ _ => rfl, trivial, fun y _ => ?_⟩
      dsimp only
      split_ifs
      · intro s x e
        dsimp only at e
        split at e
        · next u => cases e; exact (u ▸ h' _ (by simp) : Yields Q (.done _))
        · cases e
      · trivial
attribute [local irreducible] Fine
theorem fine_fold (n) {R : Check.Fold} (h : R.len ≤ 2 ^ 18) (σ x x' m) : FinePre t (fun _ => True) (Packed.foldRound t i n R σ x x' m) :=
  (fine_exchange fun _ _ => said_sum hs (past_cut _ (show 16 * R.len - 16 ≤ _ by omega) (Nat.zero_le _))).map fun _ _ => trivial
theorem fine_slot_check (F : Facts t) (l l') : FinePre t (fun _ => True) (check t i l l') := by
  have k := (Plan.rounds_ok (plan t) F.products.1 F.products.2).2.2.2
  unfold check; dsimp only
  refine (fine_listing hs i _ _ fun _ _ => .cat _ (past_narrow _ le_rfl) (by norm_num) (by norm_num)).bind fun _ _ => (fine_fitted ..).bind fun _ _ => ?_
  refine (fine_require _).bind fun _ _ => (fine_fold hs i _ (show (plan t).k1 ≤ _ by omega) ..).bind fun _ _ => ?_
  refine (fine_openCoin hs i fun _ => past_narrow _ (by norm_num)).bind fun _ _ => ?_
  refine (fine_fold hs i _ (show (plan t).k2 + 1 ≤ _ by omega) ..).bind fun _ _ => ?_
  refine (fine_openCoin hs i fun _ => past_narrow _ (by norm_num)).bind fun _ _ => (fine_require _).bind fun _ _ => ?_
  refine (fine_listing hs i _ _ fun _ _ => .cat (n := 40) _ (.ite (.cat _ (past_fitSum _ _ _ le_rfl) le_rfl (by norm_num)) past_zero)
    (by norm_num) (by norm_num)).bind fun _ _ => ?_
  exact (fine_fitted ..).bind fun _ _ => (fine_fitted ..).bind fun _ _ => by
    unfold require; split_ifs <;> simp only [Fine]
theorem fine_packed (F : Facts t) : FinePre t Result (engine t i) := by
  have hB := F.B_le; have hT := F.T_le; have hC := F.cands_le.1; have hK := F.K32
  obtain ⟨-, c₁, c₂, -, c₃, -⟩ := F.counts
  unfold engine; dsimp only
  refine (fine_exchange fun o _ => said_deal hs (short_told i F o) (fun j b => ?_) fun j hj b => ?_).bind fun _ _ => ?_
  · have : (count t false).2 = 0 := rfl
    cases b <;> exact past_cut _ ((ceil_le ..).trans (by omega)) ((ceil_le ..).trans (by omega))
  · have no (g) : j ∉ toldParties t b i g := fun m => hj (mem_participants.2 (.inl ?_))
    · funext g; simp only [entry, MoulinMajority.cut, if_neg (no g), Prod.fst_zero, Prod.snd_zero, ite_self]; rfl
    have m' : j ∈ openParties t b g := by
      unfold toldParties at m; dsimp only at m; split_ifs at m
      exacts [List.mem_of_mem_erase m, List.mem_of_mem_tail m, m]
    have := (mem_sort _).1 (List.mem_rotate.1 (List.mem_of_mem_take m'))
    split_ifs at this
    exacts [F.keepOld this, this]
  refine (fine_exchange fun o _ => said_plain hs past_zero (short_rounding i (by omega) o)
    (short_covered i _ _ _ (by rw [List.length_map, List.length_range, roots]; omega)) fun _ _ => rfl).bind fun r _ => (fine_require _).bind fun _ h => ?_
  refine (fine_slots hs i F (h.2.trans (range_subset_range.2 (by omega))) _ _ _ _ _ _ (program_prof F coins_prof) (fun j => ?_) (yields_prog t 0)).bind fun y hy => ?_
  · simp only [progProf, coinProf, coinCount]
    split_ifs with a b <;> simp only [List.length_replicate, List.length_append, List.length_nil, zeroed_4] <;> try omega
    have : [320, 352, 373, 75, 30, 15].getD (j - 1) 0 ≤ 373 := by generalize j - 1 = n at b; interval_cases n <;> decide
    exact (Nat.mul_le_mul this hT.2).trans (by norm_num)
  refine (fine_slot_check hs i F _ _).bind fun _ _ => (fine_exchange fun _ _ => said_sum hs past_zero).bind fun _ _ =>
    (fine_require _).map fun _ _ j o x => ⟨fun k hk => ?_, fun hx => ?_⟩
  · cases x
    case keyMask => exact Prod.ext (congrArg (eval t j o) (short_below 2816 _ k (by omega))) rfl
    case macKeys => exact past_cut _ ((mac_le hs hK).1.trans (by norm_num)) ((mac_le hs hK).2.trans (by norm_num)) k hk
    case nonce | cross => exact if_neg fun e => by omega
    case noise τ =>
      refine Prod.ext (congrArg (eval t j o) (a₂ := 0) ?_) rfl
      split_ifs
      · rcases e : (y.1 (τ % t.slots)).bind (· (τ / t.slots)) with _ | f
        · rfl
        · obtain ⟨a, ha, hf⟩ := Option.bind_eq_some_iff.1 e
          exact hy _ a ha _ f hf k (by omega)
      · rfl
    all_goals rfl
  · obtain ⟨τ, hτ, e⟩ := late_names hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    funext k
    rcases e with rfl | rfl | rfl <;> simp only [if_neg (show ¬ τ < t.attempts by omega)] <;> rfl
end MoulinHelped.Adaptive.Counted.Witness
