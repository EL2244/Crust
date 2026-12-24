import RobustTables.Proof.Luck.TagCells
import RobustTables.Proof.Sound.Paths

/-! # Second preimages of tags: the true key stands, and the test at the end -/
noncomputable section
namespace RobustTables.Luck.Tags
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α β : Type}
variable (C' : Finset p.Party) (key : Key) (g : X.Fixed)

/-- The list is named, and the view and the position lie within it. -/
def live (F : X.Front) (x : Place X) : Prop := F.Set x.1.list ∧ Proper x.1 ∧ x.2.1.val < x.1.list.positions.length
/-- The place of the true key of the same kind. -/
def trueAt (F : X.Front) (x : Place X) : Place X :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.right C' ((F.desk key).setting []) (g.secrets x.1.list) x.1 x.2.1 x.2.2.1)
/-- The potential under the names of `F`. -/
abbrev sum (F : X.Front) : Tabs X → ℝ≥0∞ := total (live F) (trueAt C' key g F)
variable {C' key g}
theorem trueAt_twice (F : X.Front) (x : Place X) : trueAt C' key g F (trueAt C' key g F x) = trueAt C' key g F x := by
  obtain ⟨v, i, j, k⟩ := x; cases k <;> rfl
theorem sum_same {F F' : X.Front} (h : F'.names = F.names) : sum C' key g F' = sum C' key g F := by
  have a : live F' = live F := by funext x; simp only [live, Front.Set, h]
  have b : trueAt C' key g F' = trueAt C' key g F := by funext x; simp only [trueAt, Front.desk, h]
  rw [sum, a, b]
theorem set_later {F F' : X.Front} (h : ∀ y m, F.names y = some m → F'.names y = some m) {l : Listing p} (s : F.Set l) : F'.Set l := by
  have k (y) (e : F.names y ≠ none) : F'.names y ≠ none := by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 e; simp [h y m hm]
  exact ⟨k _ s.1, fun y hy => k _ (s.2 y hy)⟩
theorem lt_of_starts {n : ℕ} : ∀ (l : List ℕ) (s : ℕ), n ∈ starts s l → n < s + l.sum
  | [], _, h => by simp [starts] at h
  | a :: l, s, h => by
    simp only [starts, List.mem_append] at h
    rcases h with h | h
    · split at h <;> simp at h; simp only [List.sum_cons]; omega
    · have := lt_of_starts l _ h; simp only [List.sum_cons]; omega
theorem sum_dropLast (l : List (β × ℕ)) : (l.dropLast.map (·.2)).sum ≤ (l.map (·.2)).sum :=
  ((List.dropLast_sublist l).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem kit_mem (v : View p) {n : ℕ} (h : n < v.list.positions.length) : Item.kit (position v n).kit ∈ Item.coin v.list.coin :: v.list.items := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨v.list.positions[n], List.getElem_mem h, ?_⟩)
  simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem trueAt_later {F F' : X.Front} (h : ∀ y m, F.names y = some m → F'.names y = some m) {x : Place X} (hx : live F x) :
    trueAt C' key g F' x = trueAt C' key g F x := by
  obtain ⟨v, i, j, k⟩ := x
  obtain ⟨hs, hp, hi⟩ := hx
  have e (y) (hy : y ∈ Item.coin v.list.coin :: v.list.items) : ((F'.desk key).setting []).named y = ((F.desk key).setting []).named y := by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (hs.2 y hy)
    simp only [Desk.setting, Desk.at', Front.desk, hm, h _ m hm]
  have kit (n) (hn : n < v.list.positions.length) : ((F'.desk key).setting []).kit v n = ((F.desk key).setting []).kit v n := e _ (kit_mem v hn)
  have coin : ((F'.desk key).setting []).coin v = ((F.desk key).setting []).coin v := e _ List.mem_cons_self
  simp only [trueAt, Prod.mk.injEq, true_and]
  cases k with
  | seed b k => simp only [Keyed.right, kit i hi]
  | chain k =>
    simp only [Keyed.right, Setting.chain, coin]
    congr 3
    · congr 1
      refine List.map_congr_left fun n hn => ?_
      have := lt_of_starts _ _ hn; have := sum_dropLast v.steps
      rw [kit n (by unfold Proper at hp; dsimp only at hp; omega)]
    · exact List.map_congr_left fun n hn => by rw [kit n ((List.mem_range.1 hn).trans hi)]
/-- Later names do not raise the potential of a table whose tags lie on named lists. -/
theorem sum_later {F F' : X.Front} (h : ∀ y m, F.names y = some m → F'.names y = some m) {T : Tabs X} (hT : ∀ x, seen T x ≠ none → F.Set x.1.list) :
    sum C' key g F' T ≤ sum C' key g F T := by
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases e : seen T x = none
  · simp [cost, e]
  by_cases l : live F' x
  · have l' : live F x := ⟨hT x e, l.2⟩
    simp only [cost, trueAt_later h l', l, l', le_refl]
  · simp [cost, l]

variable {H : Bytes → Out} {ν : Shares → PMF Pair}
theorem mem_secrets {v : View p} {T r} (hr : r ∈ (lawWith (tagged H ν g) (lift (secrets v)) T).support) : r.1 = g.secrets v.list := by
  have h := mem_fixed_laid hr (Grown.refl _)
  simp only [secrets, secretsOf, fixed_lift, mem_fixed_bind, mem_fixed_pure, look, mem_fixed_call, mem_fixed_each] at h
  obtain ⟨a, rfl, b, hb, e⟩ := h
  rw [e, funext hb]
  exact Prod.ext (if_pos id) (funext fun i => if_pos id)
theorem mem_call {x : Place X} {T r} (hr : r ∈ (tagged H ν g (cell x) T).support) : seen r.2 x = some r.1 ∧ Grown T r.2 := by
  refine ⟨?_, grown_mixed (c := call (cell x)) (by rwa [lawWith_call])⟩
  rcases mem_mixed hr with h | h
  · exact (not_plain x h.1).elim
  · exact h.2.1
/-- The test at the end holds with a chance of at most the potential. -/
theorem mean_audit (L : X.Log) (s : X.State) (T : Tabs X)
    (hL : ∀ x : Place X, .inl (.inr (.late (.tag x.1 x.2.1 x.2.2.1 x.2.2.2))) ∈ L → seen T x ≠ none ∧ s.1.Set x.1.list) :
    mean (lawWith (tagged H ν g) (tagLuck C' key L s) T) (fun r => ind r.1) ≤ sum C' key g s.1 T := by
  refine mean_anyOf (I := Grown T) (B := Twin (live s.1) (trueAt C' key g s.1)) (fun _ => Twin.one_le) L _ (fun e he U hU => ?_) (Grown.refl T)
  have other (h : lawWith (tagged H ν g) (pure False : X.Whole Prop) U = .pure (False, U)) :
      mean (lawWith (tagged H ν g) (pure False : X.Whole Prop) U) (fun r => sum C' key g s.1 r.2) ≤ sum C' key g s.1 U ∧
      ∀ r ∈ (lawWith (tagged H ν g) (pure False : X.Whole Prop) U).support, Grown T r.2 ∧
        (r.1 ∨ Twin (live s.1) (trueAt C' key g s.1) U → Twin (live s.1) (trueAt C' key g s.1) r.2) :=
    ⟨(mean_lawWith_pure _ _ _ _).le, fun r hr => by rw [mem_lawWith_pure.1 hr]; exact ⟨hU, fun h => h.elim False.elim id⟩⟩
  split
  swap
  · exact other rfl
  rename_i v i j k
  obtain ⟨hx, hs⟩ := hL (v, i, j, k) he
  have form : (lift (do
      let k' := k.right C' ((s.1.desk key).setting []) (← secrets v) v i j
      pure ((Proper v ∧ i.val < v.list.positions.length) ∧ k ≠ k' ∧ (← asked (.tag v i j k) : Tag) = (← asked (.tag v i j k') : Tag))) : X.Whole Prop) =
      lift (secrets v) >>= fun t => call (R := Cell.Val) (cell (v, i, j, k)) >>= fun a =>
        call (R := Cell.Val) (cell (v, i, j, k.right C' ((s.1.desk key).setting []) t v i j)) >>= fun b =>
          pure ((Proper v ∧ i.val < v.list.positions.length) ∧ k ≠ k.right C' ((s.1.desk key).setting []) t v i j ∧ a = b) := by
    simp only [lift, via_bind]; rfl
  rw [form]
  have one_call := total_call (G := live s.1) (t := trueAt C' key g s.1) H ν g
  refine ⟨?_, fun r hr => ⟨hU.trans (grown_mixed hr), fun h => h.elim (fun h => ?_) fun h => h.grown (grown_mixed hr)⟩⟩
  · rw [mean_lawWith_seq]
    refine (mean_mono _ fun y hy => ?_).trans ((total_calls (G := live s.1) (t := trueAt C' key g s.1) H ν g (n := 0)
      (calls_lift (secrets_zero v)).law U).trans (by simp))
    rw [mean_lawWith_call_seq, mem_secrets hy]
    refine (mean_mono _ fun w _ => ?_).trans ((one_call _ y.2).trans ?_)
    · rw [mean_lawWith_call_seq]
      refine (mean_mono _ fun _ _ => (mean_lawWith_pure _ _ _ _).le).trans ((one_call _ w.2).trans ?_)
      rw [ind_neg, zero_mul, add_zero]
      rintro ⟨z, e, -, hz⟩
      rw [← cell_inj e] at hz
      exact hz (trueAt_twice s.1 (v, i, j, k)).symm
    · rw [ind_neg, zero_mul, add_zero]
      rintro ⟨z, e, hz, -⟩
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hx
      rw [← cell_inj e, seen_grown (hU.trans (grown_mixed hy)) ha] at hz
      cases hz
  · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at ha hb
    rw [mem_lawWith_pure.1 hr] at h ⊢
    rw [mem_secrets hy] at h hb
    refine ⟨(v, i, j, k), a.1, ⟨hs, h.1⟩, fun e => h.2.1 (congrArg (·.2.2.2) e), seen_grown (mem_call hb).2 (mem_call ha).1, ?_⟩
    rw [h.2.2]; exact (mem_call hb).1

end RobustTables.Luck.Tags
