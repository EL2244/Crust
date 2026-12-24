import RobustTables.Proof.Sound.Stays
import MoulinTables.Proof.Wire.Ends.Real.Tools

/-! # Progress: true keys, terms and points read the items of their list alone -/
noncomputable section
namespace RobustTables.Sound.Unluck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {W W' : Desk X.R} {V V' : Vault p}

/-- Two desks hold the same points of the key and of the items of a list. -/
def Agree (l : Listing p) (W W' : Desk X.R) : Prop := W'.at' none = W.at' none ∧ ∀ y ∈ .coin l.coin :: l.items, W'.at' (some y) = W.at' (some y)
theorem mem_at {v : View p} {i : ℕ} (h : i < v.list.positions.length) : position v i ∈ v.list.positions := by
  rw [position, List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
theorem item_at {v : View p} {i : ℕ} (h : i < v.list.positions.length) :
    .attempt (position v i).attempt ∈ Item.coin v.list.coin :: v.list.items ∧ .kit (position v i).kit ∈ Item.coin v.list.coin :: v.list.items :=
  ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, mem_at h, by simp⟩), List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, mem_at h, by simp⟩)⟩
theorem Agree.coin {v : View p} (h : Agree v.list W W') (c c' : List Chal) : (W'.setting c').coin v = (W.setting c).coin v := h.2 _ List.mem_cons_self
theorem Agree.kit {v : View p} (h : Agree v.list W W') (c c' : List Chal) {i : ℕ} (hi : i < v.list.positions.length) :
    (W'.setting c').kit v i = (W.setting c).kit v i := h.2 _ (item_at hi).2
theorem Agree.right {v : View p} (h : Agree v.list W W') (hv : Proper v) {i : Fin 16} (hi : Released v i) (s : Secrets X.R) (j : p.Party) (k : X.Keyed) :
    k.right C' (W'.setting []) s v i j = k.right C' (W.setting []) s v i j := by
  have d := Ends.Real.done_le v
  have := hi.2
  unfold Proper at hv
  cases k with
  | chain _ =>
    simp only [Keyed.right, Setting.chain, h.coin [] []]
    refine congrArg _ (congrArg _ (congrArg₂ _ (if_congr Iff.rfl (List.map_congr_left fun n hn => ?_) rfl) (List.map_congr_left fun n hn => ?_)))
    · have := Ends.Real.starts_lt _ _ n hn
      rw [h.kit [] [] (by rw [done] at d; omega)]
    · rw [h.kit [] [] (by have := List.mem_range.1 hn; omega)]
  | seed b _ => simp only [Keyed.right, h.kit [] [] (show i.val < _ by omega)]
theorem right_iff {σ : Setting X.R} {s : Secrets X.R} {v : View p} {i : Fin 16} {j : p.Party} {k : X.Keyed} :
    k.Right C' σ s v i j ↔ k = k.right C' σ s v i j := by
  cases k <;> simp only [Keyed.Right, Keyed.right, Keyed.chain.injEq, Keyed.seed.injEq, true_and]
theorem gather_step {v : View p} (h : Agree v.list W W') (hV : Kept v.list V V') (hv : Proper v) (s : Secrets X.R) (c : List Chal) (j : p.Party) :
    (Label.step v).gather j (term C' (W'.setting c) (values key V') 0 s j (.step v)) =
      (Label.step v).gather j (term C' (W.setting c) (values key V) 0 s j (.step v)) := by
  have d := Ends.Real.done_le v
  unfold Proper at hv
  have coin := h.coin c c
  have toss : (values (R := X.R) key V').toss v.list.coin = (values key V).toss v.list.coin := by simp only [values, hV.1]
  have kit (i) (hi : i < v.list.positions.length) := h.kit c c hi
  have msk (i) (hi : i < v.list.positions.length) : (W'.setting c).masked C' v (values key V') i j = (W.setting c).masked C' v (values key V) i j := by
    simp only [Setting.masked, Setting.attempt, Setting.kit, Desk.setting, h.1, h.2 _ (item_at hi).1, h.2 _ (item_at hi).2, values,
      (hV.2.1 _ (mem_at hi)).1, (hV.2.1 _ (mem_at hi)).2]
  have bit (i) (hi : i < v.list.positions.length) : (values (R := X.R) key V').bit (position v i).kit = (values key V).bit (position v i).kit := by
    funext b; simp only [values, (hV.2.1 _ (mem_at hi)).2]
  simp only [Label.gather]
  refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext₂ fun i l => ?_))) <;>
    dsimp only <;> split <;> try rfl
  all_goals rename_i hh; simp only [term]
  · rw [coin, toss]
  · rw [msk _ (hh.2.trans_le hv)]
  · rw [kit _ (by omega), sum_congr rfl fun i hi => ?_]
    have := (mem_filter.1 hi).2.2
    rw [kit _ (by omega), msk _ (by omega)]
  · have := hh.1.2
    rw [kit _ (by omega), bit _ (by omega)]
theorem Agree.terms {v : View p} (h : Agree v.list W W') (hV : Kept v.list V V') (hv : Proper v) (s : Secrets X.R) (c : List Chal) (j : p.Party) :
    terms C' W' (values key V') s v c j = terms C' W (values key V) s v c j := by
  refine congrArg List.sum (List.map_congr_left fun l hl => congrArg _ ?_)
  rcases List.mem_cons.1 hl with rfl | hl
  · have e : W'.at' (some (.coin v.list.coin)) = W.at' (some (.coin v.list.coin)) := h.2 _ List.mem_cons_self
    simp only [Label.gather, term, Desk.setting, e, values, hV.1]
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hl
    exact gather_step (v := upTo v n) h hV ((((List.take_sublist n v.steps).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hv) s c j
theorem Agree.truth {x : Check p} {F : X.Front} (h : Agree x.v.list W (F.desk key)) (hV : Kept x.v.list V V') (hi : x.i.val < x.v.list.positions.length)
    (j : p.Party) : x.truth C' key F V' j = x.truthAt C' key W V j := by
  have e₀ : F.at' none = W.at' none := h.1
  have e₁ : F.at' (some (.attempt (position x.v x.i).attempt)) = W.at' (some (.attempt (position x.v x.i).attempt)) := h.2 _ (item_at hi).1
  simp only [Check.truth, Check.truthAt, placesAt, h.1, h.2 _ (item_at hi).1, e₀, e₁, (hV.2.1 _ (mem_at hi)).1]
/-- What a key needs at the end of the run it needed when it was tested. -/
theorem shows_back {v : View p} (hV : Kept v.list V V') (hv : Proper v) {i : ℕ} (hi : i < done v) {c c' : List Chal} (pre : c <+: c') (len : done v ≤ c.length)
    {B : Book p} {j : p.Party} {k : X.Keyed} (h : Shows C key V' v c' B i j k) : Shows C key V v c B i j k := by
  have d := Ends.Real.done_le v
  unfold Proper at hv
  obtain ⟨m, rfl⟩ := pre
  have t (n) (hn : n < done v) : TrueAt key V' v (c ++ m) n ↔ TrueAt key V v c n := by
    have := hV.2.1 _ (mem_at (v := v) (i := n) (by omega))
    simp only [TrueAt, this.1, this.2, List.getD_append _ _ _ _ (show n < c.length by omega)]
  have q (n) (hn : n < done v) : PassesAt V' v n ↔ PassesAt V v n := by
    simp only [PassesAt, (hV.2.1 _ (mem_at (v := v) (i := n) (by omega))).2]
  cases k with
  | chain _ => exact ⟨h.1.trans hV.1, fun n hn => ⟨(t n (by omega)).1 (h.2.1 n hn).1, mt (q n (by omega)).2 (h.2.1 n hn).2⟩,
      fun e n hn => (t n hn).1 (h.2.2 e n hn)⟩
  | seed b _ => exact ⟨h.1, h.2.1.trans hV.1, fun n hn => (t n hn).1 (h.2.2.1 n hn), fun n hn => mt (q n (by omega)).2 (h.2.2.2.1 n hn),
      (q i hi).symm.trans h.2.2.2.2⟩

/-! ## From a state to a later one -/
variable {s t u : X.State}
theorem later_refl (s : X.State) : Later s s :=
  ⟨fun _ h => h, subset_rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h,
    fun _ => subset_rfl, fun _ _ o h => ⟨o, h, rfl, List.prefix_rfl⟩⟩
theorem later_trans (h : Later s t) (h' : Later t u) : Later s u where
  key k e := h'.key k (h.key k e)
  made := h.made.trans h'.made
  names y m e := h'.names y m (h.names y m e)
  points a e := by
    obtain ⟨m, e'⟩ := Option.ne_none_iff_exists'.1 e
    rw [h'.points a (by rw [h.names _ m e']; simp), h.points a e]
  desk y m e := h'.desk y m (h.desk y m e)
  nonces a e := (h'.nonces a (h.made e)).trans (h.nonces a e)
  kits a e := (h'.kits a (h.made e)).trans (h.kits a e)
  coins a e := (h'.coins a (h.made e)).trans (h.coins a e)
  shifts x y e := h'.shifts x y (h.shifts x y e)
  called j := (h.called j).trans (h'.called j)
  seen j n o e := by
    obtain ⟨o', a, b, c⟩ := h.seen j n o e
    obtain ⟨o'', a', b', c'⟩ := h'.seen j n o' a
    exact ⟨o'', a', b'.trans b, c.trans c'⟩
variable {l : Listing p}
theorem agree_front (hs : Sane C key s) (h : Later s t) (hl : Laid s.2.1.desk l) : Agree l s.2.1.desk (t.1.desk key) := by
  have e (y) (hy : s.2.1.desk.named y ≠ none) : (t.1.desk key).at' y = s.2.1.desk.at' y := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 hy
    simp only [Desk.at', Front.desk, e, h.names y m (hs.desk y m e)]
  exact ⟨e _ hl.1, fun y hy => e _ (hl.2 y hy)⟩
theorem agree_desk (h : Later s t) (hl : Laid s.2.1.desk l) : Agree l s.2.1.desk t.2.1.desk := by
  have e (y) (hy : s.2.1.desk.named y ≠ none) : t.2.1.desk.at' y = s.2.1.desk.at' y := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 hy
    simp only [Desk.at', e, h.desk y m e]
  exact ⟨e _ hl.1, fun y hy => e _ (hl.2 y hy)⟩
theorem kept_of_laid (hs : Sane C key s) (h : Later s t) (hl : Laid s.2.1.desk l) : Kept l s.2.2 t.2.2 := by
  have m (y) (hy : y ∈ Item.coin l.coin :: l.items) : y ∈ s.2.1.desk.book.made := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (hl.2 y hy)
    exact hs.named y (by rw [hs.desk _ m e]; simp)
  exact ⟨h.coins _ (m _ List.mem_cons_self), fun x hx =>
    ⟨h.nonces _ (m _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))),
      h.kits _ (m _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩)))⟩, h.shifts⟩

end RobustTables.Sound.Unluck
