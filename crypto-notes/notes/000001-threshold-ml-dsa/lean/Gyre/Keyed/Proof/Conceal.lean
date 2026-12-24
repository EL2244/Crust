import Gyre.Keyed.Proof.ConcealRun
import Gyre.Keyed.Proof.ConcealUntil
/-! # Hidden keys are rarely guessed, and games 0 and 1 are near -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The link, the dealer's key or the half of a pad key that a logged input guesses. -/
def tagU (z : Seeds p.N π) (e : In p π × Prop) : Option ((Party p × Party p) × Key) := match e.1 with
  | .mask b K ct _ _ l _ => if b = false ∧ l ∉ p.C then (owner z l ct).map fun i => ((i, l), K) else none
  | _ => none
def tagK (e : In p π × Prop) : Option ((Fin p.procs × Party p) × Key) := match e.1 with
  | .kappa k sid i l | .half k sid i l | .tagKey k sid i l | .stream k sid i l =>
    if i ∈ p.C then none else (sid.2 i).bind fun n => if h : n < p.procs then some ((⟨n, h⟩, l), k) else none
  | _ => none
def tagP (e : In p π × Prop) : Option ((Batch p π × Party p × Party p) × Key) := match e.1 with
  | .pad k sid _ _ _ i l => some (if e.2 then (sid, l, i) else (sid, i, l), k)
  | _ => none
def tagT (e : In p π × Prop) : Option ((Batch p π × Party p × Party p) × Key) := match e.1 with
  | .tag k sid i l _ => some ((sid, i, l), k)
  | _ => none
def Matched (s : State p π) : In p π → Prop
  | .kappa _ sid i _ | .half _ sid i _ | .tagKey _ sid i _ | .stream _ sid i _ => (s.dealer sid i).isSome
  | _ => False
abbrev runFrom (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out)
    (E : Rho → Mat) (𝒜 : Player p π α) (T : Tab₂ p π) := lawWith (logged z keys ω enc Γ H E) 𝒜 (((Mem.start (p := p) (π := π)).1, T), [])
theorem sound_any (T : Tab₂ p π) : Sound z keys enc ((Mem.start (p := p) (π := π)).1, T) :=
  ⟨⟨fun _ _ h => by simp [Mem.start] at h, fun _ _ h => by simp [Reader.Signed, readerAt, Mem.start, Book.empty] at h⟩,
    fun _ _ h => by simp [Mem.start] at h⟩
theorem live_start (δ : Shift p π) : δ.Live (Mem.start (p := p) (π := π)).1 :=
  ⟨fun _ _ ⟨_, h, _⟩ => by simp [Mem.start] at h, fun _ _ _ ⟨⟨_, _⟩, h, _⟩ => by simpa [Mem.start] using (State.dealer_iff.1 h).2.1⟩
theorem back_none (δ : Shift p π) : back δ z (fun _ => none) = fun _ => none := by
  funext y; rcases y with y | y; rfl; cases y <;> rfl
theorem sum_counts {ι : Type} (tag : In p π × Prop → Option (ι × Key)) (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) (T) :
    ∑' i, mean (runFrom z keys ω enc Γ H E 𝒜 T) (fun r => ∑ a, ind (∃ e ∈ r.2.2, tag e = some (i, a))) ≤ Q := by
  rw [← mean_tsum]
  exact mean_le _ fun r hr => (count_le tag _).trans (by exact_mod_cast logged_length 𝒜 hQ _ r hr)
theorem le_div_of {a : ℝ≥0∞} {Q : ℕ} (h : 2 ^ 256 * a ≤ Q) : a ≤ Q / 2 ^ 256 :=
  (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).2 (mul_comm a _ ▸ h)

theorem links_rare (inj : Injective enc) (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) :
    (mean (unif (Party p → Party p → Key)) fun u => mean (runFrom { z with uniform := u } keys ω enc Γ H E 𝒜 fun _ => none) fun r =>
      ind (∃ i, ∃ e ∈ r.2.2, tagU z e = some (i, u i.1 i.2))) ≤ Q / 2 ^ 256 := by
  refine le_div_of ((mul_le_mul_right (mean_mono _ fun u _ => (mean_mono _ fun r _ => ind_exists_le _).trans (mean_tsum ..).le) _).trans ?_)
  rw [mean_tsum, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun i => per_index (fun d => Equiv.addRight (Pi.single i.1 (Pi.single i.2 d))) (fun u : Party p → Party p → Key => u i.1 i.2)
    (by simp) (fun u => runFrom { z with uniform := u } keys ω enc Γ H E 𝒜 fun _ => none)
    (fun a r => ∃ e ∈ r.2.2, tagU z e = some (i, a)) _ fun d u => ?_).trans ?_
  · let δ : Shift p π := ⟨Pi.single i.1 (Pi.single i.2 d), 0, 0, 0⟩
    have := shift_run (δ := δ) (z := { z with uniform := u }) (keys := keys) (ω := ω) (Γ := Γ) (H := H) (E := E) inj ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      (fun e => tagU z e = some (i, u i.1 i.2)) (fun _ _ => True) (fun _ _ => False) (fun _ _ _ _ => id) (fun _ _ h => h.elim)
      (fun m x h _ _ => h ⟨fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩) 𝒜 (T := fun _ => none) [] (sound_any _) (live_start δ)
    rw [back_none, show δ.drawn keys = keys from add_zero _] at this
    simp only [and_true] at this
    exact this
  · rw [← mean_tsum]
    exact mean_le _ fun u _ => sum_counts (tagU z) 𝒜 hQ _
theorem nth_add (a b : Keys p) : nth (a + b) = nth a + nth b := by
  funext n; simp only [nth, Pi.add_apply]; split <;> simp
theorem keys_rare (inj : Injective enc) (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) :
    (mean (unif (Keys p)) fun κ => mean (runFrom z (nth κ) ω enc Γ H E 𝒜 fun _ => none) fun r =>
      ind (∃ i, ∃ e ∈ r.2.2, tagK e = some (i, κ i.1 i.2) ∧ Matched r.2.1.1.state e.1)) ≤ Q / 2 ^ 256 := by
  refine le_div_of ((mul_le_mul_right (mean_mono _ fun u _ => (mean_mono _ fun r _ => ind_exists_le _).trans (mean_tsum ..).le) _).trans ?_)
  rw [mean_tsum, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun i => per_index (fun d => Equiv.addRight (Pi.single i.1 (Pi.single i.2 d))) (fun κ : Keys p => κ i.1 i.2)
    (by simp) (fun κ => runFrom z (nth κ) ω enc Γ H E 𝒜 fun _ => none)
    (fun a r => ∃ e ∈ r.2.2, tagK e = some (i, a)) _ fun d κ => ?_).trans ?_
  · let δ : Shift p π := ⟨0, nth (Pi.single i.1 (Pi.single i.2 d) : Keys p), 0, 0⟩
    let N (s : State p π) (x : In p π) := ∃ k sid j, (x = .kappa k sid j i.2 ∨ x = .half k sid j i.2 ∨ x = .tagKey k sid j i.2 ∨
      x = .stream k sid j i.2) ∧ sid.2 j = some i.1.val ∧ ∃ y ∈ s.procs[i.1.val]?, y.members.isSome ∧
        ¬ (y.party = j ∧ y.job = sid.1 ∧ y.members.map (·.1) = some sid.2)
    have := shift_run (δ := δ) (z := z) (keys := nth κ) (ω := ω) (Γ := Γ) (H := H) (E := E) inj ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      (fun e => tagK e = some (i, κ i.1 i.2)) Matched N ?_ ?_ ?_ 𝒜 (T := fun _ => none) [] (sound_any _) (live_start δ)
    · rw [back_none, show δ.seeds z = z from by simp [Shift.seeds, δ], show δ.drawn (nth κ) = nth (κ + _) from (nth_add ..).symm] at this
      exact this
    · rintro s s' x l ⟨k, sid, j, a, b, y, c, d, e⟩
      obtain ⟨y', f, g, h, -, -, m⟩ := l _ y c
      exact ⟨k, sid, j, a, b, y', f, (m d).1 ▸ d, by rw [g, h, (m d).1]; exact e⟩
    · rintro s x ⟨k, sid, j, a, b, y, c, -, e⟩ h
      have : (s.dealer sid j).isSome := by rcases a with rfl | rfl | rfl | rfl <;> exact h
      obtain ⟨⟨n, w⟩, hw⟩ := Option.isSome_iff_exists.1 this
      obtain ⟨a1, a2, a3⟩ := State.dealer_iff.1 hw
      obtain rfl : n = i.1.val := by simpa [a1] using b
      obtain rfl : w = y := by simpa [a2] using c
      exact e a3
    · intro m x dead closed hA
      obtain ⟨y, a, b, c⟩ : m.Revealed i.1 i.2 := by
        by_contra hr
        refine dead ⟨fun n l h => ?_, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
        simp only [δ, nth]
        split
        · by_cases e : (⟨n, ‹_›⟩ : Fin p.procs) = i.1
          · by_cases e' : l = i.2
            · exact (hr (e' ▸ e ▸ h)).elim
            · simp [e, e']
          · simp [e]
        · rfl
      have key {k sid j l} (t : (if j ∈ p.C then none else (Prod.snd sid j).bind fun n => if h : n < p.procs then
          some (((⟨n, h⟩ : Fin p.procs), l), k) else none) = some (i, κ i.1 i.2)) (o : ¬ m.Shown sid j l) : l = i.2 ∧ sid.2 j = some i.1.val ∧
          ∃ y ∈ m.state.procs[i.1.val]?, y.members.isSome ∧ ¬ (y.party = j ∧ y.job = sid.1 ∧ y.members.map (·.1) = some sid.2) := by
        split at t
        · cases t
        obtain ⟨n, hn, t⟩ := Option.bind_eq_some_iff.1 t
        split at t
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj t)
          exact ⟨rfl, hn, y, a, b, fun h => o ⟨(n, y), State.dealer_iff.2 ⟨hn, a, h⟩, c⟩⟩
        · cases t
      cases x with
      | kappa k sid j l => obtain ⟨rfl, h⟩ := key hA closed; exact ⟨k, sid, j, .inl rfl, h⟩
      | half k sid j l => obtain ⟨rfl, h⟩ := key hA closed; exact ⟨k, sid, j, .inr (.inl rfl), h⟩
      | tagKey k sid j l => obtain ⟨rfl, h⟩ := key hA closed; exact ⟨k, sid, j, .inr (.inr (.inl rfl)), h⟩
      | stream k sid j l => obtain ⟨rfl, h⟩ := key hA closed; exact ⟨k, sid, j, .inr (.inr (.inr rfl)), h⟩
      | _ => cases hA
  · rw [← mean_tsum]
    exact mean_le _ fun u _ => sum_counts tagK 𝒜 hQ _

/-- Game 1 with its log, as a program on the tables. -/
def hostLog (x : In p π ⊕ Move p π) (u : Mem p π × Log p π) : Tabs p π (Two In.Out (fun _ => Sent p π) x × Mem p π × Log p π) :=
  (fun r => (r.1, r.2, u.1.note x u.2)) <$> host 1 z keys ω enc Γ H E x u.1
theorem run_prog (𝒜 : Player p π α) (T) (φ : Log p π → Tab₂ p π → ℝ≥0∞) :
    mean (runFrom z keys ω enc Γ H E 𝒜 T) (fun r => φ r.2.2 r.2.1.2) = mean (lawWith (ro law₂) (𝒜.serve (hostLog (z := z) (keys := keys)
      (ω := ω) (enc := enc) (Γ := Γ) (H := H) (E := E)) (Mem.start.1, [])) T) fun r => φ r.1.2.2 r.2 := by
  rw [mean_lawWith_serve]
  exact abs_inv (fun u : Run p π => ((u.1.1, u.2), u.1.2)) (Inv := fun _ => True) (fun x u _ => by
    simp only [logged, under, hostLog, lawWith_map, PMF.map_comp]; rfl) (fun _ _ _ _ _ => trivial) 𝒜 trivial fun r => φ r.2.1.2 r.2.2
/-- The table with two halves set. -/
def preset (y y' : In p π ⊕ In p π) (v : Two In.Out In.Out y) (w : Two In.Out In.Out y') : Tab₂ p π :=
  @update _ _ (fun _ _ => propDecidable _) (@update _ _ (fun _ _ => propDecidable _) (fun _ => none) y (some v)) y' (some w)
theorem early_two (c : Tabs p π α) {y y'} (n : y ≠ y') (F : α → ℝ≥0∞) : mean (lawWith (ro law₂) c fun _ => none) (fun r => F r.1) =
    mean (law₂ y) fun v => mean (law₂ y') fun w => mean (lawWith (ro law₂) c (preset y y' v w)) fun r => F r.1 := by
  rw [ro_early law₂ y c _ rfl fun _ _ _ => rfl]
  exact mean_congr _ fun v _ => ro_early law₂ y' c _ (by simp [n.symm]) fun _ _ _ => rfl
theorem early_read (c : Tabs p π α) {y y'} (n : y ≠ y') (F : α → Two In.Out In.Out y → Two In.Out In.Out y' → Prop) :
    mean (lawWith (ro law₂) c fun _ => none) (fun r => ind (∃ v w, r.2 y = some v ∧ r.2 y' = some w ∧ F r.1 v w)) ≤
      mean (law₂ y) fun v => mean (law₂ y') fun w => mean (lawWith (ro law₂) c (preset y y' v w)) fun r => ind (F r.1 v w) := by
  have both (a : α) (T : Tab₂ p π) (v w) (e : T y = some v) (e' : T y' = some w) : mean (lawWith (ro law₂)
      (call y >>= fun v => call y' >>= fun w => pure (F a v w) : Tabs p π Prop) T) (fun r => ind r.1) = ind (F a v w) := by
    simp only [mean_lawWith_call_seq, ro_some _ e, ro_some _ e', mean_pure, mean_lawWith_pure]
  have := early_two (c >>= fun a => call y >>= fun v => call y' >>= fun w => pure (F a v w)) n ind
  simp only [mean_lawWith_seq _ _ c] at this
  refine le_trans (mean_mono _ fun r _ => ?_) (this.trans_le (mean_mono _ fun v _ => mean_mono _ fun w _ => mean_mono _ fun r hr => ?_))
  · by_cases h : ∃ v w, r.2 y = some v ∧ r.2 y' = some w ∧ F r.1 v w
    · obtain ⟨v, w, a, b, c⟩ := h
      rw [both _ _ v w a b, ind_pos c]; exact ind_le_one _
    · rw [ind_neg h]; exact zero_le
  · exact (both _ _ v w (table_grows _ hr (by simp [preset, n])) (table_grows _ hr (by simp [preset]))).le
theorem pads_rare (inj : Injective enc) (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) :
    (mean (runFrom z keys ω enc Γ H E 𝒜 fun _ => none) fun r => ind (∃ i : Batch p π × Party p × Party p, i.2.1 ≠ i.2.2 ∧
      ∃ a ∈ drawn keys i.1 i.2.1 i.2.2, ∃ b ∈ drawn keys i.1 i.2.2 i.2.1, ∃ v w : Key, r.2.1.2 (.inr (.half a i.1 i.2.1 i.2.2)) = some v ∧
        r.2.1.2 (.inr (.half b i.1 i.2.2 i.2.1)) = some w ∧ ∃ e ∈ r.2.2, tagP e = some (i, v + w))) ≤ Q / 2 ^ 256 := by
  refine le_div_of ((mul_le_mul_right ((mean_mono _ fun r _ => ind_exists_le _).trans (mean_tsum ..).le) _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun ⟨sid, i, l⟩ => ?_).trans (sum_counts (z := z) (keys := keys) (ω := ω) (enc := enc) (Γ := Γ) (H := H)
    (E := E) tagP 𝒜 hQ fun _ => none)
  by_cases h : i ≠ l ∧ (drawn keys sid i l).isSome ∧ (drawn keys sid l i).isSome
  swap
  · rw [(mean_ind_eq_zero ..).2 fun r _ ⟨a, b, c, d, e, _⟩ => h ⟨a, by simp [show _ = _ from c], by simp [show _ = _ from e]⟩]; simp
  obtain ⟨n, ha, hb⟩ := h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
  have ne : (.inr (.half a sid i l) : In p π ⊕ In p π) ≠ .inr (.half b sid l i) := by simp [n]
  simp only [ha, hb, Option.mem_def, Option.some.injEq, exists_eq_left', n, ne_eq, not_false_eq_true, true_and]
  rw [run_prog 𝒜 _ fun L T => ind (∃ v w : Key, T (.inr (.half a sid i l)) = some v ∧ T (.inr (.half b sid l i)) = some w ∧
      ∃ e ∈ L, tagP e = some ((sid, i, l), v + w)),
    run_prog 𝒜 _ fun L _ => ∑ k, ind (∃ e ∈ L, tagP e = some ((sid, i, l), k)),
    early_two _ ne fun r : α × Mem p π × Log p π => ∑ k, ind (∃ e ∈ r.2.2, tagP e = some ((sid, i, l), k))]
  refine (mul_le_mul_right (early_read _ ne fun (r : α × Mem p π × Log p π) (v w : Key) =>
    ∃ e ∈ r.2.2, tagP e = some ((sid, i, l), v + w)) _).trans ?_
  rw [mean_comm (law₂ (.inr (.half a sid i l))), mean_comm (law₂ (.inr (.half a sid i l))), ← mean_mul]
  refine mean_mono _ fun (w : Key) _ => ?_
  simp only [← run_prog 𝒜 _ fun L _ => ∑ k, ind (∃ e ∈ L, tagP e = some ((sid, i, l), k))]
  rw [show law₂ (.inr (.half a sid i l) : In p π ⊕ In p π) = unif Key from rfl]
  refine per_index (Ω := Key) (fun d => Equiv.addRight d) (· + w) (fun d v => add_right_comm v d w) (fun v : Key => runFrom z keys ω enc Γ H E 𝒜 (preset (.inr (.half a sid i l)) (.inr (.half b sid l i)) v w))
    (fun k r => ∃ e ∈ r.2.2, tagP e = some ((sid, i, l), k)) _ fun d v => ?_
  rw [← run_prog 𝒜 _ fun L _ => ind (∃ e ∈ L, tagP e = some ((sid, i, l), v + w))]
  let δ : Shift p π := ⟨0, 0, fun s c e => if (s, c, e) = (sid, i, l) then d else 0, 0⟩
  have D0 (s c e) : δ.D s c e = 0 := by simp [Shift.D, δ]
  have bk : back δ z (preset (.inr (.half a sid i l)) (.inr (.half b sid l i)) (v + d : Key) w) = preset (.inr (.half a sid i l)) (.inr (.half b sid l i)) v w := by
    funext y
    by_cases h1 : y = .inr (.half a sid i l)
    · subst h1; simp only [back]; rw [D0, add_zero]; simp [preset, ne, δ]
    by_cases h2 : y = .inr (.half b sid l i)
    · subst h2; simp only [back]; rw [D0, add_zero]; simp [preset, δ, n.symm]
    rw [back_congr δ z (T := fun _ => none), back_none]
    · simp [preset, h1, h2]
    · have m1 : moved δ z y ≠ .inr (.half a sid i l) := fun e => h1 (moved_inj δ z (e.trans (by simp [moved, D0])))
      have m2 : moved δ z y ≠ .inr (.half b sid l i) := fun e => h2 (moved_inj δ z (e.trans (by simp [moved, D0])))
      simp [preset, m1, m2]
  have := shift_run (δ := δ) (z := z) (keys := keys) (ω := ω) (Γ := Γ) (H := H) (E := E) inj ⟨fun s c e h => if_neg fun k => by
      cases k; exact h.elim (drawn_honest ha) (drawn_honest hb), fun _ _ _ _ => rfl⟩
    (fun e => tagP e = some ((sid, i, l), v + w)) (fun _ _ => True) (fun _ _ => False) (fun _ _ _ _ => id) (fun _ _ h => h.elim)
    (fun m x dead closed hA => ?_) 𝒜 (T := preset (.inr (.half a sid i l)) (.inr (.half b sid l i)) (v + d : Key) w) [] (sound_any _) (live_start δ)
  · rw [bk, show δ.drawn keys = keys from add_zero _, show δ.seeds z = z from by simp [Shift.seeds, δ]] at this
    simp only [and_true] at this
    exact this
  · have sh : m.Shown sid i l := by
      by_contra hs
      exact dead ⟨fun _ _ _ => rfl, fun s c e h => ⟨if_neg fun k => by cases k; exact hs h, rfl⟩⟩
    cases x with
    | pad k s V G u c e =>
      have hA := congrArg Prod.fst (Option.some.inj hA)
      by_cases h : m.First (.pad k s V G u c e)
      · cases (if_pos h).symm.trans hA; exact closed ⟨h, sh⟩
      · cases (if_neg h).symm.trans hA; exact h sh
    | _ => cases hA
theorem early_one (c : Tabs p π α) (y) (F : α → Two In.Out In.Out y → Prop) :
    mean (lawWith (ro law₂) c fun _ => none) (fun r => ind (∃ v, r.2 y = some v ∧ F r.1 v)) ≤ mean (law₂ y) fun v =>
      mean (lawWith (ro law₂) c (@update _ _ (fun _ _ => propDecidable _) (fun _ => none) y (some v))) fun r => ind (F r.1 v) := by
  have one (a : α) (T : Tab₂ p π) (v) (e : T y = some v) : mean (lawWith (ro law₂)
      (call y >>= fun v => pure (F a v) : Tabs p π Prop) T) (fun r => ind r.1) = ind (F a v) := by
    simp only [mean_lawWith_call_seq, ro_some _ e, mean_pure, mean_lawWith_pure]
  have := ro_early law₂ y (c >>= fun a => call y >>= fun v => pure (F a v)) (fun _ => none) rfl (φ := fun r => ind r.1) fun _ _ _ => rfl
  simp only [mean_lawWith_seq _ _ c] at this
  refine le_trans (mean_mono _ fun r _ => ?_) (this.trans_le (mean_mono _ fun v _ => mean_mono _ fun r hr => ?_))
  · by_cases h : ∃ v, r.2 y = some v ∧ F r.1 v
    · obtain ⟨v, a, c⟩ := h
      rw [one _ _ v a, ind_pos c]; exact ind_le_one _
    · rw [ind_neg h]; exact zero_le
  · exact (one _ _ v (table_grows _ hr (by simp))).le
theorem tags_rare (inj : Injective enc) (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) :
    (mean (runFrom z keys ω enc Γ H E 𝒜 fun _ => none) fun r => ind (∃ i : Batch p π × Party p × Party p,
      ∃ a ∈ drawn keys i.1 i.2.1 i.2.2, ∃ v : Key, r.2.1.2 (.inr (.tagKey a i.1 i.2.1 i.2.2)) = some v ∧
        ∃ e ∈ r.2.2, tagT e = some (i, v))) ≤ Q / 2 ^ 256 := by
  refine le_div_of ((mul_le_mul_right ((mean_mono _ fun r _ => ind_exists_le _).trans (mean_tsum ..).le) _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun ⟨sid, i, l⟩ => ?_).trans (sum_counts (z := z) (keys := keys) (ω := ω) (enc := enc) (Γ := Γ) (H := H)
    (E := E) tagT 𝒜 hQ fun _ => none)
  cases ha : drawn keys sid i l with
  | none => simp
  | some a =>
  let y : In p π ⊕ In p π := .inr (.tagKey a sid i l)
  let set (v : Key) : Tab₂ p π := @update _ _ (fun _ _ => propDecidable _) (fun _ => none) y (some v)
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  rw [run_prog 𝒜 _ fun L T => ind (∃ v : Key, T y = some v ∧ ∃ e ∈ L, tagT e = some ((sid, i, l), v)),
    run_prog 𝒜 _ fun L _ => ∑ k, ind (∃ e ∈ L, tagT e = some ((sid, i, l), k)), ro_early law₂ y _ (fun _ => none) rfl
      (φ := fun r : (α × Mem p π × Log p π) × _ => ∑ k, ind (∃ e ∈ r.1.2.2, tagT e = some ((sid, i, l), k))) fun _ _ _ => rfl]
  refine (mul_le_mul_right (early_one _ y fun (r : α × Mem p π × Log p π) (v : Key) =>
    ∃ e ∈ r.2.2, tagT e = some ((sid, i, l), v)) _).trans ?_
  simp only [← run_prog 𝒜 _ fun L _ => ∑ k, ind (∃ e ∈ L, tagT e = some ((sid, i, l), k))]
  rw [show law₂ y = unif Key from rfl]
  refine per_index (Ω := Key) (fun d => Equiv.addRight d) id (fun _ _ => rfl) (fun v : Key => runFrom z keys ω enc Γ H E 𝒜 (set v))
    (fun k r => ∃ e ∈ r.2.2, tagT e = some ((sid, i, l), k)) _ fun d v => ?_
  rw [← run_prog 𝒜 _ fun L _ => ind (∃ e ∈ L, tagT e = some ((sid, i, l), v))]
  let δ : Shift p π := ⟨0, 0, 0, fun s c e => if (s, c, e) = (sid, i, l) then d else 0⟩
  have D0 (s c e) : δ.D s c e = 0 := by simp [Shift.D, δ]
  have bk : back δ z (set (v + d)) = set v := by
    funext w
    by_cases h1 : w = y
    · subst h1; simp only [back, y]; rw [D0, add_zero]; simp [set, y, δ]
    rw [back_congr δ z (T := fun _ => none), back_none]
    · simp [set, h1]
    · have m1 : moved δ z w ≠ y := fun e => h1 (moved_inj δ z (e.trans (by simp [moved, D0, y])))
      simp [set, m1]
  have := shift_run (δ := δ) (z := z) (keys := keys) (ω := ω) (Γ := Γ) (H := H) (E := E) inj ⟨fun _ _ _ _ => rfl,
      fun s c e h => if_neg fun k => by cases k; exact drawn_honest ha h⟩
    (fun e => tagT e = some ((sid, i, l), v)) (fun _ _ => True) (fun _ _ => False) (fun _ _ _ _ => id) (fun _ _ h => h.elim)
    (fun m x dead closed hA => ?_) 𝒜 (T := set (v + d)) [] (sound_any _) (live_start δ)
  · rw [bk, show δ.drawn keys = keys from add_zero _, show δ.seeds z = z from by simp [Shift.seeds, δ]] at this
    simp only [and_true] at this
    exact this
  · have sh : m.Shown sid i l := by
      by_contra hs
      exact dead ⟨fun _ _ _ => rfl, fun s c e h => ⟨rfl, if_neg fun k => by cases k; exact hs h⟩⟩
    cases x with
    | tag => cases hA; exact closed sh
    | _ => cases hA
theorem guessRare : GuessRare := by
  intro p π z ω enc Γ H E α 𝒜 Q inj hQ
  let U (u : Party p → Party p → Key) (r : α × Run p π) := ∃ i, ∃ e ∈ r.2.2, tagU z e = some (i, u i.1 i.2)
  let K (κ : Keys p) (r : α × Run p π) := ∃ i, ∃ e ∈ r.2.2, tagK e = some (i, κ i.1 i.2) ∧ Matched r.2.1.1.state e.1
  let P (keys : ℕ → Party p → Key) (r : α × Run p π) := ∃ i : Batch p π × Party p × Party p, i.2.1 ≠ i.2.2 ∧
    ∃ a ∈ drawn keys i.1 i.2.1 i.2.2, ∃ b ∈ drawn keys i.1 i.2.2 i.2.1, ∃ v w : Key, r.2.1.2 (.inr (.half a i.1 i.2.1 i.2.2)) = some v ∧
      r.2.1.2 (.inr (.half b i.1 i.2.2 i.2.1)) = some w ∧ ∃ e ∈ r.2.2, tagP e = some (i, v + w)
  let G (keys : ℕ → Party p → Key) (r : α × Run p π) := ∃ i : Batch p π × Party p × Party p, ∃ a ∈ drawn keys i.1 i.2.1 i.2.2,
    ∃ v : Key, r.2.1.2 (.inr (.tagKey a i.1 i.2.1 i.2.2)) = some v ∧ ∃ e ∈ r.2.2, tagT e = some (i, v)
  have split (u) (κ : Keys p) : mean (lawWith (hostAt { z with uniform := u } (nth κ) ω enc Γ H E 1) 𝒜 Mem.start)
      (fun r => ind (Guessed { z with uniform := u } (nth κ) r.2)) ≤
      mean (runFrom { z with uniform := u } (nth κ) ω enc Γ H E 𝒜 fun _ => none) (fun r => ind (U u r)) +
      mean (runFrom { z with uniform := u } (nth κ) ω enc Γ H E 𝒜 fun _ => none) (fun r => ind (K κ r)) +
      mean (runFrom { z with uniform := u } (nth κ) ω enc Γ H E 𝒜 fun _ => none) (fun r => ind (P (nth κ) r)) +
      mean (runFrom { z with uniform := u } (nth κ) ω enc Γ H E 𝒜 fun _ => none) fun r => ind (G (nth κ) r) := by
    rw [← mean_add, ← mean_add, ← mean_add, ← abs_inv (fun u : Run p π => u.1) (Inv := fun _ => True) (h := logged _ _ ω enc Γ H E) (fun x u _ => by
      simp only [logged, PMF.map_comp]; exact PMF.map_id _) (fun _ _ _ _ _ => trivial) 𝒜 (s := (Mem.start, [])) trivial]
    refine mean_mono _ fun r hr => ?_
    have w := lawWith_inv (Inv := fun v : Run p π => Within { z with uniform := u } (nth κ) v.2 v.1.2) within_step 𝒜
      (fun _ h => (h rfl).elim) r hr
    refine (ind_mono (p' := ((U u r ∨ K κ r) ∨ P (nth κ) r) ∨ G (nth κ) r) fun ⟨x, mine, hx⟩ => ?_).trans
      ((ind_or_le ..).trans (add_le_add_left ((ind_or_le ..).trans (add_le_add_left (ind_or_le ..) _)) _))
    have keyed {k} {sid : Batch p π} {i l} (h : drawn (nth κ) sid i l = some k) : ∃ j : Fin p.procs × Party p, (if i ∈ p.C then none else
        (Prod.snd sid i).bind fun n => if h : n < p.procs then some (((⟨n, h⟩ : Fin p.procs), l), k) else none) = some (j, κ j.1 j.2) := by
      have hi := drawn_honest h
      simp only [drawn, if_neg hi, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at h
      obtain ⟨n, ⟨a, b⟩, rfl⟩ := h
      exact ⟨(⟨n, b⟩, l), by simp [hi, a, b, nth]⟩
    rcases w x hx with ⟨c, hc⟩ | h
    · cases x with
      | mask b K ct sid i l κ =>
        obtain ⟨rfl, hl, hK⟩ := mine
        have e : uniformKey p.C True { z with uniform := u } l ct = (owner z l ct).map (u · l) := by
          simp only [uniformKey, owner]; congr 2; funext i; exact decide_eq_decide.2 Iff.rfl
        obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 (e.symm.trans hK)
        exact .inl (.inl (.inl ⟨(j, l), _, hc, by simp [tagU, hl, a]⟩))
      | tag k sid i l y => obtain ⟨a, ha, e⟩ := mine; exact .inr ⟨(sid, i, l), a, ha, k, e, _, hc, rfl⟩
      | pad k sid V G v i l =>
        obtain ⟨n, a, ha, b, hb, s, t, e1, e2, rfl⟩ := mine
        by_cases h : c
        · exact .inl (.inr ⟨(sid, l, i), n.symm, b, hb, a, ha, t, s, e2, e1, _, hc, by simp [tagP, h, add_comm]⟩)
        · exact .inl (.inr ⟨(sid, i, l), n, a, ha, b, hb, s, t, e1, e2, _, hc, by simp [tagP, h]⟩)
      | deal => exact mine.elim
      | coin => exact mine.elim
      | _ => obtain ⟨j, hj⟩ := keyed mine.1; exact .inl (.inl (.inr ⟨j, _, hc, hj, mine.2⟩))
    · cases x with
      | pad k sid V G v i l =>
        obtain ⟨n, a, ha, b, hb, s, t, e1, e2, rfl⟩ := mine
        obtain ⟨s', t', f1, f2, f3⟩ := h n a ha b hb
        rw [e1] at f1; rw [e2] at f2; cases f1; cases f2; exact (f3 rfl).elim
      | tag k sid i l y =>
        obtain ⟨a, ha, e⟩ := mine
        obtain ⟨s, f1, f2⟩ := h a ha
        rw [e] at f1; cases f1; exact (f2 rfl).elim
      | mask => exact (h mine).elim
      | deal => exact mine.elim
      | coin => exact mine.elim
      | _ => exact (h mine.1).elim
  refine (mean_mono _ fun u _ => mean_mono _ fun κ _ => split u κ).trans ?_
  simp only [mean_add]
  rw [mean_comm, show (4 * Q / 2 ^ 256 : ℝ≥0∞) = Q / 2 ^ 256 + Q / 2 ^ 256 + Q / 2 ^ 256 + Q / 2 ^ 256 by
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]; congr 1; ring]
  exact add_le_add (add_le_add (add_le_add (mean_le _ fun κ _ => links_rare inj 𝒜 hQ) (mean_le _ fun u _ => keys_rare inj 𝒜 hQ))
    (mean_le _ fun u _ => mean_le _ fun κ _ => pads_rare inj 𝒜 hQ)) (mean_le _ fun u _ => mean_le _ fun κ _ => tags_rare inj 𝒜 hQ)

theorem wins_eq (g NG N) (𝒜 : Adversary p π) : wins g enc Γ H E NG N 𝒜 = (mean (Env.closed.law (seeds π)) fun z =>
    mean (unif (Keys p)) fun κ => mean (unif (Coins p)) fun ω => mean (lawWith (hostAt z (nth κ) ω enc Γ H E g) (𝒜 z.public) Mem.start)
      fun r => ind (Wins H E NG N r.1 r.2.1.state)).toReal := by
  refine congrArg ENNReal.toReal ?_
  rw [← mean_ind_true, Env.mean_law, Env.mean_law]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_seq]
  refine mean_congr _ fun ⟨z, _⟩ _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun κ _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun ω _ => ?_
  rw [mean_lawWith_sample_seq, Env.mean_law]
  simp only [mean_lawWith_pure, Env.random, mean_pure]
  exact mean_lawWith_serve (ro law₂) (host g z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (Wins H E NG N r.1.1 r.1.2.state)
/-- The uniform link keys may be drawn again. -/
theorem seeds_again {n : ℕ} (F : Seeds n π → ℝ≥0∞) : mean (Env.closed.law (seeds π)) F =
    mean (Env.closed.law (seeds π)) fun z => mean (unif (Fin n → Fin n → Key)) fun u => F { z with uniform := u } := by
  simp only [Env.mean_law, seeds, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_const]
theorem conceals_any (inj : Injective enc) (NG N) (𝒜 : Adversary p π) {Q} (hQ : ∀ k, (𝒜 k).Calls Sum.isLeft Q) :
    wins 0 enc Γ H E NG N 𝒜 ≤ wins 1 enc Γ H E NG N 𝒜 + 4 * Q / 2 ^ 256 := by
  rw [wins_eq, wins_eq]
  have one (g : Seeds p.N π → Keys p → Coins p → ℝ≥0∞) (h : ∀ z κ ω, g z κ ω ≤ 1) : (mean (Env.closed.law (seeds π)) fun z =>
      mean (unif (Keys p)) fun κ => mean (unif (Coins p)) fun ω => g z κ ω) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => h ..
  refine toReal_le_add_ofReal (one _ fun _ _ _ => mean_ind_le_one ..) (by positivity) ?_
  have step (z : Seeds p.N π) (κ : Keys p) (ω) := ((two_tables z enc Γ H E κ ω (𝒜 z.public) fun a s => ind (Wins H E NG N a s)).trans
    (mean_lawWith_serve (ro law₂) (host 0 z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (Wins H E NG N r.1.1 r.1.2.state))).symm.trans_le
    (untilGuess p π z κ ω enc Γ H E _ (𝒜 z.public) (fun a s => ind (Wins H E NG N a s)) inj fun _ _ => ind_le_one _)
  refine (mean_mono _ fun z _ => mean_mono _ fun κ _ => mean_mono _ fun ω _ => step z κ ω).trans ?_
  simp only [mean_add]
  gcongr
  rw [seeds_again, show ENNReal.ofReal (4 * Q / 2 ^ 256) = 4 * Q / 2 ^ 256 by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]; simp]
  refine mean_le _ fun z _ => ?_
  simp only [mean_comm (unif (Keys p)) (unif (Coins p))]
  rw [mean_comm]
  exact mean_le _ fun ω _ => guessRare p π z ω enc Γ H E _ (𝒜 z.public) Q inj (hQ _)
theorem conceals (Γ : Suite) : Conceals Γ := fun _ _ _ _ _ 𝒜 NG N _ _ _ _ _ inj c _ => conceals_any inj NG N 𝒜 fun k => (c k).1
end Gyre.Keyed
