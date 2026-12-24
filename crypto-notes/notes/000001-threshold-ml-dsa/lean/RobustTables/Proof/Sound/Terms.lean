import RobustTables.Proof.Sound.Steps
import RobustTables.Proof.After.Trail

/-! # Progress: the terms of a list, place by place -/
noncomputable section
namespace RobustTables.Sound
namespace Terms
open Common Common.KeyOnly Common.Negacyclic SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm After
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {ε : ℝ}

/-! ## Sums over the labels of a list -/
/-- The entries of one value for each label, at their places. -/
def whole (v : View p) (G : (l : Label p) → l.Msg X.R) : X.Opens := ((trail v).map fun l => spread l (kept l (G l))).sum
theorem whole_eq (v : View p) (G : (l : Label p) → l.Msg X.R) : whole v G = spread (.list v.list) (G (.list v.list)) +
    ∑ n ∈ (List.range' 1 v.steps.length).toFinset, spread (.step (upTo v n)) (Sums.keep (upTo v n) (G (.step (upTo v n)))) := by
  rw [whole, trail, List.map_cons, List.sum_cons, List.map_map, List.sum_toFinset _ List.nodup_range']
  rfl
theorem sum_gathered (v : View p) (S : Finset p.Party) (G : p.Party → (l : Label p) → Finset p.Party → l.Msg X.R) :
    ∑ j ∈ S, gathered j v (G j) = whole v fun l => ∑ j ∈ S, G j l v.list.signers := by
  simp only [gathered_eq]
  rw [← list_sum_sum]
  exact congrArg List.sum (List.map_congr_left fun l _ => (map_sum ((spreadHom l).comp (kept l)) _ _).symm)
theorem mem_steps {v : View p} {n : ℕ} : n ∈ (List.range' 1 v.steps.length).toFinset ↔ 1 ≤ n ∧ n ≤ v.steps.length := by
  rw [List.mem_toFinset, List.mem_range'_1]; omega
theorem sent_eq (v : View p) : sent v = upon v (v.steps.length - 1 - 1) := by rw [← sent_upTo v le_rfl, upTo_all]
theorem done_before {v : View p} {n : ℕ} (h : n < v.steps.length) : done (upTo v n) ≤ sent v := by
  rw [done_upTo v h.le, sent_eq]; exact upon_mono v (by omega)
theorem done_upTo_le {v : View p} {n : ℕ} (h : n ≤ v.steps.length) : done (upTo v n) ≤ done v := by
  rw [done_upTo v h, done_eq]; exact upon_mono v (by omega)
theorem steps_pos {v : View p} (h : 0 < done v) : 1 ≤ v.steps.length := by
  by_contra z
  have : v.steps = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [done, this] at h
/-- An entry that the last request alone can hold. -/
theorem whole_last {A : Type} [AddCommMonoid A] (φ : X.Opens →+ A) {v : View p} (G : (l : Label p) → l.Msg X.R) (n : ℕ) (a : 1 ≤ n) (b : n ≤ v.steps.length)
    (h0 : ∀ m, φ (m, 0) = 0) (h : ∀ m, 1 ≤ m → m ≤ v.steps.length → m ≠ n → ∀ x, φ (spread (.step (upTo v m)) (Sums.keep (upTo v m) x)) = 0) :
    φ (whole v G) = φ (spread (.step (upTo v n)) (Sums.keep (upTo v n) (G (.step (upTo v n))))) := by
  rw [whole_eq, map_add, map_sum, sum_eq_single_of_mem n (mem_steps.2 ⟨a, b⟩) fun m hm ne => h m (mem_steps.1 hm).1 (mem_steps.1 hm).2 ne _]
  exact (congrArg (· + _) (h0 _)).trans (zero_add _)
variable {v : View p} (G : (l : Label p) → l.Msg X.R)
theorem whole_list : (whole v G).1 = G (.list v.list) := by
  rw [whole_eq, Prod.fst_add, Prod.fst_sum]; exact (congrArg₂ _ rfl (sum_eq_zero fun _ _ => rfl)).trans (add_zero _)
theorem whole_mask {i : Fin 16} (h : i.val < (v.steps.map (·.2)).sum) :
    ∃ u : View p, u.list = v.list ∧ (whole v G).2.2.1 i = (G (.step u) : Terms X.R).2.1 i := by
  have top : upon v v.steps.length = (v.steps.map (·.2)).sum := by rw [upon, List.take_length]
  have ex : ∃ k, i.val < upon v k := ⟨_, top ▸ h⟩
  have hk : i.val < upon v (Nat.find ex) := Nat.find_spec ex
  have le : Nat.find ex ≤ v.steps.length := Nat.find_min' ex (top ▸ h)
  have low (m) (hm : m < Nat.find ex) : upon v m ≤ i := not_lt.1 (Nat.find_min ex hm)
  generalize Nat.find ex = k at hk le low
  have pos : 1 ≤ k := by
    by_contra z
    obtain rfl : k = 0 := by omega
    simp [upon] at hk
  have mk (m) (b : m ≤ v.steps.length) : Masked (upTo v m) i ↔ upon v (m - 1) ≤ i ∧ i < upon v m := by rw [Masked, done_upTo v b]; rfl
  refine ⟨upTo v k, rfl, (whole_last (.mk' (fun x : X.Opens => x.2.2.1 i) fun _ _ => rfl) G k pos le (fun _ => rfl) fun m a b ne x => ?_).trans ?_⟩
  · refine if_neg fun z => ?_
    obtain ⟨z1, z2⟩ := (mk m b).1 z
    rcases lt_or_gt_of_ne ne with lt | lt
    · have := low m lt; omega
    · have := upon_mono v (show k ≤ m - 1 by omega); omega
  · exact if_pos ((mk k le).2 ⟨low _ (by omega), hk⟩)
theorem whole_gate (h : sent v = 0) (h' : 0 < done v) {l : p.Party} (hl : l ∈ v.list.signers) : (whole v G).2.1 l = (G (.step v) : Terms X.R).1 l := by
  refine (whole_last (.mk' (fun x : X.Opens => x.2.1 l) fun _ _ => rfl) G _ (steps_pos h') le_rfl (fun _ => rfl) fun m a b ne x => ?_).trans ?_
  · refine if_neg fun z => ?_
    have := done_before (lt_of_le_of_ne b ne); have := z.2.1; omega
  · rw [upTo_all]; exact if_pos ⟨h, h', hl⟩
theorem whole_guard (h : sent v < done v) {i : Fin 16} (hi : i.val = sent v) {l : p.Party} (hl : l ∈ keepers v.list.signers) :
    (whole v G).2.2.2.1 i l = (G (.step v) : Terms X.R).2.2.1 l := by
  refine (whole_last (.mk' (fun x : X.Opens => x.2.2.2.1 i l) fun _ _ => rfl) G _ (steps_pos (by omega)) le_rfl (fun _ => rfl) fun m a b ne x => ?_).trans ?_
  · show (if i.val = sent (upTo v m) then (Sums.keep (upTo v m) x).2.2.1 else 0) l = 0
    split_ifs with e
    · refine if_neg fun z => ?_
      have := done_before (lt_of_le_of_ne b ne); have := z.1; omega
    · rfl
  · rw [upTo_all]
    show (if i.val = sent v then (Sums.keep v (G (.step v))).2.2.1 else 0) l = _
    rw [if_pos hi]; exact if_pos ⟨h, hl⟩
theorem whole_body {i : Fin 16} (h : Released v i) {l : p.Party} (hl : l ∈ v.list.signers) :
    (whole v G).2.2.2.2 i l = (G (.step v) : Terms X.R).2.2.2 i l := by
  refine (whole_last (.mk' (fun x : X.Opens => x.2.2.2.2 i l) fun _ _ => rfl) G _ (steps_pos (by have := h.2; omega)) le_rfl (fun _ => rfl)
    fun m a b ne x => ?_).trans ?_
  · refine if_neg fun z => ?_
    have := done_before (lt_of_le_of_ne b ne); have := z.1.2; have := h.1; omega
  · rw [upTo_all]; exact if_pos ⟨h, hl⟩
theorem whole_shut {i : Fin 16} (h : done v ≤ i) : (whole v G).2.2.2.2 i = 0 := by
  funext l
  have e := map_add (AddMonoidHom.mk' (fun x : X.Opens => x.2.2.2.2 i l) fun _ _ => rfl)
  rw [whole_eq]
  refine (e _ _).trans ?_
  rw [map_sum, sum_eq_zero fun m hm => ?_]
  · exact zero_add _
  · refine if_neg fun z => ?_
    have := done_upTo_le (mem_steps.1 hm).2; have := z.1.2; omega

/-! ## The sums under one label -/
theorem passes_cell (κ : Kit p.seeds) (D : Fp) : κ.Passes .three (cellOf p D).val ↔ κ.Passes .three (index p.seeds D) := by
  have : ((cellOf p D).val : ℤ) = index p.seeds D % 128 := by simp only [cellOf, Fin.val_ofNat]; omega
  simp only [Kit.Passes, this, Row.cells, Row.k₀]
  omega
section
variable (hR : X.R.Ok ε) (hf : #C' = p.f) (key : Key) (W : Desk X.R) (V : Vault p) (s : Secrets X.R) (chals : List Chal)
/-- The true number of a position. -/
def number (u : View p) (i : ℕ) : Fp := statistic key.2 (V.nonces (position u i).attempt) (chals.getD i 0) + (V.kits (position u i).kit).mask
include hR in
theorem shares_number (u : View p) (i : ℕ) :
    X.R.ptsL.Shares 0 Set.univ #C' ((W.setting chals).masked C' u (values key V) i) (X.R.up (number key V chals u i)) := by
  have e : (⟨W.setting chals, values key V, 0, 0⟩ : Job X.R).number u i = number key V chals u i := by
    simp only [Job.number, Desk.setting, values, number, statistic]
    push_cast
    simp only [mul_sum, mul_left_comm]
  exact e ▸ Sums.shares_masked ⟨W.setting chals, values key V, 0, 0⟩ hR u i
variable {S : Finset p.Party} (hS : #S = p.T)
include hR hf hS
theorem sum_list (l : Listing p) : ∑ j ∈ S, term C' (W.setting chals) (values key V) 0 s j (.list l) S = X.R.enc (V.coins l.coin) := by
  have big : #C' < #S := by have := hR.majority; omega
  have k (x y) := (Points.shares_fill (π := X.R.ptsK) hR.zero.1 Set.univ C' x y).interpolate (Set.subset_univ _) big
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; exact k _ _
  · rw [Prod.snd_sum]; exact k _ _
theorem sum_mask (u : View p) (i : Fin 16) :
    (∑ j ∈ S, term C' (W.setting chals) (values key V) 0 s j (.step u) S : Terms X.R).2.1 i = number key V chals u i := by
  have := hR.majority
  simp only [term, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, ← map_sum]
  rw [(shares_number hR key W V chals u i).interpolate (Set.subset_univ _) (by omega), hR.back]
theorem sum_gate (u : View p) (h : u.toss = V.coins u.list.coin) (l : p.Party) :
    (∑ j ∈ S, term C' (W.setting chals) (values key V) 0 s j (.step u) S : Terms X.R).1 l = ((W.setting []).coin u).gateKey C' s.1 l := by
  have big : 2 * #C' < #S := by have := hR.majority; omega
  have k (x y) : X.R.ptsK.Shares 0 Set.univ #C' (X.R.ptsK.fill 0 C' x y) x := Points.shares_fill hR.zero.1 _ _ _ _
  simp only [term, Prod.fst_sum, Finset.sum_apply]
  refine (((((k _ _).mono (by omega)).add ((k _ _).mul_two ((k _ _).sub_const _))).add
    ((k _ _).mul_two ((k _ _).sub_const _))).interpolate (Set.subset_univ _) big).trans ?_
  simp only [values, h, sub_self, mul_zero, add_zero]
  rfl
theorem sum_guard (u : View p) (h : ∀ k < done u, reported u k = number key V chals u k) (l : p.Party) :
    (∑ j ∈ S, term C' (W.setting chals) (values key V) 0 s j (.step u) S : Terms X.R).2.2.1 l =
      ((W.setting []).kit u (sent u)).guardKey C' (s.2 (.ofNat 16 (sent u))) l := by
  have big : 2 * #C' < #S := by have := hR.majority; omega
  have k (x y) : X.R.ptsL.Shares 0 Set.univ #C' (X.R.ptsL.fill 0 C' x y) x := Points.shares_fill hR.zero.2.1 _ _ _ _
  rw [Prod.snd_sum, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
  refine ((((k _ _).mono (by omega)).add (Points.Shares.sum (univ.filter fun i : Fin 16 => Released u i) fun i _ =>
    (k (s.2 i l).2.2 _).mul_two ((shares_number hR key W V chals u i).sub_const (X.R.up (reported u i))))).interpolate
    (Set.subset_univ _) big).trans ?_
  rw [sum_eq_zero fun i hi => by rw [h i (mem_filter.1 hi).2.2, sub_self, mul_zero], add_zero]
  rfl
theorem sum_body (u : View p) (i : Fin 16) (l : p.Party) :
    (∑ j ∈ S, term C' (W.setting chals) (values key V) 0 s j (.step u) S : Terms X.R).2.2.2 i l = let n := (W.setting []).kit u i
      if PassesAt V u i then n.accept C' (s.2 i) l else (n.seeds C' (s.2 i) l).1 := by
  have big : 2 * #C' < #S := by have := hR.majority; omega
  have k (a) (ha : X.R.ptsK.Slot a) (x y) : X.R.ptsK.Shares a Set.univ #C' (X.R.ptsK.fill a C' x y) x := Points.shares_fill ha _ _ _ _
  simp only [term, Prod.snd_sum, Finset.sum_apply]
  refine ((((k _ (hR.slots _).1 _ _).mono (by omega)).add ((k _ (hR.slots _).1 _ _).mul_two (k _ (hR.slots _).1 _ _))).interpolate
    (Set.subset_univ _) big).trans ?_
  simp only [values, passes_cell, PassesAt, Named.accept]
  by_cases h : (V.kits (position u i).kit).Passes .three (index p.seeds (reported u i))
  · simp only [h, if_true, one_mul]; rfl
  · simp only [h, if_false, zero_mul, add_zero]; rfl
end

/-! ## Terms with pads -/
variable (key : Key) (g : X.Fixed) (W : Desk X.R) (V : Vault p) (j : p.Party)
theorem padded_eq (v : View p) (chals : List Chal) : padded C C' key g W V v chals j =
    gathered j v fun l O => term C' (W.setting chals) (values key V) 0 (g.secrets v.list) j l O + ∑ i ∈ O.erase j, signed j i (g.pads C l s(j, i)) := by
  rw [gathered_add, gathered_pads j v (g.pads C)]; rfl
/-- A message reads the challenges of its masked positions alone. -/
theorem term_chals (u : View p) (o : Values X.R) (s : Secrets X.R) {chals : List Chal} (more : List Chal) (h : (u.steps.map (·.2)).sum ≤ chals.length) :
    (Label.step u).gather j (term C' (W.setting (chals ++ more)) o 0 s j (.step u)) = (Label.step u).gather j (term C' (W.setting chals) o 0 s j (.step u)) := by
  have msk {i : ℕ} (hi : i < chals.length) : (W.setting (chals ++ more)).masked C' u o i j = (W.setting chals).masked C' u o i j := by
    simp only [Setting.masked, Desk.setting, List.getD_append _ _ _ _ hi]; rfl
  have d := Sums.done_le u
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) rfl)) <;> simp only [Label.gather] <;>
    refine if_ctx_congr Iff.rfl (fun hh => ?_) fun _ => rfl
  · simp only [term]; rw [msk (hh.2.trans_le h)]
  · simp only [term]
    refine congrArg _ (congrArg₂ _ rfl (sum_congr rfl fun i hi => ?_))
    have := (mem_filter.1 hi).2.2
    rw [msk (by omega)]; rfl
end Terms
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm After Terms

theorem termSums : TermSums := fun p X ε C' key W V g v chals ok hf hS hv => by
  intro S s t
  have hR := ok.rings
  have e : t = whole v fun l => ∑ j ∈ S, term C' (W.setting chals) (values key V) 0 s j l S := sum_gathered v S _
  rw [e]
  refine ⟨(whole_list _).trans (sum_list hR hf key W V s chals hS _), fun i hi => ?_, fun h h' ht l hl => ?_, fun h ht l hl => ?_, fun i hi l hl => ?_⟩
  · obtain ⟨⟨l, toss, steps⟩, e, h⟩ := whole_mask (fun l => ∑ j ∈ S, term C' (W.setting chals) (values key V) 0 s j l S) hi
    obtain rfl : l = v.list := e
    exact h.trans (sum_mask hR hf key W V s chals hS _ i)
  · exact (whole_gate _ h h' hl).trans (sum_gate hR hf key W V s chals hS v ht l)
  · have := Sums.done_le v; have := hv.1; have := hv.2
    exact (whole_guard _ h (Nat.mod_eq_of_lt (by omega)) hl).trans (sum_guard hR hf key W V s chals hS v ht l)
  · refine (whole_body _ hi hl).trans ((sum_body hR hf key W V s chals hS v i l).trans ?_)
    simp only [seedOf, decide_eq_true_eq]; rfl

theorem paddedStep : PaddedStep := fun p X C C' key W V g j => by
  refine ⟨fun l => ?_, fun v toss x chals more ht hc => ?_⟩
  · rw [padded_eq, gathered, trail_base, List.map_singleton, List.sum_singleton]; rfl
  intro v'
  have e : v' = Book.next ⟨v, chals, 0⟩ toss x.1 x.2 := by
    show (⟨_, _, _⟩ : View p) = ⟨_, if v.steps = [] then toss else v.toss, _⟩
    split_ifs with h
    exacts [rfl, by rw [ht h]]
  have len : v'.steps.length = v.steps.length + 1 := List.length_append
  have up {n : ℕ} (a : 1 ≤ n) (b : n ≤ v.steps.length) : upTo v' n = upTo v n := by rw [e]; exact upTo_next ⟨v, chals, 0⟩ toss x.1 x.2 a b
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have tr : trail v' = trail v ++ [.step v'] := by rw [e]; exact trail_next ⟨v, chals, 0⟩ toss x.1 x.2
    rw [padded_eq, padded_eq, gathered, tr, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine congrArg₂ _ (gathered_congr j v fun l hl => ?_) rfl
    rcases mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩
    · rfl
    · rw [gather_add, gather_add]
      exact congrArg (· + _) (term_chals W j (upTo v n) _ _ more (hc ▸ upTo_total v n))
  · rw [padded_eq, gathered_eq]; exact whole_shut _ hi
  · obtain ⟨n, -, -, h, -, one⟩ := bodyView_released hi.2
    rw [h, ← one v'.steps.length (by omega) le_rfl (by rwa [upTo_all]), upTo_all]
  · have d : done v ≤ done v' := by
      have : done v' = (v.steps.map (·.2)).sum := by simp [v', done]
      exact this ▸ Sums.done_le v
    obtain ⟨n, a, b, h, r, -⟩ := bodyView_released hi
    obtain ⟨n', -, -, h', -, one⟩ := bodyView_released (hi.trans_le d)
    rw [h, h', ← one n a (by omega) (by rwa [up a b]), up a b]

end RobustTables.Sound
