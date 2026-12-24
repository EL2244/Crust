import LargeTables.Witness.Honest.Steps
import LargeTables.Proof.Wire.Honest.Top
import LargeTables.Proof.Wire.Numbers

/-! # Honest runs at one point: samplers, and Commit under any sampler -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Common.Gauss Finset Function Classical SeedEngine Moulin.Sampler
open LargeTables.Wire hiding still quiet
open LargeTables.Wire.Calm LargeTables.Wire.Clerk
open MoulinTables (Name Item Shares ChainsFit rounded)
open MoulinTables.Honest (mem_indep)
open Common.LowBits (fixed_map fixed_bind fixed_sample)
open LargeTables.Signer.Honest (honest_member dev_ne split_toList only_bind)

/-! ## Samplers -/
theorem exact_gives {σ : ℝ × ℝ} (h₁ : σ.1 ≠ 0) (h₂ : σ.2 ≠ 0) : Gives (exactNoise σ · 0) := fun a y w n => by
  refine mem_indep (fun i => ?_) fun i => ?_
  · rcases w i with ⟨e, z⟩ | ⟨e, -⟩ <;> rw [e]
    exacts [(PMF.mem_support_pure_iff ..).2 z, mem_support_gauss h₁ _ _]
  · rcases (n i).1 with e | e <;> rw [e]
    exacts [(PMF.mem_support_pure_iff ..).2 (n i).2, mem_support_gauss h₂ _ _]
theorem mass_le : Z 13.2 155 ≤ 311 ∧ 1 ≤ Z 13.2 155 := by
  have one (k : ℕ) : 0 ≤ r 13.2 k ∧ r 13.2 k ≤ 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))⟩
  have a := sum_le_card_nsmul (Icc 1 155) (r 13.2) 1 fun k _ => (one k).2
  have b : 0 ≤ ∑ k ∈ Icc 1 155, r 13.2 k := sum_nonneg fun k _ => (one k).1
  rw [Nat.card_Icc, nsmul_eq_mul] at a
  unfold Z; norm_num at a ⊢; constructor <;> linarith
theorem table_lt : c 13.2 155 16 1 < 2 ^ 127 := by
  have z : (0 : ℝ) < Z 13.2 155 := one_pos.trans_le mass_le.2
  have a : (c 13.2 155 16 1 : ℝ) ≤ 256 ^ 16 * (∑ k ∈ Icc 1 155, r 13.2 k) / Z 13.2 155 := by
    rw [c, Nat.cast_sum, mul_sum, sum_div]
    exact sum_le_sum fun k _ => Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) z.le)
  have b : 256 ^ 16 * (∑ k ∈ Icc 1 155, r 13.2 k) / Z 13.2 155 < (2 : ℝ) ^ 127 := by
    rw [div_lt_iff₀ z]; unfold Z; norm_num; linarith
  exact_mod_cast a.trans_lt b
theorem five_pos : 1 ≤ m 13.2 155 16 5 := by
  have z : (0 : ℝ) < Z 13.2 155 := one_pos.trans_le mass_le.2
  refine Nat.le_floor ?_
  have : 1 / 2 ≤ r 13.2 5 := le_trans (by norm_num) (Real.add_one_le_exp _)
  rw [le_div_iff₀ z]; have := mass_le.1; norm_num; linarith
/-- A draw of size s with the minus sign, if the entry s of the table is not empty. -/
theorem draw_has {s : ℕ} (h : s ≤ 155) (pos : s = 0 ∨ 1 ≤ m 13.2 155 16 s) : -(s : ℤ) ∈ (draw 13.2 155 16).support := by
  have anti {k l : ℕ} (e : k ≤ l) : c 13.2 155 16 l ≤ c 13.2 155 16 k := sum_le_sum_of_subset (Icc_subset_Icc_left e)
  have small : 2 * c 13.2 155 16 (s + 1) + 1 < 256 ^ 16 := by have := anti (show 1 ≤ s + 1 by omega); have := table_lt; omega
  let v : Fin 16 → Fin 256 := finFunctionFinEquiv.symm ⟨_, small⟩
  have e : ∑ i, (v i).val * 256 ^ i.val = 2 * c 13.2 155 16 (s + 1) + 1 := by
    rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
  refine (PMF.mem_support_map_iff ..).2 ⟨v, PMF.mem_support_uniformOfFintype _, ?_⟩
  have set : {k ∈ Icc 1 155 | (2 * c 13.2 155 16 (s + 1) + 1) / 2 < c 13.2 155 16 k} = Icc 1 s := by
    ext k
    simp only [mem_filter, mem_Icc]
    refine ⟨fun ⟨a, b⟩ => ⟨a.1, by_contra fun n => by have := anti (show s + 1 ≤ k by omega); omega⟩, fun a => ⟨⟨a.1, a.2.trans h⟩, ?_⟩⟩
    have step : c 13.2 155 16 s = m 13.2 155 16 s + c 13.2 155 16 (s + 1) := by
      rw [c, c, ← Finset.insert_Icc_add_one_left_eq_Icc h, sum_insert (by simp)]
    have := anti a.2
    omega
  simp only [e, set, Nat.card_Icc]
  rw [if_pos (by omega)]; simp
theorem value_has {p : PMF ℤ} (zero : 0 ∈ p.support) (ws : List ℕ) (acc : PMF ℤ) :
    (∀ v ∈ acc.support, v ∈ (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc).support) ∧
    ∀ k ∈ ws, ∀ x ∈ p.support, 0 ∈ acc.support → k * x ∈ (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc).support := by
  have step (acc : PMF ℤ) (k : ℕ) {v x} (hv : v ∈ acc.support) (hx : x ∈ p.support) :
      v + k * x ∈ (do let v ← acc; let x ← p; pure (v + k * x) : PMF ℤ).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨v, hv, (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  induction ws generalizing acc with
  | nil => exact ⟨fun _ h => h, nofun⟩
  | cons l ws ih =>
    refine ⟨fun v hv => (ih _).1 v (by simpa using step acc l hv zero), fun k hk x hx z => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact (ih _).1 _ (by simpa using step acc k z hx)
    · exact (ih _).2 k hk x hx (by simpa using step acc l z zero)
theorem long_chain {d : ℕ × ℕ} (one : 1 ≤ d.1) (last : d.2 ≤ w (d.1 + 1)) (wideEnough : 3 ≤ MoulinCores.width d / 2 ^ 17) : 6 ≤ d.1 := by
  obtain ⟨n, a⟩ := d
  by_contra lt
  have cap : (a : ℝ) ≤ 13201 := by
    have : a ≤ 13201 := last.trans (by dsimp only at one lt ⊢; interval_cases n <;> decide)
    exact_mod_cast this
  have sq : (a : ℝ) ^ 2 ≤ 13201 ^ 2 := by gcongr
  have total : ((weights n a).map fun k : ℕ => (k : ℝ) ^ 2).sum ≤ 15000 ^ 2 := by
    dsimp only at one lt
    unfold weights
    split_ifs <;> interval_cases n <;> first | omega | (simp [List.range', w] <;> linarith)
  have := Real.sqrt_le_sqrt total
  rw [Real.sqrt_sq (by norm_num)] at this
  rw [MoulinCores.width, spread, le_div_iff₀ (by positivity)] at wideEnough
  linarith
/-- **Chains that fit can give these values,** at the deviations of a profile in bounds. -/
theorem chains_give {p : Profile} (ok : p.Ok) {d : Chains} (fit : ChainsFit d) (dev : p.dev = devs d) : Gives (drawn d) := fun a y hw hn => by
  have zero : (0 : ℤ) ∈ (draw 13.2 155 16).support := by simpa using draw_has (s := 0) (by norm_num) (.inl rfl)
  have start : (0 : ℤ) ∈ (pure 0 : PMF ℤ).support := (PMF.mem_support_pure_iff ..).2 rfl
  have flat (e : ℕ × ℕ) : (0 : ℤ) ∈ (rounded 17 e 0).support := (PMF.mem_support_map_iff ..).2 ⟨0, (value_has zero _ _).1 0 start, by norm_num⟩
  have long : 6 ≤ d.first.1 := long_chain fit.1.1 fit.1.2.2 (by have := (three_le_dev ok).1; rwa [dev] at this)
  have down : (-1 : ℤ) ∈ (rounded 17 d.first 0).support := (PMF.mem_support_map_iff ..).2 ⟨_, (value_has zero _ _).2 (w 6)
    (List.mem_append_left _ (List.mem_map_of_mem (by simp only [List.mem_range'_1]; omega))) _ (draw_has (s := 5) (by norm_num) (.inr five_pos)) start,
    by norm_num [w]⟩
  refine mem_indep (fun i => ?_) fun i => ?_
  · rcases hw i with ⟨e, z⟩ | ⟨e, z | z⟩ <;> rw [e, z]
    exacts [start, flat _, down]
  · rcases (hn i).1 with e | e <;> rw [e, (hn i).2]
    exacts [start, flat _]

/-! ## The game on messages under any sampler -/
variable {p : Profile} {R : Rings p} {α : Type}
theorem only_serve {X X' σ : Type} {Y : X → Type} {Y' : X' → Type} {P : X → Prop} {P' : X' → Prop} {c : (x : X) → σ → Prog X' Y' (Y x × σ)}
    (hc : ∀ x s, P x → Only P' (c x s)) {m : Prog X Y α} (hm : Only P m) (s : σ) : Only P' (m.serve c s) := by
  induction m generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hm b hb) s
  | ask x f ih => exact only_bind (hc x s hm.1) fun r => ih r.1 (hm.2 _) r.2
theorem only_mono {X : Type} {Y : X → Type} {P P' : X → Prop} (i : ∀ x, P x → P' x) {m : Prog X Y α} (hm : Only P m) : Only P' m := by
  induction m with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hm b hb)
  | ask x f ih => exact ⟨i x hm.1, fun r => ih r (hm.2 r)⟩
theorem law_only {X σ : Type} {Y : X → Type} {E : X → Prop} {h h' : (x : X) → σ → PMF (Y x × σ)} (e : ∀ x, E x → h x = h' x) {m : Prog X Y α} (hm : Only E m) (s : σ) :
    lawWith h m s = lawWith h' m s := by
  induction m generalizing s with
  | ret a => rfl
  | draw l f ih =>
    refine PMF.ext fun r => ?_
    simp only [lawWith, PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases z : l b = 0
    · simp [z]
    · rw [ih b (hm b z)]
  | ask x f ih => simp only [lawWith, e x hm.1]; exact congrArg _ (funext fun r => ih r.1 (hm.2 _) r.2)
variable (ν : Shares → PMF Pair) (H : Bytes → Out) (g : Tables R) (C : Finset p.Party) (Q : ℕ) (C' : Finset p.Party) (key : KeyOnly.Key)
/-- The game under fixed oracles, with the sampler ν. -/
def belowWith : (x : Bytes ⊕ Turn R) → Stock R → PMF (Two (fun _ => Out) Turn.Reply x × Stock R)
  | .inl z, s => pure (H z, s)
  | .inr x, s => fixed (oracles H g) (turn C Q C' ν key x s)
variable {ν H g C Q C' key}
theorem belowWith_move (x : Move R) (s : Stock R) : belowWith ν H g C Q C' key (.inr (.move x)) s =
    (fixed (oracles H g) (s.desk.move C Q Wire.hashed ν x)).map fun r => (r.1, { s with desk := r.2 }) := fixed_map _ _ _
/-- All calls but Commit. -/
def Unsampled : Bytes ⊕ Turn R → Prop | .inr (.move (.commit ..)) => False | _ => True
theorem law_unsampled {m : Player R α} (hm : Only Unsampled m) (s : Stock R) : lawWith (belowWith ν H g C Q C' key) m s = lawWith (below H g C Q C' key) m s := by
  refine law_only (fun x hx => ?_) hm s
  rcases x with _ | _ | _ | _ | _ | x
  iterate 5 rfl
  rcases x with _ | _ | _ | _ | x
  case commit => exact hx.elim
  case late => cases x <;> rfl
  all_goals rfl
theorem law_commitWith {j : p.Party} {a : Name} {s : Stock R} (h : s.desk.Waits Q j a) :
    lawWith (belowWith ν H g C Q C' key) (play (.move (.commit j a))) s = (ν ((s.desk.mine j).shares j a)).map fun y =>
      (some ⟨.commit a, msgOf g C (s.desk.mine j) j [] s.desk.matrix y (.commit a)⟩, { s with desk := s.desk.commits j a }) := by
  rw [show lawWith (belowWith ν H g C Q C' key) (play (.move (.commit j a))) s = fixed (oracles H g) (turn C Q C' ν key (.move (.commit j a)) s) from lawWith_call ..]
  simp only [turn, Desk.move, if_pos h, fixed_map, fixed_bind, fixed_sample, send_fixed, PMF.pure_map]
  rw [PMF.map_bind]; simp only [PMF.pure_map]; rfl
theorem small_noise (gives : Gives ν) (ok : p.Ok) (hC : #C ≤ p.f) (a : Name) {y : Vec 5 ℤ} (hy : ∀ i, y i = 0 ∨ y i = -1) : ∃ z : p.Party → Pair,
    (∀ i, ∑ j ∈ p.wide a i \ C, (z j).1 i = y i) ∧ (∀ j, (z j).2 = 0) ∧
    ∀ j (m : Mine R), m.places a ≠ none → (m.attempt a).x₁ = 0 → (m.attempt a).x₂ = 0 → z j ∈ (ν (m.shares j a)).support := by
  choose u hu using fun i => honest_member (S := p.wide a i) (((ok.panels a).1 i).symm ▸ ok.sizes.2.1) hC
  refine ⟨fun j => (fun i => if j = u i then y i else 0, 0), fun i => by simp [hu i], fun _ => rfl, fun j m hm x₁ x₂ => ?_⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hm
  refine gives _ _ (fun i => ?_) fun i => ⟨?_, rfl⟩
  · by_cases c : j ∈ p.wide a i
    · refine .inr ⟨by simp [Mine.shares, hx, c, x₁, share], ?_⟩
      dsimp only; split_ifs; exacts [hy i, .inl rfl]
    · exact .inl ⟨if_neg c, if_neg (by rintro rfl; exact c (hu i).1)⟩
  · by_cases c : j ∈ p.narrow a i
    · exact .inr (by simp [Mine.shares, hx, c, x₂, share])
    · exact .inl (if_neg c)
variable {named : Item → Named R} {M N : Set Item} {mk : Item → Option Mark} {tk : Name → Moulin.Digits} {done : Set Name} {n : ℕ} {s : St R}
theorem commit_with (gives : Gives ν) {a : Name} (ok : p.Ok) (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) (ne : Cᶜ.Nonempty) (h : Lv C C' key True M N mk tk done n s)
    (ha : .attempt a ∈ N) (new : a ∉ done) (hm : mk (.attempt a) = some .waits) (hn : n < Q) (sp : Split p) {y : Vec 5 ℤ} (hy : ∀ i, y i = 0 ∨ y i = -1)
    (calm : ∀ j, ((s.2.desk.mine j).attempt a).x₁ = 0 ∧ ((s.2.desk.mine j).attempt a).x₂ = 0) :
    Reach True (lawWith (under (belowWith ν H g C Q C' key) (clerk C named 0)) (ask (.commit a sp)) s) fun r =>
      Lv C C' key True M N mk tk (insert a done) (n + 1) r.2 ∧ r.2.2.vault = s.2.vault ∧
        r.1 = some (modq y - s.2.vault.masks a, key.1.2.app (s.2.vault.masks a)) := by
  obtain ⟨T, s⟩ := s
  obtain ⟨z, z1, z2, z3⟩ := small_noise (R := R) gives ok ((card_le_card hC).trans hf.le) a hy
  obtain ⟨at', _, _, -, -, has⟩ := h.knows.items _ ha
  let t (j : p.Party) : Vec 5 Fq × Vec 6 Fq := (msgOf g C (s.desk.mine j) j [] key.1.2 (z j) (.commit a)).1
  let B : Book p := { s.desk.book with committed := insert a s.desk.book.committed, tries := s.desk.book.tries + 1 }
  rw [show lawWith (under (belowWith ν H g C Q C' key) (clerk C named 0)) (ask (.commit a sp)) (T, s) =
    (lawWith (belowWith ν H g C Q C' key) (clerk C named 0 (.inr (.commit a sp)) T) s).map fun r => (r.1.1, r.1.2, r.2) from lawWith_call .., clerk]
  refine .map (Reach.seq (Reach.mapM (Inv := fun l o u => o = l.map t ∧ ∃ K, (∀ j b, (j, b) ∈ K ↔ (j, b) ∈ s.desk.committed ∨ j ∈ l ∧ b = a) ∧
      u = { s with desk := { s.desk with book := if l = [] then s.desk.book else B, committed := K } }) _ [] [] (fun l j rest o u e i => ?_)
    ⟨rfl, _, by simp, rfl⟩) fun r ⟨i, K, hK, e⟩ => .pure ?_)
  · obtain ⟨hj, hd, -⟩ := split_toList e
    obtain ⟨i, K, hK, rfl⟩ := i
    have old : a ∉ s.desk.book.committed := h.level.done ▸ new
    have wt : Desk.Waits Q { s.desk with book := if l = [] then s.desk.book else B, committed := K } j a := by
      refine ⟨?_, fun c => ((hK j a).1 c).elim (fun c => new ((h.committed j a).1 c).2) fun c => hd c.1, ?_⟩
      · have : s.desk.book.mark j (.attempt a) = some .waits := (congrFun (h.level.mark j hj).1 _).trans hm
        dsimp only; split_ifs <;> exact this
      · dsimp only; split_ifs
        exacts [.inr (h.level.tries ▸ hn), .inl (Set.mem_insert _ _)]
    have mx : Desk.matrix { s.desk with book := if l = [] then s.desk.book else B, committed := K } = key.1.2 := by
      have : s.desk.book.key = some key.pub := h.level.key
      simp only [Desk.matrix]; split_ifs <;> simp only [B, this] <;> rfl
    rw [lawWith_map, law_commitWith wt, mx]
    refine .map (.map ((Reach.of (P := fun _ => True) (P' := (· = z j)) (fun _ _ => trivial) fun _ =>
      ⟨z j, z3 j _ (Option.ne_none_iff_exists'.2 ⟨_, (has j (mem_compl.1 hj)).1⟩) (calm j).1 (calm j).2, rfl⟩).mono
      fun x hx => ⟨by simp [i, hx.2 trivial, t], insert (j, a) K, fun j' b => ?_, ?_⟩))
    · simp only [Set.mem_insert_iff, hK, Prod.mk.injEq, List.mem_append, List.mem_singleton]; tauto
    · by_cases c : l = [] <;> simp [Desk.commits, c, old, B]
  · have nn : Cᶜ.toList ≠ [] := by simpa using ne.ne_empty
    simp only [List.nil_append] at i hK e
    rw [e, if_neg nn]
    refine ⟨⟨h.tally, ⟨h.level.key, h.level.mark, h.level.made, congrArg (insert a) h.level.done, congrArg (· + 1) h.level.tries, h.level.called⟩, h.shifts,
      h.shared, h.wires, fun j b => ?_, h.knows, h.masks⟩, rfl, congrArg some ?_⟩
    · have := h.committed j b
      simp only [hK, mem_toList, mem_compl, Set.mem_insert_iff] at this ⊢; tauto
    · rw [i, sum_map_toList]
      refine (commit_sum ok hR hC hf key.1.2 a (s.vault.masks a) z fun j hj => (has j hj).2.2.1).trans (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · simp only [← Int.cast_sum, z1, modq, Pi.sub_apply]
      · simp [z2]

end LargeTables.Witness.Honest
