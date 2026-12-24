import LowerBounds.Reductions.Proof.GuessMany
import Common.Tools.Challenge
/-! # A host with a table of offers

This host knows short `r`, `R` and `k`, fixes the offers in a table, and answers by a rule of its own. Its matrix has no kernel
vector of size up to 2,200, so openings of size up to 1,100 are unique. -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset Function
open scoped ENNReal
variable {m n Q : ℕ} {α β : Type}

/-- 3,000 times the identity, above a row of zeros. -/
def diagonal : Mat := fun i j k => if i.val = j.val ∧ k = 0 then 3000 else 0

theorem diagonal_app (v : Vec 5 Fq) (c : Fin (6 * 256)) : diagonal.app v c =
    if h : c.divNat.val < 5 then 3000 * v (finProdFinEquiv (⟨_, h⟩, c.modNat)) else 0 := by
  have one : ∀ j, ringMul (diagonal c.divNat j) v j c.modNat =
      if c.divNat.val = j.val then 3000 * v (finProdFinEquiv (j, c.modNat)) else 0 := fun j => by
    rw [ringMul, sum_eq_single c.modNat (fun e _ he => by simp [diagonal, sub_eq_zero, he.symm]) (by simp)]
    simp only [diagonal, sub_self, le_refl, if_true, and_true, ite_mul, zero_mul]
  simp only [Mat.app, one]
  split_ifs with h
  · rw [sum_eq_single ⟨_, h⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm)) (by simp), if_pos rfl]
  · exact sum_eq_zero fun j _ => if_neg fun e : c.divNat.val = j.val => h (e ▸ j.isLt)

theorem no_kernel (x : Pair) (hx : Short (2 * 1100) x) (h : image diagonal x = 0) : x = 0 := by
  have small : ∀ a b : ℤ, |a| ≤ 2200 → |b| ≤ 2200 → (3000 * (a : Fq) + b = 0) → a = 0 ∧ b = 0 := fun a b ha hb e => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3000 * a + b) q).1 (by push_cast; exact e)
    rw [abs_le] at ha hb
    simp only [q, Nat.cast_ofNat] at hk
    obtain rfl : k = 0 := by omega
    omega
  have h1 := fun i => size_le_iff_abs.1 hx.1 i
  have h2 := fun i => size_le_iff_abs.1 hx.2 i
  have at' : ∀ c, diagonal.app (modq x.1) c + (x.2 c : Fq) = 0 := congrFun h
  refine Prod.ext (funext fun i => ?_) (funext fun c => ?_)
  · have := at' (finProdFinEquiv (i.divNat.castSucc, i.modNat))
    rw [diagonal_app, dif_pos (by rw [Negacyclic.divNat_pair]; exact i.divNat.isLt)] at this
    simp only [Negacyclic.divNat_pair, Negacyclic.modNat_pair, Fin.val_castSucc, Fin.eta, Negacyclic.pair_div_mod] at this
    exact (small _ _ (h1 i) (h2 _) this).1
  · have := at' c
    rw [diagonal_app] at this
    split_ifs at this
    · exact (small _ _ (h1 _) (h2 c) this).2
    · exact (small 0 _ (by norm_num) (h2 c) (by simpa using this)).2

attribute [local irreducible] Common.image diagonal
/-- The state of the host: its secrets and the table of offers. -/
abbrev Table (m Q : ℕ) := Unknowns m ℤ × (Fin Q → Offer m)
/-- What the adversary sees of token `a`. All tokens are alike. -/
def Table.view (s : Table m Q) (a : ℕ) : View m Q :=
  ⟨⟨diagonal, image diagonal s.1.k⟩, a, ⟨fun j => image diagonal (s.1.R j), image diagonal s.1.r⟩, s.2⟩
/-- The host that answers by the rule `ans` and never changes its state. -/
abbrev table (start : PMF (Table m Q)) (ans : Table m Q → ℕ → Fin Q → Pair) : Host m fun _ : Empty => Unit where
  σ := Table m Q
  start := start
  step
    | .key, s => ((s.view 0).key, s)
    | .token, s => ((s.view 0).tok, s)
    | .offer _ i, s => (if h : i < Q then s.2 ⟨i, h⟩ else ⟨0, 0⟩, s)
    | .request a i, s => (if h : i < Q then ans s a ⟨i, h⟩ else 0, s)
    | .other _, s => ((), s)
/-- Answers `r + R u + c k` where `yes` holds, and a long vector elsewhere. -/
def truly (bx : ℕ) (yes : ℕ → ℕ → Prop) (s : Table m Q) (a : ℕ) (i : Fin Q) : Pair :=
  if yes a i then s.1.at (s.2 i) else (fun _ => bx + 1, 0)
/-- The rest of the adversary outputs what it has learned. -/
def tell : Key → Option Pair → Adversary m (fun _ : Empty => Unit) (Option Pair) := fun _ o => pure o
/-- The secrets have size at most 1,100, and true answers at most `bx`. -/
def Table.Fits (bx : ℕ) (s : Table m Q) : Prop :=
  (∀ j, Short 1100 (s.1.R j)) ∧ Short 1100 s.1.k ∧ ∀ i, Short bx (s.1.at (s.2 i))
/-- Secrets drawn as stock keys, and offers under uniform answers. -/
def uniformTable (m Q : ℕ) : PMF (Table m Q) := do
  pure (⟨← Stock.key, ← each m fun _ => Stock.key, ← Stock.key⟩, ← ideal m Q)

theorem mem_each {p : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n p).support) (i : Fin n) : v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, ← Subgaussian.pi_eq_each, Subgaussian.pi_apply] at h
  exact prod_ne_zero_iff.1 h i (mem_univ _)

theorem ideal_small {o : Fin Q → Offer m} (h : o ∈ (ideal m Q).support) (i : Fin Q) :
    (∀ j, ∑ k, |(o i).u j k| ≤ (256 : ℕ)) ∧ ∑ k, |(o i).c k| ≤ (49 : ℕ) := by
  obtain ⟨c, hc, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  obtain ⟨s, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
  obtain ⟨g, hg, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hc
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hg
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨b, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_each (mem_each hu i) j)
    refine (sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp)
    show |u i j k| ≤ 1
    rw [show u i j k = (b k).val from (congrFun e k).symm, Nat.abs_cast]
    exact_mod_cast Nat.lt_succ_iff.1 (b k).isLt
  · obtain ⟨out, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_each hw (Fintype.equivFin Seed (s i)))
    show ∑ k, |w (Fintype.equivFin Seed (s i)) k| ≤ _
    exact e ▸ sampleInBall_sum out

theorem size_combine {o : Offer m} (h : (∀ j, ∑ k, |o.u j k| ≤ (256 : ℕ)) ∧ ∑ k, |o.c k| ≤ (49 : ℕ)) {b : ℕ} {r k : Vec n ℤ}
    {R : Fin m → Vec n ℤ} (hr : size r ≤ b) (hR : ∀ j, size (R j) ≤ b) (hk : size k ≤ b) :
    size (combine o r R k) ≤ (50 + 256 * m) * b := by
  have h1 : size (∑ j, scale (o.u j) (R j)) ≤ m * (256 * b) := (size_sum_le _ _).trans ((sum_le_card_nsmul _ _ (256 * b)
    fun j _ => (size_scale_le (h.1 j) _).trans (Nat.mul_le_mul_left _ (hR j))).trans (by simp))
  have h2 := (size_scale_le h.2 k).trans (Nat.mul_le_mul_left _ hk)
  have := (size_add_le _ _).trans (add_le_add ((size_add_le _ _).trans (add_le_add hr h1)) h2)
  exact this.trans (le_of_eq (by ring))

theorem uniformTable_fits : ∀ s ∈ (uniformTable m Q).support, s.Fits ((50 + 256 * m) * 4) := fun s h => by
  obtain ⟨r, hr, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨R, hR, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨k, hk, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  have hR' := fun j => Stock.key_short (mem_each hR j)
  have wide : ∀ x : Pair, size x.1 ≤ 4 ∧ size x.2 ≤ 4 → Short 1100 x := fun x h => ⟨by omega, by omega⟩
  exact ⟨fun j => wide _ (hR' j), wide _ (Stock.key_short hk), fun i =>
    ⟨size_combine (ideal_small ho i) (Stock.key_short hr).1 (fun j => (hR' j).1) (Stock.key_short hk).1,
      size_combine (ideal_small ho i) (Stock.key_short hr).2 (fun j => (hR' j).2) (Stock.key_short hk).2⟩⟩

theorem uniformTable_offers : (uniformTable m Q).map (·.2) = ideal m Q := ext_mean fun g => by simp [uniformTable]

theorem image_at (A : Mat) (z : Unknowns m ℤ) (o : Offer m) :
    image A (z.at o) = combine o (image A z.r) (fun j => image A (z.R j)) (image A z.k) := by
  have : z.at o = z.r + ∑ j, (scale (o.u j) (z.R j).1, scale (o.u j) (z.R j).2) + (scale o.c z.k.1, scale o.c z.k.2) :=
    Prod.ext (by simp [Unknowns.at, combine, Prod.fst_sum]) (by simp [Unknowns.at, combine, Prod.snd_sum])
  simp only [this, image_add, image_sum, image_scale, combine]

theorem Table.Fits.opens {bx : ℕ} {s : Table m Q} (h : s.Fits bx) (a : ℕ) : Opens 1100 (s.view a).key (s.view a).tok s.1.R s.1.k :=
  ⟨fun j => ⟨h.1 j, rfl⟩, h.2.1, rfl⟩
theorem Table.Fits.unique {bx : ℕ} {s : Table m Q} (h : s.Fits bx) {a : ℕ} {R : Fin m → Pair} {k : Pair}
    (ho : Opens 1100 (s.view a).key (s.view a).tok R k) : R = s.1.R ∧ k = s.1.k :=
  oneOpening m 1100 (s.view a).key (s.view a).tok (fun x hx h0 => no_kernel x hx h0) _ _ _ _ ho (h.opens a)
theorem Table.Fits.search {bx : ℕ} {s : Table m Q} (h : s.Fits bx) (a : ℕ) :
    search 1100 (s.view a).key (s.view a).tok = some s.1.k := by
  have e : ∃ k R, Opens 1100 (s.view a).key (s.view a).tok R k := ⟨_, _, h.opens a⟩
  rw [Guess.search, dif_pos e, (h.unique e.choose_spec.choose_spec).2]

section Runs
variable (start : PMF (Table m Q)) (ans : Table m Q → ℕ → Fin Q → Pair)

theorem run_each {X : Type} {Y : X → Type} (B : Host m Y) (s : B.σ) (f : Fin n → Adversary m Y α) (v : Fin n → α)
    (h : ∀ i, B.run (f i) s = .pure (v i, s)) : B.run (each n f) s = .pure (v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, B.run_seq, h 0, PMF.pure_bind, B.run_seq, ih _ (fun i => v i.succ) fun i => h i.succ, PMF.pure_bind,
      B.run_pure]
    exact congrArg (fun w => PMF.pure (w, s)) (Fin.cons_self_tail v)

theorem run_offers (s : Table m Q) (a : ℕ) : (table start ans).run (each Q fun i => offer a i) s = .pure (s.2, s) :=
  run_each _ _ _ _ fun i => (lawWith_call _ _ _).trans (by simp [table]; rfl)

theorem law_opening : (table start ans).law (opening Q) = start.map fun s => (s.view 0, s) := by
  refine congrArg start.bind (funext fun s => ?_)
  refine (PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans ?_)
  show (table start ans).run ((each Q fun i => offer 0 i) >>= fun o => pure (⟨(s.view 0).key, 0, (s.view 0).tok, o⟩ : View m Q)) s = _
  rw [Host.run_seq, run_offers, PMF.pure_bind]
  rfl

theorem answer_table (v : View m Q) (s : Table m Q) (i : Fin Q) : (table start ans).answer v s i = ans s v.a i := by
  simp [Host.answer]

theorem mem_truly {bx : ℕ} {yes : ℕ → ℕ → Prop} {s : Table m Q} (h : s.Fits bx) {a : ℕ} {i : Fin Q} :
    i ∈ (table start (truly bx yes)).answered bx (s.view a) s ↔ yes a i := by
  rw [Host.answered, mem_filter, answer_table, and_iff_right (mem_univ _), truly]
  refine ⟨fun hv => by_contra fun hn => ?_, fun hy => ?_⟩
  · rw [if_neg (show ¬ yes (s.view a).a i from hn)] at hv
    have : |(bx + 1 : ℤ)| ≤ bx := size_le_iff_abs.1 hv.1.1 0
    rw [abs_le] at this
    omega
  · rw [if_pos (show yes (s.view a).a i from hy)]
    exact ⟨h.2.2 i, image_at ..⟩

theorem truly_oneNonce {bx : ℕ} {yes : ℕ → ℕ → Prop} {s : Table m Q} (h : s.Fits bx) (a : ℕ) :
    (table start (truly bx yes)).OneNonce bx 1100 (s.view a) s := fun R k ho => by
  obtain ⟨rfl, rfl⟩ := h.unique ho
  refine ⟨s.1.r, fun i hi => ?_⟩
  rw [answer_table, truly, if_pos (show yes (s.view a).a i from (mem_truly start h).1 hi)]
  rfl

variable {bx : ℕ}
theorem truly_twoNonces (h : ∀ s ∈ start.support, s.Fits bx) (yes : ℕ → ℕ → Prop) :
    (table start (truly bx yes)).twoNonces Q bx 1100 = 0 := by
  rw [Host.twoNonces, law_opening, chance_eq, mean_map,
    (mean_ind_eq_zero _ _).2 fun s hs => not_not.2 (truly_oneNonce start (h s hs) 0), ENNReal.toReal_zero]

theorem uniform_near : (table (uniformTable m Q) ans).nearUniform Q = 0 := by
  rw [Host.nearUniform, law_opening, PMF.map_comp]
  exact statDist_eq_zero.2 uniformTable_offers

variable [NeZero Q]
/-- The adversary learns the key as often as its request gets a valid answer. -/
theorem guesser_learns (h : ∀ s ∈ start.support, s.Fits bx) (bx' : ℕ) :
    chance ((table start ans).law (guesser Q bx' 1100 tell)) (fun out => out.1 ≠ none) =
      mean start fun s => #((table start ans).answered bx' (s.view 0) s) / Q := by
  rw [Host.law_guesser, law_opening, chance_eq, mean_bind, mean_map]
  refine mean_congr _ fun s hs => ?_
  simp only [mean_bind, tell, Host.run_pure, mean_pure, (h s hs).search]
  rw [mean_unif, Fintype.card_fin]
  congr 1
  simp [ind]

theorem standIn_learns (solve : Finset (Offer m × Pair) → Unknowns m ℚ) (ν : ℕ) :
    chance ((table start ans).standIn Q bx 1100 solve ν tell) (fun out => out.1 ≠ none) ≤ chance start fun s =>
      ν < #((table start ans).answered bx (s.view 0) s) ∧ (table start ans).extract solve bx 1100 (s.view 0) s ≠ none := by
  simp only [Host.standIn, law_opening, chance_eq, mean_bind', mean_map, tell, Host.run_pure, mean_pure]
  refine mean_mono _ fun s _ => mean_le _ fun j _ => ind_mono fun h => ?_
  split_ifs at h with hc
  exacts [⟨hc.2, h⟩, absurd rfl h]
end Runs

theorem gap_le (p p' : PMF α) (E : α → Prop) {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ chance p E) (h' : chance p' E ≤ b) :
    a.toReal - b.toReal ≤ statDist p p' := by
  have := event_le_add_statDist p p' {x | E x}
  have := ENNReal.toReal_mono (chance_ne_top p E) h
  have := ENNReal.toReal_mono hb h'
  unfold chance at *
  linarith

end LowerBounds.Reductions.Guess
