import RobustTools.Proof.AccountsPlan
import RobustTools.Proof.FormsLast
import SeedEngine.Proof.PadsTable
/-! One message from uniform masks: each part is uniform on the masks that give the earlier parts. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Checks Accounting Form
open SeedEngine (Sets)
open SeedEngine.Proof.Hidden
open scoped ENNReal

namespace Account
/-- A value that one-to-one moves of the table shift freely, while they keep the test, has the distribution of a uniform shift. -/
theorem shows_move {W D Y : Type} [Fintype W] [Nonempty W] [Fintype D] [AddGroup D] {K : W → Prop} {φ : W → Y} (fmt : D → Y)
    (τ : D → W → W) (inj : ∀ δ, Injective (τ δ)) (keeps : ∀ δ w, K (τ δ w) ↔ K w) (moves : ∀ w, ∃ u, ∀ δ, φ (τ δ w) = fmt (u + δ)) :
    Shows (unif W) K φ ((unif D).map fmt) := fun g => by
  choose u hu using moves
  have one (δ : D) : mean (unif W) (fun w => ind (K w) * g (φ w)) = mean (unif W) fun w => ind (K w) * g (fmt (u w + δ)) := by
    rw [← mean_unif_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj δ)))]
    simp only [Equiv.ofBijective_apply, keeps, hu]
  rw [← mean_const (unif D) (mean (unif W) fun w => ind (K w) * g (φ w)), mean_congr (unif D) fun δ _ => one δ, mean_comm,
    ← mean_mul_const, mean_map]
  refine mean_congr _ fun w _ => ?_
  rw [mean_mul]
  exact congrArg _ (mean_unif_equiv (Equiv.addLeft (u w)) fun d => g (fmt d))

variable {H : Type} [Fintype H] {f : ℕ} (G : Accounting H f)
/-- The hidden parts of the masks at one holder. -/
abbrev Cell := (c : G.Rg) → (Fin G.wide → G.P c) × (Fin G.wide ⊕ Option (Fin G.deep × Fin 15) → G.K c)
/-- The values from which a part is drawn. -/
abbrev Draw := (c : G.Rg) → (Fin G.wide → G.P c × G.K c) × (Fin 15 → G.K c)
variable {G}
/-- The hand with these parts added. -/
def plus (τ : Cell G) (S : G.Statement) (h : G.Hand) : G.Hand := fun c =>
  ((h c).1, fun a => (h c).2 a + match a with
    | .input i => if k : i < G.wide then (if i < (S c).small then G.emb c ((τ c).1 ⟨i, k⟩) else (τ c).2 (.inl ⟨i, k⟩)) else 0
    | .level n m => if k : n < G.deep ∧ m < 15 then (τ c).2 (.inr (some (⟨n, k.1⟩, ⟨m, k.2⟩))) else 0
    | .last => (τ c).2 (.inr none))
/-- The part from drawn values. -/
def format (S : G.Statement) (t : G.Talk) (u : Draw G) : G.Part := fun c m =>
  if Used S c t.length m then
    if t.length = 0 then
      if k : m < G.wide then (if m < (S c).small then G.emb c ((u c).1 ⟨m, k⟩).1 else ((u c).1 ⟨m, k⟩).2) else 0
    else if k : m < 15 then (u c).2 ⟨m, k⟩ else 0
  else 0
/-- The masks give each part so far. -/
def Fits (S : G.Statement) (h : G.Hand) (t : G.Talk) (τ : Cell G) : Prop :=
  ∀ n (hn : n < t.length), t[n].1 = part S (t.take n) (plus τ S h)

variable {S : G.Statement} {h : G.Hand} {t : G.Talk}

theorem fits_append (e : G.Part) (a : G.Coins) (τ : Cell G) : Fits S h (t ++ [(e, a)]) τ ↔ Fits S h t τ ∧ part S t (plus τ S h) = e := by
  refine ⟨fun k => ⟨fun n hn => ?_, ?_⟩, fun ⟨k, k'⟩ n hn => ?_⟩
  · have := k n (by simp; omega)
    rwa [List.getElem_append_left hn, List.take_append_of_le_length hn.le] at this
  · simpa using (k t.length (by simp)).symm
  · by_cases l : n < t.length
    · rw [List.getElem_append_left l, List.take_append_of_le_length l.le]; exact k n l
    · obtain rfl : n = t.length := by simp at hn; omega
      simpa using k'.symm

/-- A move that leaves the masks of inputs alone. -/
def rest (d : (c : G.Rg) → Option (Fin G.deep × Fin 15) → G.K c) : Cell G := fun c => (0, Sum.elim 0 (d c))

theorem like_rest (τ : Cell G) (d) (c : G.Rg) : Like (plus τ S h c) (plus (τ + rest d) S h c) := ⟨rfl, fun i => by simp [plus, rest]⟩

theorem part_rest (v : Valid S) (dp : depth S ≤ G.deep) (τ : Cell G) (d) (c : G.Rg) (m : ℕ) :
    part S t (plus (τ + rest d) S h) c m = part S t (plus τ S h) c m + if Used S c t.length m ∧ t.length ≠ 0 then
      if t.length ≤ depth S then d c none * slope S t c (plus τ S h c) (t.length - 1) m -
        (if k : t.length - 1 < G.deep ∧ m < 15 then d c (some (⟨_, k.1⟩, ⟨m, k.2⟩)) else 0)
      else d c none * share S t c (S c).blocks.length 0 else 0 := by
  rw [part_like (like_rest τ d c)]
  congr 1
  split_ifs with u l k
  · simp [plus, rest, k]
  · exact absurd ⟨by omega, used_level v u.2 l u.1⟩ k
  · simp [plus, rest]
  · rfl

theorem first (w : ∀ c, (S c).inner.length ≤ G.wide ∧ ∀ i < (S c).small, part S [] h c i ∈ (G.emb c).range) :
    Shows (unif (Cell G)) (Fits S h []) (fun τ => part S [] (plus τ S h)) ((unif (Draw G)).map (format S [])) := by
  choose! p hp using fun c => (w c).2
  refine shows_move _ (fun δ τ => τ - fun c => (fun i => ((δ c).1 i).1, Sum.elim (fun i => ((δ c).1 i).2) 0))
    (fun _ => sub_left_injective) (fun _ _ => by simp [Fits]) fun τ =>
      ⟨fun c => (fun i => (p c i - (τ c).1 i, part S [] h c i - (τ c).2 (.inl i)), 0), fun δ => funext fun c => funext fun m => ?_⟩
  by_cases u : Used S c 0 m
  · have k : m < G.wide := lt_of_lt_of_le (by simpa [Used] using u) (w c).1
    have e : part S [] h c m = ((S c).inner[m]?.map (·.eval (h c).1)).getD 0 - (h c).2 (.input m) := by simp [part, u]
    by_cases s : m < (S c).small
    · have := hp c m s
      simp [part, format, plus, u, k, s] at this ⊢
      rw [this]; ring
    · simp [part, format, plus, u, k, s]; ring
  · simp [part, format, u]

theorem level (v : Valid S) (dp : depth S ≤ G.deep) (h0 : t.length ≠ 0) (hl : t.length ≤ depth S) :
    Shows (unif (Cell G)) (Fits S h t) (fun τ => part S t (plus τ S h)) ((unif (Draw G)).map (format S t)) := by
  refine shows_move _ (fun δ τ => τ + rest fun c a => a.elim 0 fun y => if y.1.val = t.length - 1 then -(δ c).2 y.2 else 0)
    (fun _ => add_left_injective _) (fun δ τ => forall₂_congr fun n hn => ?_) fun τ =>
      ⟨fun c => (0, fun m => part S t (plus τ S h) c m), fun δ => funext fun c => funext fun m => ?_⟩
  · refine iff_of_eq (congrArg _ (funext fun c => funext fun m => ?_))
    rw [part_rest v dp, List.length_take_of_le hn.le]
    split_ifs with u _ _ <;> simp
    omega
  · rw [part_rest v dp, format]
    by_cases u : Used S c t.length m
    · have k := used_level v h0 hl u
      simp [u, h0, hl, k, show t.length - 1 < G.deep by omega]
    · simp [u, part]

theorem last (ok : G.toChecks.Ok) (v : Valid S) (dp : depth S ≤ G.deep) (hl : t.length = depth S + 1) (no : ¬ Stops S t) :
    Shows (unif (Cell G)) (Fits S h t) (fun τ => part S t (plus τ S h)) ((unif (Draw G)).map (format S t)) := by
  let r (δ : Draw G) (c : G.Rg) := (δ c).2 0 * Ring.inverse (share S t c (S c).blocks.length 0)
  let d (δ : Draw G) (τ : Cell G) := rest fun c a => a.elim (r δ c) fun y => r δ c * slope S t c (plus τ S h c) y.1 y.2
  refine shows_move _ (fun δ τ => τ + d δ τ) (fun δ τ τ' e => ?_) (fun δ τ => forall₂_congr fun n hn => ?_) fun τ =>
      ⟨fun c => (0, fun m => part S t (plus τ S h) c m), fun δ => funext fun c => funext fun m => ?_⟩
  · have s (c n m) : slope S t c (plus τ S h c) n m = slope S t c (plus τ' S h c) n m := by
      rw [← (like_rest τ _ c).slope, ← (like_rest τ' _ c).slope]
      exact congrArg (fun x => slope S t c (plus x S h c) n m) e
    have : d δ τ = d δ τ' := by simp only [d, s]
    exact add_right_cancel (e.trans (this ▸ rfl))
  · refine iff_of_eq (congrArg _ (funext fun c => funext fun m => ?_))
    rw [part_rest v dp, List.length_take_of_le hn.le]
    split_ifs with u l k
    · rw [slope_take _ (by omega)]; simp
    · exact absurd ⟨by omega, used_level v u.2 l u.1⟩ k
    · omega
    · simp
  · rw [part_rest v dp, format]
    by_cases u : Used S c t.length m
    · obtain ⟨rfl, p⟩ : m = 0 ∧ ¬ (S c).Plain := by simpa [Used, hl] using u
      rw [if_pos ⟨u, by omega⟩, if_neg (by omega), if_pos u, if_neg (by omega), dif_pos (by norm_num), Option.elim, mul_assoc,
        Ring.inverse_mul_cancel _ (share_unit ok v p hl no), mul_one]
      rfl
    · simp [u, part]

variable {Q σ : Type} {R : Q → Type} (host : (x : Q) → σ → PMF (R x × σ)) (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins))

/-- The rest of a message, on the masks that give the parts so far. -/
theorem run (step : ∀ t : G.Talk, t.length ≤ depth S + 1 → ¬ Stops S t →
      Shows (unif (Cell G)) (Fits S h t) (fun τ => part S t (plus τ S h)) (drawn S t))
    (φ : Option G.Talk × σ → ℝ≥0∞) (n : ℕ) (g : G.Dg) (t : G.Talk) (s : σ) (hl : t.length + n = depth S + 2) (no : ¬ Stops S t) :
    mean (unif (Cell G)) (fun τ => ind (Fits S h t τ) * mean (lawWith host (talk S hash (fun t => pure (part S t (plus τ S h))) n g t) s) φ) =
      mean (unif (Cell G)) (fun τ => ind (Fits S h t τ)) * mean (lawWith host (talk S hash (fun t => sample (drawn S t)) n g t) s) φ := by
  induction n generalizing g t s with
  | zero => simp only [talk, mean_mul_const]
  | succ n ih =>
    simp only [talk, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_sample]
    rw [← step t (by omega) no, mean_fibres _ (fun τ => part S t (plus τ S h)) fun e τ => ind (Fits S h t τ) *
        mean (lawWith host (hash (t.length + 1) g e) s) fun r => mean (lawWith host (if Stops S (t ++ [(e, r.1.2)]) then pure none else
          talk S hash (fun t => pure (part S t (plus τ S h))) n r.1.1 (t ++ [(e, r.1.2)])) r.2) φ,
      mean_fibres _ (fun τ => part S t (plus τ S h)) fun e τ => ind (Fits S h t τ) *
        mean (lawWith host (hash (t.length + 1) g e) s) fun r => mean (lawWith host (if Stops S (t ++ [(e, r.1.2)]) then pure none else
          talk S hash (fun t => sample (drawn S t)) n r.1.1 (t ++ [(e, r.1.2)])) r.2) φ]
    refine tsum_congr fun e => ?_
    simp only [← mul_assoc, ← ind_and, ← mean_mul]
    rw [mean_comm, mean_comm (unif (Cell G))]
    refine mean_congr _ fun r _ => ?_
    split_ifs with k
    · rfl
    · simp only [and_comm (b := Fits S h t _), ← fits_append e r.1.2, mean_mul, mean_mul_const]
      exact ih _ _ _ (by simp; omega) k

theorem point_add {K : Type} [CommRing K] (π : SeedEngine.Points H K) (a : K) (F : Finset (Sets H f)) (p p' : Sets H f → K) (l : H) :
    π.point a (only F (p + p')) l = π.point a (only F p) l + π.point a (only F p') l := by
  simp only [SeedEngine.Points.point, only, ← sum_add_distrib, ← add_mul]
  exact sum_congr rfl fun U _ => by split_ifs <;> simp

/-- A hidden set without `j` gives the point of `j` any value. -/
theorem point_onto {K : Type} [CommRing K] (π : SeedEngine.Points H K) {a : K} (ha : π.Slot a) {F : Finset (Sets H f)} {U : Sets H f}
    (hU : U ∈ F) {j : H} (hj : j ∉ U.1) (y : K) : ∃ p, π.point a (only F p) j = y := by
  have u : IsUnit (π.phi a U.1 (π.x j)) :=
    IsUnit.prod_iff.2 fun l hl => (π.apart j l fun e => hj (e ▸ hl)).mul (ha l).ringInverse
  refine ⟨Pi.single U (y * Ring.inverse (π.phi a U.1 (π.x j))), ?_⟩
  rw [SeedEngine.Points.point, sum_eq_single_of_mem U (by simpa using hj) fun U' _ ne => by simp [only, ne]]
  simp [only, hU, mul_assoc, Ring.inverse_mul_cancel _ u]

theorem exists_without {C : Finset H} {F : Finset (Sets H f)} (hF : Hides C F) {j : H} (hj : j ∉ C) : ∃ U ∈ F, j ∉ U.1 := by
  obtain ⟨W, hW, n, all⟩ := hF.2.2
  obtain ⟨U, a, b, c⟩ := exists_subsuperset_card_eq (s := C) (t := W.erase j) (n := f)
    (fun l hl => mem_erase.2 ⟨fun e => hj (e ▸ hl), hW hl⟩) hF.1 (by have := pred_card_le_card_erase (s := W) (a := j); omega)
  exact ⟨⟨U, c⟩, all _ a (b.trans (erase_subset ..)), fun k => by simpa using b k⟩

/-- The hidden parts of the masks of `j` under `st`, at `j`. -/
def atProver (G : Accounting H f) (j : H) (st : G.Dg) : G.Masks →+ Cell G := .mk' (fun w c =>
    (fun i => (G.ptsP c).point (G.slot c) (only G.hidden ((w j st c).1 i)) j,
      fun a => (G.pts c).point (G.emb c (G.slot c)) (only G.hidden ((w j st c).2 a)) j))
  fun w w' => funext fun c => Prod.ext (funext fun i => point_add ..) (funext fun a => point_add ..)

theorem slot_emb (ok : G.Fine) (c : G.Rg) : (G.pts c).Slot (G.emb c (G.slot c)) := fun l => by
  rw [← (ok.2.2 c).2 l, ← map_sub]; exact ((ok.2.2 c).1 l).map _

theorem atProver_onto (ok : G.Fine) {j : H} (hj : j ∉ G.corrupt) (st : G.Dg) : Surjective (atProver G j st) := fun τ => by
  obtain ⟨U, hU, no⟩ := exists_without ok.2.1.1 hj
  choose p hp using fun c i => point_onto (G.ptsP c) (ok.2.2 c).1 hU no ((τ c).1 i)
  choose q hq using fun c a => point_onto (G.pts c) (slot_emb ok c) hU no ((τ c).2 a)
  exact ⟨fun _ _ c => (p c, q c), funext fun c => Prod.ext (funext (hp c)) (funext (hq c))⟩

/-- The first part gives each input wire the value of its inner form, whatever the masks are. -/
theorem wires_first (h : G.Hand) (c : G.Rg) : (S c).wires (h c) (part S [] h c) =
    ((h c).1, fun i => if i < (S c).inner.length then ((S c).inner[i]?.map (·.eval (h c).1)).getD 0 else 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Claim.wires]
  split_ifs with k
  · simp [part, Used, k]
  · rfl

theorem sound_plus (τ : Cell G) : Sound S (plus τ S h) (part S [] (plus τ S h)) ↔ Sound S h (part S [] h) :=
  forall_congr' fun c => by rw [wires_first, wires_first]; rfl
end Account
open Account

theorem oneMessage : OneMessage := fun H _ f G ok Q σ R host hash L j st S h s fair φ => by
  simp only [Log.Fouls, not_or, not_not] at fair
  obtain ⟨hj, -, v, -, dp, so, w⟩ := fair
  have e (x : G.Masks) : Checks.prove S hash (masked x j st S j (h j)) st =
      talk S hash (fun t => pure (part S t (plus (atProver G j st x) S (h j)))) (depth S + 2) st [] :=
    if_pos ((sound_plus (atProver G j st x)).2 so)
  have := run host hash (h := h j) (fun t hl no => by
    by_cases z : t.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 z
      exact first fun c => ⟨(w c).1, (w c).2.2⟩
    · by_cases l : t.length ≤ depth S
      · exact level v dp z l
      · exact last ok.1 v dp (by omega) no) φ (depth S + 2) st [] s (zero_add _) (by simp [Stops])
  simp only [show ∀ τ, Fits S (h j) [] τ by simp [Fits], ind_true, one_mul, mean_const] at this
  rw [← this, ← SeedEngine.Proof.Check.unif_map_onto _ (atProver_onto ok hj st), mean_map]
  simp only [e]
end RobustTools.Proof
