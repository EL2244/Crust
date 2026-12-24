import RobustTools.Proof.Grids.ViewPlan
import RobustTools.Proof.Grids.ViewLast
import RobustTools.Proof.AccountsOne
/-! One message from uniform masks: each part is uniform on the masks that give the earlier parts. -/
noncomputable section
namespace RobustTools.Grids
open Finset Function Classical Common
open RobustTools.Checks (said coin depth Used Stops talk)
open RobustTools.Accounting (masked drawn)
open RobustTools.Proof.Account (shows_move Cell Draw plus format rest atProver atProver_onto wires_first)
open RobustTools.Grids.Form
open SeedEngine (Sets)
open SeedEngine.Proof.Hidden
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Account
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f}
/-- The masks give each part so far. -/
def Fits (S : Statement G.toChecks) (h : G.Hand) (t : G.Talk) (τ : Cell G) : Prop :=
  ∀ n (hn : n < t.length), t[n].1 = part S (t.take n) (plus τ (shape S) h)

variable {S : Statement G.toChecks} {h : G.Hand} {t : G.Talk}

theorem fits_append (e : G.Part) (a : G.Coins) (τ : Cell G) : Fits S h (t ++ [(e, a)]) τ ↔ Fits S h t τ ∧ part S t (plus τ (shape S) h) = e := by
  refine ⟨fun k => ⟨fun n hn => ?_, ?_⟩, fun ⟨k, k'⟩ n hn => ?_⟩
  · have := k n (by simp; omega)
    rwa [List.getElem_append_left hn, List.take_append_of_le_length hn.le] at this
  · simpa using (k t.length (by simp)).symm
  · by_cases l : n < t.length
    · rw [List.getElem_append_left l, List.take_append_of_le_length l.le]; exact k n l
    · obtain rfl : n = t.length := by simp at hn; omega
      simpa using k'.symm

theorem like_rest (τ : Cell G) (d) (c : G.Rg) : Like (plus τ (shape S) h c) (plus (τ + rest d) (shape S) h c) := ⟨rfl, fun i => by simp [plus, rest]⟩

theorem part_rest (v : Valid S) (dp : depth (shape S) ≤ G.deep) (τ : Cell G) (d) (c : G.Rg) (m : ℕ) :
    part S t (plus (τ + rest d) (shape S) h) c m = part S t (plus τ (shape S) h) c m + if Used (shape S) c t.length m ∧ t.length ≠ 0 then
      if t.length ≤ depth (shape S) then d c none * slope S t c (plus τ (shape S) h c) (t.length - 1) m -
        (if k : t.length - 1 < G.deep ∧ m < 15 then d c (some (⟨_, k.1⟩, ⟨m, k.2⟩)) else 0)
      else d c none * share S t c (shape S c).blocks.length 0 else 0 := by
  rw [part_like (like_rest τ d c)]
  congr 1
  split_ifs with u l k
  · simp [plus, rest, k]
  · exact absurd ⟨by omega, used_level v u.2 l u.1⟩ k
  · simp [plus, rest]
  · rfl

theorem first (w : ∀ c, (shape S c).inner.length ≤ G.wide ∧ ∀ i < (shape S c).small, part S [] h c i ∈ (G.emb c).range) :
    SeedEngine.Proof.Hidden.Shows (unif (Cell G)) (Fits S h []) (fun τ => part S [] (plus τ (shape S) h)) ((unif (Draw G)).map (format (shape S) [])) := by
  have e : Fits S h [] = RobustTools.Proof.Account.Fits (shape S) h [] := funext fun _ => by simp [Fits, RobustTools.Proof.Account.Fits]
  rw [e]
  exact RobustTools.Proof.Account.first (S := shape S) w

theorem level (v : Valid S) (dp : depth (shape S) ≤ G.deep) (h0 : t.length ≠ 0) (hl : t.length ≤ depth (shape S)) :
    SeedEngine.Proof.Hidden.Shows (unif (Cell G)) (Fits S h t) (fun τ => part S t (plus τ (shape S) h)) ((unif (Draw G)).map (format (shape S) t)) := by
  refine shows_move _ (fun δ τ => τ + rest fun c a => a.elim 0 fun y => if y.1.val = t.length - 1 then -(δ c).2 y.2 else 0)
    (fun _ => add_left_injective _) (fun δ τ => forall₂_congr fun n hn => ?_) fun τ =>
      ⟨fun c => (0, fun m => part S t (plus τ (shape S) h) c m), fun δ => funext fun c => funext fun m => ?_⟩
  · refine iff_of_eq (congrArg _ (funext fun c => funext fun m => ?_))
    rw [part_rest v dp, List.length_take_of_le hn.le]
    split_ifs with u _ _ <;> simp
    omega
  · rw [part_rest v dp, format]
    by_cases u : Used (shape S) c t.length m
    · have k := used_level v h0 hl u
      simp [u, h0, hl, k, show t.length - 1 < G.deep by omega]
    · simp [u, part]

theorem last (ok : G.toChecks.Ok) (v : Valid S) (dp : depth (shape S) ≤ G.deep) (hl : t.length = depth (shape S) + 1) (no : ¬ Stops (shape S) t) :
    SeedEngine.Proof.Hidden.Shows (unif (Cell G)) (Fits S h t) (fun τ => part S t (plus τ (shape S) h)) ((unif (Draw G)).map (format (shape S) t)) := by
  let r (δ : Draw G) (c : G.Rg) := (δ c).2 0 * Ring.inverse (share S t c (shape S c).blocks.length 0)
  let d (δ : Draw G) (τ : Cell G) := rest fun c a => a.elim (r δ c) fun y => r δ c * slope S t c (plus τ (shape S) h c) y.1 y.2
  refine shows_move _ (fun δ τ => τ + d δ τ) (fun δ τ τ' e => ?_) (fun δ τ => forall₂_congr fun n hn => ?_) fun τ =>
      ⟨fun c => (0, fun m => part S t (plus τ (shape S) h) c m), fun δ => funext fun c => funext fun m => ?_⟩
  · have s (c n m) : slope S t c (plus τ (shape S) h c) n m = slope S t c (plus τ' (shape S) h c) n m := by
      rw [← (like_rest τ _ c).slope, ← (like_rest τ' _ c).slope]
      exact congrArg (fun x => slope S t c (plus x (shape S) h c) n m) e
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
    by_cases u : Used (shape S) c t.length m
    · obtain ⟨rfl, p⟩ : m = 0 ∧ ¬ (shape S c).Plain := by simpa [Used, hl] using u
      rw [if_pos ⟨u, by omega⟩, if_neg (by omega), if_pos u, if_neg (by omega), dif_pos (by norm_num), Option.elim, mul_assoc,
        Ring.inverse_mul_cancel _ (share_unit ok v p hl no), mul_one]
      rfl
    · simp [u, part]

theorem sound_plus (τ : Cell G) : Sound S (plus τ (shape S) h) (part S [] (plus τ (shape S) h)) ↔ Sound S h (part S [] h) :=
  forall_congr' fun c => by
    rw [show ∀ h, part S [] h = Checks.part (shape S) [] h from fun _ => rfl, show part S [] h = Checks.part (shape S) [] h from rfl, wires_first, wires_first]
    rfl

variable {Q σ : Type} {R : Q → Type} (host : (x : Q) → σ → PMF (R x × σ)) (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins))

/-- The rest of a message, on the masks that give the parts so far. -/
theorem run (step : ∀ t : G.Talk, t.length ≤ depth (shape S) + 1 → ¬ Stops (shape S) t →
      SeedEngine.Proof.Hidden.Shows (unif (Cell G)) (Fits S h t) (fun τ => part S t (plus τ (shape S) h)) (drawn (shape S) t))
    (φ : Option G.Talk × σ → ℝ≥0∞) (n : ℕ) (g : G.Dg) (t : G.Talk) (s : σ) (hl : t.length + n = depth (shape S) + 2) (no : ¬ Stops (shape S) t) :
    mean (unif (Cell G)) (fun τ => ind (Fits S h t τ) * mean (lawWith host (talk (shape S) hash (fun t => pure (part S t (plus τ (shape S) h))) n g t) s) φ) =
      mean (unif (Cell G)) (fun τ => ind (Fits S h t τ)) * mean (lawWith host (talk (shape S) hash (fun t => sample (drawn (shape S) t)) n g t) s) φ := by
  induction n generalizing g t s with
  | zero => simp only [talk, mean_mul_const]
  | succ n ih =>
    simp only [talk, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_sample]
    rw [← step t (by omega) no, mean_fibres _ (fun τ => part S t (plus τ (shape S) h)) fun e τ => ind (Fits S h t τ) *
        mean (lawWith host (hash (t.length + 1) g e) s) fun r => mean (lawWith host (if Stops (shape S) (t ++ [(e, r.1.2)]) then pure none else
          talk (shape S) hash (fun t => pure (part S t (plus τ (shape S) h))) n r.1.1 (t ++ [(e, r.1.2)])) r.2) φ,
      mean_fibres _ (fun τ => part S t (plus τ (shape S) h)) fun e τ => ind (Fits S h t τ) *
        mean (lawWith host (hash (t.length + 1) g e) s) fun r => mean (lawWith host (if Stops (shape S) (t ++ [(e, r.1.2)]) then pure none else
          talk (shape S) hash (fun t => sample (drawn (shape S) t)) n r.1.1 (t ++ [(e, r.1.2)])) r.2) φ]
    refine tsum_congr fun e => ?_
    simp only [← mul_assoc, ← ind_and, ← mean_mul]
    rw [mean_comm, mean_comm (unif (Cell G))]
    refine mean_congr _ fun r _ => ?_
    split_ifs with k
    · rfl
    · simp only [and_comm (b := Fits S h t _), ← fits_append e r.1.2, mean_mul, mean_mul_const]
      exact ih _ _ _ (by simp; omega) k

end Account
open Account

theorem oneMessage : OneMessage := fun H _ f G ok Q σ R host hash L j st S h s fair φ => by
  simp only [Log.Fouls, not_or, not_not] at fair
  obtain ⟨hj, -, v, -, dp, so, w⟩ := fair
  have e (x : G.Masks) : prove S hash (masked x j st (shape S) j (h j)) st =
      talk (shape S) hash (fun t => pure (part S t (plus (atProver G j st x) (shape S) (h j)))) (depth (shape S) + 2) st [] :=
    if_pos ((sound_plus (atProver G j st x)).2 so)
  have := run host hash (h := h j) (fun t hl no => by
    by_cases z : t.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 z
      exact first fun c => ⟨(w c).1, (w c).2.2⟩
    · by_cases l : t.length ≤ depth (shape S)
      · exact level v dp z l
      · exact last ok.1 v dp (by omega) no) φ (depth (shape S) + 2) st [] s (zero_add _) (by simp [Stops])
  simp only [show ∀ τ, Fits S (h j) [] τ by simp [Fits], ind_true, one_mul, mean_const] at this
  rw [← this, ← SeedEngine.Proof.Check.unif_map_onto _ (atProver_onto ok hj st), mean_map]
  simp only [e]
end RobustTools.Grids
