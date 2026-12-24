import OutsideTables.Statement.Wire.Game
import MoulinTables.Witness.Wire.Wins

/-! # Both games can be won and lost

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins both games exactly as often as the key passes
its test. A forger whose output sets all hints never wins, whatever it did before. -/
noncomputable section
namespace OutsideTables.Witness
open Common Common.KeyOnly Function Classical
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables (KeyTest)
open MoulinTables.Witness (shownKey keysPass pr_zero)
open MoulinTables.Wire.Witness (ends pr_ends)
variable {p : Profile} {α : Type}

theorem pr_game {G : P Prop} (same : G.Same (sample (ideal Stock.key) >>= ends)) :
    Pr G = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr G := by
  have e : Pr G = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _
/-- A signature with all hints set. -/
def heavy : Sig := ⟨[], 0, fun _ => true⟩
theorem heavy_refused (H : Bytes → Out) (pk : PK) (msg : Bytes) {X : Prop} :
    ∀ a ∈ (fixed H (accepts call 55 pk msg heavy >>= fun b => pure (b ∧ X) : P Prop)).support, ¬ a := fun a ha x => by
  obtain ⟨b, hb, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  obtain ⟨c, -, hb⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 hb
  rw [(PMF.mem_support_pure_iff _ _).1 ha, (PMF.mem_support_pure_iff _ _).1 hb] at x
  exact absurd x.1.2 (by simp [heavy, weight])
variable (C C' : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ)

/-! ## On the ideal steps -/
def thief : Adversary p (Bytes × Sig) := call (R := Two (fun _ => Out) Call.Reply) (.inr .key) >>= fun r =>
  (rob r).via fun z => call (R := Two (fun _ => Out) Call.Reply) (.inl z)
/-- **The game on the ideal steps can be won,** exactly as often as a stock key passes the key test. -/
theorem winnable : Pr (game C Cs Q thief) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (game C Cs Q thief) := by
  refine pr_game (Prog.Same.right _ fun key => ?_)
  have a (c : P (Bytes × Sig)) (B : Book p) : (c.via fun z => call (R := Two (fun _ => Out) Call.Reply) (.inl z)).serve (σ := Book p)
      (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C Cs Q (B.Lets x) x B) B = (·, B) <$> c.via hash := by
    rw [serve_via, ← serve_still]
    exact congrArg (fun g => Prog.serve g c B) (funext₂ fun z B => serve_call ..)
  have b (c : P (Bytes × Sig)) (V : Vault p) : (c.via hash).serve (keeper key) V = (·, V) <$> c := by
    rw [serve_via]
    conv_rhs => rw [← via_self c, ← serve_still]
    exact congrArg (fun g => Prog.serve g c V) (funext₂ fun z V => serve_call ..)
  have e : ((around C Cs Q thief).serve (keeper key) {}).Same
      ((fun r => ((r, ({ key := shownKey key, keyed := True } : Book p)), ({} : Vault p))) <$> rob (shownKey key)) := by
    have k : Book.step C Cs Q (({} : Book p).Lets .key) .key {} = (fun k => (k, ({ key := k, keyed := True } : Book p))) <$> vault .key := by
      rw [Book.step, if_neg not_false]
    have t : around C Cs Q thief = vault .key >>= fun r => (·, ({ key := r, keyed := True } : Book p)) <$> (rob r).via hash := by
      rw [around, thief, serve_seq, serve_call]
      refine (congrArg (· >>= _) k).trans ?_
      rw [bind_map_left]
      exact congrArg _ (funext fun r => a _ _)
    rw [t, serve_seq, vault, serve_call]
    refine (Prog.Same.sample_pure _ _).trans (.of_eq ?_)
    rw [serve_map, b, Functor.map_map]; rfl
  exact (e.left _).trans (.of_eq (by rw [bind_map_left]; rfl))
/-- **It can be lost.** -/
theorem losable (A : Adversary p α) (msg : Bytes) : Pr (game C Cs Q ((fun _ => (msg, heavy)) <$> A)) = 0 := pr_zero fun H a ha => by
  obtain ⟨key, -, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  obtain ⟨r, hr, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  rw [around, serve_map, serve_map, Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, -, rfl⟩ := hr
  exact heavy_refused H _ _ a ha

/-! ## On messages -/
open Wire
def thiefOnMessages (R : Rings p) : Player R (Bytes × Sig) := call (R := Two (fun _ => Out) Move.Reply) (.inr (.key fun _ _ => {})) >>= fun r =>
  (rob r).via fun z => call (R := Two (fun _ => Out) Move.Reply) (.inl z)
/-- **The game on messages can be won,** exactly as often as a stock key passes the key test. -/
theorem winnableOnMessages (R : Rings p) : Pr (Wire.game C C' Cs Q (thiefOnMessages R)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧
    0.66 ≤ Pr (Wire.game C C' Cs Q (thiefOnMessages R)) := by
  refine pr_game (Prog.Same.right _ fun key => ?_)
  have e : (move (R := R) C C' Cs Q key (.key fun _ _ => {}) ({}, {})).Same
      (pure (shownKey key, { book := { key := shownKey key, keyed := True }, key := (shownKey key).elim (fun _ => {}) fun _ _ => {} }, {})) := by
    rw [move, booked, Book.step, if_neg not_false, serve_map, vault, serve_call]
    simp only [Stays, if_true, map_eq_pure_bind, bind_assoc, pure_bind]
    exact (Prog.Same.sample_pure _ _).trans (.refl _)
  refine ((one_call (A := Move.Reply (R := R)) (σ := Desk R × Vault p) Table.law
    (h := fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Cs Q key x s)
    (fun _ _ => rfl) e rob).left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl
/-- **It can be lost.** -/
theorem losableOnMessages {R : Rings p} (A : Player R α) (msg : Bytes) : Pr (Wire.game C C' Cs Q ((fun _ => (msg, heavy)) <$> A)) = 0 :=
  pr_zero fun H a ha => by
    obtain ⟨key, -, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    obtain ⟨r, hr, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    rw [run, aside, serve_map, serve_map, Functor.map_map, Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact heavy_refused H _ _ a ha

end OutsideTables.Witness
