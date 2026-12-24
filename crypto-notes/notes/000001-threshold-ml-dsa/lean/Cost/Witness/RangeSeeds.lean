import Cost.Statement.RangeSeeds
import Cost.Witness.RangeKeys
/-! # Witnesses for range keys with seeds and scores -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Range.Seeds.Witness
open Classical Common RangeKeys Val Cost.Ladder
open ShortLived (rows Row)
open ShortLived.Witness (zeroSig zeroAt sure accepts_zero)
open Range.Witness (alone claim forge size_claim)
open Data (code)
variable {r : Row} {L k : ℕ}

/-- An adversary that asks for points, seeds and scores, and makes one query of `G_draw`. -/
def player (r : Row) (L : ℕ) : Full.Adversary (alone r L).G (deals (alone r L) 1) := fun i => .ask (.points 0 0) fun _ => .ask (.seeds 0 0) fun _ =>
  .ask (.scores 0 0 0) fun _ => .ask (.draw (0, 0, 0) 0) fun _ => .ret (claim i.1 Nilas.Witness.blank Nilas.Witness.blank)
/-- The form meets the premises of the claim. The adversary meets the caps with three moves, one of them for seeds, and the rules with one query. It
fails the caps with no request for seeds. -/
def CapsMet : Prop := ∀ r ∈ rows, ∀ L < 2 ^ 16, ((alone r L).Ok ∧ 2 ≤ (alone r L).Λ ∧ (alone r L).C.card ≤ (alone r L).G.f) ∧ Capped (F := alone r L) (player r L) ⟨⟨3, 2 ^ 17, 1, 2 ^ 20⟩, 1⟩ ∧ (Rules.counted 1).Bounds Full.Move.isHash (player r L) ∧
  ¬ Capped (F := alone r L) (player r L) ⟨⟨3, 2 ^ 17, 1, 2 ^ 20⟩, 0⟩
/-- One party with three lots, a deal in which lot 2 is spare, and a state in which the party has echoed it. -/
abbrev three (r : Row) (L : ℕ) : Form := ⟨r, 1, 1, 1, 3, 1, 1, L, ∅, []⟩
def spare (r : Row) (L : ℕ) : Deal (three r L).G := ⟨{0}, 0, fun _ => 0, fun _ _ => 1⟩
/-- A request for seeds is answered in that state, with the share of the seed of the spare lot. -/
def Answered : Prop := ∀ r L k a sk, (spare r L).Spare 0 2 ∧ ∃ p : Full.Code (three r L).G (deals (three r L) k) (Fin 1 → Fin 3 → Fin 17 → Fq),
  let s : Full.State (three r L).G := (State.empty.put 0 0 ⟨fun _ => none, some (spare r L), none, none, fun _ => none, fun _ => none⟩, ∅)
  Full.host a sk (.seeds 0 0) s = (some ·, s) <$> p ∧ ¬ p.Calls (fun _ => true) 0
def hopeful (r : Row) (L k : ℕ) : Full.Adversary (alone r L).G (deals (alone r L) k) := fun i =>
  (fun y => claim i.1 y.1 y.2) <$> (forge i.1 (i.2 0)).via fun x => call (R := Full.Move.Reply) (.base (.hash x))
/-- The game can be won: the adversary that hopes for the identity secret 0 meets the caps with six queries and has a positive chance. -/
def CanBeWon : Prop := ∀ r L k, Capped (F := alone r L) (hopeful r L k) ⟨⟨0, 0, 1, 2 ^ 20⟩, 0⟩ ∧ (Rules.counted 6).Bounds Full.Move.isHash (hopeful r L k) ∧
  0 < Full.chance (hopeful r L k) Ending.Forged

theorem capsMet : CapsMet := fun r hr L hL => by
  have z {p : Prop} [Decidable p] (h : ¬ p) (n : ℕ) : (true && decide p).toNat ≤ n := by simp [h]
  have fit (y : Full.Move (alone r L).G (deals (alone r L) 1)) (h : (code y).size ≤ 2 ^ 17) (h' : Neat y) : ¬ (2 ^ 17 < (code y).size ∨ ¬ Neat y) := not_or.2 ⟨not_lt.2 h, not_not.2 h'⟩
  have m : (code (matrix (0 : Full.Weights (alone r L).G (deals (alone r L) 1)))).size ≤ 2 ^ 16 + 2 ^ 15 := (Nilas.size_fn (b := 36000) fun b => by
    have one (y : Fin 1 → Fq) : (code y).size ≤ 26 := Nilas.size_fn (b := 24) fun _ => (Small.out _).trans (by decide +kernel)
    have a := Nilas.size_fn (f := (matrix (0 : Full.Weights (alone r L).G (deals (alone r L) 1)) b).1) fun _ => one _
    have a' := Nilas.size_fn (f := (matrix (0 : Full.Weights (alone r L).G (deals (alone r L) 1)) b).2.1) fun _ => one _
    have a'' := Nilas.size_fn (f := (matrix (0 : Full.Weights (alone r L).G (deals (alone r L) 1)) b).2.2) fun _ => one _
    exact (show _ = _ + (_ + _ + 1) + 1 from rfl).trans_le (Nat.succ_le_of_lt (Nat.lt_succ_of_le (Nat.add_le_add a (Nat.succ_le_succ (Nat.add_le_add a' a'')))) |>.trans (by decide))).trans
      (by decide : 2 * (36000 + 1) + 1 ≤ 2 ^ 16 + 2 ^ 15)
  refine ⟨⟨(Range.Witness.capsMet r hr L hL).1, le_rfl, Nat.zero_le _⟩, ⟨⟨fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩, fun _ _ _ _ _ => le_rfl⟩, fun i =>
      ⟨⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
        ⟨z (fit (.points 0 0) (show Nat.size 2 + 1 + (1 + 1 + 1) + 1 ≤ _ by decide) trivial) _, fun _ => ⟨z (fit (.seeds 0 0) (show Nat.size 3 + 1 + (Nat.size 2 + 1 + (1 + (1 + (Nat.size 4 + 1 + 1 + 1) + 1) + 1) + 1) + 1 ≤ _ by
          decide) trivial) _, fun _ => ⟨z (fit (.scores 0 0 0) (show Nat.size 4 + 1 + (1 + (1 + (code (matrix (0 : Full.Weights (alone r L).G (deals (alone r L) 1)))).size + 1) + 1) + 1 ≤ _ by
            rw [show Nat.size 4 = 3 by decide]; omega) trivial) _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
        fun _ _ _ _ => size_claim _ (Nat.zero_le _) (Nat.zero_le _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 1 fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩, fun h => ?_⟩
  exact absurd (show 1 ≤ 0 from ((h.2 (default, fun _ => (default : Instance))).1.2 none).1) (by decide)
theorem answered : Answered := fun r L k a sk => by
  have s : (spare r L).Spare 0 2 := by simp [Deal.Spare, spare]
  have n (b : Fin 3) (h : b ≠ 2) : ¬ (spare r L).Spare 0 b := by revert b; simp [Deal.Spare, spare, Fin.forall_fin_succ]
  refine ⟨s, each 1 fun i => each 3 fun b => if i ∉ (three r L).C ∧ (spare r L).Spare i b then (Full.poly · 0) <$> Full.read (.seed (0, i, b)) else pure 0,
    ?_, fun h => ?_⟩
  · have all (u : Full.State (three r L).G) (e : (u.1.proc 0 0).deal = some (spare r L)) : Full.host (X := deals (three r L) k) a sk (.seeds 0 0) u = (some ·, u) <$>
        each 1 fun i => each 3 fun b => if i ∉ (three r L).C ∧ (spare r L).Spare i b then (Full.poly · 0) <$> Full.read (.seed (0, i, b)) else pure 0 := by
      rw [Full.host, e]
      exact if_pos ⟨by simp, e, by simp only [Quorum, Setting.f]; exact Nat.le_add_right_of_le (Finset.card_pos.2 ⟨0, by simp [e]⟩)⟩
    exact all _ rfl
  simp only [each, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, n 0 (by decide), n 1 (by decide), s, Finset.notMem_empty, not_false_eq_true, and_false, and_true, if_true, if_false] at h
  exact absurd h.1 (by simp)
instance {G : Setting} {X : Full.Dealing G} : ∀ x : Full.Point G X, Countable x.Ans := fun x => by cases x <;> infer_instance
open ShortLived.Witness (fixed_bind fixed_map) in
theorem wins_at_zero (a a' : Rho × Mat) (sk) : lazy Full.Point.law (Ending.Forged <$> (do
    let y ← (hopeful r L k (a, fun _ => (a', 0))).serve (Full.host a sk) (.empty, ∅)
    pure ⟨a, fun _ => (a', 0), y.1, ← (RangeKeys.passes a (fun _ => (a', 0)) y.1).via fun x => Full.read (.h x), y.2.1⟩ : Full.Code (alone r L).G (deals (alone r L) k) _))
    (fun _ => none) True = 1 := by
  refine (ENNReal.toReal_eq_one_iff _).1 (sure _ fun g => ?_)
  let H (x : Bytes) : Out := g (.h x)
  let h (x : Bytes) : Full.Code (alone r L).G (deals (alone r L) k) Out := Full.read (.h x)
  let f := claim (r := r) (L := L) a (zeroAt H a' ([] ++ (PK.of a 0).encode ++ [])) (zeroAt H a [])
  have ran : fixed g ((hopeful r L k (a, fun _ => (a', 0))).serve (Full.host a sk) (.empty, ∅)) = .pure (f, .empty, ∅) := rfl
  have v (k : Rho × Mat) (m : Bytes) : fixed g ((accepts call 55 (.of k 0) m (zeroAt H k m) : P Prop).via h) = .pure True :=
    (congrArg (fixed g) (Common.via_accepts' ..)).trans (accepts_zero (hash := fun x => (call x : P Out).via h) (H := H) (fun _ => rfl) k m)
  have ok : fixed g ((RangeKeys.passes a (fun _ => (a', 0)) f).via h) = .pure True := by
    have all (p : P Prop) (e : fixed g (p.via h) = .pure True) : ∀ n, fixed g ((each n fun _ => p).via h) = .pure fun _ => True := fun n => by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Common.via_bind, ShortLived.Witness.fixed_bind, e, ih, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun i => by cases i using Fin.cases <;> rfl)
    unfold RangeKeys.passes
    rw [Common.via_bind, ShortLived.Witness.fixed_bind]
    refine (congrArg (PMF.bind · _) (all _ (v a' _) _)).trans ((PMF.pure_bind ..).trans ?_)
    simp only [f, claim, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Common.via_bind, ShortLived.Witness.fixed_bind, v, PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨fun _ _ => trivial, fun _ => rfl, List.nodup_singleton _, by simp⟩)
  rw [fixed_map, ShortLived.Witness.fixed_bind, ran, PMF.pure_bind, ShortLived.Witness.fixed_bind, ok, PMF.pure_bind]
  refine (PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ⟨trivial, ?_⟩))
  have : State.heldOn (State.empty : State (alone r L).G) a f.pk f.msg = ∅ := Finset.filter_eq_empty_iff.2 fun _ _ ⟨_, _, _, _, h, _⟩ => nomatch h.1
  change (State.heldOn .empty a f.pk f.msg).card < 1
  rw [this]; exact Nat.one_pos
theorem canBeWon : CanBeWon := fun r L k => by
  have main : (Stock.key 0).toReal ≤ Full.chance (hopeful r L k) Ending.Forged := by
    let rest (a : Rho × Mat) (u : Instance × (Rho × Mat) × Pair) := lazy Full.Point.law (Ending.Forged <$> (do
      let y ← (hopeful r L k (a, fun _ => u.1)).serve (Full.host a fun i => (Fin.cons u Fin.elim0 : Fin 1 → _) i |>.2) (.empty, ∅)
      pure ⟨a, fun _ => u.1, y.1, ← (RangeKeys.passes a (fun _ => u.1) y.1).via fun x => Full.read (.h x), y.2.1⟩ : Full.Code (alone r L).G (deals (alone r L) k) _)) fun _ => none
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Nilas.Witness.bind_ge (unif (Rho × Mat)) fun a => Nilas.Witness.bind_ge (unif (Rho × Mat)) fun a' => ?_)
    have c (u : Instance × (Rho × Mat) × Pair) : (fun i => ((Fin.cons u Fin.elim0 : Fin 1 → _) i).1) = fun _ => u.1 := funext fun i => by rw [Fin.eq_zero i]; rfl
    have z : shown false (image a'.2 0) = 0 := by rw [Common.image_zero]; funext i; simp [shown, scaleUp, high_form, modpm]
    have w : rest a ((a', shown false (image a'.2 0)), a', 0) True = 1 := by rw [z]; exact wins_at_zero a a' _
    refine le_trans (le_trans (by rw [w, mul_one]) (ENNReal.le_tsum (f := fun s => Stock.key s * rest a ((a', shown false (image a'.2 s)), a', s) True) 0))
      ((PMF.bind_apply ..).symm.trans (congrArg (fun f => Stock.key.bind f True) (funext fun s => ?_))).le
    simp only [rest, ← c]; rfl
  have len (o : Out) : (take 48 o).length ≤ 48 := List.length_take_le ..
  have six (o : Full.Move (alone r L).G (deals (alone r L) k) → Bool) (h : ∀ x, o (.base (.hash x)) = false) (i) : Law.Calls o (hopeful r L k i) 0 :=
    have e (x n) : (o (.base (.hash x))).toNat ≤ n := (congrArg Bool.toNat (h x)).le.trans (Nat.zero_le _)
    ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => trivial⟩⟩⟩⟩⟩⟩
  exact ⟨⟨⟨six _ fun _ => rfl, fun _ _ _ _ _ _ _ => le_rfl⟩, fun i => ⟨six _ (fun _ => rfl) i, six _ (fun _ => rfl) i, fun _ _ _ _ _ _ => size_claim _ (len _) (len _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 6 fun _ => ⟨show 1 ≤ 6 by decide, fun _ => ⟨show 1 ≤ 5 by decide, fun _ =>
      ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩⟩,
    (ENNReal.toReal_pos Nilas.Witness.zero_key (PMF.apply_ne_top _ _)).trans_le main⟩
end Cost.Range.Seeds.Witness
