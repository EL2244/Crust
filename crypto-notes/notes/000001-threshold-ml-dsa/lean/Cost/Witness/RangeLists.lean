import Cost.Statement.RangeLists
import Cost.Witness.RangeSeeds
import RangeKeys.Main
/-! # Witnesses for range keys with lists and digests -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Range.Lists.Witness
open Classical Common RangeKeys Val Cost.Ladder
open ShortLived (rows Row)
open ShortLived.Witness (zeroSig zeroAt sure accepts_zero)
open Range.Witness (alone)
open Data (code)
variable {r : Row} {L : ℕ}

/-- One identity, lists of one place, and one opened session. -/
abbrev lone (r : Row) (L : ℕ) : Pool := ⟨alone r L, 1, 1, 1⟩
def list : Hashed.Members (lone r L).B := (fun _ => some ⟨0, Nat.one_pos⟩, [])
/-- A card for the key 0 against that list, with one signature on the empty message. -/
def claim (a : Rho × Mat) (σ s : Sig) : Hashed.Forgery (lone r L).B := ⟨list, [], .of a 0, Range.Witness.only (r := r) (L := L), fun _ => σ, [], [s]⟩
/-- An adversary that opens a session on the list, asks for seeds under the name 0 and makes one query of the hash of lists. -/
def player (r : Row) (L : ℕ) : Hashed.Adversary (lone r L).B (lone r L).X := fun i => .ask (.open (list, [], [])) fun _ =>
  .ask (.turn ⟨0, Nat.pow_pos (by decide)⟩ ∅ (.seeds ⟨0, Nat.one_pos⟩)) fun _ => .ask (.name (.list (.inl list))) fun _ => .ret (claim i.1 Nilas.Witness.blank Nilas.Witness.blank)
/-- The pool meets the premises of the claim, the list is sound, and the gains of classical and quantum adversaries are not negative. The adversary meets
the caps with two moves, one of them for seeds, and the rules with one query. It fails the caps with one move, and with no request for seeds. -/
def CapsMet : Prop := (∀ k, Hashed.Lazy.NotNegative (.counted k)) ∧ (∀ k d h, Hashed.Lazy.NotNegative (.quantum k d h)) ∧ ∀ r ∈ rows, ∀ L < 2 ^ 16,
  (lone r L).Ok ∧ (list (r := r) (L := L)).Sound ∧ Capped (player r L) ⟨⟨2, 2 ^ 6, 1, 2 ^ 20⟩, 1⟩ ∧ (Rules.counted 1).Bounds Hashed.Move.isHash (player r L) ∧
  ¬ Capped (player r L) ⟨⟨1, 2 ^ 6, 1, 2 ^ 20⟩, 1⟩ ∧ ¬ Capped (player r L) ⟨⟨2, 2 ^ 6, 1, 2 ^ 20⟩, 0⟩
/-- It hopes that the identity key has the secret 0. It reads the digest of the list, and makes the vouch and the signature under keys 0. -/
def forge (a : Rho × Mat) (k : Instance) (d : Dig) : P (Sig × Sig) := do
  pure (← zeroSig call k.1 (Hashed.Plain.vouch [] d (PK.of a 0) []), ← zeroSig call a [])
def hopeful (r : Row) (L : ℕ) : Hashed.Adversary (lone r L).B (lone r L).X := fun i => .ask (.name (.list (.inl list))) fun d =>
  (fun y => claim i.1 y.1 y.2) <$> (forge i.1 (i.2 ⟨0, Nat.one_pos⟩) d).via fun x => call (R := Hashed.Move.Reply) (.hash x)
/-- The game can be won: this adversary meets the caps with seven queries and has a positive chance. -/
def CanBeWon : Prop := ∀ r L, Capped (hopeful r L) ⟨⟨0, 0, 1, 2 ^ 20⟩, 0⟩ ∧ (Rules.counted 7).Bounds Hashed.Move.isHash (hopeful r L) ∧ 0 < Hashed.chance (hopeful r L)

theorem size_claim (a : Rho × Mat) {σ s : Sig} (h : σ.ct.length ≤ 48) (h' : s.ct.length ≤ 48) : (code (claim (r := r) (L := L) a σ s)).size ≤ 2 ^ 20 := by
  have b := Nilas.Witness.size_sig h; have c := Nilas.Witness.size_sig h'; have d := size_mat a.2
  have e : (code a.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
  have f : (code (high 0)).size ≤ 20000 := (Small.out (high 0)).trans (by decide +kernel)
  have n : (code ([] : Bytes)).size ≤ 2 := by decide +kernel
  have m : (code (list (r := r) (L := L))).size ≤ 20 := (by decide +kernel : (code (α := (Fin 1 → Option (Fin 1)) × Bytes) (fun _ => some 0, [])).size ≤ 20)
  have D : (alone r L).G.D = 1 := by simp [Setting.D, Setting.f]
  have k : (code (Range.Witness.only (r := r) (L := L) : _ → Fin 1)).size ≤ 3 := (Nilas.size_fn (b := 1) fun _ => le_rfl).trans (by rw [D])
  have v : (code (fun _ : Fin (alone r L).G.D => σ)).size ≤ 40002 := (Nilas.size_fn (b := 40000) fun _ => b).trans (by rw [D])
  have l : (code [s]).size = (code s).size + 1 + 1 := rfl
  have all (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Val) : (pair x₀ (pair x₄ (pair (pair x₁ (pair x₂ x₃)) (pair x₅ (pair x₆ (pair x₇ x₈)))))).size =
    x₀.size + x₁.size + x₂.size + x₃.size + x₄.size + x₅.size + x₆.size + x₇.size + x₈.size + 8 := by simp only [Val.size]; omega
  exact (all (code (list (r := r) (L := L))) (code a.1) (code a.2) (code (high 0)) (code ([] : Bytes)) (code (Range.Witness.only (r := r) (L := L) : _ → Fin 1))
    (code (fun _ : Fin (alone r L).G.D => σ)) (code ([] : Bytes)) (code [s])).trans_le (by omega)
theorem sound : (list (r := r) (L := L)).Sound := ⟨by simp [Hashed.Members.bad, list], fun i j _ _ _ => Subsingleton.elim (α := Fin 1) i j⟩
theorem capsMet : CapsMet := ⟨RangeKeys.Main.hashedLazyUnforgeable.1, RangeKeys.Main.hashedLazyUnforgeable.2.1, fun r hr L hL => by
  have z {p : Prop} [Decidable p] (h : ¬ p) (n : ℕ) : (true && decide p).toNat ≤ n := by simp [h]
  have fit (y : Hashed.Move (lone r L).B (lone r L).X) (h : (code y).size ≤ 2 ^ 6) (h' : Neat y) : ¬ (2 ^ 6 < (code y).size ∨ ¬ Neat y) := not_or.2 ⟨not_lt.2 h, not_not.2 h'⟩
  have a : (code (.open (list, [], []) : Hashed.Move (lone r L).B (lone r L).X)).size ≤ 2 ^ 6 :=
    (by decide +kernel : (code (α := ℕ × ((Fin 1 → Option (Fin 1)) × Bytes) × Bytes × Bytes) (4, (fun _ => some 0, []), [], [])).size ≤ 2 ^ 6)
  have s : (code (∅ : Finset (Fin 1))).size ≤ 4 := Nilas.size_fn (b := 2) fun _ => Small.out _
  refine ⟨⟨(Range.Witness.capsMet r hr L hL).1, le_rfl, (by decide : 1 ≤ 16), (by decide : 1 ≤ 2 ^ 20), (by decide : 1 ≤ 2 ^ 64)⟩, sound,
    ⟨⟨fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, fun _ _ _ _ => le_rfl⟩, fun i =>
      ⟨⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, ⟨z (fit _ a trivial) _, fun _ => ⟨z (fit (.turn _ ∅ (.seeds _))
        (show Nat.size 5 + 1 + (1 + ((code (∅ : Finset (Fin 1))).size + (Nat.size 2 + 1 + 1 + 1) + 1) + 1) + 1 ≤ _ by
          rw [show Nat.size 5 = 3 by decide, show Nat.size 2 = 2 by decide]; omega) trivial) _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
        fun _ _ _ => size_claim _ (Nat.zero_le _) (Nat.zero_le _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 1 fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd (show 1 ≤ 0 from ((h.1.1 (default, fun _ => (default : Instance))).2 ()).1) (by decide)
  · exact absurd (show 1 ≤ 0 from ((h.2 (default, fun _ => (default : Instance))).1.2 ()).1) (by decide)⟩
instance {G : Setting} {B : Hashed.Book G} {X : Full.Dealing G} : ∀ x : Hashed.Point B X, Countable x.Ans
  | .inl z => inferInstanceAs (Countable z.Ans) | .inr _ => inferInstanceAs (Countable Dig)
/-- The game after the draws of the matrix and of the identity key. -/
def rest (a : Rho × Mat) (k : Fin 1 → Instance × (Rho × Mat) × Pair) : Hashed.Code (lone r L).B (lone r L).X Prop := do
  let y ← ((hopeful r L (a, fun j => (k j).1)).serve (Hashed.host a) .empty).via (Hashed.below fun j => (k j).2)
  let d : Dig ← call (Sum.inr (Hashed.Name.list (.inl y.1.L)))
  let ok ← Hashed.onH (Hashed.passes a (fun j => (k j).1) y.1 d)
  pure ((ok ∧ (y.2.held a y.1).card < y.1.sigs.length) ∨ y.2.clash)
theorem wins_at_zero (a a' : Rho × Mat) (sk) : lazy Hashed.Point.law (rest (r := r) (L := L) a fun _ => ((a', 0), sk)) (fun _ => none) True = 1 := by
  refine (ENNReal.toReal_eq_one_iff _).1 (sure _ fun g => ?_)
  let H (x : Bytes) : Out := g (.inl (.h x))
  let d : Dig := g (.inr (.list (.inl list)))
  let h (x : Bytes) : Hashed.Code (lone r L).B (lone r L).X Out := call (Sum.inl (Full.Point.h x))
  let f := claim (r := r) (L := L) a (zeroAt H a' (Hashed.Plain.vouch [] d (PK.of a 0) [])) (zeroAt H a [])
  have ran : fixed g (((hopeful r L (a, fun _ => (a', 0))).serve (Hashed.host a) .empty).via (Hashed.below fun _ => sk)) = .pure (f, .empty) := rfl
  have v (k : Rho × Mat) (m : Bytes) : fixed g ((accepts call 55 (.of k 0) m (zeroAt H k m) : P Prop).via h) = .pure True :=
    (congrArg (fixed g) (Common.via_accepts' ..)).trans (accepts_zero (hash := fun x => (call x : P Out).via h) (H := H) (fun _ => rfl) k m)
  have ok : fixed g (Hashed.onH (Hashed.passes a (fun _ => (a', 0)) f d)) = .pure True := by
    have all (p : P Prop) (e : fixed g (p.via h) = .pure True) : ∀ n, fixed g ((each n fun _ => p).via h) = .pure fun _ => True := fun n => by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Common.via_bind, ShortLived.Witness.fixed_bind, e, ih, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun i => by cases i using Fin.cases <;> rfl)
    change fixed g ((Hashed.passes a (fun _ => (a', 0)) f d).via h) = _
    unfold Hashed.passes
    rw [Common.via_bind, ShortLived.Witness.fixed_bind]
    refine (congrArg (PMF.bind · _) (all _ (v a' _) _)).trans ((PMF.pure_bind ..).trans ?_)
    simp only [f, claim, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Common.via_bind, ShortLived.Witness.fixed_bind, v, PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨sound, fun _ => trivial, fun _ => rfl, List.nodup_singleton _, by simp⟩)
  rw [rest, ShortLived.Witness.fixed_bind]
  refine (congrArg (PMF.bind · _) ran).trans ((PMF.pure_bind ..).trans ?_)
  change fixed g (Hashed.onH (Hashed.passes a (fun _ => (a', 0)) f d) >>= _) = _
  rw [ShortLived.Witness.fixed_bind, ok, PMF.pure_bind]
  have : Hashed.State.held (Hashed.State.empty : Hashed.State (lone r L).B) a f = ∅ := Finset.filter_eq_empty_iff.2 fun _ _ u => u.1
  exact congrArg PMF.pure (eq_true (.inl ⟨trivial, (congrArg Finset.card this).trans_lt Nat.one_pos⟩))
theorem canBeWon : CanBeWon := fun r L => by
  have main : (Stock.key 0).toReal ≤ Hashed.chance (hopeful r L) := by
    let on (a : Rho × Mat) (u : Instance × (Rho × Mat) × Pair) := lazy Hashed.Point.law (rest (r := r) (L := L) a fun _ => u) fun _ => none
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Nilas.Witness.bind_ge (unif (Rho × Mat)) fun a => Nilas.Witness.bind_ge (unif (Rho × Mat)) fun a' => ?_)
    have c (u : Instance × (Rho × Mat) × Pair) : (Fin.cons u Fin.elim0 : Fin 1 → _) = fun _ => u := funext fun i => by rw [Fin.eq_zero i]; rfl
    have z : shown false (image a'.2 0) = 0 := by rw [Common.image_zero]; funext i; simp [shown, scaleUp, high_form, modpm]
    have w : on a ((a', shown false (image a'.2 0)), a', 0) True = 1 := by rw [z]; exact wins_at_zero a a' _
    refine le_trans (le_trans (by rw [w, mul_one]) (ENNReal.le_tsum (f := fun s => Stock.key s * on a ((a', shown false (image a'.2 s)), a', s) True) 0))
      ((PMF.bind_apply ..).symm.trans (congrArg (fun f => Stock.key.bind f True) (funext fun s => ?_))).le
    simp only [on, ← c]; rfl
  have len (o : Out) : (take 48 o).length ≤ 48 := List.length_take_le ..
  have seven (o : Hashed.Move (lone r L).B (lone r L).X → Bool) (h : ∀ x, o (.hash x) = false) (h' : ∀ x, o (.name x) = false) (i) : Law.Calls o (hopeful r L i) 0 :=
    have e (x n) : (o (.hash x)).toNat ≤ n := (congrArg Bool.toNat (h x)).le.trans (Nat.zero_le _)
    ⟨(congrArg Bool.toNat (h' _)).le, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
  exact ⟨⟨⟨seven _ (fun _ => rfl) fun _ => rfl, fun _ _ _ _ _ _ _ _ => le_rfl⟩, fun i => ⟨seven _ (fun _ => rfl) (fun _ => rfl) i, seven _ (fun _ => rfl) (fun _ => rfl) i,
      fun _ _ _ _ _ _ _ => size_claim _ (len _) (len _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 7 fun _ => ⟨show 1 ≤ 7 by decide, fun _ => ⟨show 1 ≤ 6 by decide, fun _ => ⟨show 1 ≤ 5 by decide, fun _ =>
      ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩,
    (ENNReal.toReal_pos Nilas.Witness.zero_key (PMF.apply_ne_top _ _)).trans_le main⟩
end Cost.Range.Lists.Witness
