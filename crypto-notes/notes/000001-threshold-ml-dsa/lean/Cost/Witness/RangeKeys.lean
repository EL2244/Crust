import Cost.Proof.Range.LateParts
import Cost.Proof.Nilas.Tools
import Cost.Witness.Nilas
/-! # Witnesses for range keys with counted reductions -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Range.Witness
open Classical Common RangeKeys Val Cost.Ladder
open ShortLived (rows Row)
open ShortLived.Witness (zeroSig zeroAt sure accepts_zero)
open Data (code)

/-- One honest party, one session, two lots and the empty prefix. -/
abbrev alone (r : Row) (L : ℕ) : Form := ⟨r, 1, 1, 1, 2, 1, 1, L, ∅, []⟩
variable {r : Row} {L : ℕ}
def only : Fin (alone r L).G.D ↪ Party (alone r L).G := ⟨fun _ => 0, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; simp only [Setting.D, Setting.f] at *; omega)⟩
/-- A card for the key 0, with one signature on the empty message. -/
def claim (a : Rho × Mat) (σ s : Sig) : Forgery (alone r L).G := ⟨.of a 0, [], only, fun _ => σ, [], [s]⟩
/-- A deal that keeps lot 1 at every place, and one that keeps lot 0 at place 5. -/
def tidy : Deal (alone r L).G := ⟨{0}, 0, fun _ => 0, fun _ _ => 1⟩
def untidy : Deal (alone r L).G := ⟨{0}, 0, fun _ => 0, fun _ n => if n = 5 then 0 else 1⟩
/-- An adversary that asks for a dealing, echoes a deal and makes one query. -/
def player (d : Deal (alone r L).G) : Adversary (alone r L).G := fun i => .ask (.ask 0 0 .deal) fun _ => .ask (.ask 0 0 (.echoDeal d)) fun _ =>
  .ask (.hash []) fun _ => .ret (claim i.1 Nilas.Witness.blank Nilas.Witness.blank)
/-- The form is in range at each row. With the tidy deal the adversary meets the caps with two moves and the rules with one query. It fails the caps
with one move, and with the other deal, which has the same code. The tidy deal is well formed, so `RangeKeys.Witness.HonestRun` runs on deals of its form. -/
def CapsMet : Prop := ∀ r ∈ rows, ∀ L < 2 ^ 16, (alone r L).Ok ∧ Capped (F := alone r L) (player tidy) ⟨2, 2 ^ 12, 1, 2 ^ 20⟩ ∧
  (Rules.counted 1).Bounds Move.isHash (player (r := r) (L := L) tidy) ∧ ¬ Capped (F := alone r L) (player tidy) ⟨1, 2 ^ 12, 1, 2 ^ 20⟩ ∧
  ¬ Capped (F := alone r L) (player untidy) ⟨2, 2 ^ 12, 1, 2 ^ 20⟩ ∧ code (untidy (r := r) (L := L)) = code (tidy (r := r) (L := L)) ∧
  (tidy (r := r) (L := L)).Ok
/-- It hopes that the identity key has the secret 0, and makes the vouch and the signature under keys 0. -/
def forge (a : Rho × Mat) (k : Instance) : P (Sig × Sig) := do
  pure (← zeroSig call k.1 ([] ++ (PK.of a 0).encode ++ []), ← zeroSig call a [])
def hopeful (r : Row) (L : ℕ) : Adversary (alone r L).G := fun i =>
  (fun y => claim i.1 y.1 y.2) <$> (forge i.1 (i.2 0)).via fun x => call (R := Move.Reply) (.hash x)
/-- The game can be won. This adversary meets the caps with six queries, and wins whenever that secret is 0, which has a positive chance. -/
def CanBeWon : Prop := ∀ r L, Capped (F := alone r L) (hopeful r L) ⟨0, 0, 1, 2 ^ 20⟩ ∧ (Rules.counted 6).Bounds Move.isHash (hopeful r L) ∧
  (Stock.key 0).toReal ≤ chance (hopeful r L) Ending.Forged ∧ 0 < chance (hopeful r L) Ending.Forged
/-- The caps of `Steps` admit the moves of an honest run (`RangeKeys.Witness.HonestRun`), which reach the key and the responses: in all ranges a deal and a plan
fit `2^30` bits, and a vouch, a request and an answer fit `2^15` bits beside their terms and message. -/
def Admits : Prop := ∀ F : Form, F.Ok → ∀ κ l, let bits (x : Ask F.G) := (code (.ask κ l x : Move F.G)).size
  (∀ d, bits (.echoDeal d) ≤ 2 ^ 30) ∧ (∀ π, bits (.echoPlan π) ≤ 2 ^ 30) ∧ (∀ ops terms, bits (.vouch ops terms) ≤ (code terms).size + 2 ^ 15) ∧
  ∀ v < 2 ^ 13, (∀ msg sum, bits (.request v msg sum) ≤ (code msg).size + 2 ^ 15) ∧ ∀ ops, bits (.answer v ops) ≤ 2 ^ 15

theorem admits : Admits := fun F ok κ l => by
  have : Fine F := ⟨ok⟩
  have a : (code κ).size ≤ 65 := Nilas.size_nat (κ.isLt.trans ok.2.2.2.1)
  have b : (code l).size ≤ 8 := size_party l
  have t (x : Ask F.G) : (code (.ask κ l x : Move F.G)).size ≤ (code x).size + 80 := by
    change Nat.size 2 + 1 + ((code κ).size + ((code l).size + (code x).size + 1) + 1) + 1 ≤ _; rw [show Nat.size 2 = 2 by decide]; omega
  have s (j : ℕ) (h : j < 2 ^ 4) (v : Val) : (pair (num j) v).size ≤ v.size + 6 := by have := Nat.size_le.2 h; simp only [Val.size]; omega
  refine ⟨fun d => (t _).trans ?_, fun π => (t _).trans ?_, fun ops terms => (t _).trans ?_, fun v hv => ⟨fun msg sum => (t _).trans ?_, fun ops => (t _).trans ?_⟩⟩
  · have := size_deal (V := F.view) d; have := s 3 (by decide) (code d); change (pair (num 3) (code d)).size + 80 ≤ _; omega
  · have := size_deal (V := F.view) π.deal; have r := plan_small (V := F.view) π; have d := (ranges (F := F)).2.2.2.2.2.2.2.2
    have : (code π.r).size ≤ 8 := Nilas.size_nat (k := 7) (by omega)
    have : (code (π.P : _ → _)).size ≤ (π.r + 1) * (8 + 1) + 1 := Nilas.size_fn fun i => size_party _
    have : (code (π.K : _ → _)).size ≤ F.G.D * (8 + 1) + 1 := Nilas.size_fn fun i => size_party _
    have := size_six π.sum; have := s 5 (by decide) (code π)
    have : (code π).size = (code π.deal).size + ((code π.r).size + ((code (π.P : _ → _)).size + ((code (π.K : _ → _)).size + (code π.sum).size + 1) + 1) + 1) + 1 := rfl
    change (pair (num 5) (code π)).size + 80 ≤ _; omega
  · have := size_ops ops; have := s 7 (by decide) (pair (code ops) (code terms))
    change (pair (num 7) (pair (code ops) (code terms))).size + 80 ≤ _; simp only [Val.size] at *; omega
  · have := Nilas.pad_size (small (F := F)).2.1 sum; have := Nilas.size_nat hv; have := s 8 (by decide) (pair (code v) (pair (code msg) (code sum)))
    change (pair (num 8) (pair (code v) (pair (code msg) (code sum)))).size + 80 ≤ _; simp only [Val.size] at *; omega
  · have := size_ops ops; have := Nilas.size_nat hv; have := s 10 (by decide) (pair (code v) (code ops))
    change (pair (num 10) (pair (code v) (code ops))).size + 80 ≤ _; simp only [Val.size] at *; omega
theorem size_claim (a : Rho × Mat) {σ s : Sig} (h : σ.ct.length ≤ 48) (h' : s.ct.length ≤ 48) : (code (claim (r := r) (L := L) a σ s)).size ≤ 2 ^ 20 := by
  have b := Nilas.Witness.size_sig h; have c := Nilas.Witness.size_sig h'; have d := size_mat a.2
  have e : (code a.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
  have f : (code (high 0)).size ≤ 20000 := (Small.out (high 0)).trans (by decide +kernel)
  have n : (code ([] : Bytes)).size ≤ 2 := by decide +kernel
  have D : (alone r L).G.D = 1 := by simp [Setting.D, Setting.f]
  have k : (code (only (r := r) (L := L) : _ → Fin 1)).size ≤ 3 := (Nilas.size_fn (b := 1) fun _ => le_rfl).trans (by rw [D])
  have v : (code (fun _ : Fin (alone r L).G.D => σ)).size ≤ 40002 := (Nilas.size_fn (b := 40000) fun _ => b).trans (by rw [D])
  have l : (code [s]).size = (code s).size + 1 + 1 := rfl
  have all (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Val) : (pair (pair x₁ (pair x₂ x₃)) (pair x₄ (pair x₅ (pair x₆ (pair x₇ x₈))))).size =
    x₁.size + x₂.size + x₃.size + x₄.size + x₅.size + x₆.size + x₇.size + x₈.size + 7 := by simp only [Val.size]; omega
  exact (all (code a.1) (code a.2) (code (high 0)) (code ([] : Bytes)) (code (only (r := r) (L := L) : _ → Fin 1)) (code (fun _ : Fin (alone r L).G.D => σ))
    (code ([] : Bytes)) (code [s])).trans_le (by omega)
theorem capsMet : CapsMet := fun r hr L hL => by
  have one : ∀ r ∈ rows, 1 ≤ r.cap := by decide +kernel
  have z {p : Prop} [Decidable p] (h : ¬ p) : (true && decide p).toNat ≤ 0 := by simp [h]
  have a : ¬ (2 ^ 12 < (code (.ask 0 0 .deal : Move (alone r L).G)).size ∨ ¬ Neat (.ask 0 0 .deal : Move (alone r L).G)) :=
    not_or.2 ⟨not_lt.2 (show Nat.size 2 + 1 + (1 + (1 + (1 + 1 + 1) + 1) + 1) + 1 ≤ _ by decide), not_not.2 trivial⟩
  have b : ¬ (2 ^ 12 < (code (.ask 0 0 (.echoDeal tidy) : Move (alone r L).G)).size ∨ ¬ Neat (.ask 0 0 (.echoDeal tidy) : Move (alone r L).G)) := by
    refine not_or.2 ⟨not_lt.2 ?_, not_not.2 fun _ _ _ => rfl⟩
    have a₁ : (code (tidy (r := r) (L := L)).counted).size ≤ 10 := (by decide +kernel : (code fun i : Fin 1 => decide (i = 0)).size ≤ 10).trans_eq' (by
      congr 2; funext i; simp [tidy])
    have a₂ : (code (tidy (r := r) (L := L)).cm).size ≤ 1100 := (Nilas.size_fn (b := 1031) fun _ => Nilas.size_fn (b := 514) fun _ => Nilas.dig_size _).trans (by decide : 1 * (1031 + 1) + 1 ≤ 1100)
    have a₃ : (code (tidy (r := r) (L := L)).key).size ≤ 10 := (by decide +kernel : (code fun _ : Fin 1 => (0 : Fin 2)).size ≤ 10)
    have a₄ : (code (listed (tidy (r := r) (L := L)))).size ≤ 20 := (by decide +kernel : (code (α := Fin 1 → Fin 2 → Fin 2) fun _ _ => 1).size ≤ 20)
    change Nat.size 2 + 1 + (1 + (1 + (Nat.size 3 + 1 + ((code tidy.counted).size + ((code tidy.cm).size + ((code tidy.key).size + (code (listed tidy)).size + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
    rw [show Nat.size 2 = 2 by decide, show Nat.size 3 = 2 by decide]; omega
  refine ⟨⟨hr, le_rfl, (by decide : 1 ≤ 128), (by decide : 1 < 2 ^ 64), one r hr, (by decide : 2 ≤ 2 ^ 13), (by decide : 1 ≤ 2 ^ 13), (by decide : 1 < 2 ^ 13), hL, Nat.zero_le _⟩,
    ⟨⟨fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, fun _ _ _ _ => le_rfl⟩, fun i =>
      ⟨⟨z a, fun _ => ⟨(z b).trans (Nat.zero_le _), fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, fun _ _ _ => size_claim _ (Nat.zero_le _) (Nat.zero_le _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 1 fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩, fun h => ?_, fun h => ?_, rfl,
    by simp [tidy, Setting.D, Setting.f], fun _ => ⟨Nat.one_pos, fun _ => le_rfl, fun a (ha : a < 1) b (hb : b < 1) _ => by omega⟩⟩
  · exact absurd (show 1 ≤ 0 from ((h.1.1 (default, fun _ => (default : Instance))).2 none).1) (by decide)
  · have u : ¬ Neat (.ask 0 0 (.echoDeal untidy) : Move (alone r L).G) := fun t => absurd (t 0 5 (by decide : 1 ≤ 5)) (by decide : ¬ (0 : Fin 2) = 1)
    have := ((h.2 (default, fun _ => (default : Instance))).1.2 none).1
    simp [u, Move.isHash] at this
instance {G : Setting} : ∀ x : Point G, Countable x.Ans
  | .h _ => inferInstanceAs (Countable Out) | .g .. => inferInstanceAs (Countable (Dig × Cover G))
  | .coins _ => Function.Injective.countable (f := fun c : Coins G => (c.x, c.op, c.coef)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simpa using e
open ShortLived.Witness (fixed_bind fixed_map) in
theorem wins_at_zero (a a' : Rho × Mat) (sk) : lazy Point.law (Ending.Forged <$> (do
    let r ← ((hopeful r L (a, fun _ => (a', 0))).serve (host a) .empty).via (below a.2 sk)
    pure ⟨a, fun _ => (a', 0), r.1, ← (RangeKeys.passes a (fun _ => (a', 0)) r.1).via RangeKeys.hash, r.2⟩ : O (alone r L).G _)) (fun _ => none) True = 1 := by
  refine (ENNReal.toReal_eq_one_iff _).1 (sure _ fun g => ?_)
  let H (x : Bytes) : Out := g (.h x)
  have e : ∀ x, fixed g (RangeKeys.hash x : O (alone r L).G Out) = .pure (H x) := fun _ => rfl
  let f := claim (r := r) (L := L) a (zeroAt H a' ([] ++ (PK.of a 0).encode ++ [])) (zeroAt H a [])
  have ran : fixed g (((hopeful r L (a, fun _ => (a', 0))).serve (host a) .empty).via (below a.2 sk)) = .pure (f, .empty) := rfl
  have v (k : Rho × Mat) (m : Bytes) : fixed g ((accepts call 55 (.of k 0) m (zeroAt H k m) : P Prop).via RangeKeys.hash) = .pure True :=
    (congrArg (fixed g) (Common.via_accepts' ..)).trans (accepts_zero (hash := fun x => (call x : P Out).via RangeKeys.hash) (H := H) (fun _ => rfl) k m)
  have ok : fixed g ((RangeKeys.passes a (fun _ => (a', 0)) f).via RangeKeys.hash) = .pure True := by
    have all (p : P Prop) (h : fixed g (p.via RangeKeys.hash) = .pure True) : ∀ n, fixed g ((each n fun _ => p).via RangeKeys.hash) = .pure fun _ => True := fun n => by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Common.via_bind, ShortLived.Witness.fixed_bind, h, ih, PMF.pure_bind]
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
theorem canBeWon : CanBeWon := fun r L => by
  have main : (Stock.key 0).toReal ≤ chance (hopeful r L) Ending.Forged := by
    let rest (a : Rho × Mat) (k : Instance × (Rho × Mat) × Pair) := lazy Point.law (Ending.Forged <$> (do
      let r ← ((hopeful r L (a, fun _ => k.1)).serve (host a) .empty).via (below a.2 fun i => (Fin.cons k Fin.elim0 : Fin 1 → _) i |>.2)
      pure ⟨a, fun _ => k.1, r.1, ← (RangeKeys.passes a (fun _ => k.1) r.1).via RangeKeys.hash, r.2⟩ : O (alone r L).G _)) fun _ => none
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Nilas.Witness.bind_ge (unif (Rho × Mat)) fun a => Nilas.Witness.bind_ge (unif (Rho × Mat)) fun a' => ?_)
    have c (k : Instance × (Rho × Mat) × Pair) : (fun i => ((Fin.cons k Fin.elim0 : Fin 1 → _) i).1) = fun _ => k.1 := funext fun i => by rw [Fin.eq_zero i]; rfl
    have z : shown false (image a'.2 0) = 0 := by rw [Common.image_zero]; funext i; simp [shown, scaleUp, high_form, modpm]
    have w : rest a ((a', shown false (image a'.2 0)), a', 0) True = 1 := by rw [z]; exact wins_at_zero a a' _
    refine le_trans (le_trans (by rw [w, mul_one]) (ENNReal.le_tsum (f := fun s => Stock.key s * rest a ((a', shown false (image a'.2 s)), a', s) True) 0))
      ((PMF.bind_apply ..).symm.trans (congrArg (fun f => Stock.key.bind f True) (funext fun s => ?_))).le
    simp only [rest, ← c]; rfl
  have len (o : Out) : (take 48 o).length ≤ 48 := List.length_take_le ..
  have six (o : Move (alone r L).G → Bool) (h : ∀ x, o (.hash x) = false) (i) : Law.Calls o (hopeful r L i) 0 :=
    have e (x) : (o (.hash x)).toNat ≤ 0 := (congrArg Bool.toNat (h x)).le
    have e' (x n) : (o (.hash x)).toNat ≤ n := (e x).trans (Nat.zero_le _)
    ⟨e _, fun _ => ⟨e' _ _, fun _ => ⟨e' _ _, fun _ => ⟨e' _ _, fun _ => ⟨e' _ _, fun _ => ⟨e' _ _, fun _ => trivial⟩⟩⟩⟩⟩⟩
  exact ⟨⟨⟨six _ fun _ => rfl, fun _ _ _ _ _ _ _ => le_rfl⟩, fun i => ⟨six _ (fun _ => rfl) i, fun _ _ _ _ _ _ => size_claim _ (len _) (len _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 6 fun _ => ⟨show 1 ≤ 6 by decide, fun _ => ⟨show 1 ≤ 5 by decide, fun _ =>
      ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩⟩, main,
    (ENNReal.toReal_pos Nilas.Witness.zero_key (PMF.apply_ne_top _ _)).trans_le main⟩
end Cost.Range.Witness
