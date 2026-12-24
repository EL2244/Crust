import MoulinMajority.Counted.Kept.Chain
import MoulinMajority.Counted.Kept.Proof.LanesFit
import MoulinMajority.Counted.Kept.Proof.Lends
import MoulinMajority.Counted.Witness.Proof.CombinedRest
open Cost Cost.Kept MoulinMajority.Counted.Combined.Witness MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Witness MoulinMajority.Counted.Kept.Base MoulinMajority.ManyKeys
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept.Sound
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit Cost.Circuit.Shape
open Cost.Data (code)
open Cost.Kept (Table value poly Truly)
open Cost.Kept.Sound (Fit Total poly_holds)
open MoulinMajority.Counted.Kept.Base (lent_fit truly_full)
variable {below : Bool} {a b r m x y ρ : ℕ} {E : Library} {w : Kept.Table} {Λ : ℕ → ℕ} {τ t u : Shape} {v : Val} {i : Option ℕ}

def Own (b r : ℕ) (n : Shape) : Prop := n = bits 1 ∧ b = 0 ∧ r = 2 ∨ ∃ i ∈ Finset.Ico b r, n = known (num i)
theorem lanes_cases (hu : (lanes below a b r τ).out i t = some u) : i = some 15 ∧ u = rows 256 (bits 23) ∨
    (∃ n t', i = some 16 ∧ t = node (known (num n)) t' ∧ below ∧ n < min b r ∧ u = bits 2049) ∨
    (∃ n t' T, i = some 17 ∧ t = node n t' ∧ τ = Shape.table T u ∧ Own b r n ∧ 1088 ≤ u.width) ∨
    (∃ n t', i = some 18 ∧ t = node n t' ∧ Own b r n ∧ (lends below).out (some 1) t' = some u) ∨
    (i = some 1 ∨ i = some 2 ∨ i = none ∧ below) ∧ (lends below).out i t = some u := by
  simp only [lanes] at hu
  split at hu
  · exact .inl ⟨rfl, (Option.some.inj hu).symm⟩
  · obtain ⟨c, hu⟩ := Option.ite_none_right_eq_some.1 hu
    exact .inr (.inl ⟨_, _, rfl, rfl, c.1, c.2, (Option.some.inj hu).symm⟩)
  · split at hu
    · obtain ⟨c, hu⟩ := Option.ite_none_right_eq_some.1 hu
      obtain rfl := Option.some.inj hu
      exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl, rfl, c.1, c.2⟩))
    · cases hu
  · obtain ⟨c, hu⟩ := Option.ite_none_right_eq_some.1 hu
    exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, c, hu⟩)))
  · exact .inr (.inr (.inr (.inr ⟨(Option.ite_none_right_eq_some.1 hu).1, hu⟩)))
def Whole (τ : Shape) : Prop := ∀ T u, τ = Shape.table T u → τ.Holds T
theorem lanes_full (W : Whole τ) : (lanes below a b r τ).Full := fun _ _ _ h => by
  obtain ⟨-, rfl⟩ | ⟨_, _, -, -, -, -, rfl⟩ | ⟨_, _, T, -, -, e, -⟩ | ⟨_, _, -, -, -, h⟩ | ⟨-, h⟩ := lanes_cases h
  exacts [rows_full (bits_full 23) 256, bits_full _, ⟨_, (e ▸ W _ _ e).2 (num 0)⟩, lends_full _ _ _ _ h, lends_full _ _ _ _ h]
variable {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)]
theorem lanes_fit (F : (lends below).Fits R' E ρ) (H : below → ∀ q (o : R' q), (bits 2049).Holds (code o)) (W : Whole τ)
    (T : Kept.Truly E R' ρ w) (x y m : ℕ) (Λ : ℕ → ℕ) : Fit (lanes below a b r τ) (through (τ.value.getD (num 0)) x y b m Λ w) := by
  have G := lent_fit F T
  intro i t u v hu s o e
  obtain ⟨rfl, rfl⟩ | ⟨n, t', rfl, rfl, c, -, rfl⟩ | ⟨n, t', T', rfl, rfl, rfl, -⟩ | ⟨n, t', rfl, rfl, -, hu⟩ | ⟨c, hu⟩ := lanes_cases hu
  · obtain ⟨A, e', rfl⟩ := Option.map_eq_some_iff.1 (show (w (.inr (2, v.snd))).map (poly v.fst) = some o from e)
    exact poly_holds (ρ := 0) (G (some 2) (known v.snd) _ v.snd (gives.1 below _) rfl A e') _
  · obtain ⟨k, -, e'⟩ := Option.bind_eq_some_iff.1 (show (stacked (Λ v.fst.nat) m v.snd).bind (fun k => w (.inl k)) = some o from e)
    obtain ⟨q, o', -, rfl, -⟩ := T.2 _ _ e'
    exact H c q o'
  · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 (show Option.map (fun k : Val => T'.get k.path) _ = some o from e)
    exact (W _ _ rfl).2 k
  · rcases v with _ | ⟨p, _ | ⟨q, q'⟩⟩
    · exact s.elim
    · obtain ⟨k, e', -⟩ := Option.bind_eq_some_iff.1 (show (grown x y _ _ (num 0)).bind _ = some o from e)
      simp [grown, stacked] at e'
    · obtain ⟨k, -, e'⟩ := Option.bind_eq_some_iff.1 (show Option.bind _ (fun k => w (.inr (1, pair k q'))) = some o from e)
      exact G (some 1) (node (known k) t'.right) u (pair k q') hu ⟨rfl, (parts_hold' s.2).2⟩ o e'
  · obtain rfl | rfl | ⟨rfl, -⟩ := c <;> exact G _ t u v hu s o e
def Stands (below : Bool) {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (E : Library) : Prop :=
  (∃ w, Kept.Truly E R' (2 ^ 14) w ∧ ∀ q : Q', ∃ o, w (.inl (code q)) = some o) ∧ ∀ w, Kept.Truly E R' (2 ^ 14) w → ∀ a b r τ x y m Λ, Whole τ →
    Fit (lanes below a b r τ) (through (τ.value.getD (num 0)) x y b m Λ w) ∧ (lanes below a b r τ).Full
open MoulinMajority in
theorem stands_of {G : Setup} (k : Kit G) (L : ∀ below j t u, (lends below).out (some j) t = some u → ∀ v, t.Holds v →
    ∀ o ∈ (E.law j v).support, u.Holds o) : (Stands false (Ask.Reply (ι := Hosts k)) E ∧ Stands false Nothing E) ∧
    Stands true (fun _ : Bytes => Out) E :=
  have no {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] : (lends false).Fits R' E (2 ^ 14) :=
    ⟨fun t _ e => absurd ((lends_none t).symm.trans e) nofun, L false⟩
  ⟨⟨⟨truly_full fun | .enc _ | .dec .. => ⟨none, show 1 ≤ 2 ^ 14 by decide⟩,
      fun _ T _ _ _ _ x y m Λ W => ⟨lanes_fit no nofun W T x y m Λ, lanes_full W⟩⟩,
    truly_full (·.elim), fun _ T _ _ _ _ x y m Λ W => ⟨lanes_fit no nofun W T x y m Λ, lanes_full W⟩⟩,
    truly_full fun _ => ⟨0, (Met.out_size' _).le.trans (by norm_num)⟩, fun _ T _ _ _ _ x y m Λ W =>
      ⟨lanes_fit ⟨fun t u e q hq o _ => lends_hash t u e q hq o, L true⟩ (fun _ _ o => out_holds (ρ := 0) o) W T x y m Λ, lanes_full W⟩⟩
open MoulinMajority in
theorem lends_stands {G : Setup} (k : Kit G) (D : Val → PMF ℤ) (z : ℕ → Search G) (y : Cheaters.Prices) :
    ∀ E ∈ [Witness.setting k D y.toPrices, Combined.Witness.setting k D z y],
      (Stands false (Ask.Reply (ι := Hosts k)) E ∧ Stands false Nothing E) ∧ Stands true (fun _ : Bytes => Out) E :=
  List.forall_mem_cons.2 ⟨stands_of k (lends_laws k D _), List.forall_mem_singleton.2 (stands_of k (Combined.Witness.laws k D z y))⟩
end MoulinMajority.Counted.Kept.Sound
