import MoulinTables.Witness.Two.Engine.Top.Join
import MoulinTables.Witness.Two.Engine.Honest.Point
import MoulinTables.Proof.Two.Engine.Values

/-! # Points of a zero nonce, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Over Honest Honest.Mail
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {key : Key}

theorem map_points {R R' : Type} [CommRing R] [CommRing R'] {π : Points p.Party R} {π' : Points p.Party R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') {y v} (sh : π.Shares s Set.univ p.f y v) (nil : φ v = 0) (j) :
    φ (y j) = π'.fill s' C'.1 0 (fun l => φ (y l)) j := by
  have e := (Proof.fills _ _ π _ z C'.1 v y).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh) j trivial
  rw [e, fill_add, map_add, map_fill φ h z hs, map_fill' φ h z hs, nil, ← fill_add]

/-- After a batch on streams with a zero nonce, the points of the nonce lie on polynomials with the value 0, in the first slot. -/
theorem zeroed (ok : F.Ok) {υ d hid rid} {a : F.Index} (ha : a.val = 0) (sl : F.slot 0 = default) {s : F.Home}
    (m : Mailed (truePlan X write lead back key υ d) key hid rid a s) (zero : nonceX ((hid.mix (table F C' υ)).src rid) a = 0) :
    Zeroed C'.1 s.mine (F.name rid a) ∧ ∀ j ∈ p.preparers, (s.mine j).slot (F.name rid a) = default := by
  obtain ⟨-, e₀, out, -, -, ⟨-, -, g', y, sh, ou⟩, mine, -⟩ := m
  let q := truePlan X write lead back key υ d
  let h := q.hand ((hid.mix q.known).src rid)
  have card : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by rw [ok.seeds, Fintype.card_finset_len, Fintype.card_fin]
  have one : a.val < 1 := by omega
  have sa : F.slot a = default := ha ▸ sl
  have fair : Fair key.2 h := ⟨fun l => by
    show ((storeOf key.2 0 0 (.ring p.row.wideTop) l).map _).getD 0 = _
    rw [storeOf, if_pos rfl]; rfl, fun _ => rfl⟩
  obtain ⟨x₁, x₂, -⟩ := valuesOut p F ∅ C' (X.layout (order fun _ => d)) (order fun _ => d) key.2 h (fun _ => ()) (q.prog.inView e₀) q.prog.depth ok card
    (fun _ => fair) le_rfl a one
  have ex : ∃ b, F.name rid a = F.name rid b := ⟨a, rfl⟩
  have ch : ex.choose = a := name_index ex
  have pt (j) (hj : j ∈ p.preparers) (k w u) (hu : q.prog.out k w = some u) : (((out j).held k w).map (·.point)).getD 0 = y k w j := by
    rw [Option.some.inj (ou j ⟨hj, notMem_empty _⟩)]
    dsimp only
    erw [hu]; rfl
  have o₁ (i) : q.prog.out (.ring p.row.wideTop) (a, .inl i) = some ⟨nonceWire a p.row.wideTop 1 (.inl i), none, ∅⟩ := if_pos ⟨one, rfl⟩
  have o₂ (i) : q.prog.out (.ring p.row.narrowTop) (a, .inr i) = some ⟨nonceWire a p.row.narrowTop 1 (.inr i), none, ∅⟩ := if_pos ⟨one, rfl⟩
  refine ⟨⟨fun i l => F.down₁ (y (.ring p.row.wideTop) (a, .inl i) l), fun i l => F.down₂ (y (.ring p.row.narrowTop) (a, .inr i) l), fun j hj => ?_⟩, fun j hj => ?_⟩ <;>
    simp only [mine j hj, learn, dif_pos ex, ch]
  · refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · rw [pt j hj _ _ _ (o₁ i)]
      exact map_points F.down₁ ok.down₁.1 (F.words.isSlot _) ((ok.down₁.2.1 _).trans (congrArg _ sa)) (sh _ _ _ (o₁ i))
        ((x₁ i).trans ((congrArg (fun x : Pair => (x.1 i : F.R.R₁)) zero).trans Int.cast_zero)) j
    · rw [pt j hj _ _ _ (o₂ i)]
      exact map_points F.down₂ ok.down₂.1 (F.words.isSlot _) ((ok.down₂.2.1 _).trans (congrArg _ sa)) (sh _ _ _ (o₂ i))
        ((x₂ i).trans ((congrArg (fun x : Pair => (x.2 i : F.R.R₂)) zero).trans Int.cast_zero)) j
  · exact sa

theorem sum_zero {A B : Type} [CommRing A] [AddCommGroup B] (π : Points p.Party A) {s : A} (z : π.Slot s) (pr : A →+ B) (k : A) {D O : Finset p.Party}
    (n : #D < #O) (y : p.Party → A) : ∑ j ∈ O, pr (π.weight s O j * k * π.fill s D 0 y j) = 0 := by
  have e := (Points.shares_fill z Set.univ D 0 y).interpolate (P := O) (Set.subset_univ _) n
  rw [← map_sum, show ∑ j ∈ O, π.weight s O j * k * π.fill s D 0 y j = k * ∑ j ∈ O, π.weight s O j * π.fill s D 0 y j by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, e, mul_zero, map_zero]
/-- Then the shares of each place sum to zero over its panel. -/
theorem shares_zero {ε : ℝ} (hp : p.Ok) (hR : F.R.Ok ε) (ok : F.Ok) {m : p.Party → Mine F.R} {n : Name} (z : Zeroed C'.1 m n)
    (sl : ∀ j ∈ p.preparers, (m j).slot n = default) :
    ∃ (a₁ : p.Party → Fin (5 * 256) → ZMod (2 ^ p.row.n)) (a₂ : p.Party → Fin (6 * 256) → ZMod (2 ^ (p.row.n - 1))),
      (∀ j, (m j).shares j n = (fun i => some (a₁ j i).val, fun i => some (a₂ j i).val)) ∧
      (∀ i, (p.wide n i).Nonempty ∧ ∑ j ∈ p.wide n i, a₁ j i = 0) ∧ ∀ i, (p.narrow n i).Nonempty ∧ ∑ j ∈ p.narrow n i, a₂ j i = 0 := by
  obtain ⟨y₁, y₂, z⟩ := z
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  have c₁ (i) : #C'.1 < #(p.wide n i) := by rw [C'.2, (hp.panels n).1]; omega
  have c₂ (i) : #C'.1 < #(p.narrow n i) := by rw [C'.2, (hp.panels n).2]; omega
  refine ⟨fun j i => F.R.pr₁ (F.R.pts₁.weight (F.R.slot₁ ((m j).slot n)) (p.wide n i) j * p.row.k₁ * (m j).x₁ n i),
    fun j i => F.R.pr₂ (F.R.pts₂.weight (F.R.slot₂ ((m j).slot n)) (p.narrow n i) j * p.row.k₂ * (m j).x₂ n i), fun _ => rfl,
    fun i => ⟨card_pos.1 ((Nat.zero_le _).trans_lt (c₁ i)), ?_⟩, fun i => ⟨card_pos.1 ((Nat.zero_le _).trans_lt (c₂ i)), ?_⟩⟩
  · refine (sum_congr rfl fun j hj => ?_).trans (sum_zero _ (hR.slots default).2.1 F.R.pr₁ p.row.k₁ (c₁ i) (y₁ i))
    have hj := (ok.panels n).1 i hj
    beta_reduce
    rw [sl j hj, (z j hj).1]
  · refine (sum_congr rfl fun j hj => ?_).trans (sum_zero _ (hR.slots default).2.2 F.R.pr₂ p.row.k₂ (c₂ i) (y₂ i))
    have hj := (ok.panels n).2.1 i hj
    beta_reduce
    rw [sl j hj, (z j hj).2]
theorem zeroSums : ZeroSums := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hR ok ha sl m zero =>
  let ⟨z, s⟩ := zeroed ok ha sl m zero
  let ⟨a₁, a₂, e, x, y⟩ := shares_zero hp hR ok z s
  ⟨a₁, a₂, e, fun i => (x i).2, fun i => (y i).2⟩

end MoulinTables.Two.Run.Top
