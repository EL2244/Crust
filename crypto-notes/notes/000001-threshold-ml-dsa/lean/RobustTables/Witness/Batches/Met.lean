import RobustTables.Witness.Batches.Frame
import RobustTables.Witness.Batches.Layouts
import RobustTables.Witness.Rows.Firm

/-! # The premises of the claims on batches are met among 4 and among 25 holders

The number of a batch holds the name of the run above the bits that name its preparers. A batch has 128 numbers for attempts, kits and coins. The panels of an attempt follow from
the preparers and from its index. Strings for replies are numbers: one part names the reply to a round, and the other part the notes. The instance is not cheap: requests, replies, notes and
names are numbered by choice. -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Witness (Sized Roomy counted exists_pairs)
open MoulinTables.Wire.Witness (AsInText)
open MoulinCores (bits Picked)
open RobustTools (Extra)
open RobustTables.Witness.Rows (panel card_panel panel_mono crew le_crew exists_bits)

/-! ## Names -/
section Names
variable {N : ℕ}
/-- The number whose bits name the members of `S`. -/
def code (S : Finset (Fin N)) : ℕ := (exists_bits (fun j => decide (∃ i ∈ S, i.val = j)) N).choose
theorem code_lt (S : Finset (Fin N)) : code S < 2 ^ N := (exists_bits _ N).choose_spec.1
theorem code_bits (S : Finset (Fin N)) (k : ℕ) : ({j | (2 ^ N * k + code S).testBit j} : Finset (Fin N)) = S := by
  have e : ∀ j < N, (code S).testBit j = decide (∃ i ∈ S, i.val = j) := (exists_bits _ N).choose_spec.2
  ext j; simp [Nat.testBit_two_pow_mul_add _ (code_lt S), e j j.2, Fin.val_inj]
theorem code_inj {S S' : Finset (Fin N)} {k k' : ℕ} (h : 2 ^ N * k + code S = 2 ^ N * k' + code S') : k = k' ∧ S = S' := by
  refine ⟨?_, by rw [← code_bits S k, h, code_bits]⟩
  have d (k c) (hc : c < 2 ^ N) : (2 ^ N * k + c) / 2 ^ N = k := by rw [Nat.mul_add_div (Nat.two_pow_pos N), Nat.div_eq_of_lt hc, add_zero]
  rw [← d k _ (code_lt S), h, d k' _ (code_lt S')]
/-- The items of batch `b`. -/
def items (b : Name) : List Item :=
  (List.range' (128 * b) 128).map .attempt ++ (List.range' (128 * b) 128).map .kit ++ (List.range' (128 * b) 128).map .coin
/-- The batch of an item. -/
def batch : Item → Name | .attempt a | .kit a | .coin a => a / 128
theorem items_ok (b : Name) : (items b).Nodup ∧ ∀ y, y ∈ items b ↔ batch y = b := by
  have e (a b : ℕ) : 128 * b ≤ a ∧ a < 128 * b + 128 ↔ a / 128 = b := by omega
  refine ⟨?_, fun y => by cases y <;> simp [items, batch, List.mem_range'_1, e]⟩
  have one {g : Name → Item} (h : Injective g) (s n) : ((List.range' s n).map g).Nodup := (List.nodup_range' (step := 1)).map h
  refine ((one (fun _ _ => Item.attempt.inj) _ _).append (one (fun _ _ => Item.kit.inj) _ _) ?_).append (one (fun _ _ => Item.coin.inj) _ _) ?_ <;>
    intro y <;> cases y <;> simp
end Names

/-- The profile among `3f + 1` holders, with panels of `T₁` and `T₂`, the deviations `σ` and Moulin's ranking. -/
def row (f T₁ T₂ : ℕ) (σ : ℝ × ℝ) : Profile where
  N := 3 * f + 1
  f := f
  T := 2 * f + 1
  T₁ := T₁
  T₂ := T₂
  seeds := (3 * f + 1).choose f - 1
  preparers := univ
  wide a _ := panel (crew _ (2 * f + 1) (a / 128)) (a % 128) T₁
  narrow a _ := panel (crew _ (2 * f + 1) (a / 128)) (a % 128) T₂
  dev := σ
  rank := Moulin.ranked
variable {p : Profile} (F : Frame p)
/-- The number of the batch under a name and a set of preparers. -/
def lot (rid : F.Dg) (S : Finset p.Party) : ℕ := 2 ^ p.N * Fintype.equivFin F.Dg rid + code S
/-- Names and batches, with `r` digits. -/
def yard (r : ℕ) : Yard F where
  Λ := GaloisField Common.q 11
  fin := Fintype.ofFinite _
  emb := algebraMap _ _
  batch := batch
  items := items
  crew := crew p.N p.T
  digits := r
  lot := lot F
  name rid S a := 128 * lot F rid S + a
theorem crew_lot (rid : F.Dg) {S : Finset p.Party} (h : p.T ≤ #S) : crew p.N p.T (lot F rid S) = S :=
  (congrArg (fun S' => if p.T ≤ #S' then S' else univ) (code_bits S _)).trans (if_pos h)
theorem yard_ok (most : F.most = 128) (r : ℕ) : (yard F r).Ok := by
  have lt (a : F.Index) : a.val < 128 := a.2.trans_eq most
  refine ⟨fun rid S a rid' S' a' h => ?_, fun rid S h => ⟨crew_lot F rid h, fun y => ((items_ok _).2 y).trans ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩⟩⟩
  · replace h : @Eq ℕ (128 * lot F rid S + a.val) (128 * lot F rid' S' + a'.val) := h
    have := lt a; have := lt a'
    have l := code_inj (show lot F rid S = lot F rid' S' by omega)
    exact ⟨(Fintype.equivFin F.Dg).injective (Fin.ext l.1), l.2, Fin.ext (by omega)⟩
  · have e' (n : ℕ) (e : n / 128 = lot F rid S) : n = (yard F r).name rid S ⟨n % 128, (Nat.mod_lt _ (by norm_num)).trans_eq most.symm⟩ := by
      change @Eq ℕ n (128 * lot F rid S + n % 128); omega
    cases y
    exacts [⟨_, .inl (congrArg _ (e' _ e))⟩, ⟨_, .inr (.inl (congrArg _ (e' _ e)))⟩, ⟨_, .inr (.inr (congrArg _ (e' _ e)))⟩]
  · have := lt a
    rcases e with rfl | rfl | rfl <;> change @Eq ℕ ((128 * lot F rid S + a.val) / 128) (lot F rid S) <;> omega

/-! ## Strings -/
/-- The element with this number. -/
def nth (M : Type) [Finite M] (i : ℕ) : Option M := if h : i < Nat.card M then some ((Finite.equivFin M).symm ⟨i, h⟩) else none
theorem nth_self {M : Type} [Finite M] (m : M) : nth M (Finite.equivFin M m).val = some m :=
  (dif_pos (Finite.equivFin M m).2).trans (congrArg some ((Finite.equivFin M).symm_apply_apply m))
theorem exists_decode : ∃ decode : Bytes → Option (Request F), Surjective decode := by
  have : Countable (Request F) := Injective.countable (f := fun o : Request F => (o.nonces, o.kits, o.coins, o.salt, o.crew)) fun ⟨⟨_, _, _, _⟩, _⟩ ⟨⟨_, _, _, _⟩, _⟩ h => by
    cases h; rfl
  obtain ⟨g, hg⟩ := exists_surjective_nat (Option (Request F))
  have := Denumerable.ofEncodableOfInfinite Bytes
  exact ⟨g ∘ Denumerable.eqv Bytes, hg.comp (Denumerable.eqv Bytes).surjective⟩
variable {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- Salts and strings of 32 bytes, with the notes in the second part of a number. -/
def extra (C : Finset p.Party) (C' : Sets p.Party p.f) (str : F.Str → ℕ) (large : ∀ c, 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ) : Extra (F.setting C C') where
  Salt := Salt
  Seed := Salt
  entry := ()
  notes e := (nth (p.Party → F.Dg) (str e).unpair.2).getD fun _ => Classical.arbitrary _
  least := 2 ^ 256
  large c := (large c).trans (Nat.card_le_card_of_surjective _ IsLocalRing.residue_surjective |>.trans_eq Nat.card_eq_fintype_card)
theorem card_salt : Fintype.card Salt = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (pow_mul 2 8 32).symm

variable {F}
/-- What the rules and the tools for one pair of sets meet beside `Joined`. -/
structure Serves (E : Extra (F.setting C C')) (X : Rules F C C') : Prop where
  sizes : Fintype.card E.Salt = 2 ^ 256 ∧ Fintype.card E.Seed = 2 ^ 256 ∧ E.least = 2 ^ 256
  /-- Each request that fits has a string. -/
  requests : ∀ o : Request F, o.Fits → ∃ s, X.request s = some o
  /-- Each reply has a string, beside each list of notes. -/
  replies : ∀ m h, ∃ e, (∀ P r, X.read P r e = some m) ∧ E.notes e = h
  /-- All preparers of a request stand on each panel, whatever the salts. -/
  panels : ∀ o, (∀ x, (X.layout o).panel x = o.crew) ∧ (X.layout o).wide = o.crew ∧ (X.layout o).narrow = o.crew ∧
    ∀ ν, X.layout { o with salt := ν } = X.layout o
  /-- Places are packed exactly if all holders prepare, and packed values read back. -/
  packs : ∀ o : Request F, let P := o.program (X.layout o)
    (∀ x, P.Checked x → ((P.bundle x).isSome ↔ o.crew = univ)) ∧
    ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V, ∀ x b, P.bundle x = some b →
      ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x
/-- All that the rows meet. The chains are those that the rule of proofs/serac-keys.md picks for the least widths. -/
structure Met (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) : Prop where
  rank : p.rank = Moulin.ranked
  chains : ChainsFit d ∧ p.dev = devs 17 d
  picked : Picked (2 ^ 17 * √((Row.three.smooth₁ + 32 * 1183 ^ 2) / (p.T₁ - p.f : ℕ))) d.first ∧
    Picked (2 ^ 16 * √((Row.three.smooth₂ + 1200 ^ 2) / (p.T₂ - p.f : ℕ))) d.second
  counted : F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted
  sized : Sized F
  levels : F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧ F.depth ≤ 72
  rings : AsInText F.R 256 (p.f + 1)
  /-- Nonces and kits use all slots. -/
  slots : ∀ s, (∃ a < F.most, F.nonceSlot a = s) ∧ ∃ a < F.most, F.kitSlot a = s
  field : Fintype.card Y.Λ = Common.q ^ 11
  /-- Panels follow from the preparers and the index. -/
  panels : ∀ rid S a, p.T ≤ #S → ∀ i k, p.wide (Y.name rid S a) i = panel S a p.T₁ ∧ p.narrow (Y.name rid S a) k = panel S a p.T₂
  sets : ∀ C : Finset p.Party, #C ≤ p.f → ∃ C' : Sets p.Party p.f, C ⊆ C'.1
  /-- One reading of requests serves all pairs of sets. -/
  joined : ∃ decode, ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 →
    ∃ (E : Extra (F.setting C C')) (X : Rules F C C'), X.decode = decode ∧ Serves E X ∧ Joined Y E X (bits 256)

theorem met {f T₁ T₂ : ℕ} (r : ℕ) (one : 1 ≤ f) (hf : f ≤ 8) (hs : (3 * f + 1).choose f ≤ 5200300) (h₁ : f + 1 ≤ T₁) (h₂ : T₁ ≤ T₂) (h₃ : T₂ ≤ 2 * f + 1) :
    ∃ (d : MoulinTables.Chains) (F : Frame (row f T₁ T₂ (devs 17 d))), Met _ d F (yard F r) := by
  obtain ⟨d, fit, x, y⟩ := MoulinTables.chainsExist .three (T₁ - f) (T₂ - f) (by omega) (by omega) (by omega) (by omega)
  have s := Sampled.smooth_pos .three
  have u := MoulinTables.Witness.wide_enough (n := 17) (by omega) (by linarith [s.1]) x.2.2.1
  have v := MoulinTables.Witness.wide_enough (n := 16) (by omega) (by linarith [s.2]) y.2.2.1
  have pos : 0 < (3 * f + 1).choose f := Nat.choose_pos (by omega)
  have big (b) : 2 * f + 1 ≤ #(crew (3 * f + 1) (2 * f + 1) b) := le_crew (by omega) b
  let p := row f T₁ T₂ (devs 17 d)
  have all : #(univ : Finset p.Party) = 3 * f + 1 := card_fin _
  have : Few p := ⟨show 3 * f + 1 + f ≤ 200 by omega, le_rfl, show 2 * f + 1 ≤ 200 by omega⟩
  have cnt : counted.wide.Counted 55 70 60 ∧ counted.narrow.Counted 63 95 70 ∧ counted.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  let n := Fintype.card (Run.Witness.Tag (frame p counted)) + (frame p counted).depth + 1
  let F := sized p counted n
  obtain ⟨room, deep⟩ := roomy p F (show 3 * f + 1 ≤ 25 by omega) rfl cnt rfl (Fintype.card_fin _) (Fintype.card_fin _)
  have z : Sized F := sized_sizes p counted n
  have fo (n) : (sized p counted n).Ok := sized_ok p counted n (all ▸ show 2 * f + 1 ≤ 3 * f + 1 by omega) (Nat.sub_add_cancel pos) fun _ =>
    ⟨fun _ => subset_univ _, fun _ => subset_univ _⟩
  have fo' : (frame p counted).Ok := let h := fo n; ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
  have ok : (yard F r).firm.Ok (bits 256) :=
    { profile := ⟨by simp [p, row]; omega, ⟨show 3 * f + 1 ≤ 256 by omega, show _ - 1 + 1 ≤ _ by omega, h₁, h₁.trans h₂⟩,
        fun _ => ⟨fun _ => card_panel _ _ (h₂.trans (h₃.trans (big _))), fun _ => card_panel _ _ (h₃.trans (big _))⟩, ⟨u.1, v.1, u.2, v.2⟩,
        Honest.ranked_injective⟩
      holders := ⟨rfl, rfl, rfl⟩, rings := rings_ok p, salts := le_rfl, items := items_ok, crews := big
      panels := fun _ => ⟨fun _ => rfl, fun _ => rfl, union_subset (filter_subset _ _) (filter_subset _ _)⟩
      nested := fun _ => .inl (panel_mono _ _ h₂) }
  have hit (s : Fin (f + 1)) : ∃ a < 128, Fin.ofNat (f + 1) a = s := ⟨s, by omega, Fin.ext (Nat.mod_eq_of_lt s.2)⟩
  obtain ⟨decode, onto⟩ := exists_decode F
  refine ⟨d, F, rfl, ⟨fit, rfl⟩, ⟨x, y⟩, cnt, z, ⟨rfl, Fintype.card_fin _, Fintype.card_fin _, deep⟩, rings_text p, fun s => ⟨hit s, hit s⟩,
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card Common.q 11 (by norm_num)), fun rid S a h i k => ?_, fun C hC => ?_, decode, fun C C' h => ?_⟩
  · have lt : a.val < 128 := a.2
    have e₁ : (128 * lot F rid S + a.val) / 128 = lot F rid S := by omega
    have e₂ : (128 * lot F rid S + a.val) % 128 = a.val := by omega
    exact ⟨congrArg₂ (panel · · T₁) ((congrArg _ e₁).trans (crew_lot F rid h)) e₂, congrArg₂ (panel · · T₂) ((congrArg _ e₁).trans (crew_lot F rid h)) e₂⟩
  · obtain ⟨C', a, -, b⟩ := exists_subsuperset_card_eq (subset_univ C) hC ((show f ≤ 3 * f + 1 by omega).trans_eq all.symm)
    exact ⟨⟨C', b⟩, a⟩
  obtain ⟨e⟩ := exists_pairs room C C'
  have large (c) : 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ := by
    rcases c with _ | c | _ | _
    exacts [(SeedEngine.Witness.residues_galoisField 2 256).ge, c.elim, z.fields.2.1.ge, z.fields.2.2.2.ge]
  have whole (S : Finset p.Party) : 3 * f + 1 ≤ #S ↔ S = univ := ⟨fun h => eq_univ_of_card _ ((card_le_univ S).antisymm ((Fintype.card_fin _).trans_le h)), fun h => h ▸ all.ge⟩
  refine ⟨extra F C C' id large, ⟨decode, fun o => laid e (bundled o) o.crew, fun _ _ s => nth _ s.unpair.1⟩, rfl,
    ⟨⟨card_salt, card_salt, rfl⟩, fun o fits => ?_, fun m g => ?_, fun o => ⟨fun _ => rfl, rfl, rfl, fun _ => rfl⟩, fun o =>
      ⟨fun x hx => (packed_iff fo' (by omega) (by omega) ((checked_use _ _ x).1 hx)).trans (whole _), reads_back (packer_reads p counted).1 (packer_reads p counted).2⟩⟩,
    ⟨ok, h, C'.2⟩, fo n, laid_ok e le_rfl room bundled _ _ fun o x b hx =>
      ⟨spare p counted n _ (bundled_spec hx).1, (checked_use _ _ x).2 (bundled_spec hx).2.1, round_bundled hx⟩, yard_ok F rfl r, one, Nat.one_le_two_pow, large⟩
  · obtain ⟨s, hs⟩ := onto (some o)
    exact ⟨s, by simp only [Rules.request, hs, Option.filter_some, decide_eq_true fits, if_true]⟩
  · exact ⟨Nat.pair (Finite.equivFin _ m) (Finite.equivFin _ g), fun _ _ => by simp [nth_self],
      by simp only [extra, id, Nat.unpair_pair]; erw [nth_self]; rfl⟩

/-- **The premises of the claims on batches are met** among 4 holders beside 1 (panels of 2 and 3, 11 digits) and among 25 beside 8 (panels of 12 and 17, 12 digits). -/
theorem premises_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F),
    (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ Met p d F Y := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨d, F, h⟩ := met (f := 1) (T₁ := 2) (T₂ := 3) 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d', F', h'⟩ := met (f := 8) (T₁ := 12) (T₂ := 17) 12 (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
  exact ⟨⟨_, d, _, _, rfl, h⟩, _, d', _, _, rfl, h'⟩

end RobustTables.Batch.Witness
