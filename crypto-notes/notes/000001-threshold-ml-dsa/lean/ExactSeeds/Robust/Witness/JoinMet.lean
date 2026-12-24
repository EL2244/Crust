import ExactSeeds.Robust.Witness.JoinAdmits
import ExactSeeds.Robust.Proof.Join.SizeTerms
import ExactSeeds.Proof.Delta
/-! # The premises on batches in rounds and runs can be met together

The instance has 25 holders, of which eight may be corrupt, and nine slots. All holders prepare each batch of 36 attempts, all kept and open
places of a batch are packed, and its check does not fold. The batch is that of `SlotBatch/Statement/Met`, with each gate in one slot. It is larger
than the batch that proofs/exact-on-slots.md prices, and its circuits are shown to exist and are not written. No instance has a batch with fewer preparers or
another number of holders. Both requests of the profile pass the test of the engine on inputs, and runs on their attempts pass the test (L2).
The rules on items are not applied here, and no run of the game is shown. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Join Setup
open SlotBatch.Witness (Eight slot)
open SlotBatch.Prep.Design (program)
open RobustTools (Extra)
open SeedEngine.Witness.Wide (decode decode_encode)

section Met
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
/-- The party is ready on the batch, and holds each output of its program with its address. -/
def Ready (B : J.Book) : Prop := ∃ o ∈ B.out, ∃ z ∈ J.X.parse B.x, ∀ s y, ∀ u ∈ z.prog.out s y,
  ∃ v ∈ o.held s y, v.address = u.tag.map (⟨B.rid, ·, u.wire.slot, u.knows⟩)
/-- The result of an honest run has this form. -/
theorem ready_result (B : J.Book) (L : J.E.Live) (t j) (x : J.X.parse B.x = some L.req) (rid : B.rid = L.view.rid)
    (out : B.out = some (L.result t j)) : Ready B :=
  ⟨_, out, _, x, fun _ _ u hu => ⟨_, congrArg (Option.map _) hu, rid ▸ rfl⟩⟩
/-- The addresses that a party holds from this batch alone, under its last digest. -/
def addresses (B : J.Book) (g : J.E.Dg) (s : J.E.S) (y : J.E.Out s) : Option J.E.Address :=
  (B.out.filter (·.digest = g)).bind fun o => (o.held s y).bind (·.address)
/-- The input passes the test of the engine at each holder with its salt in `ν` and with these addresses. -/
def Takes (x : J.E.Name) (ν : J.E.H → J.E.Dg) (held : J.E.Dg → (s : J.E.S) → J.E.Out s → Option J.E.Address) : Prop :=
  ∃ z ∈ J.X.parse x, ∀ i, z.Fits i (some (ν i)) () held fun _ _ => none
/-- A request among all holders for batch `n`, with 36 attempts, fresh parts and gates, where batch `m` makes the kept parts. -/
def wanted (Γ : Profile) (m n : ℕ) : BatchReq Γ.N :=
  ⟨univ, none, if m = n then 36 else 0, 36, 36, (List.range 36).map fun i => ((m, i), (n, i))⟩
variable (J) in
/-- The set-up fits at the sizes of the design. Each reply can stand beside each list of notes, and all parts and attempts of a batch give output
but for `90 · 2⁻⁷⁰`. Each holder takes a first input on any salts, and then a second one that carries the kept parts of the first. With the
outputs of both, it admits each run on their attempts and gates, where attempt `i` and gate `i` of both batches share a slot, and each slot
has four of each. -/
structure JoinMet (A : Mat) : Prop where
  fits : J.Fits A ∧ J.D.Sound
  sizes : J.E.Paired 256 ∧ J.E.Rings 256 J.X.rowed ∧ Fintype.card J.extra.Salt = 2 ^ 256 ∧ Fintype.card J.extra.Seed = 2 ^ 256 ∧
    J.extra.least = q ^ 11
  programs : ∀ x z, J.X.parse x = some z → z.prog.preparers = univ ∧ z.prog.last = 142 ∧ (∀ c, ¬ z.prog.Folds c) ∧
    ∀ p, z.prog.Checked p → z.prog.bundle p ≠ none
  notes : ∀ P r m h, ∃ e, J.X.read P r e = some m ∧ J.extra.notes e = h
  gives : ∀ x, ∀ y ∈ J.order x, mean (SlotBatch.Batch.openings J.D.batch y.r)
    (fun o => ind (¬ ∀ P, ∀ i < Batch.made y.r P, o.Gives J.D.batch 0 y.r P i)) ≤ 90 / 2 ^ 70
  runs : ∃ (home : ℕ → G.Sl) (lay : ℕ → G.Lay), (∀ s, #{i ∈ range 36 | home i = s} = 4) ∧
    ∀ ν, ∃ x, Takes x ν (fun _ _ _ => none) ∧ J.request x 0 (byName []) = some (wanted Γ 0 0) ∧
    ∀ B : J.Book, B.x = x → B.req = wanted Γ 0 0 → Ready B → ∀ ν', ∃ x', Takes x' ν' (addresses B) ∧
      J.request x' 1 (byName [B]) = some (wanted Γ 0 1) ∧ ∀ B' : J.Book, B'.x = x' → B'.req = wanted Γ 0 1 → Ready B' →
        ∀ r : Request Γ, (∀ y ∈ r.attempts ++ r.gates, y.1 ≤ 1 ∧ y.2 < 36) → (∀ a, r.slot a = home (r.name a).2) →
          (∀ g, r.gateSlot g = home (r.gates.getD g default).2) → Admits [B, B'] r (r.attempts.map fun y => lay y.2)
end Met
/-- `2^127` calls of each kind to the oracles, `2^80` acts of each kind, and `2^64` names of batches. -/
def usual : Join.Counts :=
  ⟨⟨2 ^ 127, 2 ^ 127, 2 ^ 127, 2 ^ 127, 2 ^ 80, 2 ^ 80, 2 ^ 80, 2 ^ 80, 2 ^ 80, 2 ^ 80, 2 ^ 64⟩,
    2 ^ 127, 2 ^ 127, 2 ^ 127, 2 ^ 80, 2 ^ 80, 2 ^ 80, 2 ^ 127, 2 ^ 80, 2 ^ 80⟩

namespace Nine
variable (admits : Bytes → Prop) (cap span : ℕ) (κ : Eight) (A : Mat)
theorem has_of {books : List (setup admits cap span κ A).Book} {n : ℕ} {B} (e : books[n]? = some B) (ready : Ready B) {b rid}
    (prog : ∀ z ∈ (profile κ A).parse B.x, z.prog = program (order κ A b rid)) : Has books n b := by
  obtain ⟨o, ho, z, hz, held⟩ := ready
  refine ⟨B, e, o, ho, rid, fun s y h => ?_⟩
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨v, hv, -⟩ := held s y u (by rw [prog z hz]; exact hu)
  exact (show _ = some v from hv).trans_ne nofun
theorem setup_met : JoinMet (setup admits cap span κ A) A where
  fits := ⟨setup_fits .., SlotBatch.Prep.Proof.deals _ _ (SlotBatch.Witness.Full.design_ok ..)⟩
  sizes := by
    have card : Fintype.card (Fin 256 → ZMod 2) = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact ⟨SlotBatch.Witness.Full.setting_paired .., ⟨.inl rfl, fun r => r.elim⟩, by convert card, by convert card, rfl⟩
  programs x z h := by
    obtain ⟨b, rid, e, -⟩ := get_parse κ A h
    exact e ▸ ⟨rfl, last_eq .., fun _ f => f rfl, (table κ A b rid).packed⟩
  notes P r m h := ⟨Nat.pair (Finite.equivFin _ m) (Finite.equivFin _ h),
    (congrArg (fun x : ℕ × ℕ => decode _ x.1) (Nat.unpair_pair ..)).trans (decode_encode m),
    congrArg (Option.getD · fun _ => Classical.arbitrary _) ((congrArg (fun x : ℕ × ℕ => decode _ x.2) (Nat.unpair_pair ..)).trans (decode_encode h))⟩
  gives x y h := by
    obtain ⟨b, rid, rfl⟩ := order_eq admits cap span κ A h
    exact SlotBatch.Witness.Full.gives κ A b
  runs := by
    refine ⟨slot, lay admits cap span κ, fun s => by convert SlotBatch.Witness.card_slot 4 s,
      fun ν => ⟨(ν, none), ⟨_, rfl, fun i => takes_first κ A ν i _ _ rfl⟩, request_first .., ?_⟩⟩
    rintro B hx hr ready ν'
    obtain ⟨o, ho, z, hz, held⟩ := id ready
    have first : ∀ z ∈ (profile κ A).parse B.x, z.prog = program (order κ A false 0) := by rw [hx]; rintro _ ⟨⟩; rfl
    refine ⟨(ν', some (B.rid, o.digest)), ⟨_, rfl, fun i => takes_second κ A B.rid ν' o.digest i _ (fun s y u hu => ?_) _ rfl⟩,
      request_second _ _ _ _ _ _ _ _ _ _ _ (by simp [byName, List.findIdx?_cons, show B.out = some o from ho]), ?_⟩
    · obtain ⟨v, hv, e⟩ := held s y u (by rw [first z hz]; exact hu)
      simp only [addresses, show B.out = some o from ho, Option.filter_some, decide_true, if_true, Option.bind_some, show _ = some v from hv, e]
      rfl
    rintro B' hx' hr' ready' r within hs hg
    have zero : Has [B, B'] 0 false := has_of _ _ _ _ _ rfl ready first
    have one : Has [B, B'] 1 true := has_of _ _ _ _ _ rfl ready' (rid := B.rid) (by rw [hx']; rintro _ ⟨⟩; rfl)
    refine admits_of r (fun y hy => ?_) (fun y hy => ?_) (fun a _ => hs a) fun g _ => hg g
    · obtain ⟨le, lt⟩ := within y (List.mem_append_left _ hy)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with e | e <;> rw [e]
      exacts [⟨lt, false, 0, zero, zero, by simp [hr, wanted, lt]⟩, ⟨lt, true, 0, one, zero, by simp [hr', wanted, lt]⟩]
    · obtain ⟨le, lt⟩ := within y (List.mem_append_right _ hy)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with e | e <;> rw [e]
      exacts [⟨lt, false, zero⟩, ⟨lt, true, one⟩]
theorem small : (setup admits cap span κ A).term usual +
    (engine admits cap span κ).bound ((setup admits cap span κ A).runs usual) < 1 / 2 ^ 119 := by
  obtain ⟨a, b, c, d, e⟩ := (setup_met admits cap span κ A).sizes
  have holders : Fintype.card (setup admits cap span κ A).E.H = 25 := Fintype.card_fin 25
  have parts : SeedEngine.parts (setup admits cap span κ A).E.deep = 465 := (by decide : SeedEngine.parts 30 = 465)
  have width : (setup admits cap span κ A).X.width = 26 := rfl
  refine Join.Proof.Top.size _ _ _ 256 usual (wide_valid admits) a b c d e (engine_shaped admits cap span κ).sized.1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [SeedEngine.Setting.Counts.Capped, Extra.Counts.engine, SeedEngine.Setting.Counts.calls, RobustTools.Committing.tries,
      RobustTools.Committing.all, Engine.Counts.Usual, Setup.runs, Setup.offers, holders, parts, width, usual] <;> norm_num
end Nine

/-- **The premises can be met** among 25 holders on nine slots, for each rule on messages, each two caps on accounts and each set of at most eight
corrupt holders. At the usual counts the terms sum to at most `2^-119` for each forger that keeps to these counts. -/
theorem join_met (admits : Bytes → Prop) (cap span : ℕ) : let Γ : Profile := ⟨25, 8, design, true, admits⟩
    Γ.Valid ∧ Γ.σ.delta < 1 ∧ ∀ C : Finset (Fin 25), #C ≤ 8 → ∃ (G : Engine Γ) (J : Mat → Setup Γ G), G.corrupt = C ∧ G.Fits ∧
      Shaped (2 ^ 8) cap span G ∧ (∀ A, JoinMet (J A) A) ∧ (∃ B : Join.Forger J, ∀ pk, Keeps (B pk) usual) ∧
      ∃ ε ε' : ℝ, ε + ε' ≤ 1 / 2 ^ 119 ∧ ∀ B : Join.Forger J, (∀ pk, Keeps (B pk) usual) → Join.Fits J B usual ε ε' := by
  refine ⟨Nine.wide_valid admits, ExactSeeds.Proof.designDelta.2.trans_lt (by norm_num), fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  let κ : Eight := ⟨C, ⟨U, card⟩, sub⟩
  let ε' := (Nine.engine admits cap span κ).bound ((Nine.setup admits cap span κ 0).runs usual)
  refine ⟨_, Nine.setup admits cap span κ, rfl, Nine.engine_fits .., Nine.engine_shaped .., Nine.setup_met admits cap span κ,
    ⟨fun _ => pure ([], ⟨[], 0, fun _ => false⟩), fun _ => by constructor <;> first | trivial | exact Nat.zero_le _⟩,
    1 / 2 ^ 119 - ε', ε', (sub_add_cancel ..).le,
    fun B keeps => ⟨Nine.setup_fits admits cap span κ, Nine.engine_fits .., keeps, fun A => ⟨?_, le_rfl⟩⟩⟩
  exact le_sub_iff_add_le.2 (Nine.small admits cap span κ A).le
end ExactSeeds.Robust.Witness
