import SeedEngine.Specified.Witness.CipherSizedForm

/-! # The price of the cipher by the size of each batch has an instance at the sizes of the specification

The setting is that of `Witness.Size` in the form with AES among up to 31 holders, with a toy KEM, one hidden seed and caps far under the totals of the figures
in `proofs/seed-engine.md`. The profile has a
program of a link alone for each way to pick moduli. The fourth part of the label of a seed is no label of the specification. No premise limits it, so the prices here show where this form puts
its entries (`Witness.CipherLimits`). `Witness.CipherBatch` runs a batch. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness
open SeedEngine.Setting (Counts Few)
open SeedEngine.Witness.Short (pair)
open Setup.Setting (Serves Look Wire Hedging Derive reorder hedged unhedged freshOpens freshSimulator wiredBound)
open GyreHelped.Links (Key)
open Streaming Dealing

section General
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {X : E.Profile}

omit [E.Chosen] in
/-- Rules that ignore the program. -/
def anyProgram (L : Form S P) (N : Probes L.counter) : L.Rules := ⟨fun l => N.probe ⟨l.1.1, l.2⟩, fun l => N.cap l.1, N.beyond⟩

theorem sums_of_few {Q α β : Type} {R : Q → Type} {f : (c : Q) → R c → Option β} {w : β → ℝ} {b : ℝ} (hb : 0 ≤ b) (hw : ∀ x, w x ≤ b) {n : ℕ}
    {A : Prog Q R α} {s : Finset β} (h : Few f n A s) : Sums f w (n * b) A s := by
  induction A generalizing s with
  | ret a => exact (sum_le_card_nsmul _ _ _ fun x _ => hw x).trans ((nsmul_eq_mul _ b).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hb))
  | draw p k ih => exact fun x => ih x (h x)
  | ask c k ih => exact fun r => ih r (h r)

/-- **One rule for all programs is a case.** Its premises and counts give those by program, where `n` names cost `n β`. -/
theorem any_program {L : Form S P} {N : Probes L.counter} {β : ℝ} {γ} (hβ : 0 ≤ β) :
    (L.Spares X N β γ → L.SparesFor X (anyProgram L N) (fun _ => β) γ) ∧
    ∀ {B α : Type} {RB : B → Type} (C) (A : Joint S P B RB α) (n o W), L.Brings C N γ A n o W →
      L.BringsFor X C (anyProgram L N) (fun _ => β) γ A n o (n * β) W :=
  ⟨fun h => ⟨fun l => h.rare ⟨l.1.1, l.2⟩, h.read, h.keys, fun _ _ _ => h.name, h.other⟩, fun _ _ _ _ _ h =>
    ⟨h.1, sums_of_few hβ (fun x => by cases X.parse x; exacts [hβ, le_rfl]) h.1, h.2.1, by
      convert h.2.2 using 1
      funext c r r'
      rcases c with c | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases r <;> cases r' <;> rfl)⟩⟩

omit [E.Chosen] in
/-- **After a clash the table may name another program.** Let two requests have different programs. A table that names one program for the label of a seed grows by a
second input with the same name, and then names the other. So a solver that went on would read one stream by two rules. -/
theorem owner_moves {x x' : E.Name} (h : (X.parse x).map (·.prog) ≠ (X.parse x').map (·.prog)) (r U) : ∃ u u' : Y.Table,
    (∀ y v, u y = some v → u' y = some v) ∧ ¬ u.Clash ∧ u'.Clash ∧ (∃ y, u (.inl y) = some r) ∧
    u.owner (S := S) X (.inl (.seed r U)) ≠ u'.owner (S := S) X (.inl (.seed r U)) := by
  let tab (p : E.Name → Prop) : Y.Table := fun | .inl z => if p z then some r else none | .inr _ => none
  have at' (p z v) : tab p (.inl z) = some v ↔ p z ∧ r = v := by simp only [tab]; split_ifs with c <;> simp [c]
  have own (p) (e : ∃ z, p z) : ∃ z, p z ∧ (tab p).owner (S := S) X (.inl (.seed r U)) = (X.parse z).map (·.prog) := by
    have e' : ∃ z, tab p (.inl z) = some r := e.imp fun z k => (at' p z r).2 ⟨k, rfl⟩
    exact ⟨e'.choose, ((at' ..).1 e'.choose_spec).1, dif_pos e'⟩
  have ne : x ≠ x' := fun e => h (e ▸ rfl)
  have go (a) (ha : a = x ∨ a = x') (k : (X.parse a).map (·.prog) ≠ (tab fun z => z = x ∨ z = x').owner (S := S) X (.inl (.seed r U))) :
      ∃ u u' : Y.Table, (∀ y v, u y = some v → u' y = some v) ∧ ¬ u.Clash ∧ u'.Clash ∧ (∃ y, u (.inl y) = some r) ∧
      u.owner (S := S) X (.inl (.seed r U)) ≠ u'.owner (S := S) X (.inl (.seed r U)) := by
    refine ⟨tab (· = a), tab fun z => z = x ∨ z = x', ?_, fun ⟨y, y', _, n, b, c⟩ => n (((at' ..).1 b).1.trans ((at' ..).1 c).1.symm),
      ⟨x, x', r, ne, (at' (fun z => z = x ∨ z = x') x r).2 ⟨Or.inl rfl, rfl⟩, (at' (fun z => z = x ∨ z = x') x' r).2 ⟨Or.inr rfl, rfl⟩⟩, ⟨a, (at' ..).2 ⟨rfl, rfl⟩⟩, ?_⟩
    · rintro (y | y) v e
      exacts [(at' (fun z => z = x ∨ z = x') y v).2 ⟨((at' (· = a) y v).1 e).1.symm ▸ ha, ((at' (· = a) y v).1 e).2⟩, e]
    · obtain ⟨z, rfl, e⟩ := own (· = a) ⟨a, rfl⟩
      exact e ▸ k
  obtain ⟨z, rfl | rfl, e⟩ := own (fun z => z = x ∨ z = x') ⟨x, .inl rfl⟩
  exacts [go x' (.inr rfl) (e ▸ h.symm), go x (.inl rfl) (e ▸ h)]

variable {M z K p m}

set_option exponentiation.threshold 600 in
theorem Met.clash (h : Met S P X M z K p m) (d : Fintype.card E.Dg = 2 ^ 512) {b : ℕ} (hb : b ≤ 2 ^ 24) :
    2 * (((1 + b) * K.calls E + b * Fintype.card E.Sets * m + K.salts + p : ℕ) : ℝ) ^ 2 / Fintype.card E.Dg ≤ 1 / 2 ^ 140 := by
  obtain ⟨⟨a, -, -, c, -⟩, e⟩ := h.capped
  have f := h.types.2.2
  simp only [Counts.calls] at a c
  have k : (1 + b) * K.calls E + b * Fintype.card E.Sets * m + K.salts + p ≤ 2 ^ 184 :=
    calc _ ≤ (1 + 2 ^ 24) * 2 ^ 128 + 2 ^ 24 * 2 ^ 31 * 2 ^ 128 + 2 ^ 128 + 2 ^ 128 := by
          gcongr
          · rw [Counts.calls]; omega
          · omega
      _ ≤ _ := by norm_num
  have k' : (((1 + b) * K.calls E + b * Fintype.card E.Sets * m + K.salts + p : ℕ) : ℝ) ≤ 2 ^ 184 := by exact_mod_cast k
  rw [d]
  refine le_trans (b := 2 * (2 ^ 184) ^ 2 / ((2 ^ 512 : ℕ) : ℝ)) (by gcongr) (by norm_num)

/-- **The caps of the claim at size follow from these premises.** -/
theorem Met.sizeCaps (h : Met S P X M z K p m) : #({E.plus} : Finset E.Sets) ≤ 2 ∧ K.calls E + p ≤ 2 ^ 128 ∧ K.salts ≤ 2 ^ 128 ∧ m ≤ 2 ^ 128 ∧
    Fintype.card E.Sets ≤ 2 ^ 31 := by
  obtain ⟨⟨a, -, -, c, -⟩, e⟩ := h.capped
  simp only [Counts.calls] at a c ⊢
  exact ⟨by simp, by omega, c, e, h.types.2.2⟩

/-- **Both claims apply together.** From Algorithm 6 and from a dealer, the bound holds with `2⁻¹²⁰ + 2⁻¹²⁸` for the price, the sums of the bounds of names and labels, and `2⁻¹⁴⁰` for a
clash of names, with at most `2²⁴` pages for a first coin or a label. -/
theorem Met.wholeSize (h : Met S P X M z K p m) (w : WholeSize) (c : PriceAtSize) (d : Fintype.card E.Dg = 2 ^ 512)
    (h₁ : ∑ k, Y.first.count k ≤ 2 ^ 24) (h₂ : ∀ l, ∑ k, (S.reach l).count k ≤ 2 ^ 24) (T : Serves E S.short P) (I : Intake E) (L : Form S P)
    (N : L.Rules) {β γ} (s : L.SparesFor X N β γ) (o : ℕ) (V V' : ℝ) :
    (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (q q' : ℕ),
      Counted A K p m → L.BringsFor X {E.plus} N β γ A K.names o V V' → A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q →
      A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q' →
      let A' := (above T X I L.fn A).via (reorder D)
      hedged D A' < goal T X I L.fn (freshOpens D) (freshSimulator D) {E.plus} M A + wiredBound (unhedged D A') q +
        (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + (1 / 2 ^ 120 + 1 / 2 ^ 128) +
        |L.sizedTerms T X I (freshOpens D) (freshSimulator D) {E.plus} N A (K.names + o)| + (V + V' + 1 / 2 ^ 140)) ∧
    ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop) (d q : ℕ), Counted A K p m → L.BringsFor X {E.plus} N β γ A K.names o V V' →
      A.Calls (fun | .inl (.inl c) => c.deals | _ => false) d → A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) q →
      let A' := above T X I L.fn A
      dealtFresh D A' < goal T X I L.fn Post.opens (dealtSimulator D) {E.plus} M A + dealtTerms D A' d + dealtCost D d q +
        (1 / 2 ^ 120 + 1 / 2 ^ 128) + |L.sizedTerms T X I Post.opens (dealtSimulator D) {E.plus} N A (K.names + o)| + (V + V' + 1 / 2 ^ 140) := by
  have k := w E Y S P h.setup T X M _ z h.premises h.within I L N β γ s K p m o _ V V' h₁ h₂
  have := h.price c
  have := h.clash d le_rfl
  simp only [card_singleton, Nat.cast_one, one_mul] at k
  exact ⟨fun W D A q q' a b d e => (k.1 W D A q q' a b d e).trans_lt (by linarith),
    fun D A d q a b e f => (k.2 D A d q a b e f).trans_lt (by linarith)⟩
end General

variable (Z : SeedEngine.Witness.Sizes) [few : Fact (Z.N ≤ 31)] (sel : (G Z).Name → Fin Z.N → Bool)

theorem chosen_met {P : Setup.Setting} (h : P.Ok) : Met (byProgram Z) P (chosen Z sel) (matchings Z) sizes caps (2 ^ 126) (2 ^ 120) :=
  let o := met Z (fun _ => true) _ (tested_reads Z (fun _ => true) _) (tested_timed Z (fun _ => true) _) (fun _ => Nat.zero_le _) h
  ⟨h, ⟨ok Z, chosen_ok Z sel, o.premises.one, SeedEngine.Proof.least_paired (paired Z) ⟨.inl rfl, fun r => r.elim⟩, .inl rfl, byProgram_reads Z _,
    byProgram_timed Z _, chosen_suffices Z sel, (fourth Z).most fun _ => Nat.zero_le _, mem_singleton_self _⟩,
    o.within, o.paired, o.numbers, o.refused, o.capped, o.types⟩

/-! ## The rules of two programs differ -/

theorem place_cases (pick k i s) : (∃ c, (strung Z pick k).place i s = blockList (.inl c)) ∨
    s.val ≠ 0 ∧ ∃ x a, (strung Z pick k).place i s = blockList (.inr ((decide ((seedCode Z).kind i = .small), x), a)) := by
  have e : (strung Z pick k).place i s = (blockPlace (position (seedCode Z).kind (home Z) (front Z pick) (M := 2 ^ 15 * 4)
      (fun k => (fit Z pick k).trans (by norm_num)) ⟨i, s, ⟨0, bits_pos _⟩⟩).2.1).1 := rfl
  rw [e]
  unfold position
  dsimp only
  split_ifs with h
  exacts [.inl ⟨_, rfl⟩, .inr ⟨h, _, _, rfl⟩]

theorem lane_region {ι : Type} {a : Lane} {x : List ι} {c : Cell ι} (h : c ∈ region (wire a x)) : c.1 = a ∨ c.1 = .bit := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
    exact .inl rfl
  · exact .inr (congrArg Prod.fst (List.eq_of_mem_replicate h))

omit few in
theorem lane_blinds (m : Bool) {c} (h : c ∈ blinds Z fun _ => m) : c.1 = resLane m ∨ c.1 = .bit := by
  rcases List.mem_append.1 h with h | h
  · exact .inr ((lane_region h).elim id id)
  · obtain ⟨m', -, g⟩ := List.mem_flatMap.1 h
    clear h
    split_ifs at g with e
    · obtain ⟨_, e⟩ := e
      exact (show m' = m from e) ▸ lane_region g
    · cases g

/-- A blind toward the first holder in the ring of the modulus `m`. -/
def blind (m : Bool) : (seedCode Z).ι := .inr (.inr ⟨⟨0, (Nat.succ_pos _).trans_le Z.many⟩, .odd m, none, ⟨0, by cases m <;> decide⟩⟩)

omit few in
theorem blind_served (m : Bool) (U) : Served Z (fun _ => m) U (blind Z m) := by
  refine ⟨(held_wire (seedCode Z).kind (a := resLane m) (x := (List.finRange Z.N).flatMap fun v => (List.finRange (pair.degree m)).map fun x =>
    .inr (.inr ⟨v, .odd m, none, x⟩)) rfl ?_).mono _ fun c hc => List.mem_append_right _ (List.mem_flatMap.2 ⟨m, by cases m <;> simp, ?_⟩), nofun⟩
  · exact List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩
  · rw [if_pos ⟨⟨0, (Nat.succ_pos _).trans_le Z.many⟩, rfl⟩]
    exact List.mem_append_left _ hc

/-- **The rule of each of two programs asks, on some stream of blinds, for a block that the rule of the other never asks for.** In one program all dealers pick `q`, and in the
other all pick 1021. -/
theorem rules_differ (m : Bool) (U) : ∃ t, ∃ j ∈ (servedRule Z (fun _ => m) U 2).asked t, ∀ t', j ∉ (servedRule Z (fun _ => !m) U 2).asked t' := by
  let w := servedStrung Z (fun _ => m) U 2
  have one : 1 < ((seedCode Z).kind (blind Z m)).spares + 1 := by cases m <;> exact (by decide : 1 < 32 + 1)
  refine ⟨w.cut.symm (fun _ _ => ⟨_, Nat.sub_lt (Nat.two_pow_pos _) one_pos⟩, fun _ => 0), w.place ⟨blind Z m, rfl, blind_served Z m U⟩ ⟨1, one⟩,
    (w.mem_asked_iff _).2 (.inr ⟨_, _, rfl, fun r _ => ?_⟩), fun t' h => ?_⟩
  · rw [w.cut.apply_symm_apply]
    cases m
    exacts [(by decide : 1 * 1021 ≤ 2 ^ 10 - 1), (by decide : 1 * q ≤ 2 ^ 23 - 1)]
  · obtain ⟨i, s, e⟩ : ∃ i s, (servedStrung Z (fun _ => !m) U 2).place i s = w.place ⟨blind Z m, rfl, blind_served Z m U⟩ ⟨1, one⟩ := by
      rcases ((servedStrung Z (fun _ => !m) U 2).mem_asked_iff _).1 h with h | ⟨i, s, e, -⟩
      · obtain ⟨i, -, e⟩ := mem_image.1 h
        exact ⟨i, 0, e⟩
      · exact ⟨i, s, e⟩
    obtain ⟨i, hi, held, out⟩ := i
    obtain ⟨f, π, a, -⟩ := id held
    rw [hi] at a
    have l := lane_blinds Z (!m) a
    obtain ⟨x, y, b⟩ : ∃ x y, (strung Z (fun _ => m) 2).place ⟨blind Z m, rfl⟩ ⟨1, one⟩ =
        blockList (.inr ((decide ((seedCode Z).kind (blind Z m) = .small), x), y)) := ⟨_, _, rfl⟩
    rcases place_cases Z (fun _ => !m) 2 ⟨i, hi⟩ s with ⟨c, g⟩ | ⟨ne, x', y', g⟩
    · cases blockList.injective (g.symm.trans (e.trans b))
    · have k := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (blockList.injective (g.symm.trans (e.trans b))))).1).1
      have lt := s.2
      dsimp only at l k lt ne
      rcases l with l | l
      · have k' : (resLane !m) = .small ↔ resLane m = .small := (congrArg (· = Lane.small) l).to_iff.symm.trans (decide_eq_decide.1 k)
        cases m <;> simp at k'
      · generalize s.val = v at lt ne
        rw [l] at lt
        exact ne (Nat.lt_one_iff.1 lt)

/-- **In the form with AES the premises by program hold with all others,** among up to 31 holders and for any way to read the picks from the input of a name. The label of a seed has
three long parts and one that is not long. For `n` holders outside its set the caps for sources, masks and blinds are `11 n + 319`, `302 n + 486` and 846 blocks. -/
theorem sized_met (n h₁ h₂ h₃ enc F₀) :
    let S := byProgram Z
    let L := fourForm Z (setUp S n h₁ h₂ h₃) enc F₀
    let N := fourRules Z (setUp S n h₁ h₂ h₃) enc F₀
    Met S (setUp S n h₁ h₂ h₃) (chosen Z sel) (matchings Z) sizes caps (2 ^ 126) (2 ^ 120) ∧ Ready S n h₁ h₂ h₃ ∧
      (∀ x, ∃ y, (chosen Z sel).parse x = some y ∧ y.prog = program Z (sel x)) ∧
      L.SparesFor (chosen Z sel) N (fun _ => servedPrice (Z.N - Z.f)) otherPrice ∧ L.blocks = 6324224 ∧ Fintype.card L.Blk = 2 ^ 128 ∧
      Fintype.card (G Z).Dg = 2 ^ 512 ∧ ∑ k, (hashing Z).first.count k ≤ 2 ^ 14 ∧ (∀ l, ∑ k, (S.reach l).count k ≤ 2 ^ 14) ∧
      ∀ x r U pick, ¬ L.long (L.π.part (x, .inl (.seed r U)) (0 : Fin 4)) ∧ ∀ i : Fin 3, ∃ h : L.long (L.π.part (x, .inl (.seed r U)) i.succ),
        N.probe ⟨(_, some (program Z pick)), h⟩ = servedRule Z pick U i ∧
        N.cap (L.π.part (x, .inl (.seed r U)) i.succ, some (program Z pick)) = ![11 * (Z.N - Z.f) + 319, 302 * (Z.N - Z.f) + 486, 846] i := by
  obtain ⟨a, b⟩ := ready (byProgram Z) n h₁ h₂ h₃ (.refl _)
  refine ⟨chosen_met Z sel a, b, fun _ => ⟨_, rfl, rfl⟩, four_spares .., rfl, card_block,
    (Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin]), (Fin.sum_univ_two _).trans_le (by decide : 2 ^ 13 + 2 ^ 13 ≤ 2 ^ 14),
    fun l => ?_, fun _ _ U pick => ⟨id, fun i => ⟨trivial, congrArg (servedRule Z · U i) (pickOf_program Z pick), ?_⟩⟩⟩
  · rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> exact Nat.zero_le _
  · fin_cases i <;> rfl

set_option exponentiation.threshold 500 in
/-- **The instance among 25 holders,** of whom twelve are corrupt. The first bit of the salt of holder 0 says whether all dealers pick `q` or 1021, and both programs occur. The caps are
462, 4,412 and 846 blocks, where one rule with no fourth part has the padded caps 11,512, 20,712 and 11,812. A name costs under `2⁻¹⁰⁴` under one hidden seed. -/
theorem sized_among25 (n h₁ h₂ h₃ enc F₀) :
    let sel (x : (G among25).Name) (_ : Fin among25.N) : Bool := x ⟨0, by decide⟩ 0 = 1
    let P := setUp (byProgram among25) n h₁ h₂ h₃
    card (G among25).corrupt = 12 ∧ (∀ m, ∃ x y, (chosen among25 sel).parse x = some y ∧ y.prog = program among25 fun _ => m) ∧
    Met (byProgram among25) P (chosen among25 sel) (matchings among25) sizes caps (2 ^ 126) (2 ^ 120) ∧
    (fourForm among25 P enc F₀).SparesFor (chosen among25 sel) (fourRules among25 P enc F₀) (fun _ => namePrice [462, 4412, 846] / 2) otherPrice ∧
    namePrice [462, 4412, 846] / 2 < 1 / 2 ^ 104 := by
  refine ⟨by decide, fun m => ⟨fun _ _ => if m then 1 else 0, _, rfl, ?_⟩, (sized_met _ _ n h₁ h₂ h₃ enc F₀).1, four_spares .., by
    norm_num [namePrice]⟩
  cases m <;> rfl

end SeedEngine.Specified.Witness.Size
