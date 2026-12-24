import LargeTables.Witness.Frame.Built
import LargeTables.Witness.Layout
import LargeTables.Witness.Supply.Exists
import LargeTables.Proof.Honest.Check

/-! # The premises of the join can be met at each row of the specification -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Function Classical LargeTables.Proof LargeTables.Proof.Lanes SeedEngine LargeTables.Run LargeTables.Setting
open MoulinTables (ChainsFit digitError)

theorem frame_roomy {z : Size} (ok : z.Ok) (chain : Bool) {n : ℕ} (hn : 2 ^ 60 ≤ n) : Roomy (frame ok chain n) (2 ^ 12) 18 := by
  have hh := ok.holders; have hs := ok.slots
  obtain ⟨a, b⟩ := (frame_capped ok chain n).names
  have A : Fintype.card (frame ok chain n).A = n := Fintype.card_fin n
  refine ⟨⟨by norm_num, le_rfl, by norm_num, (Fintype.card_fin _).trans_le (by omega), by show z.N ≤ 256; omega⟩, fun ρ => ?_, (frame_capped ok chain n).short, ?_⟩
  · have := a ρ
    rw [A]; omega
  · let proj : (ρ : Rg) → Four →+ (frame ok chain n).setting.P ρ
      | .bit => .fst _ _ | .short => (AddMonoidHom.fst _ _).comp (.snd _ _) | .long => (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (.snd _ _))
      | .res => (AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (.snd _ _))
    let inj : (ρ : Rg) → (frame ok chain n).setting.P ρ →+ Four
      | .bit => .inl _ _ | .short => (AddMonoidHom.inr _ _).comp (.inl _ _) | .long => (AddMonoidHom.inr _ _).comp ((AddMonoidHom.inr _ _).comp (.inl _ _))
      | .res => (AddMonoidHom.inr _ _).comp ((AddMonoidHom.inr _ _).comp (.inr _ _))
    have H : Nat.card (frame ok chain n).setting.H ≤ 100 := (Nat.card_fin _).trans_le hh.2.1
    obtain ⟨read, pack, e⟩ := exists_reads (G := (frame ok chain n).setting) proj inj (fun ρ y => by cases ρ <;> rfl) (n := n) (by grw [H, b]; omega)
    refine ⟨fun j l => s(j, l), read, pack, read, fun j l => ?_, e.surjective, e⟩
    show univ.filter (· ∈ s(j, l)) = _
    ext x; simp

/-- The f + 1 holders from the one that the first byte of the digest names. -/
def turning {z : Size} (ok : z.Ok) (g : Fin 64 → Fin 256) : Fin 1 ⊕ Fin z.f ↪ Fin z.N :=
  have h : 1 + z.f ≤ z.N := by have := ok.holders; have := ok.slots; omega
  haveI : NeZero z.N := ⟨by omega⟩
  (finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb h)).trans (Equiv.addRight (Fin.ofNat z.N (g 0))).toEmbedding
theorem turning_onto {z : Size} (ok : z.Ok) (j : Fin z.N) : ∃ g, turning ok g (.inl 0) = j :=
  ⟨fun _ => ⟨j, by have := ok.holders; omega⟩, Fin.ext (by simp [turning, Fin.val_add, Nat.mod_eq_of_lt j.2])⟩
/-- The premises at the row z, for the frame F and the layouts X. -/
structure AtSize (z : Size) {p : Profile} (F : Frame p) (X : F.Rules) (d : Chains) : Prop where
  sized : F.Sized
  holders : p.N = z.N ∧ p.f = z.f ∧ p.T = z.T
  panels : p.T₁ = z.T₁ ∧ p.T₂ = z.T₂
  slots : Fintype.card F.σ = z.κ ∧ Fintype.card F.bits.Lane = 4 ∧ F.κz = z.κz ∧ F.most = 576
  noise : ChainsFit d ∧ p.dev = devs d
  pick : p.rank = Moulin.ranked ∧ digitError z.r p.T₂ ≤ 40000
  rounds : ∀ o P, X.program o = some P → P.depth + P.height ≤ 300
  pairs : (∀ k, #(F.members k) ≤ 2) ∧ ∃ dl : F.Dg → Fin 1 ⊕ Fin p.f ↪ p.Party, (∀ j, ∃ g, dl g (.inl 0) = j) ∧ ∀ o P, X.program o = some P → P.Good ∧ OnPairs dl P
  setup : ∀ C C' : Finset p.Party, C ⊆ C' → #C' = p.f → Setup F X C C'
/-- **The premises can be met at each row of the specification,** from 5 of 7 to 67 of 100, in both forms, on pair keys and by one layout for all sets C': the
corrupt holders, slots, bundles and sizes of panels of the row, four lanes, batches of up to 576, chains that fit and Moulin's ranking. Each program is good, its supply is a dealing from pools on pair keys whose
dealers follow from the digest of the name or feed a chosen wire, its parties read their own keys only, and its lists give additive corrections. -/
theorem deployable (z : Size) (hz : z ∈ rows) (chain : Bool) : ∃ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains), p.chain = chain ∧ AtSize z F X d := by
  have ok := rows_ok z hz
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 ^ 60 ≤ n := ⟨_, le_rfl⟩
  obtain ⟨X, good, rules⟩ := exists_rules layoutExists supplyExists (frame_ok ok chain n) (frame_roomy ok chain hn) ⟨(⟨0, by omega⟩ : Fin n)⟩ (turning ok)
  refine ⟨large ok chain, frame ok chain n, X, chains ok, rfl, frame_sized ok chain n, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨Fintype.card_fin _, Fintype.card_fin 4, rfl, rfl⟩, ⟨chains_fit ok, rfl⟩,
    ⟨rfl, ok.digits⟩, fun o P e => Nat.add_le_add (frame_depth ok chain n X e) (good o P e).1.height_le, ⟨fun k => ?_, _, turning_onto ok, good⟩, fun C C' h c => ⟨large_ok ok chain, frame_ok ok chain n, rules C' c, h, c⟩⟩
  induction k using Sym2.ind with
  | _ j l =>
    refine (card_le_card (t := {j, l}) fun x hx => ?_).trans card_le_two
    simpa using (mem_filter.1 hx).2

/-- The program has a wire with a role that meets E. -/
def HasRole {G : Setting} (P : G.Program) (E : (ρ : G.Rg) → G.Role ρ → Prop) : Prop := ∃ ρ x, E ρ (P.role ρ x)
/-- **The premises of the engine hold together for live programs.** At 100 holders, f = 33 and 17 slots the setting is in bounds, and three programs meet the rules with
supplies that have the property for each set of 33 and give corrections. Each has gates, values kept under pads and drawn or carried wires. The first has lifts, further rows and chosen
rows, the second lifts and stored wires, and the third carried and public wires. -/
theorem live_programs : ∃ (G : Setting) (P₁ P₂ P₃ : G.Program), G.Ok ∧ Fintype.card G.H = 100 ∧ G.f = 33 ∧ Fintype.card G.σ = 17 ∧
    (∀ P ∈ [P₁, P₂, P₃], P.Good ∧ (∃ dl, OnPairs dl P) ∧ (∀ C', #C' = G.f → P.Shifts C') ∧ (∃ ρ t, (P.cover ρ t).isSome) ∧
      ∃ ρ v u l, P.value ρ v = some u ∧ u.how = .values l ∧ l ≠ []) ∧
    ((∃ ρ l, P₁.Formed (ρ := ρ) l) ∧ (∃ ρ e, P₁.further ρ e ≠ []) ∧ HasRole P₁ fun _ r => ∃ g, r = .chosen g ∧ g ≠ 0) ∧ ((∃ ρ l, P₂.Formed (ρ := ρ) l) ∧ HasRole P₂ fun _ r => ∃ l, r = .stored l) ∧
    (HasRole P₃ fun _ r => ∃ ρ g x m, r = .carried ρ g x m) ∧ HasRole P₃ fun _ r => ∃ y, r = .known y := by
  obtain ⟨p, F, X, d, -, h⟩ := deployable ⟨100, 33, 67, 50, 68, 13, 17, 16⟩ (by simp [rows]) false
  obtain ⟨C', -, hC⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := p.f) (by rw [card_univ, Fintype.card_fin, h.holders.1, h.holders.2.1]; norm_num)
  have ok := (h.setup ∅ C' (empty_subset _) hC).frame
  have most : 1 ≤ F.most := le_of_le_of_eq (by norm_num) h.slots.2.2.2.symm
  have g : F.Dg := Classical.arbitrary _
  have e₂ : X.program (.attempts none 1) = some ((F.attempts none 1).program (X (.attempts none 1))) := by simp [Frame.Rules.program, Frame.sketch, most]
  have all (o P) (e : X.program o = some P) : P.Good ∧ (∃ dl, OnPairs dl P) ∧ ∀ C', #C' = p.f → P.Shifts C' :=
    ⟨(h.pairs.2.choose_spec.2 o P e).1, ⟨_, (h.pairs.2.choose_spec.2 o P e).2⟩, fun C' c => ((h.setup ∅ C' (empty_subset _) c).rules o P e).1⟩
  let a : F.Index := ⟨0, most⟩
  have has : Frame.Has 1 (F.spot a).1 := ⟨a, Nat.one_pos, rfl⟩
  have z : 0 < F.κz := by rw [h.slots.2.2.1]; norm_num
  let t := (F.keyAt (.inl 0)).1
  have more : ∃ ρ e, (F.firstBatch.program (X .first)).further ρ e ≠ [] := by
    obtain ⟨s, hs⟩ := Fintype.exists_ne_of_one_lt_card (h.slots.1 ▸ by norm_num : 1 < Fintype.card F.σ) F.base
    exact ⟨Rg.long, (.squares, s, F.lane F.first .long), by simp [Frame.Sketch.program, Frame.Sketch.further, Frame.firstBatch, Frame.once, Frame.pos, hs]⟩
  refine ⟨F.setting, F.firstBatch.program (X .first), (F.attempts none 1).program (X (.attempts none 1)), (F.secondBatch g 0).program (X (.second g 0)), ok.engine,
    (Fintype.card_fin _).trans h.holders.1, h.holders.2.1, h.slots.1, ?_, ⟨⟨.long, .key t 0, rfl⟩, more, .long, .m 0, _, rfl, fun e => ?_⟩,
    ⟨⟨.short, .wide (F.spot a).1 0 0, ?_⟩, .short, .key (.inl 0), _, rfl⟩, ⟨.bit, .maskBit 0, _, _, _, _, rfl⟩, .res, .select ⟨0, z⟩, _, rfl⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨(all .first _ rfl).1, (all .first _ rfl).2.1, (all .first _ rfl).2.2, ⟨.long, .packed t, rfl⟩, .long, (.gram 0, Frame.pos .long (F.base, F.first)), ?_⟩,
      ⟨(all _ _ e₂).1, (all _ _ e₂).2.1, (all _ _ e₂).2.2, ⟨.short, .x (F.spot a).1 (.inl 0), ?_⟩, .short,
        (.u (F.uAt (a, 0)).1, Frame.pos .short (F.base, (F.uAt (a, 0)).2)), ?_⟩,
      (all (.second g 0) _ rfl).1, (all (.second g 0) _ rfl).2.1, (all (.second g 0) _ rfl).2.2, ⟨.res, .turn ⟨0, z⟩ 0, ?_⟩, .res,
        (.copy (.inl 0), Frame.pos .res (F.base, F.first)), ?_⟩
    · simp [Frame.Sketch.program, Frame.firstBatch, Frame.once]
    · simp [Frame.Sketch.program, Frame.attempts, has]
    · have ex : ∃ y : F.Index × Fin 256, (y.1.val < 1 ∧ (F.uAt y).1 = (F.uAt (a, 0)).1) ∧
          Frame.pos .short (F.base, (F.uAt y).2) = Frame.pos (F := F) .short (F.base, (F.uAt (a, 0)).2) := ⟨(a, 0), ⟨Nat.one_pos, rfl⟩, rfl⟩
      refine ⟨_, _, congrArg (Option.map _) (dif_pos ex), rfl, List.ne_nil_of_length_pos ?_⟩
      rw [star_length]; norm_num
    · simp [Frame.Sketch.program, Frame.secondBatch]
    · simp [Frame.Sketch.program, Frame.secondBatch, Frame.once]
  · obtain ⟨j, hj⟩ := card_pos.1 ((Nat.succ_pos _).trans_eq (ok.dealers.1 (.inr 0)).symm)
    have : Nontrivial F.long.P := (algebraMap F.long.P F.long.Λ).domain_nontrivial
    have := congrFun (DFunLike.congr_fun (congrFun e j) ((0, 1), 0)) F.base
    simp [Frame.feed, hj, Frame.sumLong] at this
  · simp [Program.Formed, Frame.Sketch.program, Frame.attempts, has]

end LargeTables.Witness
