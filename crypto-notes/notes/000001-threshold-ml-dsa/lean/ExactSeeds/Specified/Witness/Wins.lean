import ExactSeeds.Specified.Statement.Played
import ExactSeeds.Specified.Witness.WinsSetup
import ExactSeeds.Specified.Witness.Met
/-! # The game on the engine as specified can be won -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Specified.Witness (dealOut dealOut_calls via_none)
open SeedEngine.Setup.Witness (toy toy_failure)
open SeedEngine.Setup.Witness.Passing (sending sending_calls)
open Joined.Witness (nine key)
open Prep.Key.Design (program)
open GyreHelped.Links (Key Digest)
open scoped ENNReal

section Any
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
theorem read_onto {α β : Type} [Fintype α] [Nonempty α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) (a : α) :
    ∃ b : β, Joined.Witness.Blocks.read b = a :=
  ⟨(Fintype.equivFin β).symm ((Fintype.equivFin α a).castLE h), by
    simp [Joined.Witness.Blocks.read, Nat.mod_eq_of_lt (Fintype.equivFin α a).2]⟩
theorem card_room (z : Cut) (α : Type) [Fintype α] {a : ℕ} (h : z.Holds a) :
    2 ^ a ≤ Fintype.card ((z.reach true true).Pages SeedEngine.Specified.Witness.Size.Page × z.Plain α true true) := by
  have many : Fintype.card (Fin z.uses → Fin z.blocks → Fin 16 → Fin 256) = 2 ^ (8 * 16 * (z.blocks * z.uses)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Cut.card_bytes, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
  refine ((Nat.pow_le_pow_right two_pos (by have := h.2; omega)).trans_eq many.symm).trans ?_
  exact Fintype.card_le_of_injective (fun x => (Classical.arbitrary _, x)) fun _ _ e => (Prod.mk.inj e).2
theorem filled_wraps {K : Kit S} (h : K.Good) {p : S.E.Plan} (hp : ∀ n, p.write n = K.write₀) (none' : ∀ x, p.prog.target x = none) :
    SeedEngine.Specified.Witness.Wraps p (leftOut p.prog K.write₀) (filling (K.paging true).fill₀) := wraps_in h.read₀ hp none'
/-- In the form with AES some function gives any chosen streams under seeds. -/
theorem exists_steady {K : Kit S} (h : K.Good) (D : Type) (Q : S.E.Program) (t : S.E.Sets → S.E.Stream) :
    ∃ F : D → (K.paging true).top.short.Fn, Steady F Q t := by
  have one (rid : S.E.Dg) (U : S.E.Sets) : ∃ b : (K.paging true).top.long.Raw (.seed rid U),
      ((K.paging true).top.read Q (.seed rid U) b).1 = t U := by
    have le := Nat.card_eq_fintype_card (α := SeedEngine.Setting.Use.Ans S.E (.seed rid U)) ▸ (h.short₀ rid U).le
    obtain ⟨b, e⟩ := read_onto (α := SeedEngine.Setting.Use.Ans S.E (.seed rid U))
      (β := (batchCut.reach true true).Pages SeedEngine.Specified.Witness.Size.Page × batchCut.Plain (SeedEngine.Setting.Use.Ans S.E (.seed rid U)) true true)
      (le.trans (by
        exact card_room batchCut _ batch_holds))
      (t U, Classical.arbitrary _)
    exact ⟨b, congrArg Prod.fst e⟩
  choose b e using one
  refine ⟨fun _ _ => fun
    | .inl (.seed rid U) => (Fin.elim0, (b rid U).2)
    | _ => Classical.arbitrary _, fun n κ rid U τ => ?_⟩
  rw [← e rid U]
  exact congrArg (fun x => ((K.paging true).top.read Q (.seed rid U) x).1) (Prod.ext (funext fun k => k.elim0) rfl)
theorem keeps_small {Z : Paging S} {P B} {RB : B → Type} {A : Attacker Z P RB} {n : ℕ} (le : n ≤ 2 ^ 64)
    (h : Keeps A ⟨n, n, n, n, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ 0) : Keeps A (small 1) smallUnder 0 :=
  ⟨h.1.mono le, h.2.mono le, h.3.mono le, h.4.mono le, h.5, h.6.mono (Nat.zero_le _), h.7.mono (Nat.zero_le _), h.8.mono (Nat.zero_le _),
    h.9.mono (Nat.zero_le _), h.10.mono Subset.rfl (Nat.zero_le _), h.11.mono (Nat.zero_le _), h.12.mono (Nat.zero_le _),
    h.13.mono (Nat.zero_le _), h.14.mono (Nat.zero_le _), h.15⟩
/-- The forger wins on each set-up with one name of a run for each holder. -/
theorem won_of {Z : Paging S} {P : SeedEngine.Setup.Setting} (ok : P.Ok) (ids : Fintype.card P.Id = Γ.N) (all : Fintype.card P.H = Γ.N)
    (T : SeedEngine.Setup.Setting.Serves S.E Z.top.short P) {τ} {run : P.H → P.Id} (fit : T.fits τ) (inj : Injective run) {p : S.E.Plan} {wrap t η}
    (r : Ready Z p wrap t η) {F : P.Dg → Z.top.short.Fn} (steady : Steady F p.prog t) (z : S.E.H → P.Dg → Z.Y₀.Beside) {b : ℕ}
    (pages : ∑ k, Z.Y₀.first.count k ≤ b) (few : (1 + b) * p.calls ≤ 2 ^ 64)
    (small : (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η) ≤ .ofReal (1 / 2 ^ 190)) : Z.Won P := by
  obtain ⟨_, -, good, -⟩ := r.order
  have shape := good.shape
  refine ⟨T, F, fun H cap strong => ⟨fun D => ?_, fun W D => ?_⟩⟩
  · have won := dealer_wins T F z H cap strong r steady fit (by positivity) small D inj.injOn
    refine ⟨forger z H p wrap (dealOut D τ run) fun j => run (T.same j), keeps_small few (forger_keeps shape pages le_rfl), ?_, ?_, won⟩
    · refine forger_setup z H shape (o := SeedEngine.Specified.Dealing.Post.deals) ?_ (fun _ => rfl) ?_
      · exact dealOut_calls D τ run (fun _ _ _ => rfl) (fun _ => rfl) le_rfl
      · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
    · refine forger_setup z H shape (o := SeedEngine.Specified.Dealing.Post.hashes) ?_ (fun _ => rfl) ?_
      · exact dealOut_calls D τ run (fun _ _ _ => rfl) (fun _ => rfl) le_rfl
      · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
  obtain ⟨k₀, -⟩ := W.κ.keygen.support_nonempty
  obtain ⟨c₀, -⟩ := (W.κ.encaps k₀.1).support_nonempty
  have won := kem_wins T F z H cap strong r steady fit (by positivity) small ok D c₀.1 inj.injOn
  refine ⟨forger z H p wrap ((sending τ run c₀.1).via fun c => .ask (.inl c) .ret) fun j => run (T.same j),
    keeps_small few (forger_keeps shape pages le_rfl), ?_, ?_, le_trans ?_ won⟩
  · refine forger_setup z H shape (o := fun | .inl (.hash _) => true | _ => false) ?_ (by rintro ((_ | _) | _) <;> rfl) ?_
    · refine (Prog.Calls.via (k := 1) (fun c => ?_) sending_calls).mono (by simp)
      cases c <;> exact ⟨le_rfl, fun _ => trivial⟩
    · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
  · refine forger_setup z H shape (o := Sum.isRight) ?_ (by rintro (_ | _) <;> rfl) ?_
    · exact via_none (fun c => by exact ⟨Nat.zero_le _, fun _ => trivial⟩) _
    · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
  · have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
    have n : Fintype.card P.Slot ≤ Γ.N * Γ.N := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul ids.le ((Fintype.card_subtype_le _).trans_eq all)
    have n' : (Fintype.card P.Slot : ℝ) ≤ Γ.N * Γ.N := by exact_mod_cast n
    have := mul_le_mul_of_nonneg_right n' f
    rw [← ids] at this ⊢
    linarith
open SeedEngine.Setup.Witness in
/-- It wins on the set-up of the instance. -/
theorem setUp_won {K : Kit S} (good : K.Good) (room : S.E.f + 2 ≤ Γ.N) (sets : ∀ B ∈ S.E.family, 2 ≤ #B)
    {p : S.E.Plan} {wrap t η} (r : Ready (K.paging true) p wrap t η) (few : p.calls ≤ 2 ^ 25)
    (small : (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η) ≤ .ofReal (1 / 2 ^ 190)) (j : S.E.H) (h₁ h₂ h₃) :
    (K.paging true).Won { setUp K true j with hashName := h₁, hashKey := h₂, hashList := h₃ } := by
  have all : Fintype.card S.E.H = Γ.N := (Fintype.card_congr S.holder.symm).trans (Fintype.card_fin _)
  let T := (K.paging true).top.short
  have ok := Serving.under_ok (E := S.E) (K := T) (j₀ := j) (K' := Key) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (all ▸ room) sets
  obtain ⟨F, steady⟩ := exists_steady good Digest p.prog t
  exact won_of ok all all (Serving.serves (E := S.E) (K := T) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (.refl _)) (τ := ()) trivial injective_id r steady
    (fun j n => (0, 0, j)) (b := 2 ^ 36) (by norm_num : ∑ _ : Fin 2, 2 ^ 35 ≤ 2 ^ 36) ((Nat.mul_le_mul_left _ few).trans (by norm_num)) small
end Any

variable (e : Rho → Mat)
/-- The set of the proof, and the suite among honest holders. -/
abbrev four : SeedEngine.Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
@[inherit_doc four] abbrev calm := suite ∅ four (empty_subset _) e
/-- The plan of the honest coordinator. -/
def plan : (calm e).E.Plan where
  prog := program (Keygen.order _ e)
  known := Classical.arbitrary _
  lasting := fun _ _ => none
  priv := fun _ => ()
  salt := Classical.arbitrary _
  name := id
  source := fun _ c => c.elim
  first := fun _ _ => ()
  entry := fun _ _ _ => ()
  rule := fun _ _ _ => 0
  write := fun _ => (kit ∅ four (empty_subset _) e).write₀
  lead := (0 : Fin 9)
theorem plan_fits : (plan e).Fits (calm e).X where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read _ m _ _ _ := (kit_good ∅ four (empty_subset _) e).read₀ _ _ m
  back x b k := nomatch (show (none : Option _) = some b from k)
theorem plan_calls : (plan e).calls ≤ 2 ^ 25 := by
  have a : @Fintype.card _ (calm e).E.places ≤ 2 ^ 20 := Keygen.places_le _ e
  have b : (plan e).prog.last ≤ 78 := Keygen.last_le _ e
  have c : Fintype.card ((s : (calm e).E.S) × (calm e).E.Las s) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
  have d : Fintype.card (calm e).E.H = 9 := Fintype.card_fin 9
  have f : SeedEngine.parts (calm e).E.deep = 190 := (by decide : SeedEngine.parts 19 = 190)
  show 2 + Fintype.card ((s : (calm e).E.S) × (calm e).E.Las s) + Fintype.card (calm e).E.H * (4 + @Fintype.card _ (calm e).E.places) +
    ((plan e).prog.last + 1) * ((Fintype.card (calm e).E.H + 1) * (2 + Fintype.card (calm e).E.H * SeedEngine.parts (calm e).E.deep)) ≤ _
  rw [c, d, f]
  omega
theorem plan_node : (plan e).prog.nodeChance ≤ .ofReal (1 / 2 ^ 220) := by
  have least := (suite_fits ∅ four (empty_subset _) e).rings.2.2.2.2
  have card : Fintype.card (calm e).E.Rg ≤ 3 := Joined.Witness.Blocks.card_rings
  unfold SeedEngine.Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ (((7 : ℕ) : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [show ((plan e).prog.blocks c).length = 7 from List.length_replicate]
    gcongr
    exact least c (mem_univ _)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    norm_num
set_option exponentiation.threshold 300 in
theorem plan_small : (2 * (plan e).calls : ℕ) * ((plan e).prog.nodeChance + .ofReal (1 / 2 ^ 260)) ≤ .ofReal (1 / 2 ^ 190) := by
  refine (mul_le_mul' (Nat.cast_le.2 (Nat.mul_le_mul_left 2 (plan_calls e))) (add_le_add_left (plan_node e) _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Control: the game can be won.** -/
theorem wins : Wins := by
  refine ⟨nine true, ⟨rfl, rfl, rfl⟩, fun e => ?_⟩
  have good := kit_good ∅ four (empty_subset _) e
  have fits := paging_fits ∅ four (empty_subset _) e true
  have sizes : (calm e).K.c = 6308 ∧ (calm e).K.g = 630 := ⟨by simp only [suite, Prep.Key.Nine.bare], by simp only [suite, Prep.Key.Nine.bare]⟩
  have wraps := filled_wraps good (p := plan e) (fun _ => rfl) (Joined.Witness.Keygen.no_target _)
  obtain ⟨t, r⟩ := exists_ready (p := plan e) fits.keys.1 rfl (Keygen.flat _ e) (fun _ _ h => by cases h; rfl) (plan_fits e)
    (fun _ _ => rfl) sizes wraps fits.keys.2.1.2.2.1 (by decide)
  exact ⟨_, _, _, _, _, _, instance_met ∅ four (empty_subset _) e true, setUp_won good (by decide : 4 + 2 ≤ 9)
    (fun _ h => (notMem_empty _ h).elim) r (plan_calls e) (plan_small e) _⟩
end ExactSeeds.Joined.Specified.Witness
