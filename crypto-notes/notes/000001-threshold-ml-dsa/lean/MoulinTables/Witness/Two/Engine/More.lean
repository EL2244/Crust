import MoulinTables.Witness.Two.Engine.Honest
import MoulinTables.Witness.Two.Engine.Wins
import Common.Tools.Calls

/-! # More instances in two rounds: the rows of the specification, row 2f, true outputs, and a forger that keeps to counts -/
noncomputable section
namespace MoulinTables.Two.Run.More
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Run.Frame MoulinTables.Two.Run.Witness Honest Passes Over
open MoulinTables.Two.Witness (large row row_ok rows_ok)

/-! ## The rows of the specification -/
theorem site {r : Row} {p' n f T T₁ T₂ κ : ℕ} (fit : Fits r ((n + 1).choose f - 1) p') (pr : p'.Prime)
    (z : n + 1 + f < 2 * T ∧ f + 1 ≤ T₁ ∧ f + 1 ≤ T₂ ∧ T₁ ≤ n + 1 ∧ T₂ ≤ n + 1 ∧ 1 ≤ f ∧ 2 * f + 1 ≤ T ∧ T ≤ n + 1 ∧ n + 1 ≤ 30 ∧ κ ≤ 8) : Site (row r p' n f T T₁ T₂) κ :=
  ⟨row_ok z.1 (by omega) fit z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1, rfl, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2, pr,
    Nat.sub_add_cancel (Nat.choose_pos (by omega))⟩
/-- **The five profiles on one slot,** `T = N = 2f + 1` on row 2s, with the panel sizes of specs/frazil.md. Both rings fold. -/
theorem one_slot : ∀ x ∈ [(1, 2), (2, 3), (4, 7), (6, 10), (8, 13)], Works (row .twoSmall 151 (2 * x.1) x.1 (2 * x.1 + 1) x.2 (2 * x.1 + 1)) 1 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact works_plain runs (site ⟨nofun, by decide +kernel, by norm_num, fun _ => ⟨by decide +kernel, by norm_num⟩⟩ (by norm_num) (by norm_num)) nofun rfl (by simp [row])
/-- **The six profiles on `f + 1` slots,** `T = 2f + 1` of `N = 3f + 1`, with the rows, primes and panel sizes of the specification. No ring folds. -/
theorem on_slots : ∀ x ∈ [(Row.twoSmall, 151, 1, 2), (.twoSmall, 151, 2, 3), (.twoSmall, 151, 3, 5), (.twoSmall, 151, 4, 7), (.two, 101, 6, 9), (.two, 101, 8, 12)],
    Works (row x.1 x.2.1 (3 * x.2.2.1) x.2.2.1 (2 * x.2.2.1 + 1) x.2.2.2 (2 * x.2.2.1 + 1)) (x.2.2.1 + 1) False := by
  have one {r : Row} {p' f T₁ : ℕ} (h : Site (row r p' (3 * f) f (2 * f + 1) T₁ (2 * f + 1)) f) (ne : r ≠ .three) (hf : f ≤ 8) :
      Works (row r p' (3 * f) f (2 * f + 1) T₁ (2 * f + 1)) (f + 1) False :=
    works_flat runs h ne rfl (show 2 * f + 1 ≤ 25 by omega) (spare_all h _ (show 2 * f + (f + 1) ≤ 3 * f + 1 by omega) le_rfl)
      (show 3 * f + 1 ≤ #(univ : Finset (Fin (3 * f + 1))) by simp)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 exact one (site ⟨nofun, by decide +kernel, by norm_num, fun _ => ⟨by decide +kernel, by norm_num⟩⟩ (by norm_num) (by norm_num)) nofun (by norm_num)
  all_goals exact one (site ⟨nofun, by decide +kernel, by norm_num, nofun⟩ (by norm_num) (by norm_num)) nofun (by norm_num)
/-- **Row 2f** at 17 of 25 beside 8, on one slot. -/
theorem fine_row : Works (row .twoFine 101 24 8 17 12 17) 1 :=
  works_plain runs (site ⟨nofun, by decide +kernel, by norm_num, nofun⟩ (by norm_num) (by norm_num)) nofun rfl (by simp [row])

/-! ## True outputs on the messages of the engine -/
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- The points `y` have degree `f` and the value `v` at the slot of the output. -/
def Lies (y : (F.setting C C').Outs) (k : Sort' p) (x : F.Made k) (s : F.R.Slot) (v : (F.kind k).P) : Prop := (F.kind k).pts.Shares ((F.kind k).slot s) Set.univ p.f (y k x) v
/-- Each honest preparer holds its point of each output, and the points of an attempt lie on its true values under the streams `t` and the key `s`. -/
def True' (o : F.Order) (s : Pair) (t : F.Streams) (out : p.Party → Option (F.setting C C').Result) : Prop := ∃ y : (F.setting C C').Outs,
  (∀ j ∈ p.preparers, j ∉ C → ∃ r ∈ out j, ∀ k x, (o.out (C := C) (C' := C') k x).isSome → (r.held k x).map (·.point) = some (y k x j)) ∧
  ∀ a, o.Has a → let x := attemptOf C' t s a
    (∀ i, ∃ v, Lies y (.ring p.row.wideTop) (a, .inl i) (F.slot a) v ∧ F.down₁ v = x.x.1 i) ∧
    (∀ i, ∃ v, Lies y (.ring p.row.narrowTop) (a, .inr i) (F.slot a) v ∧ F.down₂ v = x.x.2 i) ∧
    (∀ i c, Lies y (.small i) (.second a c) default ((secondOf x c).val : Wire.Res p i)) ∧ (∀ i c, Lies y (.small i) (.gram a c) default ((gramOf x c).val : Wire.Res p i)) ∧
    (∀ i, Lies y (.small i) (.mask a) default ((maskOf x).val : Wire.Res p i)) ∧
    ∀ b, ∃ v, Lies y .bit (a, b) (F.slot a) v ∧ F.embE v = if x.Passes b.val then 1 else 0
/-- **On the messages of the engine the outputs are points of the true values,** for all hidden and known streams, but for the chance that the coin of a level meets a node.
The batch is the first one of the engine's own game, and corrupt parties follow the code. -/
theorem true_outputs {X : F.Rules C C'} {k ε} (J : Joined X k ε) {o : F.Order} (fits : o.Fits) (s ring gram known write lead back)
    (lay : ∀ ν, X.layout { o with salt := ν } = X.layout o) (rd : ∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y)
    (bk : let P := o.program (X.layout o)
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) (hid : (F.setting C C').Table) :
    let u := Honest.plan X o s ring gram known write lead back
    mean (lawWith (real X.profile).answer (u.run X.profile) (Real.first hid, fun _ => none))
      (fun r => ind (¬ True' o s ((hid.mix known).src r.1.1) r.1.2.2)) ≤ u.prog.nodeChance := by
  intro u
  have good := programGood p F C C' X J.frame J.rules
  refine le_trans ?_ (Proof.Honest.passes _ (setting_ok F J.sets.1 J.sets.2) X.profile _ u (good.1.good (.inl o) _ (if_pos fits)).1
    (plan_fits fits lay (good.2 o).2 rd bk) hid)
  refine mean_ind_mono _ fun r _ h z => h ?_
  obtain ⟨-, -, g, y, sh, out⟩ := z.resolve_right (plan_accepts programGood J _ _)
  refine ⟨y, fun j hj hc => ⟨_, out j ⟨hj, hc⟩, fun k x hx => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
    have e : u.prog.out k x = some v := hv
    simp only [e, Option.map_some]
  · have card : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by rw [Fintype.card_finset_len, Fintype.card_fin, J.frame.seeds]
    have fair : Fair s (u.hand ((hid.mix known).src r.1.1)) := ⟨fun l => by simp [u, Plan.hand, Honest.plan, Store.at, storeOf], fun _ => rfl⟩
    obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ := valuesOut p F C C' (X.layout o) o s _ u.priv (u.prog.inView r.1.2.1) u.prog.span J.frame card (fun _ => fair)
      (Nat.le_add_right ..) a ha
    exact ⟨fun i => ⟨_, sh (.ring _) (a, .inl i) _ (if_pos ⟨ha, rfl⟩), v₁ i⟩, fun i => ⟨_, sh (.ring _) (a, .inr i) _ (if_pos ⟨ha, rfl⟩), v₂ i⟩,
      fun i c => v₃ i c _ (if_pos ha) ▸ sh (.small i) (.second a c) _ (if_pos ha), fun i c => v₄ i c _ (if_pos ha) ▸ sh (.small i) (.gram a c) _ (if_pos ha),
      fun i => v₅ i _ (if_pos ha) ▸ sh (.small i) (.mask a) _ (if_pos ha), fun b => ⟨_, sh .bit (a, b) _ (if_pos ha), v₆ b _ (if_pos ha)⟩⟩

/-! ## Counts -/
/-- **The forger of `bothWon` keeps to counts:** four calls of `H` and one other move. -/
theorem thief_counted : MailCalls (keyThief F C C' _ _ : F.MailPlayer C C' _) 4 0 0 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨by simp, ?_⟩ <;> rintro (_ | k) <;>
    simp [MoulinCores.Witness.steal, challengeOf, digest, call, Prog.Calls, bind, pure, Prog.bind, Functor.map]

end MoulinTables.Two.Run.More
