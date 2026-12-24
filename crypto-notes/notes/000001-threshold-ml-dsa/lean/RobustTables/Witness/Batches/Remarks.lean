import RobustTables.Witness.Batches.Met
import RobustTables.Witness.Batches.Controls
import RobustTables.Proof.Batches.Numbers

/-! # The remarks on cost, packing and counts, as theorems -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'} {ε : ℝ}

/-- **The routine of a spoil is called with no opening.** At the last entry of a check on a view that is not sound, the simulator of batches calls it. It draws only if the
functionality allows the spoil, which this does not show. -/
theorem closes_redraws {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} (X : G.Profile) (M : G.Program → G.Matching) (i : G.H) (u : Extra.Course G) (s : E.Sim) (T : G.Track)
    (hw : s.world u.view.rid = none) (hT : s.track u.req.prog u.view.rid = some T)
    (bad : ¬ T.Sound (M u.req.prog) u.req.prog (s.base.table u.req.prog) u.view (s.base.sums u.req.prog T u.view)) :
    ∃ (k : E.Sim → E.commits.Goal × E.Sim) (s' : E.Sim), s'.world = s.world ∧ Extra.closes X M i u s = k <$> Extra.redraws X M u.req u.view.rid T s' := by
  unfold Extra.closes
  dsimp only
  rw [if_neg (not_not.2 hw), hT, Option.elim_some, if_neg fun h => bad h.2.2.2]
  refine ⟨_, _, ?_, rfl⟩
  rfl
/-- **Two limits of the tools do not reach this program.** It carries no value, and it has no sum place. -/
theorem no_carry_no_sum (o : Request F) (L : F.Layout C C') :
    (∀ k, IsEmpty ((F.setting C C').Car k)) ∧ ∀ x S t w c b, (o.program L).role x ≠ .sum S t w c b :=
  ⟨fun _ => inferInstanceAs (IsEmpty Empty), no_sum o L⟩
/-- **The reading of requests is a free map.** Each test on strings may decide whether a request is read, under the same premises and at the same error. The test that always fails gives
rules that read no request. -/
theorem free_decode (J : Joined Y E X ε) (g : Bytes → Prop) : let X' : Rules F C C' := { X with decode := fun s => if g s then X.decode s else none }
    Joined Y E X' ε ∧ (∀ h m, error X' E h m = error X E h m) ∧ ∀ s, X'.request s = if g s then X.request s else none := by
  intro X'
  refine ⟨⟨J.fine, J.frame, J.rules, J.names, J.one, J.fields⟩, fun _ _ => rfl, fun s => ?_⟩
  by_cases h : g s <;> simp [X', Rules.request, h]
/-- **A packed place needs `2f` preparers more than the setting has slots.** On `f + 1` slots, a batch of fewer than all holders so sends all its places unpacked. -/
theorem unpacked (J : Joined Y E X ε) (o : Request F) (fits : o.Fits)
    (few : #o.crew < 2 * p.f + Fintype.card F.R.Slot ∨ Fintype.card F.R.Slot = p.f + 1 ∧ #o.crew < p.N) (x) : (o.program (X.layout o)).bundle x = none := by
  by_contra h
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
  have a : 2 * p.f + Fintype.card F.R.Slot ≤ #o.crew := (((J.rules o fits).2.2.2.2.2.2.2.1 x b hb).1).1
  have := J.fine.ok.holders.1
  omega
set_option exponentiation.threshold 1100 in
/-- **The caps matter.** Take residue fields of exactly `2^256` elements and batches of 128. At `2^128` for each count the error passes `2^-120`, the term for messages passes `2^-115`, and the bound
on the calls of the forger passes `2^151`. At the caps of `BatchNumbers` this bound lies between `2^137` and `2^138`. With `b = m = 2^120` the term for messages passes `2^-123`. -/
theorem beyond_caps (one : 1 ≤ E.least) (hK : residues F.R.K = 2 ^ 256) (hL : residues F.words.check.Λ = 2 ^ 256) (hS : residues F.small.check.Λ = 2 ^ 256) (most : F.most = 128) :
    let n (m b : ℕ) := 2 * m + 3 * F.most * b
    bits 120 < error X E (2 ^ 128) (2 ^ 128) ∧ bits 115 < (34 * n (2 ^ 128) (2 ^ 128) : ℕ) * bits 256 ∧ 2 ^ 151 < 36992 * n (2 ^ 128) (2 ^ 128) ∧
      2 ^ 137 < 2 ^ 128 + 36992 * n (2 ^ 120) (2 ^ 113) ∧ 2 ^ 128 + 36992 * n (2 ^ 120) (2 ^ 113) < 2 ^ 138 ∧ bits 123 < (34 * n (2 ^ 120) (2 ^ 120) : ℕ) * bits 256 := by
  refine ⟨?_, ?_⟩
  · rw [Numbers.error_eq X E one, Numbers.b 120, hK, hL, hS, add_comm (3 * _ / _), add_assoc]
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (by positivity))
    norm_num
  · simp only [most]
    rw [Numbers.b 115, Numbers.b 256, Numbers.b 123]; norm_num
open MoulinTables.Run.Witness (Gates) in
/-- **The frame of the witnesses is not cheap.** It names over `2^48` bundles, whatever the circuits and the holders are. -/
theorem many_bundles (p : Profile) [Few p] (g : Gates) :
    2 ^ 48 < Fintype.card (sized p g (Fintype.card (MoulinTables.Run.Witness.Tag (frame p g)) + (frame p g).depth + 1)).Bundle := by
  have tag : 128 * (1280 * 9 + 1536 * 11) ≤ Fintype.card (MoulinTables.Run.Witness.Tag (frame p g)) := by
    simp only [MoulinTables.Run.Witness.Tag, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
    change _ ≤ 128 * _
    nlinarith [Nat.zero_le (Fintype.card (frame p g).wide.gates.Gate), Nat.zero_le (Fintype.card (frame p g).narrow.gates.Gate),
      Nat.zero_le (Fintype.card (frame p g).kit.toss.Gate), Nat.zero_le (Fintype.card (frame p g).kit.cells.Gate)]
  have srt : 22 ≤ Fintype.card (Frame.Sort' p) := by
    have := Fintype.card_le_of_injective (Frame.Sort'.ring (p := p)) fun _ _ h => by cases h; rfl
    simpa using this
  set n := Fintype.card (MoulinTables.Run.Witness.Tag (frame p g)) + (frame p g).depth + 1
  have : Fintype.card (sized p g n).Bundle = Fintype.card (Frame.Sort' p) * (n * n) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card (_ × Fin n × Fin n) = _
    simp
  rw [this]
  have hn : 128 * (1280 * 9 + 1536 * 11) ≤ n := by omega
  calc 2 ^ 48 < 22 * ((128 * (1280 * 9 + 1536 * 11)) * (128 * (1280 * 9 + 1536 * 11))) := by norm_num
    _ ≤ _ := Nat.mul_le_mul srt (Nat.mul_le_mul hn hn)

end RobustTables.Batch.Witness
