import Rime.Estimates.Repair.Proof.ExpandA.Top
import Rime.Estimates.Repair.Proof.Guarded.Row
import Rime.Estimates.Repair.Proof.JoinClean
open Common.Hop Rime.Estimates.Repair.Strict
noncomputable section
namespace Rime.Estimates.Repair.Join
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound (Made)
theorem rest_le (H : Layers) {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Bound.Fit C' ld)
    {x : Choice} (ok : x.Ok) (weak : Bool) (B) (v : Gains) (N) (p : Pos v) (b : v.Bounds Dealt.Call.isOra B)
    (n : Sends Dealt.Call.isOra B N) :
    (dealtGame (Strict.Masked.signer ρ W) (if weak then .weak else .released) C').chance B ≤ restFlags C' x weak B v N := by
  have z := row_sizes ρ hl
  obtain ⟨⟨R, m⟩, s, ⟨D, mark, rare, names⟩, -⟩ := Strict.Masked.fits ρ W (Strict.row_few ρ hl).1 (Strict.mass ρ hl)
  have c := (fitFlags hl f).count
  have b' := (Strict.passed _ _ _ _ _ B).1 v b; have n' := (Strict.passed _ _ _ _ _ B).2 N n
  have := Strict.guards _ _ _ _ _ _ R (if weak then .weak else .released) C' B c m
  have e := H.passed ρ W C' _ N n'
  have := (H.shows ρ W C' _ _ z.1 z.2.1 f.sub).trans (masked_le H hl f ok weak _ _ N (pos_under p _ _) (e.1 v b') e.2)
  have := Strict.kinds (Strict.Masked.watch ρ W) C' ((laxFlags ρ W).run B)
  have := Strict.draws _ _ _ C' _ N _ c (by positivity) s n'
  have := Strict.points H.tools _ _ _ C' _ v N D mark rare _ _ _ c (by positivity) (by positivity) (Strict.row_few ρ hl).2 names b' n'
  simp only [restFlags, Wide.restFlags, Strict.plain]; linarith
variable {p : Wide.Route} (hp : p.Holds)
include hp
theorem bound : Bound p := fun ρ hl W C' ld x f ok w A v N i q n => by
  have a := Whole.rows_sized ρ hl
  exact Wide.underBoth (Wide.steps hp) (Strict.fit_strict hl f) (rest_le layers hl f ok) (Strict.fourMasked ρ W)
    (sound_again (Whole.sounds ρ hl W w i.1 i.2.2)) ⟨i.1, i.2.1, a.1, by change w.pre.length ≤ 16; rw [i.2.2]; decide⟩
    (cleanFlags w a.1 a.2) (Whole.few_mono (few9 ρ W) (by unfold Rest.Share.work; nlinarith)) A q.1 q.2 n
theorem each_of {P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P o A v → Pos v ∧ v.Bounds o A) : Each p P :=
  fun ρ hl W C' ld x f ok w A v N i q => bound hp ρ hl W C' ld x f ok w A v N i (h _ _ _ _ _ A v q)
theorem counted_of : Counted p := each_of hp fun _ _ _ _ _ A _ ⟨q, e, c⟩ => e ▸ ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩
theorem quantum_of : Quantum p := each_of hp fun _ _ _ _ _ _ _ ⟨F, q, d, h, e, e', c⟩ =>
  e ▸ e' ▸ ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩
theorem rowsFlags (tl : Tools) (ls : Lasts) {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Strict.Masked.signer ρ W) C' ld (Rest.Share.work ρ)) (x : Choice) (r : ℕ) : RowsFlags p C' x ld r := by
  have k := hp.top.two (Masked.setting ρ W); have k' : 1 ≤ p.width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  have Y : Bound.Leads (laxFlags ρ W) _ _ _ _ _ _ _ (p.width (Masked.setting ρ W)) True p.codes := Strict.leads_lax
  refine ⟨fun weak => ?_, ?_, Wide.msis tl ls hp h r⟩
  · refine ((Made.comp tl ls k' (Wide.leads_planted hp h r) (.comp tl ls k' Y (.comp tl ls k' (leads_shown shapes C' k) (.comp tl ls k'
      (leads_sums C' k) (.comp tl ls k' (leads_many shapes C' k) (made_grid ls shapes (Rest.Core.Many.frame ρ W x.tries) (.claim weak) k)))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.2.1, d.2.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [Wide.atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Made.comp tl ls k' (Wide.leads_planted hp h r) (.comp tl ls k' Y (.comp tl ls k' (leads_shown shapes C' k) (.comp tl ls k'
      (leads_sums C' k) (.comp tl ls k' (leads_many shapes C' k) (made_sis ls shapes (Rest.Core.Many.frame ρ W x.tries) k)))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.2.1, d.2.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [Wide.atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
theorem rows_of : Rows p := fun ρ h _ _ _ x f _ =>
  have key := Keygen.claims; have k := Strict.fit_strict h f
  ⟨Wide.forger tools lasts k, fun r => ⟨Wide.rowsKey tools lasts key.2.2.2.1 (Moves.lastShape tools) key.2.2.2.2.1 key.2.2.2.2.2 k r,
    rowsFlags hp tools lasts (row_sizes ρ h).2.2 k x r⟩⟩
theorem through : Through p :=
  ⟨bound hp, counted_of hp, quantum_of hp, rows_of hp, Wide.host, Wide.lifts, Whole.met_at _ _ rfl rfl⟩
omit hp in
theorem claims : Claims := through Wide.holds
end Rime.Estimates.Repair.Join
