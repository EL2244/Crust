import Rime.Mldsa87.Masked.Proof.Bound.Bound
import Rime.Mldsa87.Masked.Proof.Bound.RowSide
import Rime.Mldsa87.Masked.Proof.Box.Top
import Rime.Mldsa87.Masked.Proof.Figures.Join
import Rime.Mldsa87.Masked.Proof.HashBytes.Served
import Rime.Mldsa87.Masked.Proof.Msis
import Rime.Mldsa87.Masked.Proof.Recorded.Zero
import Rime.Mldsa87.Masked.Proof.Sessions.All
import Rime.Mldsa87.Proof.HashBytes.WideJoin
import Rime.Mldsa87.Proof.HashBytes.WideRow
import Rime.Mldsa87.Proof.KeyGeneration.Top
import Rime.Mldsa87.Proof.ToolLookTop
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
theorem made_over {I Q α I' Q' α' D : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o'} {data : L.σ → D}
    {fits c w j} (h : Bound.Made L o o' data fits c w j False) : Hop.Shaped L o o' data fits c w j False :=
  let ⟨a, Inv, r, s, f, _⟩ := h; ⟨a, Inv, r, s, f, False.elim⟩
theorem layers : Bound.Layers :=
  have key := Keygen.claims
  ⟨tools, key.1, key.2.1, key.2.2.1, Sess.twice tools, Share.sessions tools, Share.shape, Core.boundMasked tools,
    Numbers.holdsMasked, Constants.rows_fine, Recorded.masked, meetsLooks⟩
theorem bound : Bound := fun ρ hl W C' ld x f ok w whole i A v N p b n => by
  have fit := Bound.fitMasked hl f
  obtain ⟨n₁, b₁, -⟩ := (passing tools _ _).1 (code w) whole A v (.counted 0) N n
  obtain ⟨n₂, b₂⟩ := (passing tools _ _).2.1 _ (v.under (Wide.weight whole) 0) N n₁
  have after (c : Win) (r : ℕ) : let B := (planted (Masked.signer ρ W) C' ld r).run ((toWide (code w) whole).run A)
      (dealtGame (Masked.signer ρ W) c C').chance B ≤
        Bound.masked C' x (c = .weak) B (dealtGains whole (Masked.setting ρ W) (Share.work ρ) v N) (N + 2) +
          if c = .strong then Strong.msis ((Sess.toMsis _ C').run B) else 0 := by
    intro B
    obtain ⟨n₃, b₃, -⟩ := (passing tools _ _).2.2 C' ld _ r _ (v.under (Wide.weight whole) 0) (.counted 0) N fit n₁
    have k (weak : Bool) := Bound.masked_le layers hl f ok weak B (dealtGains whole (Masked.setting ρ W) (Share.work ρ) v N) (N + 2)
      (fun _ _ => p _ _) (b₃ (b₁ b)) n₃
    cases c with
    | weak => simpa using k true
    | released => simpa using k false
    | strong => exact (layers.two _ _ C' _).trans (add_le_add (by simpa using k false) (by simp))
  have J := Wide.joins tools Keygen.claims (Whole.steps tools)
  exact ⟨fun c => J _ _ _ whole _ c C' ld _ A v N _ 0 (served hl i) fit (ending_game c) p b n (le_of_eq (add_zero _).symm) (after c),
    J _ _ _ whole _ .released C' ld _ A v N _ _ (served hl i) fit (ending_four _ _) p b n
      (layers.fourMasked ρ W _ (typedGains whole v) N (b₂ (b₁ b)) n₂) (after .released)⟩
theorem counted_of : Counted := fun ρ hl W C' ld x f ok w whole i A q N h n =>
  bound ρ hl W C' ld x f ok w whole i A _ N (Bound.pos_counted q) ((tools.meets _ _ _ _ _).1 A q h) n
theorem quantum_of : Quantum := fun ρ hl W C' ld x f ok w whole i A q d h N c n =>
  bound ρ hl W C' ld x f ok w whole i _ _ N (Bound.pos_looks meetsLooks q d h) (meetsLooks.2.1 _ _ _ _ _ A q d h c).1 n
theorem rowsEnd {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (whole : Bool) {C' : PieceSet (Masked.setting ρ W)} {ld}
    (hK : 1 ≤ ρ.K) (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Bound.Choice) (r : ℕ) : RowsEnd w whole C' ld x r := by
  have tl := tools; have ls := lasts
  have k := Bound.two_le_width (Masked.setting ρ W)
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, ?_⟩
  · refine behind (code w) whole tl ls ((Shaped.comp' tl ls one_le_two (leads_planted tl h r 2) (made_over
      (.comp tl ls one_le_two (Bound.leads_sums C' le_rfl False) (.comp tl ls one_le_two (Bound.leads_many C' le_rfl False)
        (Bound.made_key ls (Core.Many.frame ρ W x.tries) (.claim weak) le_rfl False))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩) (fun A => ?_) ?_
    · simp [Wide.atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine behind (code w) whole tl ls ((Shaped.comp' tl ls one_le_two (leads_planted tl h r 2) (made_over
      (.comp tl ls one_le_two (Bound.leads_sums C' le_rfl False) (.comp tl ls one_le_two (Bound.leads_many C' le_rfl False)
        (Bound.made_sis ls (Core.Many.frame ρ W x.tries) le_rfl False))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩) (fun A => ?_) ?_
    · simp [Wide.atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine behind (code w) whole tl ls ((Shaped.comp' tl ls one_le_two (leads_planted tl h r 2) (made_over
      (Bound.made_msis ls _ C' le_rfl (fun g a x y l => (h.work g a x y l).1) False))).mono (le_of_eq rfl) fun _ d => d.1)
      (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_
    simp only [max_self]; omega
theorem rows_of : Rows := fun ρ h _ _ _ x f _ w whole _ r =>
  have key := Keygen.claims
  ⟨rowsKey (code w) whole tools lasts key.2.2.2.2.1 key.2.2.2.2.2 (Bound.fitMasked h f) r,
    rowsEnd w whole (Bound.row_sizes ρ h).2.2 (Bound.fitMasked h f) x r⟩
theorem sides_of : Sides := fun ρ _ W C' ld _ _ _ w whole _ r => Wide.sides (code w) whole tools (Bound.flat_masked ρ W) C' ld r
theorem claims : Claims := ⟨bound, counted_of, quantum_of, Wide.host, rows_of, sides_of, codes, Wide.facts⟩
end Rime.Mldsa87.MaskedForm.Joined
