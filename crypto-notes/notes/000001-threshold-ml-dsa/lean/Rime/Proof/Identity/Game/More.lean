import Rime.Proof.Adaptive.Top
import Rime.Proof.Flags.Top
import Rime.Proof.Identity.Game.Closed
import Rime.Proof.Identity.Game.Row
import Rime.Proof.Identity.MoreClaims
import Rime.Proof.Shake.Full
import Rime.Proof.Wanted.All
open Rime.Bound Rime.Model.Adaptive Rime.Model.Wanted
noncomputable section
namespace Rime.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Identity
variable {ρ : Row} {W : World ρ.n}
theorem three {E : Premise → Prop} (mono : ∀ P P' : Premise, (∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) →
    E P → E P') (h : E fun o A v => Pos v ∧ v.Bounds o A) : Three E :=
  ⟨h, mono _ _ (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) h,
    mono _ _ (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) h⟩
variable (H : Identity.Hop)
include H
theorem flags_of : Three FlagsEach ∧ FlagsPrinted ∧ FlagsClosed := by
  refine ⟨three (fun P P' h E ρ hρ W C' ld y f oy δ d x k weak v N u ok un => have b := E ρ hρ W C' ld y f oy δ d x k weak v N u ok un
      ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
        fun A p => (b.2 w hw).2 A (h _ _ _ _ _ _ _ p)⟩⟩) fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => ?_,
    fun ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw A out m => (Flags.printed_eq ((steadies ρ W).2 w hw.masked).2 ..).trans_le
      (printed_of H ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw.masked _ out ((Flags.passes ρ W _ _ A).2.1 N m)),
    fun ρ hρ W C' ld f cap δ d x k weak q N w A u ok un hw c n => ?_⟩
  · obtain ⟨a, b⟩ := bound_of H ρ hρ W C' ld y f oy δ d x k weak v N u ok un
    have s := steadies ρ W
    have n (Φ A) := (Flags.passes ρ W Φ (Output ρ W) A).2.1 N
    have g (Φ A) := (Flags.passes ρ W Φ (Output ρ W) A).1 v
    refine ⟨fun A p m => ?_, fun w hw => ⟨fun whole A p m => ?_, fun A p m => ?_⟩⟩
    · exact (Flags.chance_eq s.1 ..).trans_le (a _ ⟨p.1, g _ A p.2⟩ (n _ A m))
    · exact (Flags.chance_eq ((s.2 w hw.masked).1 whole) ..).trans_le ((b w hw.masked).1 whole _ ⟨p.1, g _ A p.2⟩ (n _ A m))
    · have c := (b w hw.masked).2 _ ⟨p.1, g _ A p.2⟩ (n _ A m)
      exact ⟨(Flags.chance_eq (s.2 w hw.masked).2 ..).trans_le c.1, (Flags.chance_eq (s.2 w hw.masked).2 ..).trans_le c.2⟩
  · have st := ((steadies ρ W).2 w hw.masked).2
    have p := Flags.passes ρ W _ _ A
    simp only [Flags.chance_eq st]
    exact closed_of H ρ hρ W C' ld f cap δ d x k weak q N w _ u ok un hw.masked (p.2.2 q c) (p.2.1 N n)
theorem want_of : Three WantEach ∧ WantPrinted ∧ WantClosed := by
  refine ⟨three (fun P P' h E ρ hρ W C' ld y f oy δ d x k v N u ok un => have b := E ρ hρ W C' ld y f oy δ d x k v N u ok un
      ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
        fun A p => (b.2 w hw).2 A (h _ _ _ _ _ _ _ p)⟩⟩) fun ρ hρ W C' ld y f oy δ d x k v N u ok un => ?_,
    fun ρ hρ W C' ld y f oy δ d x k N u ok un w hw A out m => (printed_eq ((steadies ρ W).2 w hw).2 ..).trans_le
      (printed_of H ρ hρ W C' ld y f oy δ d x k true N u ok un w hw _ out ((Wanted.passes ρ W _ _ A).2.1 N m)),
    fun ρ hρ W C' ld f cap δ d x k q N w A u ok un hw c n => ?_⟩
  · obtain ⟨a, b⟩ := bound_of H ρ hρ W C' ld y f oy δ d x k true v N u ok un
    have s := steadies ρ W
    have n (Φ A) := (Wanted.passes ρ W Φ (Output ρ W) A).2.1 N
    have g (Φ A) := (Wanted.passes ρ W Φ (Output ρ W) A).1 v
    refine ⟨fun A p m => ?_, fun w hw => ⟨fun whole A p m => ?_, fun A p m => ?_⟩⟩
    · exact (chance_eq s.1 ..).trans_le (a _ ⟨p.1, g _ A p.2⟩ (n _ A m))
    · exact (chance_eq ((s.2 w hw).1 whole) ..).trans_le ((b w hw).1 whole _ ⟨p.1, g _ A p.2⟩ (n _ A m))
    · have c := (b w hw).2 _ ⟨p.1, g _ A p.2⟩ (n _ A m)
      exact ⟨(chance_eq (s.2 w hw).2 ..).trans_le c.1, (chance_eq (s.2 w hw).2 ..).trans_le c.2⟩
  · have st := ((steadies ρ W).2 w hw).2
    have p := Wanted.passes ρ W _ _ A
    simp only [chance_eq st]
    exact closed_of H ρ hρ W C' ld f cap δ d x k true q N w _ u ok un hw (p.2.2 q c) (p.2.1 N n)
theorem full_of : Full := by
  intro ρ hρ W C' ld y f oy δ d x k weak v N u ok un w hw A p b n
  obtain ⟨b₀, n₀⟩ := Shake.Fully.spots_pass (code w) b n
  obtain ⟨b₁, n₁⟩ := (Wide.passing tools).1 _ _ _ _ Sum.isLeft (Shake.Plain (ρ := ρ) (W := W)) (fun rho => .inl (.a rho)) (fun _ A => A) _ _ N
    (fun _ => rfl) b₀ n₀
  have p₀ : Pos (Shake.spotted v) := pos_under p _ _
  have a := ((raised_of H ρ hρ W C' ld y f oy δ d weak _ N u (pos_under p₀ (· + 1) 0)).2 w).1 true _ b₁ n₁
  refine (Shake.full_le ρ hρ W C' ld y f oy x k weak v N ok un w hw A p b n).trans ?_
  unfold Shake.onFull onFull Shake.narrowed
  exact hidden_mono p₀ a
omit H in
theorem Views.imp {δ d} {P P' : View ρ W → Prop} (h : Views δ d P) (i : ∀ V, P V → P' V) : Views δ d P' :=
  ⟨i _ h.1, fun w hw => let ⟨a, b, c, d⟩ := h.2 w hw; ⟨i _ a, i _ b, i _ c, i _ d⟩⟩
open Rime.Model.Adaptive in
theorem adapt_bound : AdaptEach fun o A v => Pos v ∧ v.Bounds o A := fun ρ hρ W δ d u => by
  have one (V : View ρ W) (s : (cs : Guess ρ) → PieceSet (setting ρ (recast W cs)) → Fin ρ.n → Choice → Bool →
        Player (V.low cs) (Output ρ (recast W cs)) → Gains → ℕ → ℝ) (h : (∀ x c k least weak A, (weak = true → c ≤ ρ.n) →
        Adaptive.chance V.face x c k least weak A ≤ ∑ cs ∈ pairs W c least weak, V.static x k False weak cs A) ∧ V.Costs)
      (hs : ∀ x k weak y (v : Gains) N cs B C' ld, Choice.Ok y → Tests.Ok x ρ → Counts.Under k W → Bound.Fit C' ld → Pos v →
        v.Bounds Sum.isLeft B → Sends Sum.isLeft B N → chance x (V.low cs) k False weak B ≤ s cs C' ld y weak B v N)
      (x : Tests) (k : Counts) (least weak) (y : Choice) (v : Gains) (N A) (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n)
      (oy : y.Ok) (ox : x.Ok ρ) (un : k.Under W) (f : ∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs))
      (p : Pos v ∧ v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) : Adaptive.chance V.face x ρ.t k least weak A ≤
        ∑ cs ∈ pairs W ρ.t least weak, s cs (C' cs) (ld cs) y weak (V.reduce x cs A) (v.under id (V.own N)) N :=
    (h.1 x ρ.t k least weak A fun _ => (row_sizes ρ hρ).2.1).trans (sum_le_sum fun cs m => have c := h.2 x cs A N n
      hs x k weak y _ N cs _ (C' cs) (ld cs) oy ox un (f cs m) (pos_under p.1 _ _) (c.2.2 v p.2) c.1)
  have h := (Adaptive.parties ρ W).and (costs ρ W)
  refine ⟨one _ _ h.1 fun x k weak y v N cs B C' ld oy ox un f p b n =>
    (bound_of H ρ hρ (recast W cs) C' ld y f oy δ d x k weak v N u ox un).1 B ⟨p, b⟩ n, fun w hw => ?_⟩
  have a x k weak y v N cs B C' ld oy ox un f p b n :=
    ((bound_of H ρ hρ (recast W cs) C' ld y f oy δ d x k weak v N u ox un).2 _ (Adaptive.Moves.wired_mv cs w hw)).1 true B ⟨p, b⟩ n
  have c x k weak y v N cs B C' ld oy ox un f p b n :=
    full_of H ρ hρ (recast W cs) C' ld y f oy δ d x k weak v N u ox un _ (Adaptive.Moves.wired_mv cs w hw) B p b n
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 w hw
  exact ⟨one _ _ h₁ a, one _ _ h₂ a, one _ _ h₃ c, one _ _ h₄ c⟩
theorem adapt_of : Three AdaptEach ∧ AdaptPrinted :=
  have T := three (E := AdaptEach) (fun _ _ h E ρ hρ W δ d u => (E ρ hρ W δ d u).imp fun _ b x k least weak y v N A C' ld oy ox un f p =>
    b x k least weak y v N A C' ld oy ox un f (h _ _ _ _ _ _ _ p)) (adapt_bound H)
  ⟨T, fun ρ hρ W δ d u => (T.2.1 ρ hρ W δ d u).imp fun V b x k least weak y N A out C' ld oy ox un f n =>
    (Adaptive.printed_le V.face x ρ.t k least weak out A).trans (b x k least weak y _ N (Adaptive.capped k out A) C' ld oy ox un f
      ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i))⟩
theorem more_of : More := ⟨flags_of H, want_of H, full_of H, adapt_of H⟩
theorem claims_of : Claims :=
  ⟨faced, raised_of H, inner_of H, bound_of H, counted_of H, quantum_of H, printed_of H, closed_of H, rows⟩
end Rime.Model.Identity
