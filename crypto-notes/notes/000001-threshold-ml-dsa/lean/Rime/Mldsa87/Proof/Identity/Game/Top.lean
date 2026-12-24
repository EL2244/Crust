import Rime.Mldsa87.Proof.Game.All
import Rime.Mldsa87.Proof.Identity.Game.Carry
open Rime.Mldsa87.Identity Rime.Mldsa87.MaskedForm.Bound
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Tool Rime.Mldsa87.Identity
variable {ρ : Row} {W : World ρ.n}

theorem root_mono {x x' X : ℝ} (h : x ≤ x') (p : 0 ≤ X) : (√x + X) ^ 2 ≤ (√x' + X) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) p) (add_le_add (Real.sqrt_le_sqrt h) le_rfl) 2
section
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w N : ℕ} {v : Gains} {δ : ℝ} {d : G.W.identity.Sig}
theorem keyed_mono {c A x e e'} (h : Pos v) (l : e ≤ e') : keyed T c C' ld w A v N x e ≤ keyed T c C' ld w A v N x e' :=
  root_mono (by linarith) ((h _ _).1 _ (by positivity)).1
theorem headed_mono {n e e'} (h : Pos v) (l : e ≤ e') : headed G v n e ≤ headed G v n e' :=
  add_le_add le_rfl (root_mono (by linarith) ((h _ _).1 _ (by positivity)).1)
theorem hidden_mono {n x x'} (h : Pos v) (l : x ≤ x') : Wide.hidden v n x ≤ Wide.hidden v n x' :=
  root_mono (by linarith) ((h _ _).1 _ (by positivity)).1
theorem rec_pass {A : Attacker T} (hv : v.Bounds Call.isOra A) (hN : Sends Call.isOra A N) :
    v.Bounds Call.isOra ((Whole.toRec T).run A) ∧ Sends Call.isOra ((Whole.toRec T).run A) N := by
  have : Nonempty (Whole.toRec T).σ := ⟨none⟩
  have p := tools.passes _ _ _ _ _ _ _ _ (Whole.toRec T) _ _ _ Whole.Halving.rec_profile
  have o (m) := tools.owns _ _ _ _ _ _ _ _ (Whole.toRec T) _ m A N hN
  refine ⟨?_, p.2.1 A N ((o _).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m n => by
    cases x <;> first | exact (n rfl).elim | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩)⟩
  have := p.1 ‹_› A v 0 ((o _).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m n => ?_, fun _ _ _ => trivial⟩) hv
  · simpa only [Gains.under, id, mul_zero, add_zero] using this
  · cases x <;> first | exact (n rfl).elim | exact ⟨le_rfl, fun _ => le_rfl⟩
variable (H : Identity.Hop) (f : Keygen.Fit T C' ld w) (u : Rarely G.W.identity δ)
include H f u
theorem sum_le {A : Attacker T} (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ identity T δ d w A v N :=
  sum_le_sum fun i _ => H G T C' ld w A v N δ d f b n h u.1 u.2 i
theorem whole_le {A : Attacker T} (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) (c rest) :
    Bound.whole solvers T w c C' ld A v N rest ≤ whole T δ d w c C' ld A v N rest :=
  keyed_mono (T := T) (c := c) (A := A) p (sum_le H f u b n h)
theorem heading_le {A : Attacker T} (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) :
    Whole.heading A v (2 * calls G w N) ≤ heading T δ d w A v N :=
  headed_mono (G := G) p (sum_le H f u (rec_pass b n).1 (rec_pass b n).2 (rec_hedged h))
omit H f u in
theorem mat_pass (C : Whole.Coding T) (full) {A : Wide.Both C} (b : v.Bounds (Wide.hashes C) A) (n : Sends (Wide.hashes C) A N) :
    (Wide.typedGains full v).Bounds Call.isOra ((Wide.toMat T).run ((Wide.toWide C full).run A)) ∧
      Sends Call.isOra ((Wide.toMat T).run ((Wide.toWide C full).run A)) N := by
  obtain ⟨n₁, b₁, -⟩ := (Wide.passing tools G T).1 C full A v (.counted 0) N n
  obtain ⟨n₂, b₂⟩ := (Wide.passing tools G T).2.1 _ (v.under (Wide.weight full) 0) N n₁
  exact ⟨b₂ (b₁ b), n₂⟩
theorem wide_le {C : Whole.Coding T} {full} {A : Wide.Both C} (p : Pos v) (b : v.Bounds (Wide.hashes C) A)
    (n : Sends (Wide.hashes C) A N) (h : Hedged ((Wide.toMat T).run ((Wide.toWide C full).run A))) (c rest more) :
    Wide.terms C full w c C' ld A v N rest more ≤ wide T δ d w C full c C' ld A v N rest more := by
  obtain ⟨b', n'⟩ := mat_pass C full b n
  have p' : Pos (Wide.typedGains full v) := pos_under (pos_under p _ _) _ _
  exact hidden_mono p (add_le_add (add_le_add (keyed_mono (T := T) (c := c) p' (sum_le H f u b' n' h)) le_rfl)
    (heading_le H f u p' b' n' h))
end

theorem typed_pass (A : Player (typed (signer ρ W)) (Output ρ W)) {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    v.Bounds Call.isOra (fromTyped A) ∧ Sends Call.isOra (fromTyped A) (2 * N) := by
  obtain ⟨b', n', -⟩ := (relayed ρ W).1 _ _ A v N
  have r := (relayed ρ W).2 _ _ _ _ _ (Call.Reply (T := signer ρ W)) (fun | .inl z => .ora z | .inr y => y.call)
    (fun | .inl _, r => r | .inr _, r => r) Sum.isLeft Call.isOra (by rintro (z | y); rfl; cases y <;> rfl)
    ((down ρ W (typed (signer ρ W)).Rep).run A) v (2 * N)
  exact ⟨r.1 (b' b), r.2 (n' n)⟩
variable (H : Identity.Hop)
include H
theorem both_le (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld y δ d weak} {v : Gains} {N} (f : Bound.Fit C' ld) (u : Rarely W.identity δ) (p : Pos v)
    {w : Encoding.Wire (setting ρ W)} {whole} (A : Player (both (code w) whole) (Output ρ W)) (b : v.Bounds Sum.isLeft A)
    (n : Sends Sum.isLeft A N) : Model.onBoth C' ld y weak A v N ≤ onBoth δ d C' ld y weak A v N := by
  obtain ⟨b', n'⟩ := pass_both relayed (code w) whole A b n
  have a := wide_le (A := fromBoth A) (d := d) H (fitMasked hρ f) u p b' n' ((faced ρ W).2 (code w) whole A).1 (claim weak)
    (fun B => masked C' y (claim weak = .weak) B (Wide.dealtGains whole (setting ρ W) (Share.work ρ) v (2 * N)) (2 * N + 2) +
      if claim weak = .strong then Strong.msis ((Sess.toMsis _ C').run B) else 0) 0
  unfold Model.onBoth onBoth Joined.terms termsJoined
  unfold fromBoth at a ⊢
  exact add_le_add le_rfl a
theorem raised_of : Raised := fun ρ hρ W C' ld y f _ δ d weak v N u p => by
  refine ⟨fun A b n => ?_, fun w whole A b n => ⟨both_le H hρ f u p A b n, fun hw => ?_⟩⟩
  · obtain ⟨b', n'⟩ := typed_pass A b n
    have a := whole_le (d := d) H (fitMasked hρ f) u p b' n' ((faced ρ W).1 A).1 (claim weak) (masked C' y)
    unfold Model.onTyped onTyped Bound.termsMasked termsMasked
    unfold fromTyped at a ⊢
    exact add_le_add le_rfl a
  · obtain ⟨-, m⟩ := least ρ hρ W w whole A hw
    exact sum_le_sum fun h hh => both_le (W := counting W h) H hρ ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ u p _
      ((m h).2.1 v b) ((m h).2.2 N n)
theorem inner_of : Inner := fun ρ hl W C' ld y f ok δ d c v N u p => by
  refine ⟨fun A b n h => ?_, fun w whole hw A b n h => ?_⟩
  · have a : Bound.termsMasked solvers C' y c ld A v N ≤ termsMasked δ d C' y c ld A v N := by
      unfold Bound.termsMasked termsMasked; exact whole_le H (fitMasked hl f) u p b n h c _
    exact ⟨a, ((Bound.claims.1 ρ hl W C' ld y f ok A v N p b n).1 c).trans a⟩
  · have a : Joined.terms w whole C' ld y c A v N 0 ≤ termsJoined δ d w whole C' ld y c A v N :=
      wide_le H (fitMasked hl f) u p b n h ..
    exact ⟨a, ((Joined.claims.1 ρ hl W C' ld y f ok w whole hw A v N p b n).1 c).trans a⟩
theorem bound_of : Bound := fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => by
  obtain ⟨a, b⟩ := claims.2.1 ρ hρ W C' ld y f oy x k weak v N ok un
  have r (p) := raised_of H ρ hρ W C' ld y f oy δ d weak v N u p
  refine ⟨fun A p n => (a A p n).trans ((r p.1).1 A p.2 n), fun w hw whole A p n => ?_⟩
  have c := b w hw whole A p n; have e := (r p.1).2 w whole A p.2 n
  exact ⟨c.1.trans e.1, c.2.trans (e.2 hw)⟩
omit H in
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => have b := H ρ hρ W C' ld y f oy δ d x k weak v N u ok un
    ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw whole A p => b.2 w hw whole A (h _ _ _ _ _ _ _ p)⟩
theorem counted_of : Counted := each_mono (by
  rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) (bound_of H)
theorem quantum_of : Quantum := each_mono (by
  rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩
  exact ⟨pos_looks meetsLooks q d h, (meetsLooks.2.1 _ _ _ _ _ F q d h c).1⟩) (bound_of H)
theorem printed_of : Printed := fun ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw whole A out n =>
  (printed_le x _ k True weak out A).trans ((counted_of H ρ hρ W C' ld y f oy δ d x k weak _ N u ok un).2 w hw whole (capped k out A)
    ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i)).2
end Rime.Mldsa87.MaskedForm.Model.Identity
