import Rime.Proof.Game.All
import Rime.Proof.Identity.Game.Carry
open Rime.Bound Rime.Identity
noncomputable section
namespace Rime.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool Rime.Identity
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
theorem rec_pass {A : Rime.Attacker T} (hv : v.Bounds Call.isOra A) (hN : Sends Call.isOra A N) :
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
theorem sum_le {A : Rime.Attacker T} (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ identity T δ d w A v N :=
  sum_le_sum fun i _ => H G T C' ld w A v N δ d f b n h u.1 u.2 i
theorem whole_le {A : Rime.Attacker T} (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) (c rest) :
    Bound.whole solvers T w c C' ld A v N rest ≤ whole T δ d w c C' ld A v N rest :=
  keyed_mono (T := T) (c := c) (A := A) p (sum_le H f u b n h)
theorem wide_le {A : Wide.Attacker T} (p : Pos v) (b : (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat T).run A))
    (n : Sends Call.isOra ((Wide.toMat T).run A) N) (h : Hedged ((Wide.toMat T).run A)) (c rest) :
    Wide.whole T w C' ld rest c A v N ≤ wide T δ d w C' ld rest c A v N :=
  keyed_mono (T := T) (c := c) (A := (Wide.toMat T).run A) (pos_under p _ _) (sum_le H f u b n h)
theorem heading_le {A : Rime.Attacker T} (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) :
    Whole.heading A v (2 * calls G w N) ≤ heading T δ d w A v N :=
  headed_mono (G := G) p (sum_le H f u (rec_pass b n).1 (rec_pass b n).2 (rec_hedged h))
theorem hidden_le {A : Wide.Attacker T} (p : Pos v) (b : (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat T).run A))
    (n : Sends Call.isOra ((Wide.toMat T).run A) N) (h : Hedged ((Wide.toMat T).run A)) (c rest m) :
    Wide.hidden v m (Wide.whole T w C' ld rest c A v N + Whole.heading ((Wide.toMat T).run A) (v.under (· + 1) 0) (2 * calls G w N)) ≤
    Wide.hidden v m (wide T δ d w C' ld rest c A v N + heading T δ d w ((Wide.toMat T).run A) (v.under (· + 1) 0) N) :=
  hidden_mono p (add_le_add (wide_le H f u p b n h c rest) (heading_le H f u (pos_under p (· + 1) 0) b n h))
end

theorem typed_pass (A : Player (typed (signer ρ W)) (Output ρ W)) {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    v.Bounds Call.isOra (fromTyped A) ∧ Sends Call.isOra (fromTyped A) (2 * N) := by
  obtain ⟨b', n', -⟩ := (relayed ρ W).1 _ _ A v N
  have r := (relayed ρ W).2 _ _ _ _ _ (Call.Reply (T := signer ρ W)) (fun | .inl z => .ora z | .inr y => y.call)
    (fun | .inl _, r => r | .inr _, r => r) Sum.isLeft Call.isOra (by rintro (z | y); rfl; cases y <;> rfl)
    ((down ρ W (typed (signer ρ W)).Rep).run A) v (2 * N)
  exact ⟨r.1 (b' b), r.2 (n' n)⟩
theorem bytes_pass {C : Whole.Coding (signer ρ W)} {whole} (A : Player (bytes C whole) (Output ρ W)) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    (v.under (Whole.weight whole) 0).Bounds Call.isOra (fromBytes A) ∧ Sends Call.isOra (fromBytes A) (2 * N) :=
  Whole.typed_pass C tools whole (pass_bytes relayed C whole A b n).1 (pass_bytes relayed C whole A b n).2
theorem both_pass {C : Whole.Coding (signer ρ W)} (A : Player (both C) (Output ρ W)) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat _).run (fromBoth A)) ∧ Sends Call.isOra ((Wide.toMat _).run (fromBoth A)) (2 * N) := by
  obtain ⟨b₀, n₀⟩ := pass_both relayed C A b n
  obtain ⟨b₁, n₁⟩ := ((Wide.passing tools).2 _ _).1 C _ v _ b₀ n₀
  obtain ⟨b₂, n₂⟩ := (Wide.passing tools).1 _ _ _ _ Call.isOra Wide.Plain (.ora <| .a ·) (fun _ A => A) _ v _ (fun _ => rfl) b₁ n₁
  unfold fromBoth
  exact ⟨b₂, n₂⟩
variable (H : Identity.Hop)
include H
theorem both_le (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld y δ d weak} {v : Gains} {N} (f : Bound.Fit C' ld) (u : Rarely W.identity δ) (p : Pos v)
    {w : Encoding.Wire (setting ρ W)} (A : Player (both (code w)) (Output ρ W)) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    Model.onBoth C' ld y weak A v N ≤ onBoth δ d C' ld y weak A v N := by
  obtain ⟨b', n'⟩ := both_pass A b n
  have h := (((faced ρ W).2 (code w)).2 A).1
  have a := hidden_le (A := fromBoth A) (d := d) H (fitMasked hρ f) u p b' n' h (claim weak) (masked C' y)
    (30 * calls (setting ρ W) (Share.work ρ) (2 * N))
  unfold Model.onBoth onBoth
  unfold fromBoth at a ⊢
  dsimp only
  exact add_le_add le_rfl a
theorem raised_of : Raised := fun ρ hρ W C' ld y f _ δ d weak v N u p => by
  refine ⟨fun A b n => ?_, fun w => ⟨fun whole A b n => ?_, fun A b n => ⟨both_le H hρ f u p A b n, fun hw => ?_⟩⟩⟩
  · obtain ⟨b', n'⟩ := typed_pass A b n
    have a := whole_le (d := d) H (fitMasked hρ f) u p b' n' ((faced ρ W).1 A).1 (claim weak) (masked C' y)
    unfold Model.onTyped onTyped Bound.termsMasked termsMasked
    unfold fromTyped at a ⊢
    exact add_le_add le_rfl a
  · obtain ⟨b', n'⟩ := bytes_pass A b n
    have h := (((faced ρ W).2 _).1 whole A).1
    have p' := pos_under p (Whole.weight whole) 0
    have a := add_le_add (whole_le (d := d) H (fitMasked hρ f) u p' b' n' h (claim weak) (masked C' y))
      (heading_le (d := d) H (fitMasked hρ f) u p' b' n' h)
    unfold Model.onBytes onBytes Bound.termsMasked termsMasked
    unfold fromBytes at a ⊢
    exact add_le_add le_rfl a
  · obtain ⟨-, m⟩ := least ρ hρ W w A hw
    exact sum_le_sum fun h hh => both_le (W := counting W h) H hρ ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ u p _
      ((m h).2.1 v b) ((m h).2.2 N n)
theorem inner_of : Inner := by
  refine ⟨fun ℓ hl W C' ld y f ok δ d c A v N u p b n h => ?_, fun ρ hl W C' ld y f ok δ d c A v N u p b n h => ?_⟩
  · have a : Bound.termsOpen solvers C' y c ld A v N ≤ termsOpen δ d C' y c ld A v N := by
      unfold Bound.termsOpen termsOpen; exact whole_le H (fitOpen hl f) u p b n h c _
    exact ⟨a, ((Bound.claims.1.1 ℓ hl W C' ld y f ok A v N p b n).1 c).trans a⟩
  · have a : Bound.termsMasked solvers C' y c ld A v N ≤ termsMasked δ d C' y c ld A v N := by
      unfold Bound.termsMasked termsMasked; exact whole_le H (fitMasked hl f) u p b n h c _
    exact ⟨a, ((Bound.claims.1.2 ρ hl W C' ld y f ok A v N p b n).1 c).trans a⟩
theorem bound_of : Bound := fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => by
  obtain ⟨a, b⟩ := claims.2.1 ρ hρ W C' ld y f oy x k weak v N ok un
  have r (p) := raised_of H ρ hρ W C' ld y f oy δ d weak v N u p
  refine ⟨fun A p n => (a A p n).trans ((r p.1).1 A p.2 n), fun w hw => ⟨fun whole A p n =>
    ((b w hw).1 whole A p n).trans (((r p.1).2 w).1 whole A p.2 n), fun A p n => ?_⟩⟩
  have c := (b w hw).2 A p n; have e := ((r p.1).2 w).2 A p.2 n
  exact ⟨c.1.trans e.1, c.2.trans (e.2 hw)⟩
omit H in
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => have b := H ρ hρ W C' ld y f oy δ d x k weak v N u ok un
    ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
      fun A p => (b.2 w hw).2 A (h _ _ _ _ _ _ _ p)⟩⟩
theorem counted_of : Counted := each_mono (by
  rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) (bound_of H)
theorem quantum_of : Quantum := each_mono (by
  rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) (bound_of H)
theorem printed_of : Printed := fun ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw A out n =>
  (printed_le x _ k True weak out A).trans (((counted_of H ρ hρ W C' ld y f oy δ d x k weak _ N u ok un).2 w hw).2 (capped k out A)
    ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i)).2
end Rime.Model.Identity
