import Rime.Estimates.Repair.Proof.Game.Byte
import Rime.Estimates.Repair.Proof.Identity.Hop
import Rime.Estimates.Repair.Proof.Identity.Layers
import Rime.Estimates.Repair.Proof.Identity.Row
import Rime.Estimates.Repair.Proof.Runs.Top
open Rime.Estimates.Bound Rime.Estimates.Keygen.Join Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Still.Identity Rime.Estimates.Repair.Whole Rime.Estimates.Repair.Wide
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Moves
open Rime.Identity (hedged)
open Rime.Model.Identity (Rarely)
open Rime.Estimates.Keygen.Join (sq_le pos_under)
variable [M : Caps]
theorem hops : Hops := fun G T C' ld w A v N δ d fit b n h u i => by
  obtain ⟨n', b'⟩ := rec_pass n
  obtain ⟨b₁, n₁⟩ := Keygen.passed tools Moves.counts b n
  obtain ⟨b₂, n₂⟩ := Whole.Halving.passed tools (b' v b) n' le_rfl
  have x := hop false G T C' ld w _ _ _ δ d fit b₁ n₁ (moves_hedged 7 h) u.1 u.2 i
  have y := hop true G T C' ld w _ _ _ δ d fit b₂ n₂ (moves_hedged 0 (rec_hedged h)) u.1 u.2 i
  rw [toEufAt_false] at x
  rw [show toEufAt true T = Whole.toEufOpen T from congrArg
    (fun h => ({ Still.Keygen.Shell.toEuf T with host := h } : Still.Keygen.ToEuf T)) (funext₂ fun x s => by cases x <;> rfl)] at y
  rw [Shell.toEuf, tools.composes]
  exact ⟨x, y⟩
section
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w N : ℕ} {v : Gains} {δ : ℝ} {d : G.W.identity.Sig}
theorem keyed_mono {S c A x e e'} (p : Pos v) (l : e ≤ e') : keyed T S c C' ld w A v N x e ≤ keyed T S c C' ld w A v N x e' :=
  Keygen.Join.sq_le (by simp only [below]; linarith) (hops_pos p _)
theorem headed_mono {n e e'} (p : Pos v) (l : e ≤ e') : headed G v n e ≤ headed G v n e' :=
  add_le_add le_rfl (Keygen.Join.sq_le (by linarith) ((p _ _).1 _ (by positivity)).1)
omit M in
theorem hidden_mono {n x x'} (p : Pos v) (l : x ≤ x') : Wide.hidden v n x ≤ Wide.hidden v n x' :=
  Keygen.Join.sq_le (by linarith) ((p _ _).1 _ (by positivity)).1
variable (f : Keygen.Fit T C' ld w) (u : Rarely G.W.identity δ) (p : Pos v) {A : Attacker T} (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N)
  (h : Hedged A)
include f u p b n h
theorem terms_le {S : Solvers} (e : S.low.toEuf T = Still.Keygen.Shell.toEuf T) (c x) :
    S.terms T c C' ld w A v N x ≤ keyed T S c C' ld w A v N x (identity T δ d w A v N) := by
  refine le_of_eq_of_le (b := keyed T S c C' ld w A v N x
    (∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((S.low.toEuf T).run ((toStill T).run A))))) rfl (keyed_mono p (sum_le_sum fun i _ => ?_))
  have := (hops G T C' ld w A v N δ d f b n h u i).1
  rwa [Shell.toEuf, tools.composes, ← e] at this
theorem heading_le : Whole.heading A v (2 * calls G w N) ≤ heading T δ d w A v N :=
  headed_mono (G := G) p (sum_le_sum fun i _ => (hops G T C' ld w A v N δ d f b n h u i).2)
theorem whole_le {r : Bound.Route} (e : r.S.low.toEuf T = Still.Keygen.Shell.toEuf T) (c rest) :
    Bound.whole r T w c C' ld A v N rest ≤ whole T δ d w r c C' ld A v N rest := terms_le f u p b n h e c _
omit b n h in
theorem hidden_le {r : Wide.Route} (e : r.S.low.toEuf T = Still.Keygen.Shell.toEuf T) {A : Wide.Attacker T}
    (b : (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat T).run A)) (n : Sends Call.isOra ((Wide.toMat T).run A) N)
    (h : Hedged ((Wide.toMat T).run A)) (c rest m) :
    Wide.hidden v m (Wide.whole r T w C' ld rest c A v N + Whole.heading ((Wide.toMat T).run A) (v.under (· + 1) 0) (2 * calls G w N)) ≤
    Wide.hidden v m (wide T δ d w r c C' ld A v N rest + heading T δ d w ((Wide.toMat T).run A) (v.under (· + 1) 0) N) :=
  have p' := Keygen.Join.pos_under p (· + 1) 0
  hidden_mono p (add_le_add (terms_le f u p' b n h e c _) (heading_le f u p' b n h))
end
def Keeps (p : Bound.Route) : Prop := ∀ G (T : Signer G), p.S.low.toEuf T = Still.Keygen.Shell.toEuf T
section
variable {ρ : Row} (hρ : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Bound.Fit C' ld) {δ} (u : Rarely W.identity δ)
  (d : W.identity.Sig) {v : Gains} (p : Pos v) {N : ℕ}
include hρ f u p
attribute [local irreducible] Bound.whole whole Wide.hidden Wide.whole wide Whole.heading heading Plain.zero Layer.run
theorem typed_le {r : Bound.Route} (k : Keeps r) {A} (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) (x c) :
    termsFlags r C' x c ld A v N + Plain.zero W v N ≤ onTyped δ d C' ld x c r A v N := by
  have a := whole_le (d := d) (fitFlags hρ f) u p b n h (k _ _) c (restFlags C' x)
  unfold onTyped termsFlags
  exact add_le_add a le_rfl
omit hρ f u p in
theorem both_pass {G : Setting} {T : Signer G} {C : Whole.Coding T} {A : Wide.Both C} (b : v.Bounds (Wide.Ask.isOra Whole.Ask.isOra) A)
    (n : Sends (Wide.Ask.isOra Whole.Ask.isOra) A N) :
    (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat T).run ((Wide.toWide C).run A)) ∧
      Sends Call.isOra ((Wide.toMat T).run ((Wide.toWide C).run A)) N := by
  obtain ⟨b₁, n₁⟩ := ((Wide.passing tools Wide.holds).2 _ _).1 C _ v _ b n
  obtain ⟨b₂, n₂⟩ := (Wide.passing tools Wide.holds).1 _ _ _ _ Call.isOra Wide.Plain (.ora <| .a ·) (fun _ A => A) _ v _ (fun _ => rfl) b₁ n₁
  exact ⟨b₂, n₂⟩
theorem both_le {r : Wide.Route} (k : Keeps r.toRoute) {wire} {A : Wide.Both (codeFlags wire)}
    (b : v.Bounds (Wide.Ask.isOra Whole.Ask.isOra) A) (n : Sends (Wide.Ask.isOra Whole.Ask.isOra) A N)
    (h : Hedged ((Wide.toMat _).run ((Wide.toWide _).run A))) (x c) :
    let w := Rest.Share.work ρ; let m := calls (Masked.setting ρ W) w N; let B := (Wide.toWide (codeFlags wire)).run A
    Wide.hidden v (30 * m) (Wide.whole r _ w C' ld (restFlags C' x) c B v N +
      Whole.heading ((Wide.toMat _).run B) (v.under (· + 1) 0) (2 * m)) + Plain.zero W v N ≤ onBoth δ d C' ld x c r A v N := by
  obtain ⟨b', n'⟩ := both_pass b n
  have a := hidden_le (d := d) (fitFlags hρ f) u p (k _ _) b' n' h c (restFlags C' x)
    (30 * calls (Masked.setting ρ W) (Rest.Share.work ρ) N)
  unfold onBoth
  exact add_le_add a le_rfl
end
theorem bound_of {r : Wide.Route} (k : Keeps r.toRoute) (t : Plain.Bound r.toRoute) (t' : Plain.Bytes.Bound r) : Bound r :=
    fun ρ hρ W C' ld x f ok δ d v N u => by
  refine ⟨fun A a n h => ?_, fun wire A hw a n h c => (t' ρ hρ W C' ld x f ok wire A v N hw a n c).trans
    (both_le hρ f u d a.1 k a.2 n (faced h) x c)⟩
  have y := t ρ hρ W C' ld x f ok A v N a.1 a.2 n
  have z := typed_le hρ f u d a.1 k a.2 n h x
  exact ⟨fun c => (y.1 c).trans (z c), y.2.trans (by linarith only [z .released])⟩
theorem each_mono {r : Wide.Route} {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each r P) : Each r P' :=
  fun ρ hρ W C' ld x f ok δ d v N u => have b := H ρ hρ W C' ld x f ok δ d v N u
    ⟨fun A a => b.1 A (h _ _ _ _ _ _ _ a), fun wire A hw a => b.2 wire A hw (h _ _ _ _ _ _ _ a)⟩

open Rime.Estimates.Bound (Low Few low_quantum row_caps work_small few over_le square_le)
open Rime.Estimates.Num (sqrt_le)
open Rime.Bound (root_at)
theorem price_small {G : Setting} (y : Bound.Few G) (hi : G.W.qRun ≤ 2 ^ 24) {w q d h N : ℕ} (hw : w ≤ 2 ^ 16) (c : Within q d h N) {x δ : ℝ}
    (hδ : 1 / 2 ^ 73 ≤ δ) (hx : x ≤ δ / 2 ^ 29 / 2) : price G w (Gains.quantum q d h) N (δ / 2 ^ 126) x ≤ δ / 2 ^ 29 := by
  obtain ⟨κ, hκ, rfl⟩ := Bound.exists_scale hδ
  have κ0 : 0 ≤ κ := by linarith
  have hN := c.2.2.2.2
  have hn := y.n
  have m : Still.Keygen.calls G w (2 * (N + 2)) ≤ 2 ^ 120 := by
    have := Nat.mul_le_mul (Bound.work_le y hw) (show 2 * (N + 2) + 2 ≤ 2 ^ 94 + 6 by omega); unfold Still.Keygen.calls; omega
  have L : Bound.Low ((Gains.quantum q d h).under id ((8 * G.n + 16) * (N + 2))) (2 ^ 120) (2 ^ 129) :=
    (low_quantum (B := 2 ^ 127) c (by norm_num)).under (fun _ h => h)
      (by have := Nat.mul_le_mul (show 8 * G.n + 16 ≤ 96 by omega) (show N + 2 ≤ 2 ^ 94 by omega); omega)
  have o : 1 ≤ 8 := by norm_num
  have c₁ := L.collide 1 o _ m (1 / 2 ^ 512) (by norm_num)
  have w₁ := over_le hi (s := 2 ^ 512) (by norm_num) (show _ ≤ (1 / 2 ^ 244 : ℝ) ^ 2 by norm_num)
  have e₁ := (L.hideE 1 o _ m _ w₁.1).2.trans (mul_le_mul_of_nonneg_left w₁.2 (by norm_num))
  have y₁ := L.hideX 1 o (Still.Keygen.calls G w (2 * (N + 2))) _ w₁.1
  have y₂ := y₁.2.trans (mul_le_mul_of_nonneg_left (sqrt_le (by norm_num) w₁.2) (by norm_num))
  have a₂ := square_le hi (s := 2 ^ 257) (c := 1 / 2 ^ 209) (by norm_num) (by norm_num)
  have a₃ := square_le hi (s := 2 * 2 ^ 512) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have g : ((2 * (N + 2) + 4 : ℕ) : ℝ) * (κ * (1 / 2 ^ 73) / 2 ^ 126) ≤ 2 ^ 95 * (κ * (1 / 2 ^ 73) / 2 ^ 126) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * (N + 2) + 4 ≤ 2 ^ 95 by omega)) (by positivity)
  exact (add_le_add a₂ (root_at hκ (A := 9 / 10 / 2 ^ 51) (X := 1 / 2 ^ 166) (by norm_num) ((add_le_add (add_le_add (add_le_add hx g) c₁)
    (add_le_add e₁ a₃)).trans (by linarith only [hκ])) y₁.1 (y₂.trans (by norm_num)))).trans (by linarith only [hκ])
theorem sized_of {r : Bound.Route} (k : Keeps r) (S : Runs.Sized r) : Sized r := fun δ g hδ hg ρ hρ W C' ld A q d h N s f cap mv a he u c H => by
  obtain ⟨n10, t8, parts, -⟩ := row_caps ρ hρ
  have l := few hρ f
  have K : HardKey r _ c C' ld A.shadow (δ / 2 ^ 29) δ := by
    refine ⟨fun i => ?_, H.2.1, H.2.2.1⟩
    have := (hops _ _ C' ld _ _ _ N _ s (fitFlags hρ f) ((tools.meets _ _ _ _ _).2 A q d h a.2.1) a.2.2 he u i).1
    rw [Solvers.toEuf, k]
    exact this.trans (price_small ⟨n10, show #W.C ≤ 7 by omega, parts⟩ cap.2.1 (work_small hρ) a.1 hδ (H.1 i))
  exact S δ g hδ hg ρ hρ W C' ld A q d h N f cap mv a c (H.2.2.2.imp (⟨K, ·⟩) fun ⟨e, E⟩ => ⟨e, K, E⟩)
theorem through {r : Wide.Route} (k : Keeps r.toRoute) (t : Plain.Bound r.toRoute) (t' : Plain.Bytes.Bound r) (S : Runs.Sized r.toRoute) :
    Through r :=
  ⟨bound_of k t t', each_mono (by
      rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) (bound_of k t t'),
    each_mono (by
      rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩)
      (bound_of k t t'), sized_of k S⟩
theorem claims : Claims :=
  ⟨hops, fun _ _ _ _ => faced, through (fun _ _ => rfl) Plain.claims.2.2.1.1 Plain.Bytes.claims.2.2.1.1 Runs.claims.1.1,
    through (fun _ _ => rfl) Plain.claims.2.2.2.1.1 Plain.Bytes.claims.2.2.2.1.1 Runs.claims.1.2, forgers⟩
end Rime.Estimates.Repair.Identity
