import Rime.Proof.Identity.Game.ShakeTop
import Rime.Reasons.Proof.Shake.Identity.Plan
import Rime.Reasons.Proof.Shake.Least
import Rime.Reasons.Proof.Shake.ShownAll
open Rime.Encoding Rime.Model Rime.Model.Identity Rime.Reasons
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool
open Rime.Identity (Hedged toFresh price)
namespace Shown
theorem typed_pass {ρ : Rime.Row} {W : World ρ.n} {w : Wire (setting ρ W)} (A : Rime.Reasons.Player (full (code w)) ShownValues (Model.Output ρ W))
    {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) : (((spotted v).under (· + 1) 0).under (Whole.weight true) 0).Bounds
      Call.isOra (Shown.typedOf A) ∧ Sends Call.isOra (Shown.typedOf A) (2 * N) := by
  obtain ⟨b₁, n₁⟩ := Tops.narrowed_pass (code w) b n
  have r := Shown.relayed ρ W _ _ (Reasons.narrowed A) ((spotted v).under (· + 1) 0) N
  obtain ⟨b', n'⟩ := Tops.pass_bytes (code w) true _ (r.1 b₁) (r.2.1 n₁)
  exact Whole.typed_pass (code w) tools true b' n'
theorem typed_hedged {ρ : Rime.Row} {W : World ρ.n} {w : Wire (setting ρ W)} (A : Rime.Reasons.Player (full (code w)) ShownValues (Model.Output ρ W)) :
    Hedged (Shown.typedOf A) ∧ Hedged ((Whole.toRec _).run (Shown.typedOf A)) :=
  have h := sorted_hedged (code w) true (bytes_hedged (code w) true (Tops.down_fresh (Reasons.narrowed A)))
  ⟨h, rec_hedged h⟩
theorem forgers_of (H : Freshens) (a : Plan.Shown.Grounds) (b : Plan.Shown.Swings) (c : Plan.Shown.Tokens) (e : Plan.Shown.Forges) (f : Plan.Formats) :
    Forgers := fun ρ hρ W₀ VK σ lab w S k hw ok C' ld d A v N i fit hv hN => by
  have h (use) : (lowProbe (code w) use i).chance ((Shown.lift (code w) S).run A) ≤ forges S d use i A := by
    rw [Hop.composes]
    exact (b ρ hρ W₀ VK σ lab w S k hw ok use i _).trans ((c ρ hρ W₀ VK σ lab w S k hw ok use i A).trans
      ((e ρ hρ W₀ VK σ lab w S k hw ok use i A).trans (f _ _ _ S d _)))
  have u := a ρ hρ W₀ VK σ lab w S k hw ok ((Shown.lift (code w) S).run A) i
  have p := Shake.Shown.claims.2.1 ρ hρ W₀ VK σ lab w S k hw ok A v N hN
  exact both_le H (fitMasked hρ fit) (typed_pass _ (p.1 hv) p.2) (typed_hedged _) i (u.1.trans (h false)) (u.2.trans (h true))
theorem party_of (g : Forgers) : Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice)
    (x : Tests) (k : Model.Counts) weak (v : Gains) N A d, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → Pos v →
    v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → (Shown.game x (code w) S k False weak).chance A ≤ side S d c C' ld y weak A v N :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d fit oy ox u pos hv hN => by
    obtain ⟨p1, p2⟩ := Shake.Shown.claims.2.1 ρ hρ W₀ VK σ lab w S c hw ok A v N hN
    have q := under_pos pos id (own ρ c N)
    refine (Shake.Shown.claims.1 ρ hρ W₀ VK σ lab w S c hw ok x k False weak A v N hv hN).trans ((add_comm _ _).trans_le (add_le_add le_rfl
      ((Shake.Shown.claims.2.2.1 ρ hρ _ C' ld y fit oy x k weak _ N ox u w hw _ q (p1 hv) p2).trans ?_)))
    have q₁ := under_pos q (max · 1) 0
    have q₃ := under_pos (under_pos q₁ (· + 1) 0) (Whole.weight true) 0
    refine root_mono (add_le_add (add_le_add le_rfl (add_le_add ((terms_eq ..).trans_le (keyed_mono q₃ ?_))
      (headed_mono (G := setting ρ (marked W₀ lab σ)) q₃ ?_))) le_rfl) ((q₁ _ _).1 _ (by positivity)).1
    · exact sum_le_sum fun i _ => (g ρ hρ W₀ VK σ lab w S c hw ok C' ld d A v N i fit hv hN).1
    · exact sum_le_sum fun i _ => (g ρ hρ W₀ VK σ lab w S c hw ok C' ld d A v N i fit hv hN).2
theorem bound_of (g : Forgers) : Bound := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u b n => by
  refine ⟨party_of g ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u b.1 b.2 n, ?_⟩
  obtain ⟨l, m⟩ := Shake.Least.Shown.union ρ (marked W₀ lab σ) σ w S A
  refine (l x k weak).trans (sum_le_sum fun h hh => ?_)
  exact party_of g ρ hρ (counting W₀ h) VK σ lab (wire h w) (Least.carried h S) c ((m h).1 hw) ⟨(m h).2.1 c ok.toOk, ok.shows⟩ C' ld y x k weak v N _ d
    ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ oy xo u b.1 ((m h).2.2.1 v b.2) ((m h).2.2.2 N n)
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u p =>
    H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u (h _ _ _ _ _ _ _ p)
theorem claims_of (g : Forgers) : Claims :=
  have b := bound_of g
  ⟨g, b, each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) b,
    each_mono (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) b⟩
end Shown
end Rime.Shake.Identity
