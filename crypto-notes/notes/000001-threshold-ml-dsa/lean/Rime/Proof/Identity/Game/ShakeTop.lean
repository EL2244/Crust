import Rime.Proof.Identity.Game.Carry
import Rime.Proof.Identity.Game.ShakePlan
import Rime.Proof.Shake.All
import Rime.Proof.Shake.Least
open Common.Hop Rime.Encoding Rime.Identity Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool
open Rime.Identity (Hedged toFresh price)
def Freshens : Prop := ∀ G (T : Signer G) C' ld w (A : Rime.Attacker T) (v : Gains) N i x, Keygen.Fit T C' ld w →
  v.Bounds Call.isOra A → Sends Call.isOra A N → Hedged A → euf G.W.identity ((toSigner G.W.identity i).run ((toFresh T).run A)) ≤ x →
  euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ price G w v N 0 x
theorem freshens_of (a : Identity.Ties) (b : Makes) (c : Identity.Names) (d : Identity.Hides)
    (e : Onces) : Freshens := by
  intro G T C' ld w A v N i x fit hv hN hA f
  have b := b G T C' ld w i A v N fit hv hN
  have c := c G T C' ld w i A v N fit hv hN
  have d := d G T C' ld w i A v N fit hv hN
  have e := e G T C' ld w i A v N fit hv hN
  rw [(a G T i A hA).2] at f
  rw [(a G T i A hA).1]
  refine b.trans ((add_comm _ _).trans_le (add_le_add le_rfl (c.trans ?_)))
  rw [← Real.sq_sqrt (Hop.chance_nonneg (Identity.game early i) A)]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans d (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)) 2
  rw [mul_zero]; exact add_le_add (e.trans (add_le_add (f.trans (add_zero x).ge) le_rfl)) le_rfl
theorem rec_pass {G : Setting} {T : Signer G} {A : Rime.Attacker T} {v : Gains} {N} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) : v.Bounds Call.isOra ((Whole.toRec T).run A) ∧ Sends Call.isOra ((Whole.toRec T).run A) N := by
  have : Nonempty (Whole.toRec T).σ := ⟨none⟩
  have p := tools.passes _ _ _ _ _ _ _ _ (Whole.toRec T) _ _ _ Whole.Halving.rec_profile
  have o (m) := tools.owns _ _ _ _ _ _ _ _ (Whole.toRec T) _ m A N hN
  refine ⟨?_, p.2.1 A N ((o _).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m n => by
    cases x <;> first | exact (n rfl).elim | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩)⟩
  have := p.1 ‹_› A v 0 ((o _).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m n => ?_, fun _ _ _ => trivial⟩) hv
  · simpa only [Gains.under, id, mul_zero, add_zero] using this
  · cases x <;> first | exact (n rfl).elim | exact ⟨le_rfl, fun _ => le_rfl⟩
theorem typed_pass {ρ : Row} {W : World ρ.n} {w : Wire (setting ρ W)} (A : Model.Player (full (code w)) (Model.Output ρ W))
    {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    (((spotted v).under (· + 1) 0).under (Whole.weight true) 0).Bounds Call.isOra (typedOf A) ∧ Sends Call.isOra (typedOf A) (2 * N) := by
  obtain ⟨b₀, n₀⟩ := Fully.spots_pass (code w) b n
  obtain ⟨b₁, n₁⟩ := (Wide.passing tools).1 _ _ _ _ Sum.isLeft Plain (fun rho => .inl (.a rho)) (fun _ A => A) _ _ N (fun _ => rfl) b₀ n₀
  obtain ⟨b', n'⟩ := pass_bytes Model.relayed (code w) true (narrowed (code w) A) b₁ n₁
  exact Whole.typed_pass (code w) tools true b' n'
theorem typed_hedged {ρ : Row} {W : World ρ.n} {w : Wire (setting ρ W)} (A : Model.Player (full (code w)) (Model.Output ρ W)) :
    Hedged (typedOf A) ∧ Hedged ((Whole.toRec _).run (typedOf A)) := ((Identity.faced ρ W).2 (code w)).1 true (narrowed (code w) A)
theorem both_le (H : Freshens) {G : Setting} {T : Signer G} {C' ld w} (f : Keygen.Fit T C' ld w) {B : Rime.Attacker T} {v : Gains} {N}
    (b : v.Bounds Call.isOra B ∧ Sends Call.isOra B N) (g : Hedged B ∧ Hedged ((Whole.toRec T).run B)) (i : HonestParty G) {x x' : ℝ}
    (h : euf G.W.identity ((toSigner _ i).run ((toFresh T).run B)) ≤ x)
    (h' : euf G.W.identity ((toSigner _ i).run ((toFresh T).run ((Whole.toRec T).run B))) ≤ x') :
    euf G.W.identity ((toSigner _ i).run ((Shell.toEuf T).run B)) ≤ price G w v N 0 x ∧
    euf G.W.identity ((toSigner _ i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤ price G w v N 0 x' :=
  ⟨H G T C' ld w _ v N i x f b.1 b.2 g.1 h, H G T C' ld w _ v N i x' f (rec_pass b.1 b.2).1 (rec_pass b.1 b.2).2 g.2 h'⟩
theorem forgers_of (H : Freshens) (a : Plan.Grounds) (b : Plan.Swings) (c : Plan.Tokens) (e : Plan.Forges) (f : Plan.Formats) :
    Forgers := fun ρ hρ W₀ VK σ lab w S k hw ok C' ld d A v N i fit hv hN => by
  have h (use) : (lowProbe (code w) use i).chance ((lift (code w) S).run A) ≤ forges S d use i A := by
    rw [composes]
    exact (b ρ hρ W₀ VK σ lab w S k hw ok use i _).trans ((c ρ hρ W₀ VK σ lab w S k hw ok use i A).trans
      ((e ρ hρ W₀ VK σ lab w S k hw ok use i A).trans (f _ _ _ S d _)))
  have u := a ρ hρ W₀ VK σ lab w S k hw ok ((lift (code w) S).run A) i
  have p := Shake.claims.2.2.1 ρ hρ W₀ VK σ lab w S k hw ok A v N hN
  exact both_le H (fitMasked hρ fit) (typed_pass _ (p.1 hv) p.2) (typed_hedged _) i (u.1.trans (h false)) (u.2.trans (h true))
theorem seat_of (g : Forgers) : Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice)
    (x : Tests) (k : Model.Counts) weak (v : Gains) N A d, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → Pos v →
    v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → (game x (code w) S k False weak).chance A ≤ side S d c C' ld y weak A v N :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d fit oy ox u pos hv hN => by
    obtain ⟨p1, p2⟩ := Shake.claims.2.2.1 ρ hρ W₀ VK σ lab w S c hw ok A v N hN
    have q := under_pos pos id (own ρ c N)
    refine (Shake.claims.2.1 ρ hρ W₀ VK σ lab w S c hw ok x k False weak A v N hv hN).trans ((add_comm _ _).trans_le (add_le_add le_rfl
      ((Shake.claims.2.2.2.1 ρ hρ _ C' ld y fit oy x k weak _ N ox u w hw _ q (p1 hv) p2).trans ?_)))
    have q₁ := under_pos q (max · 1) 0
    have q₃ := under_pos (under_pos q₁ (· + 1) 0) (Whole.weight true) 0
    refine root_mono (add_le_add (add_le_add le_rfl (add_le_add ((terms_eq ..).trans_le (keyed_mono q₃ ?_))
      (headed_mono (G := setting ρ (marked W₀ lab σ)) q₃ ?_))) le_rfl) ((q₁ _ _).1 _ (by positivity)).1
    · exact sum_le_sum fun i _ => (g ρ hρ W₀ VK σ lab w S c hw ok C' ld d A v N i fit hv hN).1
    · exact sum_le_sum fun i _ => (g ρ hρ W₀ VK σ lab w S c hw ok C' ld d A v N i fit hv hN).2
theorem bound_of (g : Forgers) : Bound := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u b n => by
  refine ⟨seat_of g ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u b.1 b.2 n, ?_⟩
  obtain ⟨l, m⟩ := Least.union ρ (marked W₀ lab σ) σ w S A
  refine (l x k weak).trans (sum_le_sum fun h hh => ?_)
  exact seat_of g ρ hρ (counting W₀ h) VK σ lab (wire h w) (Least.carried h S) c ((m h).1 hw) ⟨(m h).2.1 c ok.toOk, ok.shows⟩ C' ld y x k weak v N _ d
    ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ oy xo u b.1 ((m h).2.2.1 v b.2) ((m h).2.2.2 N n)
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u p =>
    H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A d f oy xo u (h _ _ _ _ _ _ _ p)
theorem claims_of (g : Forgers) : Claims :=
  have b := bound_of g
  have c : Counted := each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) b
  ⟨g, b, c, each_mono (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) b,
    fun ρ hρ W₀ VK σ lab w S k hw ok C' ld y x n weak N A out d f oy xo u s => (Least.printed_le' x _ S n True weak out A).trans
      (c ρ hρ W₀ VK σ lab w S k hw ok C' ld y x n weak _ N (Least.capped n out A) d f oy xo u
        ⟨n.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (s i)).2⟩
end Rime.Shake.Identity
