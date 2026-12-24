import Flurry.Proof.EndLast
import Common.Tools.Law
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.Laws
import Common.Dist
import Common.Tools.Mean
import Common.Tools.RingSlots
/-! # The last step: from the game in which the target is planted to SelfTargetMSIS -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
namespace Ending
variable {G : Setting} {α β : Type} {g : Fn G} {rho : Rho} {A : Mat} {τ : ℕ} {t : Vec 6 Fq}

/-- The key of a vouched string whose plant has the number τ is the high part of t. -/
theorem aimed {m K} (h : Held g rho A τ t m K) (hI : m.Inv) (good : K.Good) {r} (b : m.Backs r)
    (at' : (K.plant r.kid).map Prod.fst = some τ) : r.pk = PK.encode ⟨rho, A, high t⟩ := by
  obtain ⟨p, pl, -, key⟩ := backed_key h hI b
  obtain ⟨v, pk, aim⟩ := key good
  rw [pl] at at'
  exact aim (Option.some.inj at') ▸ pk
/-- A set point of a signature on the message belongs to a complete request on it. -/
theorem set_complete {m K K'} (h : Held g rho A τ t m K) (hI : m.Inv) (few : #G.C < G.T) (c : More K K') (good : K'.Good)
    (tw : ¬ Twin g τ t m K) {r pk msg} (b : m.Backs r) (at' : (K'.plant r.kid).map Prod.fst = some τ) (epk : r.pk = pk.encode)
    (told : Told K' pk.encode msg (muAt g K pk msg)) : ∃ owner : Bytes → Request G, Set.InjOn owner {y | K.set y ≠ none} ∧
      ∀ sg, K.set (pointAt g K pk msg sg) ≠ none → owner (pointAt g K pk msg sg) ∈ complete m r msg := by
  obtain ⟨own, inj, ho⟩ := set_points h few
  refine ⟨own, inj, fun sg x => ?_⟩
  obtain ⟨cp, -, e⟩ := ho _ x
  replace e := (List.take_left' (l₁ := muAt g K pk msg) (encodings.2.2.2.2.1 64 _ (by norm_num))).symm.trans e
  exact complete_on (h.mild c.mild) hI few good ((Frame.calm (m := m) c.mild.1).twin ▸ tw) b at'
    (aimed (h.mild c.mild) hI good b at') cp (by rw [← e, epk]; exact told)
/-- A forgery on a good state of the invariant solves the problem. -/
theorem solved {m K} (h : Held g rho A τ t m K) (hI : m.Inv) (few : #G.C < G.T) (tw : ¬ Twin g τ t m K) {f : Forgery G} {K' x'}
    (c : More K K') (told : Told K' f.pk.encode f.msg (muAt g K f.pk f.msg))
    (w : wonAt Forged τ f (OkAt g K f.pk f.msg f.sig ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) x' m K') :
    let x := readAt g K f.pk f.msg f.sig
    Solved g A t (x.1, x.2.1, f.sig.z) := by
  obtain ⟨⟨good, ⟨ok, epk, eA⟩, backs, none⟩, at'⟩ := w
  refine solved_at h few ok (epk.symm.trans (aimed (h.mild c.mild) hI good backs at')) eA ?_
  by_contra x
  obtain ⟨own, -, ho⟩ := set_complete h hI few c good tw backs at' epk told
  have := ho _ x
  rw [none] at this
  exact this
/-- A program that calls H alone, on the oracles of Plain. -/
def onPlain (p : P α) : Prog (Bytes ⊕ Own G) (Plain G) α := p.via fipsCall
theorem serve_onPlain (p : P α) (T) : (onPlain (G := G) p).serve (keeps Own.law) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
theorem aside_onPlain (p : Prog (Bytes ⊕ Own G) (Plain G) α) (f : α → P β) :
    aside Own.law (p >>= fun a => onPlain (f a)) = aside Own.law p >>= f := by
  have e := Law.serve_bind (h := keeps (V := fun _ : Bytes => Out) Own.law) p (fun a => onPlain (f a)) fun _ => none
  unfold aside
  erw [e]
  show Prod.fst <$> (_ >>= _) = _
  simp only [serve_onPlain, _root_.map_bind, Functor.map_map, bind_map_left, id_map']
/-- The problem's test. -/
def check (A : Mat) (t : Vec 6 Fq) (x : World.Target) : P Prop := do
  let c := sampleInBall (← call (take 48 (← call (x.1 ++ w1Encode x.2.1))))
  pure (x.1.length = 64 ∧ size (centred x.2.2) ≤ 724481 ∧
    size (centred ((fun k => (523776 * (x.2.1 k).val : Fq)) - (A.app x.2.2 - scale c t))) ≤ 724481)
theorem fx_check (x) : Common.fixed g (onPlain (check A t x)) = .pure (Solved g A t x) := rfl
/-- The problem, for a reduction on the oracles of Plain that does not read the seed of the matrix. -/
theorem stmsis_eq (B : Mat → Vec 6 Fq → Prog (Bytes ⊕ Own G) (Plain G) World.Target) :
    World.rom.stmsis65 (fun a t => aside Own.law (B a.2 t)) = (chance (do
      let A ← sample (unif Mat); let t ← sample (unif (Vec 6 Fq)); let x ← B A t; onPlain (check A t x))).toReal := by
  let F (A : Mat) : P Prop := sample (unif (Vec 6 Fq)) >>= fun t => aside Own.law (B A t) >>= check A t
  have a : World.rom.stmsis65 (fun a t => aside Own.law (B a.2 t)) = Pr (sample (unif (Rho × Mat)) >>= fun a => F a.2) :=
    World.rom_pr _
  have b : aside Own.law (do
      let A ← sample (unif Mat); let t ← sample (unif (Vec 6 Fq)); let x ← B A t; onPlain (check A t x)) =
      sample (unif Mat) >>= F :=
    congrArg (Prog.draw _) (funext fun A => congrArg (Prog.draw _) (funext fun t => aside_onPlain (B A t) _))
  rw [a, ← Pr_aside, b, Pr, Pr, law_sample, law_sample]
  exact congrArg _ ((mean_unif_prod fun a : Rho × Mat => law (F a.2) (fun _ => none) True).trans
    (mean_const (unif Rho) (mean (unif Mat) fun A => law (F A) (fun _ => none) True)))
/-- From a bound on each run at fixed oracles to the problem. -/
theorem to_problem (hπ : 64 ≤ G.π1) (τ : ℕ) (W) (𝒜 : Attacker G)
    (B : Mat → Vec 6 Fq → Prog (Bytes ⊕ Own G) (Plain G) World.Target)
    (h : ∀ g A t μ, Thin G A μ → (mean (unif Rho) fun rho => worth (atFixed g (code A (target A t τ)) rho A)
      (ends g (code A (target A t τ)) A W rho) (𝒜 rho A) (.empty, .empty)) ≤
        (mean (Common.fixed g (B A t)) fun x => ind (Solved g A t x)) + G.U ^ 2 * μ) :
    (mean (unif (Vec 6 Fq)) fun t => alone (target · t τ) W 𝒜).toReal ≤
      (World.rom.stmsis65 fun a t => aside Own.law (B a.2 t)) + G.U ^ 2 / 2 ^ 1000 := by
  obtain ⟨μ, hμ, hm⟩ := thin hπ
  have e : (mean (unif (Vec 6 Fq)) fun t => alone (target · t τ) W 𝒜) = chance (do
      let t ← sample (unif (Vec 6 Fq)); game (fun A => code A (target A t τ)) (pure .empty) W 𝒜) :=
    (PMF.bind_apply ..).symm
  rw [e, stmsis_eq]
  generalize hp : (do
    let A ← sample (unif Mat); let t ← sample (unif (Vec 6 Fq)); let x ← B A t; onPlain (check A t x) :
      Prog (Bytes ⊕ Own G) (Plain G) Prop) = p'
  refine (ENNReal.toReal_mono (by have := chance_ne_top p'; finiteness)
    (chance_le (p' := p') 1 (G.U ^ 2 * 2⁻¹ ^ 1000) fun g => ?_)).trans (le_of_eq ?_)
  · subst hp
    simp only [one_mul, fx_bind, fx_sample, mean_bind, mean_game, mean_pure', fx_check, mean_pure]
    rw [mean_comm]
    refine (mean_mono _ fun A _ => mean_mono _ fun t _ => h g A t _ (hμ A)).trans ?_
    simp only [mean_add, mean_const, mean_mul]
    exact add_le_add le_rfl (mul_le_mul_right hm _)
  · rw [one_mul, ENNReal.toReal_add (chance_ne_top _) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv]
theorem mean_play {Z σ φ : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Code G σ V) (A : Mat) (s : σ) (𝒜 : Player G φ)
    (last : Last G φ σ V α) (F : α → ℝ≥0∞) : mean (Common.fixed g (play c A s 𝒜 last)) F = mean (unif Rho) fun rho =>
      worth (atFixed g c rho A) (fun f s => mean (Common.fixed g (last rho f s.2)) fun r => F (r.1 s.1 r.2)) (𝒜 rho A)
        (.empty, s) := by
  simp only [play, fx_bind, fx_sample, mean_bind, worth, fixed_serve, fx_pure, mean_pure]
  rfl
/-- The output of toSis. -/
def answer (f : Forgery G) (_ : Prop) (x : Read) (_ : Mem G) (_ : Kept G) : World.Target := (x.1, x.2.1, f.sig.z)
theorem one_run (few : #G.C < G.T) {I : Mem G → Prop} (hI : Lasting I) {μ} (hμ : Thin G A μ) (p : Prog (Call G) Call.Reply (Forgery G)) :
    worth (atFixed g (code A (target A t τ)) rho A) (ends g (code A (target A t τ)) A (wonAt Forged τ) rho) p (.empty, .empty) ≤
      worth (atFixed g (code A (target A t τ)) rho A) (fun f s => mean (Common.fixed g
        (reading (code A (target A t τ)) A answer rho f s.2)) fun r => ind (Solved g A t (r.1 s.1 r.2))) p (.empty, .empty) +
      G.U ^ 2 * μ := by
  refine worth_twin hI hμ (fun _ _ => mean_le _ fun _ _ => ind_le_one _) (fun f s hs tw => ?_) p
  obtain ⟨K1, c1, told, e1⟩ := fx_reading (g := g) (rho := rho) (A := A) (make := target A t τ) (wonAt Forged τ) f s.2
  obtain ⟨K2, c2, -, e2⟩ := fx_reading (g := g) (rho := rho) (A := A) (make := target A t τ) answer f s.2
  simp only [ends, e1, e2, mean_pure]
  exact ind_mono fun w => solved hs.2 (hI.inv _ hs.1) few tw c1 told w
end Ending
open Ending

theorem ends_holds (keeping : Keeping) : Ends := by
  intro G 𝒜 τ few hP hπ
  obtain ⟨I, hI⟩ := keeping G few hP
  refine to_problem hπ τ _ 𝒜 (fun A t => play (code A (target A t τ)) A .empty 𝒜 (reading (code A (target A t τ)) A answer))
    fun g A t μ hμ => ?_
  rw [Ending.mean_play]
  exact (mean_mono _ fun rho _ => one_run few hI hμ (𝒜 rho A)).trans_eq (by rw [mean_add, mean_const])
end Flurry
