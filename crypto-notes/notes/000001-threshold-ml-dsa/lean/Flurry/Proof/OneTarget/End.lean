import Flurry.Proof.OneTarget.EndTwins
import Flurry.Proof.OneTarget.Plan
import Flurry.Proof.StrongEnd
import Common.Ladder.Proof.PlantGap
/-! # One target for all keys, the last step: planted keys, and the solution of SelfTargetMSIS -/
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function Ending Strong
open scoped ENNReal
variable {G : Setting} {w n₀ : ℕ} {g : Fn G} {rho : Rho} {A : Mat} {t t' : Vec 6 Fq} {m : Mem G} {K : Kept G}

/-- A valid signature under the high part of t + A s, at a point that is not set, solves the problem once c s is taken out of z. -/
theorem solved_shift (h : Held g rho A n₀ t' m K) (few : #G.C < G.T) {pk msg sg} {s : Vec 5 ℤ} (ok : OkAt g K pk msg sg)
    (hs : size s ≤ 4089) (epk : pk.encode = PK.encode ⟨rho, A, high (t + A.app (modq s))⟩) (eA : pk.rho = rho → pk.A = A)
    (free : K.set (pointAt g K pk msg sg) = none) : let x := readAt g K pk msg sg
    Solved g A t (x.1, x.2.1, sg.z - scale x.2.2 (modq s)) := by
  obtain ⟨e1, e2⟩ := encodings.2.2.2.1 _ _ epk
  obtain rfl : pk = ⟨rho, A, high (t + A.app (modq s))⟩ := by
    have := eA e1; cases pk; dsimp only at e1 e2 this; rw [e1, e2, this]
  have k1 := ok.2
  rw [hashAt, free, Option.getD_none] at k1
  have k2 : hashAt g K sg.ct = g (.inl sg.ct) := by
    obtain ⟨own, -, ho⟩ := set_points h few
    have : K.set sg.ct = none := by
      by_contra x
      have := (ho _ x).2.1
      rw [k1, encodings.2.2.2.2.1 48 _ (by norm_num)] at this
      omega
    rw [hashAt, this]; rfl
  dsimp only [Solved, readAt]
  refine ⟨encodings.2.2.2.2.1 64 _ (by norm_num), (Ladder.size_sub _ _).trans
    ((Nat.add_le_add (Nat.le_of_lt_succ ok.1) (Ladder.size_scale_modq _ _)).trans (by omega)), ?_⟩
  show size (centred (_ - (_ - scale (sampleInBall (g (.inl (take 48 (g (.inl (pointAt g K _ msg sg))))))) t))) ≤ _
  rw [← k1, ← k2, Ladder.app_sub, Common.app_scale, sub_sub, add_comm, ← Ladder.scale_add]
  exact solves A _ sg.z sg.h (hashAt g K sg.ct)
/-- The output of toSis, for the shifts s. -/
def chosen (s : Fin G.U → Vec 5 ℤ) (f : Many G w) (_ : Prop) (x : Fin f.m → Read) (_ : Mem G) (K : Kept G) : World.Target :=
  let u : Vec 5 ℤ := (K.plant f.r.kid).elim 0 fun p => if h : p.1 < G.U then s ⟨p.1, h⟩ else 0
  ((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z - scale (x i).2.2 (modq u))).find?
    fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0)
/-- The vector at which the key with the number n is aimed. -/
def aim (k : Fin G.U → Vec 6 Fq) (n : ℕ) : Vec 6 Fq := if h : n < G.U then k ⟨n, h⟩ else 0
theorem aims_planted (k : Fin G.U → Vec 6 Fq) (n : ℕ) : Aims G n (aim k n) (planted A k) :=
  fun l _ _ => by simp only [planted, aim, dif_pos l]
/-- On a good state of the invariant for each number, the wrapper's event makes the output a solution. -/
theorem chosen_solves {s : Fin G.U → Vec 5 ℤ} {k : Fin G.U → Vec 6 Fq} (hs : ∀ j, size (s j) ≤ 4089)
    (hk : ∀ j, high (k j) = high (t + A.app (modq (s j)))) (all : ∀ n, Held g rho A n (aim k n) m K) (hI : m.Inv)
    (few : #G.C < G.T) (tw : ¬ Twins g m K) {f : Many G w} {K' K''} (c : More K K') (c' : More K K'')
    (told : Told K' f.pk.encode f.msg (muAt g K f.pk f.msg)) {ok ok' x}
    (won : won Past (wrapped (hashAt g K) rho A f) ok x m K') :
    Solved g A t (chosen s f ok' (pointsBy (hashAt g K) f) m K'') := by
  obtain ⟨good, backs, many⟩ := won
  have a : Apart (hashAt g K) rho A f := by
    by_contra n
    simp [wrapped, if_neg n] at many
  simp only [wrapped, if_pos a, List.length_replicate] at backs many
  obtain ⟨pass, epk, eA⟩ := a
  obtain ⟨p, pl, lt, -⟩ := backed_key (all 0) hI backs
  have h := all p.1
  have at' : (K'.plant f.r.kid).map Prod.fst = some p.1 := by rw [c.mild.1.plant, pl]; rfl
  have pk := epk.symm.trans (aimed (h.mild c.mild) hI good backs at')
  have inj := (eA (encodings.2.2.2.1 _ _ pk).1).2
  obtain ⟨i, free⟩ : ∃ i, K.set (pointAt g K f.pk f.msg (f.sig i)) = none := by
    by_contra each
    push Not at each
    obtain ⟨own, io, ho⟩ := set_complete h hI few c good (fun q => tw (.of h pl rfl q)) backs at' epk told
    have le := Set.encard_le_encard_of_injOn (f := fun i => own (pointAt g K f.pk f.msg (f.sig i))) (s := Set.univ)
      (t := complete m f.r f.msg) (fun i _ => ho _ (each i)) fun i _ j _ e =>
        inj (encodings.2.1 (List.append_cancel_left (io (each i) (each j) e)))
    simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at le
    exact absurd many (not_lt.2 le)
  rw [aim, dif_pos lt, hk] at pk
  unfold chosen
  rw [c'.mild.2, c'.mild.1.plant, pl]
  dsimp only [Option.elim]
  rw [dif_pos lt]
  generalize e : List.find? _ _ = o
  cases o with
  | none => exact absurd (decide_eq_true free) (List.find?_eq_none.1 e _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  | some y =>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some e)
    have free := List.find?_some e
    exact solved_shift h few (pass j) (hs _) pk (fun e => (eA e).1) (of_decide_eq_true free)
/-- Two last values that the invariant for each number orders give ordered runs on planted keys. -/
theorem worth_planted {φ : Type} {I : Mem G → Prop} (hI : Lasting I) (k : Fin G.U → Vec 6 Fq)
    {fin fin' : φ → Mem G × Kept G → ℝ≥0∞} (last : ∀ f s, (∀ n, Inv g rho A n (aim k n) I s) → fin f s ≤ fin' f s)
    (p : Prog (Call G) Call.Reply φ) : worth (atFixed g (code A (planted A k)) rho A) fin p (.empty, .empty) ≤
      worth (atFixed g (code A (planted A k)) rho A) fin' p (.empty, .empty) := by
  have : ∀ s, (∀ n, Inv g rho A n (aim k n) I s) → worth (atFixed g (code A (planted A k)) rho A) fin p s ≤
      worth (atFixed g (code A (planted A k)) rho A) fin' p s := by
    induction p with
    | ret f => intro s hs; simpa using last f s hs
    | draw p k ih => intro s hs; rw [worth_draw, worth_draw]; exact mean_mono p fun b _ => ih b s hs
    | ask x k ih =>
      intro s hs; rw [worth_ask, worth_ask]
      exact mean_mono _ fun r hr => ih r.1 r.2 fun n => inv_step hI (aims_planted _ n) x (hs n) r hr
  exact this _ fun _ => inv_start hI
/-- The reduction on the oracles of Plain. -/
def solver (𝒜 : Player G (Many G w)) (A : Mat) (t : Vec 6 Fq) : Prog (Bytes ⊕ Own G) (Plain G) World.Target := do
  let s ← sample (each G.U fun _ => Ladder.wideShift); let k ← sample (each G.U fun j => Ladder.plantedKey A t (s j))
  play (code A (planted A k)) A .empty 𝒜 (readingAll (code A (planted A k)) A (chosen s))
/-- The bound for one matrix, at fixed oracles. -/
theorem one_matrix (few : #G.C < G.T) {I : Mem G → Prop} (hI : Lasting I) (𝒜 : Player G (Many G w)) :
    (mean (unif Rho) fun rho => worth (atFixed g (code A (mixed A G.U)) rho A)
      (Flurry.ends g (code A (mixed A G.U)) A (won Past) rho) (wrap 𝒜 rho A) (.empty, .empty)) ≤
    (mean (unif (Vec 6 Fq)) fun t => mean (Common.fixed g (solver 𝒜 A t)) fun x => ind (Solved g A t x)) +
      (G.U * .ofReal (Ladder.plantGap A) + G.U ^ 3 * rare) := by
  let fin (rho : Rho) (f : Many G w) (s : Mem G × Kept G) : ℝ≥0∞ :=
    Flurry.ends g (code A (mixed A G.U)) A (won Past) rho (wrapped (hashAt g s.2) rho A f) s
  have one (rho f s) : fin rho f s ≤ 1 := mean_le _ fun _ _ => ind_le_one _
  let φ (k : Fin G.U → Vec 6 Fq) : ℝ≥0∞ := mean (unif Rho) fun rho => worth (atFixed g (code A (planted A k)) rho A)
    (fun f s => if Twins g s.1 s.2 then 0 else fin rho f s) (𝒜 rho A) (.empty, .empty)
  calc _ ≤ mean (each G.U fun _ => unif (Vec 6 Fq)) φ + G.U ^ 3 * rare := by
        rw [mean_comm, ← mean_const (unif Rho) (G.U ^ 3 * rare), ← mean_add]
        refine mean_mono _ fun rho _ => ?_
        rw [ahead, worth_wrap _ (fun s => hashAt g s.2) (atFixed_f (F := hashAt g) (fun y K => fx_readF y K) rho A)]
        exact worth_twins hI (one rho) _
    _ ≤ _ := by
        rw [← add_assoc]
        refine add_le_add ((Ladder.uniform_le_planted A φ fun k => mean_le _ fun rho _ => worth_le _ _ (fun f s => by
          split_ifs; exacts [zero_le, one ..]) _ _).trans (add_le_add (mean_mono _ fun t _ => ?_) le_rfl)) le_rfl
        rw [Ladder.each_bind (fun _ => Ladder.wideShift) fun _ => Ladder.plantedKey A t, mean_bind]
        simp only [solver, fx_bind, fx_sample, mean_bind, Ending.mean_play]
        refine mean_mono _ fun s hs => mean_mono _ fun k hk => mean_mono _ fun rho _ => worth_planted hI k (fun f x hx => ?_) _
        split_ifs with tw
        · exact zero_le
        obtain ⟨K1, c1, told, e1⟩ := fx_reading (g := g) (rho := rho) (A := A) (make := mixed A G.U) (won Past)
          (wrapped (hashAt g x.2) rho A f) x.2
        obtain ⟨K2, c2, e2⟩ := gives_readingAll (gives_fips (g := g) (c := code A (planted A k)) (I := More x.2)
          (F := hashAt g x.2) (fun y K c => c.hash g ▸ fx_readF y K) fun y d K c => c.trans (.note K y d)) A (chosen s) rho f
          x.2 (.refl _)
        simp only [fin]
        rw [Flurry.ends, e1, e2, mean_pure, mean_pure]
        exact ind_mono fun won => chosen_solves (ok' := True) (x := ([], 0, 0)) (fun j => Ladder.size_wideShift (Ladder.each_support hs j))
          (fun j => Ladder.high_refill (Ladder.each_support hk j)) (fun n => (hx n).2) (hI.inv _ (hx 0).1) few tw c1 c2 told won
/-- The last step. -/
theorem ends (keeping : Keeping) : Ends := by
  intro G w 𝒜 few hP
  obtain ⟨I, hI⟩ := keeping G few hP
  have gap : mean (unif Mat) (fun A => ENNReal.ofReal (Ladder.plantGap A)) ≤ 1 / 2 ^ 190 := by
    rw [Ladder.mean_unif_ofReal Ladder.plantGap_nonneg]
    refine (ENNReal.ofReal_le_ofReal Ladder.plantedSize.1).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
  rw [show World.rom.stmsis65 (toSis 𝒜) = _ from stmsis_eq (solver 𝒜), alone]
  generalize hp : (do
    let A ← sample (unif Mat); let t ← sample (unif (Vec 6 Fq)); let x ← solver 𝒜 A t; onPlain (check A t x) :
      Prog (Bytes ⊕ Own G) (Plain G) Prop) = p'
  refine (ENNReal.toReal_mono (by have := chance_ne_top p'; finiteness)
    (chance_le (p' := p') 1 (G.U * (1 / 2 ^ 190) + G.U ^ 3 * rare) fun g => ?_)).trans (le_of_eq ?_)
  · subst hp
    simp only [one_mul, fx_bind, fx_sample, mean_bind, mean_game, mean_pure', fx_check, mean_pure]
    refine (mean_mono _ fun A _ => one_matrix few hI 𝒜).trans ?_
    simp only [mean_add, mean_const, mean_mul]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_right gap _) le_rfl)
  · rw [one_mul, ENNReal.toReal_add (chance_ne_top _) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      add_assoc]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, mul_one_div]
end Flurry.OneTarget
