import Refine.Glaze.Statement.Crate
import Refine.Glaze.Proof.Steered.Typing
import Refine.Glaze.Proof.Recoded.Top
/-! # The crate's programs on tapes -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

theorem recoding_dry (φ k) (y : Y.Point ⊕ Move Y) (w : Watch Y) : Common.Law.Calls poolCall (recoding φ k y w) (1 * (poolCall y).toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact listen_dry φ k (.inl z) w
  swap; · exact listen_dry φ k (.inr (.coins c x)) w
  rw [recoding]
  refine Dry.bind ?_ fun x' => Dry.bind (listen_dry φ k (.inr (.send i S x')) w) fun _ => trivial
  cases w.pool i S
  · trivial
  rw [Option.elim_some]
  unfold passedIn
  (repeat' split) <;> first | exact trivial | skip
  refine (Dry.members fun j => ?_).map _
  unfold rewritten
  cases partsOf (Y := Y) _ _
  · trivial
  · exact Dry.look.bind fun _ => (Dry.via _).bind fun _ => trivial
@[reducible] def recodingDry (Y : Setup) : DryEar Y := { run := recoding, oracle := fun _ _ _ _ => rfl, dry := recoding_dry }

/-- A request that makes and reads no proof runs alike, for any functions. -/
theorem told_plain (F : Funs Y) (V) (g : Y.Tables) (dealt i S) {x : Request} (h1 : ¬ (x matches .prove _)) (h2 : ¬ (x matches .answer _)) (s : Hosted Y) :
    hostTold (F.recode V) g dealt (.inr (.send i S x)) s = hostTold F g dealt (.inr (.send i S x)) s := by
  have one (seed B σ s) : runsTold (F.recode V) g dealt i S x seed B σ s = runsTold F g dealt i S x seed B σ s := by
    unfold runsTold
    simp only [Funs.recode, step_recode σ h1 h2]
  have del (B) : delivered g dealt ((F.recode V).X g B) = delivered g dealt (F.X g B) := rfl
  rw [hostTold, hostTold]
  cases x <;> simp only [one, del]
/-- A request other than Score does not steer. -/
theorem told_steer (F : Funs Y) (s₁ s₂) (g : Y.Tables) (dealt i S) {x : Request} (n : ¬ (x matches .score _)) (s : Hosted Y) :
    hostTold (F.steeredBy s₁) g dealt (.inr (.send i S x)) s = hostTold (F.steeredBy s₂) g dealt (.inr (.send i S x)) s := by
  have r (seed B σ s') : runsTold (F.steeredBy s₁) g dealt i S x seed B σ s' = runsTold (F.steeredBy s₂) g dealt i S x seed B σ s' := by
    have e (f) : σ.step (programsFor ((F.steeredBy s₁).X g B) (dealt i) i S f) (Y.numbers (F.X g B) (dealt i).1) (keyFor (F.X g B) (dealt i) i S)
        (x.call (str seed)) = σ.step (programsFor ((F.steeredBy s₂).X g B) (dealt i) i S f) (Y.numbers (F.X g B) (dealt i).1)
        (keyFor (F.X g B) (dealt i) i S) (x.call (str seed)) := by
      rw [show programsFor ((F.steeredBy s₁).X g B) (dealt i) i S f = _ from programs_steer (F.X g B) (s₁ g B) (dealt i) i S f,
        show programsFor ((F.steeredBy s₂).X g B) (dealt i) i S f = _ from programs_steer (F.X g B) (s₂ g B) (dealt i) i S f]
      generalize programsFor (F.X g B) (dealt i) i S f = O
      exact step_steer O _ _ _ _ σ _ (by cases x <;> first | exact (n rfl).elim | exact Bool.false_ne_true)
    unfold runsTold
    exact congrArg (PMF.map _) (congrArg₂ (ite _) (congrArg overTail (funext e)) (congrArg PMF.pure (e _)))
  unfold hostTold
  cases x <;> first | exact (n rfl).elim | (simp only [r]; try rfl)
attribute [local irreducible] steerOn in
theorem agree_crate (K : Calls Y) (V) {g : Y.Tables} (hg : Y.Drawn g) (hr : Y.rules = .spec Y.ρ.T Y.ρ.dev₂) {pub dealt} (keys : Keys dealt) :
    AgreeBut (K.toFuns.steered.recode V) (K.patched.toFuns.recode V) g pub dealt := by
  intro s w y ⟨_, _, sim⟩ ws
  obtain ⟨b, seen, same⟩ := probe_yields K hg hr keys sim ws y
  refine ⟨b, seen, fun nb => ?_⟩
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · rfl
  swap; · rfl
  by_cases hx : ∃ m, x = .score m
  · obtain ⟨m, rfl⟩ := hx
    rw [told_plain _ _ _ _ _ _ (x := .score m) Bool.false_ne_true Bool.false_ne_true, told_plain _ _ _ _ _ _ (x := .score m) Bool.false_ne_true Bool.false_ne_true, same nb]
  · have e (s') : (K.toFuns.steeredBy s').recode V = (K.toFuns.recode V).steeredBy s' := rfl
    rw [show K.toFuns.steered = K.toFuns.steeredBy fun g B => steerOn Y (K.X g B).shake from rfl,
      show K.patched.toFuns = K.toFuns.steeredBy (patched K.toFuns) from rfl, e, e]
    exact told_steer _ _ _ g dealt i S (by cases x <;> first | exact Bool.false_ne_true | exact (hx ⟨_, rfl⟩).elim) s

theorem onTapes_of (h : Handles fun _ => True) (s : Sees fun x => ¬ (x matches .start _)) (c : Carried) (r : Recoded) (v : Vetted) (re : Rereads)
    (l : Lifted) (a : ∀ Y : Setup, Y.ρ ∈ rows → Apart₆ Y) (cells : ∀ (Y : Setup) (z : Y.Point), spots z ≠ [] → ¬ Point.Weighs z → Nonempty (Cell z)) :
    OnTapes := by
  intro Y K A R q w M row hs hC hr hA
  refine ⟨?_, (c Y K _ R row hs hC).2.2 _ _ ((r Y K (filled A) R row hs).2 _ M ((l Y K A R row hs hC).1 q w M hA).2)⟩
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  letI := recodingDry Y
  let V : Hash → Input → Bytes → Option Bool := (Argument.accepts · Argument.level192)
  obtain ⟨T, eT⟩ := typing_at (cellsOf (cells Y))
  have good : ∀ᵐ t ∂both₆ Y, ∃ (hg : Y.Drawn (T.Φ t)) (reads : ∀ (K : Calls Y) B, ReadsAll ((K.X (reread t.1 t.2) B).over t.1) (T.Φ t) K.φ B),
      Vets (T.Φ t) (V (curry t.1)) ∧ ∀ (K K' : Funs Y) (A : Reader Y), K'.X (T.Φ t) = (K.over t.1).X t.2 →
        winsBytes K A t = winsTold K' (T.Φ t) fun x => (A x).via (answered fun y => string Y.L (t.1 y) 0) := by
    filter_upwards [T.good, Measure.quasiMeasurePreserving_fst.ae (re Y)] with t ⟨hg, arg, reads, told⟩ e
    refine ⟨hg, reads, v Y _ _ (fun _ _ => 0) row fun z f => ?_, told⟩
    rw [arg z (by rintro l r rfl; exact f)]
    exact (e t.2).1 z f
  have at' (t : (Spot → Flow) × Y.Tables) (reads) : ((K.at t (T.Φ t) reads).patched.X (T.Φ t) 0).H = curry t.1 := by rw [patched_at]; rfl
  have two (t : (Spot → Flow) × Y.Tables) (reads) : ((K.at t (T.Φ t) reads).patched.toFuns.recode V).X (T.Φ t) =
      ((K.patched.toFuns.recode V).over t.1).X t.2 := funext fun B => by
    show ((K.at t (T.Φ t) reads).patched.X (T.Φ t) B).recode K.φ V = _
    rw [patched_at]; rfl
  obtain ⟨mF, le⟩ := flag_mean T row K.φ (recoding_counts row K.φ) A fun x => ⟨(hA x).1, (hA x).2.2⟩
  have s1 := chance_add (F₁ := K.toFuns.crate) (F₂ := K.patched.toFuns.recode V) (A := A) mF le (good.mono fun t ⟨hg, reads, vets, told⟩ => by
    rw [told _ ((K.at t _ (reads K)).toFuns.steered.recode V) A (funext fun B => by
      simp only [Funs.steered, Funs.recode, Funs.crate, Funs.over, Calls.at_eq]; rfl), told _ _ A (two t (reads K))]
    exact told_flag h (K.at t _ (reads K)).patched _ row hs hg fun pub dealt keys => ⟨agree_crate _ V hg hr keys,
      recoded_move (heeded_all h s hg keys) hg (by rw [at']; exact vets)⟩)
  have s2 := mean_le (cellsOf (cells Y)) (a Y row) (pooling_inj row) (K.patched.toFuns.recode V) A (fun x => (hA x).1)
    (good.mono fun t ⟨hg, reads, vets, told⟩ => by
      rw [fixed_opened, told _ _ A (two t (reads K)), (r Y (K.at t _ (reads K)).patched _ R row hs).1 _ V hg (by rw [at']; exact vets),
        ← congrFun eT t]
      exact (c Y (K.at t _ (reads K)).patched _ R row hs hC).1 _ hg)
  refine s1.trans (add_le_add s2 (div_le_div_of_nonneg_right ?_ (by positivity)))
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  push_cast; nlinarith

end Refine.Glaze.Play
