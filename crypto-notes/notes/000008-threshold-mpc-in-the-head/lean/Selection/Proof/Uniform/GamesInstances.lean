import Selection.Proof.Uniform.GamesBasic
import Selection.Proof.Ratio.Fresh
/-! From keys of `Gen` to uniform instances. -/
namespace Selection.Mqom.Uniform
open Faest
open Faest.Prog hiding pure bind
variable {P : Params} {α : Type}

theorem delta_le : delta P ≤ 1 / 2 ^ 104 := by cases P <;> decide +kernel

theorem prob_le_one (p : Prog Sig.empty Bool) : p.prob ≤ 1 := expect_le _ fun b => by cases b <;> decide

theorem prob_nonneg (p : Prog Sig.empty Bool) : 0 ≤ p.prob := expect_nonneg _ fun b => by cases b <;> decide

/-- A game that reads the streams under the keys for a seed, against the same game with the streams of a uniform
system. -/
theorem streams_step (hU : UniformStreams) (hS : StreamsUniform) (H : Hashes P)
    (rest : Vector K 2 → BitVec 256 → Streams 128 P.m P.ne → Prog (O P) Bool) :
    (1 - delta P) * (icm (fun E => avg fun w => avg fun seed =>
        (withFns ((cipherIn H).fns E) (rest w seed (E.streams (keys H seed) P.ne))).prob) - keysAgree H) ≤
      avg fun w => system.expect fun s => avg fun seed =>
        if clashes (streamCalls (keys H seed) (s.streams P)) [] then 0
        else ((cipherIn H).lazily (rest w seed (s.streams P)) (streamCalls (keys H seed) (s.streams P))).prob := by
  have hδ : 0 ≤ 1 - delta P := by
    have := delta_le (P := P)
    have : (1 : Rat) / 2 ^ 104 ≤ 1 := by decide +kernel
    grind
  have sub {β : Type} [Enum β] (f g : β → Rat) : avg f - avg g = avg fun b => f b - g b := by
    have := avg_add (fun b => f b - g b) g
    have e : (fun b => f b - g b + g b) = f := funext fun b => by grind
    rw [e] at this; grind
  simp only [icm, expect_avg_comm]
  rw [keysAgree_eq, ← avg_const (α := Vector K 2) (avg fun seed => ind _), sub, ← avg_mul_left]
  refine avg_mono fun w => ?_
  rw [sub, ← avg_mul_left]
  refine avg_mono fun seed => ?_
  by_cases hn : (keys H seed).toList.Nodup
  · have h := hU _ _ _ (cipherIn H) P.m P.ne (by cases P <;> decide) (keys H seed) (rest w seed) hn
    rw [Prog.prob, bind_eq, expect_bind, ← hS P, expect_bind] at h
    rw [ind_false (fun h => h hn), Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero]
    refine Rat.le_trans h (expect_mono _ fun s => ?_)
    rw [expect_pure]
    split <;> exact Rat.le_refl
  · rw [ind_true hn]
    refine Rat.le_trans ?_ (expect_nonneg _ fun s => by split; exact Rat.le_refl; exact prob_nonneg _)
    have h := expect_le (idealCipher 128 128) fun E =>
      prob_le_one (withFns ((cipherIn H).fns E) (rest w seed (E.streams (keys H seed) P.ne)))
    generalize Prog.expect _ _ = x at h ⊢
    have := Rat.mul_nonneg hδ (show 0 ≤ 1 - x by grind)
    grind

theorem expect_point (hP : PointUniform) (g : Point P → Rat) : point.expect g = avg fun w => g (unpack w) := by
  rw [← (hP P).1, expect_bind, expect_eq_ex, ex_vec ex_block]; rfl

/-! ## Guessing -/

def pgowRest (A : PK P → Prog (GuessSig P) Unit) (w : Vector K 2) (seed : BitVec 256) (s : Streams 128 P.m P.ne) :
    Prog (O P) Bool :=
  ((A ⟨seed, values (read P s) w⟩).simulate (pgowOracles w[0]) false).bind fun r => .pure r.2

theorem advPgow_eq (H : Hashes P) (A) : advPgow H A = icm fun E => avg fun w => avg fun seed =>
    (withFns ((cipherIn H).fns E) (pgowRest A w seed (E.streams (keys H seed) P.ne))).prob := by
  refine congrArg icm (funext fun E => ?_)
  show ex ((cipherIn H).fns E) (pgowGame A) _ = _
  rw [pgowGame, ex_bind, ex_gen]
  simp only [ev_publicKey]; rfl

def pgowAnswer : Handler (GuessSig P) (UniformSig P) Table
  | .fn q, t => lazyFn (fun t x => ask (S := UniformSig P) (.hash t x)) q t
  | .guess g, t => (ask (S := UniformSig P) (.guess g)).bind fun b => .pure (b, t)

theorem pgow_swap (H : Hashes P) (x : Point P) (p : Prog (GuessSig P) α) (won t) :
    (((p.simulate (pgowOracles x.head) won).simulate (lazyWith H) t).bind fun r => .pure r.1.2) =
      ((p.simulate pgowAnswer t).simulate (uniformOracles H x) won).bind fun r => .pure r.2 := by
  induction p generalizing won t with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i won t)
  | query q k ih =>
    cases q with
    | fn q =>
      have := simulate_lazyFn H (hash := fun t x => ask (S := UniformSig P) (.hash t x))
        (h := uniformOracles H x) (s := won) (fun _ _ => rfl) q t
      simp only [simulate_query, simulate_bind, pgowAnswer, pgowOracles, this, bind_assoc', pure_bind', pure_eq,
        simulate_pure, ih]
    | guess g => exact ih _ _ _

theorem pgowUniform_eq (A : PK P → Prog (GuessSig P) Unit) (s y) : pgowUniform A s y =
    (setUp (fun t x => ask (S := UniformSig P) (.hash t x)) s y).bind fun r =>
      r.elim (.pure ()) fun r => ((A r.1).simulate pgowAnswer r.2).bind fun _ => .pure () := by
  simp only [pgowUniform, bind_eq, pure_eq]
  congr 1; funext r
  rcases r with _ | ⟨pk, t⟩
  · rfl
  · simp only [Option.elim]
    congr 2; funext q t; cases q <;> rfl

theorem pgow_instances (hU : UniformStreams) (hS : StreamsUniform) (hV : PackedValues) (hP : PointUniform)
    (H : Hashes P) (A) : (1 - delta P) * (advPgow H A - keysAgree H) ≤ advPgowUniform H (pgowUniform A) := by
  rw [advPgow_eq]
  refine Rat.le_trans (streams_step hU hS H _) (Ratio.le_of_eq' ?_)
  have hs (x s y) := simulate_setUp H (hash := fun t x => ask (S := UniformSig P) (.hash t x))
    (h := uniformOracles H x) (u := false) (fun _ _ => rfl) s y
  simp only [advPgowUniform, Prog.prob, bind_eq, pure_eq, expect_bind, expect_point hP, pgowUniform_eq, simulate_bind,
    hs, expect_bits, expect_pure]
  refine avg_congr fun w => congrArg _ (funext fun s => avg_congr fun seed => ?_)
  simp only [setUpAt]
  split
  · rfl
  · have := congrArg (Prog.expect · fun b => if b then 1 else 0) (pgow_swap H (unpack w)
      (A ⟨seed, packAll P (s.eval (unpack w))⟩) false (streamCalls (keys H seed) (s.streams P)))
    simpa only [lazily_eq, pgowRest, hV P, (hP P).2, Option.elim, simulate_bind, expect_bind, simulate_pure,
      expect_pure] using this

/-! ## Solving -/

def mqRest (A : PK P → Prog (O P) (Vector K 2)) (w : Vector K 2) (seed : BitVec 256) (s : Streams 128 P.m P.ne) :
    Prog (O P) Bool :=
  (A ⟨seed, values (read P s) w⟩).bind fun w' => .pure (values (read P s) w' == values (read P s) w)

theorem advMq_eq (H : Hashes P) (A) : advMq H A = icm fun E => avg fun w => avg fun seed =>
    (withFns ((cipherIn H).fns E) (mqRest A w seed (E.streams (keys H seed) P.ne))).prob := by
  refine congrArg icm (funext fun E => ?_)
  show ex ((cipherIn H).fns E) (mqGame A) _ = _
  rw [mqGame, ex_bind, ex_gen]
  simp only [ex_bind, ex_det (det_publicKey ..), ev_publicKey, ex_pure]
  simp only [mqRest, Prog.prob, Ratio.withFns_bind, expect_bind]; rfl

theorem mqUniform_eq (A : PK P → Prog (O P) (Vector K 2)) (s y) : mqUniform A s y =
    (setUp (fun t x => ask (S := HashSig P) (t, x)) s y).bind fun r => r.elim (.pure none) fun r =>
      ((A r.1).simulate (lazyFn fun t x => ask (S := HashSig P) (t, x)) r.2).bind fun a => .pure (some (unpack a.1)) := by
  simp only [mqUniform, bind_eq, pure_eq]
  congr 1; funext r
  rcases r with _ | ⟨pk, t⟩ <;> rfl

theorem expect_withFns {S : Sig} (f : (q : S.Q) → S.R q) (p : Prog S α) (g) :
    (withFns f p).expect g = (p.simulate (fun q (u : Unit) => .pure (f q, u)) ()).expect fun r => g r.1 := by
  have := simulate_forward (S' := Sig.empty) (fun q => .pure (f q)) p ()
  simp only [pure_bind'] at this
  rw [this, expect_bind]; rfl

theorem mq_swap (H : Hashes P) (p : Prog (O P) α) (t) :
    (p.simulate (lazyFn fun t x => ask (S := HashSig P) (t, x)) t).simulate (S := HashSig P)
      (fun q (u : Unit) => .pure (H q.1 q.2, u)) () = (p.simulate (lazyWith H) t).bind fun r => .pure (r, ()) := by
  induction p generalizing t with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i t)
  | query q k ih =>
    have := simulate_lazyFn H (hash := fun t x => ask (S := HashSig P) (t, x))
      (h := fun q (u : Unit) => .pure (H q.1 q.2, u)) (s := ()) (fun _ _ => rfl) q t
    simp only [simulate_query, simulate_bind, this, bind_assoc', pure_bind', ih]

theorem mq_instances (hU : UniformStreams) (hS : StreamsUniform) (hV : PackedValues) (hI : PackInjective)
    (hP : PointUniform) (H : Hashes P) (A) :
    (1 - delta P) * (advMq H A - keysAgree H) ≤ advMqUniform H (mqUniform A) := by
  rw [advMq_eq]
  refine Rat.le_trans (streams_step hU hS H _) (Ratio.le_of_eq' ?_)
  have hs (s y) := simulate_setUp H (hash := fun t x => ask (S := HashSig P) (t, x))
    (h := fun q (u : Unit) => .pure (H q.1 q.2, u)) (u := ()) (fun _ _ => rfl) s y
  simp only [advMqUniform, Prog.prob, bind_eq, pure_eq, expect_bind, expect_point hP, mqUniform_eq, simulate_bind,
    hs, expect_bits, expect_pure, expect_withFns]
  refine avg_congr fun w => congrArg _ (funext fun s => avg_congr fun seed => ?_)
  simp only [setUpAt]
  split
  · rfl
  · simp only [lazily_eq, mqRest, hV P, Option.elim, simulate_bind, expect_bind, simulate_pure, expect_pure, mq_swap,
      ind_bool]
    refine congrArg _ (funext fun r => ind_congr ?_)
    simp only [beq_iff_eq, Option.map_some, Option.some.injEq]
    exact ⟨hI P _ _, congrArg _⟩

theorem uniformInstances_of (hU : UniformStreams) (hS : StreamsUniform) (hV : PackedValues) (hI : PackInjective)
    (hP : PointUniform) : UniformInstances := fun _ H =>
  ⟨pgow_instances hU hS hV hP H, mq_instances hU hS hV hI hP H⟩

end Selection.Mqom.Uniform
