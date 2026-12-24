import Block.Statement.ManyQuantum
import Block.Proof.Many.Cheap
import Block.Proof.Quantum.Lift
/-! # The reduction to one key around a quantum adversary -/
noncomputable section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting Finset
open IdealSigner (Oracle)
open MoulinUnaided (law_map)
open MoulinUnaided.Quantum (inside_alike)
open MoulinTracked.Signer (Kit Loss lines18)
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) {𝒜 : ManyForger G Q} {q d h M : ℕ}

theorem many_run (A) : (manyGame C G Q).run A () = (capped (many G Q) Q).game C ((capped _ Q).unanswered 4) A := by
  simp only [Code.run, manyGame, Model.game, Model.play, bind_map_left, opening]
  exact (Law.bind_assoc ..).symm
omit kit in
theorem manyPlayed : ManyPlayed := fun G Q C 𝒜 q d h T u => by
  have pw : Law.Pointwise Move.isOracle (fun _ => true) 1 (manyGame C G Q).host := fun x s hx => by
    cases x <;> first | exact ⟨call _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases hx
  have run : forgeryMany G Q C 𝒜.shadow = (Env.random Oracle.law).Pr ((manyGame C G Q).run 𝒜.shadow ()) := by
    rw [many_run]; rfl
  have meets : (𝒜.inside (manyGame C G Q)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((manyGame C G Q).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (manyGame C G Q)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ pw u ()).lawWith_eq _ s))
  rw [run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
theorem key_run (A) : atKey g C A = (keyCode g C G Q).run A := funext fun _ => rfl
theorem key_within (u : Sends Move.isOracle 𝒜.shadow M) {ok ok'} (v : 𝒜.Meets Move.isOracle ok q d h) (plain : ∀ f, ok f → Law.Plain Move.isOracle f 1)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve (keyCode g C G Q).host s)) :
    (𝒜.inside (keyCode g C G Q)).Within Move.isOracle ok' q d (h + 39 * M) := by
  have := (served_plain 𝒜 (keyCode g C G Q) (n₁ := 0) (n₃ := 0) (Many.cheapKeys G Q g).pointwise v plain hok
    (fun _ _ _ => (Many.cheapKeys G Q g).own (u _) _) fun _ _ => trivial).1
  rwa [show 0 + 39 * M + 0 + 1 * h = h + 39 * M by omega] at this
omit kit in
theorem manyKeys : ManyKeys := fun G Q C 𝒜 f q d h M c u => by
  have w (g) := key_within (ok' := (Law.Plain Move.isOracle · 1)) g C u c (fun _ v => v) fun _ s v => plain_served (Many.cheapKeys G Q g).pointwise v s
  have like (g i) : Alike (atKey g C 𝒜.shadow i) ((guessing g C 𝒜 f h M).shadow i) := by
    rw [key_run]
    exact (inside_alike 𝒜 _ (Many.cheapKeys G Q g).pointwise c i).trans
      (Log.cutOff _ _ _ _ _ _ _ _ _ _ _ q d 0 ((w g).2 i) ((w g).1.2 i)).1.symm
  refine ⟨(Many.manyKeys G Q C _).trans_eq (sum_congr rfl fun g _ => Prog.Same.pr (.of_alike ?_) _), fun g => ⟨⟨(trims _ _ _ _ _ _ _ _ _ _ _ (w g)).1,
    fun i => ((like g i).calls_iff _).1 fun k _ => law_map Prod.fst ((Many.cheapKeys G Q g).sends (u _) _)⟩, fun enc v => ?_⟩⟩
  · exact Alike.bind_left (Alike.bind_right _ fun y => Alike.serve_left (like g _) _ _) _
  · refine (trims _ _ _ _ _ _ _ _ _ _ _ (key_within g C u v (fun _ e => e.plain) ?_)).1
    rintro _ s ⟨x, hx, rfl⟩
    cases x <;> cases hx
    exact ⟨.oracle _, rfl, rfl⟩
theorem manySecure_of {N : ℕ} {l : Loss} (s : Secure N l) (t : AtStock N l) : ManySecure N l := fun G Q C 𝒜 f α q d h M r h1 a1 a2 c u cap => by
  obtain ⟨a, b⟩ := manyKeys G Q C 𝒜 f q d h M c u
  have i (g) : Inside Q (guessing g C 𝒜 f h M) α q d (h + 39 * M) (2 * M) := ⟨h1, a1, a2, (b g).1, by omega⟩
  have sum {y : ℕ → ℝ} {x : ℝ} (e : ∀ g, forgery Q C (guessing g C 𝒜 f h M).shadow ≤ y g + x) :
      forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, y g + G * x :=
    a.trans ((sum_le_sum fun g _ => e g).trans_eq (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]))
  exact ⟨sum fun g => (s Q C _ α q d _ _ r (i g)).1, sum fun g => (s Q C _ α q d _ _ r (i g)).2,
    fun pre S N L x y => sum fun g => t Q C _ α q d _ _ r (i g) pre S N L x y⟩
omit kit in
theorem manyLines (s : Lines) (t : LinesAtStock) : ManyLines :=
  ⟨⟨@manySecure_of lines18 _ _ s.1.1 t.1.1, @manySecure_of lines18 _ _ s.1.2 t.1.2⟩,
    @manySecure_of wide18 _ _ s.2.1 t.2.1, @manySecure_of wide18 _ _ s.2.2 t.2.2⟩
end Block.Quantum
