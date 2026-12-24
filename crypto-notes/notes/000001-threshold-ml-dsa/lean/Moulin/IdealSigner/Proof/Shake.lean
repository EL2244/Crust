import Moulin.IdealSigner.Statement.Shake
import Moulin.IdealSigner.Proof.Cheap
import Moulin.IdealSigner.Proof.Top
import Common.Hops.ExpandA
/-! # The lift to SHAKE128 under ExpandA -/
noncomputable section
namespace Moulin.IdealSigner.Shake
open Common Classical Function
open Common.Hop (under calls_via calls_add calls_each raise_lower)
open Common.ExpandA (Apart Slots)
set_option exponentiation.threshold 400

def sorted : (z : Oracle) → Prog (Rho ⊕ Oracle) (Apart Oracle.Answer) z.Answer
  | .expandA rho => .ask (.inl rho) .ret | z => .ask (.inr z) .ret
def isA : Oracle → Bool | .expandA _ => true | _ => false
theorem left {β : Type} {p : Prog Oracle Oracle.Answer β} {n : ℕ} (h : Law.Calls isA p n) : Law.Calls Sum.isLeft (p.via sorted) n :=
  one_mul n ▸ calls_via h fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem none_a (y) : Law.Calls isA (call (Oracle.hash y) : Prog Oracle Oracle.Answer Out) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem digest_a (pk m) : Law.Calls isA (digest (call <| Oracle.hash ·) pk m : Prog Oracle Oracle.Answer _) 0 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
attribute [local irreducible] digest in
theorem answer_a (C s) (x : Call) (hx : ¬ x.isOracle) (σ) : Law.Calls isA (answer C s x σ) 1 := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact (hx rfl).elim
  · split_ifs; exacts [fun _ _ => trivial, trivial]
  · split; exacts [fun _ _ => trivial, trivial]
  · split; exacts [⟨Nat.zero_le _, fun _ _ _ => trivial⟩, trivial]
  · split; exacts [⟨le_rfl, fun _ _ _ => trivial⟩, trivial]
  · split_ifs; exacts [fun _ _ _ _ => trivial, trivial]
  · split
    · split_ifs
      · refine calls_add (n := 0) (m := 1) (digest_a ..) fun _ => calls_add (n := 0) (m := 1) ?_ fun _ => trivial
        exact calls_add (n := 16 * 0) (m := 0) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (none_a _)) fun _ =>
          calls_add (n := 16 * 0) (m := 0) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (none_a _)) fun _ => trivial
      · trivial
    · trivial
  · trivial
  · trivial
theorem wins_a (new o σ) : Law.Calls isA (wins (call <| Oracle.hash ·) new o σ : Prog Oracle Oracle.Answer _) 1 := by
  unfold wins; split
  · trivial
  refine calls_add (n := 0) (m := 1) ?_ fun _ => trivial
  cases o.forgery with
  | none => trivial
  | some f => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem slots (C new) : Slots (game C new) Call.isOracle Plain typed (.oracle <| .expandA ·) (fun _ A => A) sorted 1 := by
  refine ⟨fun z => by cases z <;> exact inferInstanceAs (Countable (_ → _)), ⟨(0, .empty)⟩,
    fun z => by cases z <;> exact (bind_pure _).symm, fun β p => ?_, fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s k e => ?_,
    fun _ _ => trivial, fun c s e => (raise_lower _).symm ▸ left (Shared.Gauss.Core.calls_map _ (answer_a C _ c e _)),
    fun a s => (raise_lower _).symm ▸ left (wins_a ..)⟩
  · let e : Oracle → Rho ⊕ Oracle := fun | .expandA rho => .inl rho | z => .inr z
    let m : (z : Oracle) → Apart Oracle.Answer (e z) → z.Answer := fun | .expandA _ => id | .hash _ => id | .weights .. => id
    refine Eq.trans ?_ (Hop.tables.1 _ _ β Oracle.Answer (Apart Oracle.Answer) Oracle.law (laws (fun _ => unif Mat) Oracle.law) e m p
      (fun a b h => by cases a <;> cases b <;> simp_all [e]) fun z => by cases z <;> exact PMF.map_id _)
    congr 2; funext z; cases z <;> rfl
  · rcases c with (y | rho | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases e
    exacts [⟨.hash y, id, rfl⟩, (k rho rfl).elim, ⟨.weights s w, id, rfl⟩]
theorem sampled_a (C s) (x : Call) (hx : ¬ x.isOracle) (σ) : Law.Calls isA (answerSampled C s x σ) 1 := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _
  · exact (hx rfl).elim
  · simp only [answerSampled]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · exact answer_a C s _ hx σ
  · simp only [answerSampled]; split; exacts [⟨Nat.zero_le _, fun _ _ _ => trivial⟩, trivial]
  all_goals exact answer_a C s _ hx σ
theorem slots_sampled (C new) :
    Slots (gameSampled C new) Call.isOracle Plain typed (.oracle <| .expandA ·) (fun _ A => A) sorted 1 :=
  have s := slots C new
  ⟨s.count, s.some, s.through, s.law, fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s k e => by
    rcases c with (y | rho | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases e
    exacts [⟨.hash y, id, rfl⟩, (k rho rfl).elim, ⟨.weights s w, id, rfl⟩], s.first,
    fun c s e => (raise_lower _).symm ▸ left (Shared.Gauss.Core.calls_map _ (sampled_a C _ c e _)), s.last⟩
theorem secure {C α} (r : Range C α) (A) (v : Gains) (M : ℕ) (b : v.Bounds mark A) (n : Sends mark A M)
    (small : Proof.Rows.Small (v.under (· + 1) 0) (34 * C.attempts + 6) C.attempts)
    (pos : 0 ≤ v.search 2 (64 * (M + 2)) (1 / 2 ^ 512)) : Secure C A α v M := by
  obtain ⟨y, z⟩ := ExpandA.passes _ _ _ _ Call.isOracle Plain (.oracle <| .expandA ·) (fun _ A => A) A v M (fun _ => rfl) b n
  have both {x : ℝ} (e : (game C .mu).chance (toMat.run A) ≤ x)
      (s : (game C .message).chance (toMat.run A) ≤ (game C .mu).chance (toMat.run A) + v.collide 2 (64 * (M + 2)) (1 / 2 ^ 512)) :
      Under C A v M x := by
    have a := ExpandA.lifts _ _ _ _ _ _ _ _ _ _ _ _ A v M (slots C .mu) b n _ e
    have c := ExpandA.lifts _ _ _ _ _ _ _ _ _ _ _ _ A v M (slots_sampled C .message) b n _
      ((masks C .message _).trans (mul_le_mul_of_nonneg_left (s.trans (add_le_add e le_rfl)) (Real.exp_pos _).le))
    have d := ExpandA.lifts _ _ _ _ _ _ _ _ _ _ _ _ A v M (slots_sampled C .mu) b n _
      ((masks C .mu _).trans (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le))
    rw [one_mul] at a c d
    exact ⟨a, d, c⟩
  obtain ⟨p, q, s⟩ := IdealSigner.secure C r _ _ M y z small pos
  exact ⟨both p s, both q s⟩
theorem classical : Classical := fun C _ A n M r hn hs q => by
  refine secure r A _ M ((Hop.meets _ _ _ _ _).1 A n hn) hs ?_ (by unfold Gains.counted; positivity)
  have := Proof.Rows.small_counted (q := 2 * n) (room' (M := M) r.1 (by omega)) r.1
  simpa only [Proof.Rows.Small, Gains.under, Gains.counted, Nat.cast_one, one_mul, mul_zero, add_zero, Nat.cast_mul,
    one_add_one_eq_two] using this
theorem quantum : Quantum := fun C _ A n d h M r hn hs q => by
  refine secure r _ _ M ((Hop.meets _ _ _ _ _).2 A n d h hn) hs ?_ (sq_nonneg _)
  have := Proof.Rows.small_quantum (q := 2 * n) (d := d) (h := 2 * h) (n := 34 * C.attempts + 6)
    (by rw [add_comm _ (2 * h), ← add_assoc]; exact room' (M := M) r.1 (by omega)) r.1
  simpa only [Proof.Rows.Small, Gains.under, Gains.quantum, Nat.cast_one, one_mul, mul_zero, add_zero, Nat.cast_mul,
    one_add_one_eq_two] using this
theorem light (C) {β : Type} [Nonempty β] (last : Output → Instance → State × Table → Code β)
    (h : ∀ c o i u, Law.Calls c (last o i u) 64) : Light C last := by
  have r := reduction_reads C last
  have n : toMat.Reads mark Call.isOracle _ _ _ := ExpandA.narrow_reads fun _ => rfl
  obtain ⟨a, b⟩ := (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n).2.1 _ _ _ _ _ _ _ _ _ _ r
  have s := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ toMat _ mark Call.isOracle _ _ _ _ 0 1 64
    (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 (ExpandA.narrow_steps _ _ fun x e => by show (Call.isOracle x).toNat ≤ 0; simp [e])
    (ExpandA.narrow_steps _ _ fun _ _ => Bool.toNat_le _) (reduction_steps C last h)
  have e : (fun A => (reduction C last).run (toMat.run A)) = (toMat.comp (reduction C last)).run :=
    funext fun A => (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ A).symm
  unfold Light; rw [e]
  refine Hop.reduces _ _ _ _ _ _ _ _ _ (toMat.comp (reduction C last)) _ _ _ _ _ _ (fun k => max k 1 + 1) _ 128 4
    ⟨a, fun d => b ((), d)⟩ s (fun _ u => u.2.fits C) ⟨?_, ?_⟩ (ExpandA.small_ask small_calls) (Hop.small_const Out) (.inl le_rfl)
  · rintro (p | z); exacts [ExpandA.narrow_flat p, law_flat z]
  · rintro (p | _ | _ | _)
    exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))]
theorem cheap : Cheap := fun C => let ⟨a, b, c, d⟩ := lasts_short; ⟨light C _ a, light C _ b, light C _ c, light C _ d⟩
end Moulin.IdealSigner.Shake
