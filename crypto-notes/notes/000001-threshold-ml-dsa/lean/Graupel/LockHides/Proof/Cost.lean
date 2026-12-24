import Graupel.LockHides.Proof.Count
import Graupel.LockHides.Proof.Games
/-! # The cost of the reductions -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {S : Setting} {Q Z α σ E : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool}
variable (C : Rules S (Prog Q R) σ E)
theorem host : Forwards := fun S => by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  refine calls_via (c := (· matches .inr _)) (k := 1) (n := 0) (Law.calls_iff.2 ((serve_spends _ (w := 0) (calls_moment _
    (a := 0) (b := 0) (d := 0) ?_ ?_ ?_) ?_ x s 0 hx (mul_zero _).le).imp fun _ _ _ => trivial)) fun z => ?_
  · exact fun _ _ => Law.calls_map.2 (calls_sample _)
  · exact fun _ _ => calls_none (fun _ => calls_call _ le_rfl) _
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ _ _ => calls_sample _
  · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem solver_reads (m) : (reduction S m).Reads Call.isOracle (fun _ => false) (·.2.2) (answering S) fun _ => 1 := by
  refine ⟨fun s x hx => ?_, fun T x k hx => ?_⟩ <;> rcases x with (z | y) | _ | _ <;> try cases hx
  · rfl
  · rfl
  · exact weigh_side _ le_rfl
  · simp only [answering, readCell]; cases T y.1; exacts [weigh_side _ le_rfl, trivial]
theorem solver_steps (m w) (select : ∀ x y, Law.Calls (fun _ => true) (S.select x y) w) :
    (reduction S m).Steps Call.isOracle (Sum.elim (fun _ => false) fun _ => true) (Few S) w := by
  refine ⟨fun _ _ _ => ⟨by simp, Nat.zero_le _⟩, fun x s hx few => ?_, fun _ _ _ => trivial⟩
  obtain ⟨t, D, T⟩ := s
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · exact (hx rfl).elim
  · by_cases o : t.Opens τ
    swap; · exact (congrArg (Law.Spends _ · w _) (serve_late _ o ..)).mpr few
    refine (congrArg (Law.Spends _ · w _) (serve_opens _ o ..)).mpr (spends_of (Law.calls_mono
      (calls_moment _ (a := 0) (b := 1 * w) (d := 0) ?_ ?_ ?_ ..) (by omega : 0 + (1 * w + 0) ≤ w)) ?_)
    · exact fun _ _ _ _ _ _ => trivial
    · exact fun _ _ => calls_via (select ..) fun _ => calls_one _
    · exact fun _ _ _ => calls_add (n := plantCount m * (64 * 0)) (m := 0)
        (calls_each fun _ => calls_each fun _ => calls_call _ le_rfl) fun _ _ _ => trivial
    · refine leaves_bind (P := fun r => ∃ o', r.2.2 = T.put (fun j => (τ, S.hash (r.1 j))) o') (fun _ _ => ⟨_, rfl⟩)
        fun ⟨y, D', T'⟩ ⟨o', e'⟩ => leaves_bind (leaves_true _) fun b _ => ?_
      obtain rfl : T' = T.put (fun j => (τ, S.hash (y j))) o' := e'
      rcases b with _ | a
      · exact ⟨few_step (fun j => (τ, S.hash (y j))) few.1 (put_keys T (fun j => (τ, S.hash (y j))) o'), o.2⟩
      refine leaves_bind (P := fun r => ∃ F, r.2.2 = update (T.put (fun j => (τ, S.hash (y j))) o') (τ, S.hash (y a.pick)) (some F))
        (leaves_bind (leaves_true _) fun _ _ _ => ⟨_, rfl⟩)
        fun r ⟨F, e⟩ => ⟨few_step (fun j => (τ, S.hash (y j))) few.1 fun k hk => ?_, o.2⟩
      by_cases i : k = (τ, S.hash (y a.pick))
      · exact .inr ⟨_, i.symm⟩
      · exact put_keys T _ o' (by simpa only [Set.mem_ofPred_eq, e, update_of_ne i] using hk)
  · by_cases o : t.Waits τ
    swap; · exact (congrArg (Law.Spends _ · w _) (serve_idle _ o ..)).mpr few
    obtain ⟨_, _, _, o⟩ := o
    exact (congrArg (Law.Spends _ · w _) (serve_ready _ o ..)).mpr fun _ _ => few
theorem solver_sends (m B) : Sends (fun _ => false) ((reduction S m).run B) (S.cap * (plantCount m * 64)) := by
  refine (Pass.passes _ _ _ _ _ _ _ _ _ _ _ _ fun x s hx =>
    ⟨_, (solver_reads m).host s x hx, fun k => (solver_reads m).weigh _ x k hx⟩).2.1 B _ ?_
  refine own_of (reduction S m) _ _ (fun s => (S.cap - s.1.count) * (plantCount m * 64)) _ (fun _ _ _ => le_rfl) (serve_spends _
    (fun t τ x s => Law.calls_mono (calls_moment _ (a := 0) (b := 0) (d := plantCount m * (64 * 1) + 0) ?_ ?_ ?_ t τ x s)
      (by omega : 0 + (0 + (plantCount m * (64 * 1) + 0)) ≤ plantCount m * 64)) ?_) (fun _ _ _ => trivial) B
  · exact fun _ _ _ _ _ _ => trivial
  · exact fun _ _ => calls_none (fun _ => calls_call _ le_rfl) _
  · exact fun _ _ _ => calls_add (calls_each fun _ => calls_each fun _ => calls_one _) fun _ _ _ => trivial
  · exact fun _ _ _ _ _ => calls_sample _
theorem cost : Cost := by
  refine ⟨fun S m => ⟨solver_reads m, solver_steps m, solver_sends m⟩, spots_le, ?_, by
    rw [mass, show (2 : ℝ) ^ 384 = 16 * 2 ^ 380 by rw [show 384 = 4 + 380 from rfl, pow_add]; norm_num,
      div_mul_cancel_left₀ (by norm_num), one_div]⟩
  have three : (3 : ℝ) ≤ 2 ^ (1.6 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (n := 5) (by norm_num), ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [show (83.6 : ℝ) = (82 : ℕ) + 1.6 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
  linarith
end Graupel.Lock
