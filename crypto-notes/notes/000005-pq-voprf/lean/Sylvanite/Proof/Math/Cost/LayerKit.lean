import Sylvanite.Proof.Math.Cost.LayerRun
import Sylvanite.Proof.Math.Cost.DriveRule
import Sylvanite.Spec.Final.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-! Round trips of the codecs, and adversaries of the plain model in the timed one. -/
open ENNReal Aeneas Aeneas.Std
namespace Sylvanite.Cost
open Final Model Scheme _root_.Sylvanite.Comp Privacy
variable {G α σ : Type} {RG : G → Type}

@[simp] theorem length_num (n : ℕ) : (num n).length = 16 := by simp [num]

theorem unnum_digits (k n : ℕ) : Nat.ofDigits 256
    (((List.range k).map fun i => BitVec.ofNat 8 (n / 256 ^ i)).map BitVec.toNat) = n % 256 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, Nat.ofDigits_append, ih, Nat.mod_pow_succ]
    simp [Nat.ofDigits]

theorem unnum_num {n : ℕ} (h : n < 2 ^ 128) : unnum (num n) = n :=
  (unnum_digits 16 n).trans (Nat.mod_eq_of_lt (by norm_num at h ⊢; exact h))

theorem num_inj {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : num a = num b) : a = b := by
  rw [← unnum_num ha, h, unnum_num hb]

theorem Reply.dec_enc (r : Reply) (h : ∀ x ∈ r.leak, x < 256) : Reply.dec r.enc = r := by
  obtain ⟨l, a, b, o, k⟩ := r
  have : (l.map (BitVec.ofNat 8)).map BitVec.toNat = l := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)).trans (List.map_id _)
  cases a <;> cases b <;> cases o <;> cases k <;> simp [Reply.dec, Reply.enc, flag, this] <;>
    simpa using this

theorem Reply.to_of (q : Srv) (r : q.Ans ℕ) : (Reply.of q r).to q = r := by
  cases q with
  | key => obtain ⟨l, _ | k⟩ := r <;> rfl
  | _ => rfl

/-- An answer that is passed on unchanged. -/
theorem Reply.through (q : Srv) (r : q.Ans ℕ) (h : ∀ x ∈ (Reply.of q r).leak, x < 256) :
    (Reply.dec (Reply.of q r).enc).to q = r := by rw [Reply.dec_enc _ h, Reply.to_of]

/-- An adversary that never ticks. -/
noncomputable def timedOf (A : Rom.Adv G RG α) : timed.Adv G RG α :=
  A.subst fun
    | .inl (.inl e) => e.elim
    | .inl (.inr b) => own (.inr b)
    | .inr g => call g

theorem timedOf_serve (h : ∀ q, σ → Comp Bytes (fun _ => Block) (RG q × σ)) (A : Rom.Adv G RG α)
    (s : σ) : eraseP (serve h (timedOf A) s) = Model.plain (serve h A s) := by
  induction A generalizing s with
  | pure a => rfl
  | query q k ih =>
    rcases q with (e | b) | q
    · exact e.elim
    · exact congrArg (Comp.query b) (funext fun r => ih r s)
    · refine (subst_bind ..).trans (Eq.trans ?_ (subst_bind ..).symm)
      refine congr (congrArg _ ((eraseP_hon _).trans ?_)) (funext fun o => ih o.1 o.2)
      exact ((subst_subst ..).trans (subst_ask_id _)).symm
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)

variable {Leak : Type} (S : Scheme Bytes (fun _ => Block) Leak)

theorem omuAdv_timedOf (A : Rom.Adv Srv (Srv.Ans Leak) Forgery) :
    S.omuAdv (timedOf A) = S.omuAdv A := by
  simp only [Scheme.omuAdv, Scheme.real, Scheme.real_omu, Scheme.serve_withBook, bind_map_left]
  rw [timed_run]
  erw [rom_run]
  congr 2
  refine (subst_bind ..).trans (Eq.trans ?_ (subst_bind ..).symm)
  refine congr (congrArg _ (timedOf_serve _ A _)) (funext fun o => (eraseP_hon _).trans ?_)
  exact ((subst_subst ..).trans (subst_ask_id _)).symm

end Sylvanite.Cost
