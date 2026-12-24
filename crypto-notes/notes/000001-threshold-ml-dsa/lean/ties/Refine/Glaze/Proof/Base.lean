import Refine.Glaze.Proof.Good
import Refine.GlazeProof.Proof.Field
import Refine.GlazeProof.Proof.Runs
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Scalar
import Refine.Mldsa.Proof.Params
/-! # Words below P in Rust's states, and small shared facts -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

/-- All words are below P. -/
def Canons (l : List Fp) : Prop := ∀ w ∈ l, Canon w
def Rows {N : Usize} (l : List (Std.Array Fp N)) : Prop := ∀ a ∈ l, Canons a.val
def LinkWords : session.Link → Prop
  | .Tossed _ l x | .Opened _ l x | .Settling _ l x _ => Canons l.val ∧ Rows x.val
  | .Committed _ l x share _ _ => Canons l.val ∧ Rows x.val ∧ Canons share.val
  | _ => True
def BlockWords : session.Block → Prop
  | .Bound _ bd => Canons bd.scores.val
  | .Proved _ links bd _ sent => Canons links.val ∧ Canons bd.scores.val ∧ Canons sent.val
  | _ => True
structure PoolWords (p : session.Pool) : Prop where
  coins : ∀ c ∈ p.coins.val, CoinWords c
  link : LinkWords p.link
  toss : ∀ t ∈ p.toss, Canons t.lambda.val ∧ Rows t.links.val
  state : ∀ x ∈ p.state.val, BlockWords x
def Words (s : session.Signer) : Prop := (∀ c ∈ s.coins, ∀ x ∈ c.shares.val, CoinWords x) ∧ ∀ p ∈ s.pool, PoolWords p

/-- A result of the code stands for a result of the specification. -/
def Res {α β : Type} (R : α → β → Prop) : core.result.Result α session.Abort → Except Abort β → Prop
  | .Ok a, .ok b => R a b
  | .Err e, .error e' => abort e = e'
  | _, _ => False
/-- A step of a pool gave the reply and the state of the specification. -/
def Gave {α β : Type} (f : α → β) (r : core.result.Result α session.Abort × session.Pool) (y : Except Abort β × Pool) : Prop :=
  outcome f r.1 = y.1 ∧ poolOf r.2 = y.2 ∧ PoolWords r.2
/-- A pool that the code holds under the group g and the key K. -/
structure Held (g : session.Group) (K : session.Key) (O : Outside) (ρ : Ranges) (p : session.Pool) : Prop where
  good : PoolGood O (setting g) (keyOf K) ρ (poolOf p)
  words : PoolWords p

theorem Words64.max (h : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, h]
/-- The string s holds the label l. -/
def Named (s : Str) (l : String) : Prop := bytes (show Slice U8 from s).val = label l ∧ label l ≠ [] ∧ (label l).length < 2 ^ 10

@[step] theorem format_k_spec (f : params.Format) : params.Format.k f ⦃ r => r.val = (par (setOf f)).k ⦄ := by
  cases f <;> simp only [params.Format.k, params.Format.set, bind_tc_ok, setOf] <;>
    step with Mldsa.params_spec as ⟨p, hp⟩ <;> exact hp.k
@[step] theorem format_l_spec (f : params.Format) : params.Format.l f ⦃ r => r.val = (par (setOf f)).l ⦄ := by
  cases f <;> simp only [params.Format.l, params.Format.set, bind_tc_ok, setOf] <;>
    step with Mldsa.params_spec as ⟨p, hp⟩ <;> exact hp.l
theorem setting_kl (g : session.Group) : ((setting g).k = 6 ∧ (setting g).l = 5) ∨ ((setting g).k = 8 ∧ (setting g).l = 7) := by
  simp only [setting]
  cases g.row.format
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
@[step] theorem P_spec : params.P ⦃ r => r.val = Moulin.P ⦄ := by
  unfold params.P
  step*
theorem Q_val : params.Q.val = 8380417 := by simp [params.Q]

end Refine.Glaze
