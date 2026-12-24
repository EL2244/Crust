import Sylvanite.Proof.Leak.Bound.Hasher
import Sylvanite.Spec.Cost.Code
import Sylvanite.Proof.Impl.HashInst
/-! The bounds for code whose hash layer asks an oracle, with every event counted as a step. -/
open Aeneas Aeneas.Std Result sylvanite_core
namespace Sylvanite.Leak.Bound
open _root_.Sylvanite.Cost Impl Hash

def hashLen : Ev → ℕ | .hash m => m.length | _ => 0
def hashOne : Ev → ℕ | .hash _ => 1 | _ => 0

@[reducible] def Wt.steps : Wt where
  w _ := 1
  hc := hashOne
  hb := hashLen
  w_le e := by cases e <;> simp [words]
  pub _ := ⟨rfl, rfl⟩
  plain _ h := by cases h <;> exact ⟨rfl, rfl⟩

@[reducible] def Wt.zero : Wt where
  w _ := 0
  hc _ := 0
  hb _ := 0
  w_le _ := Nat.zero_le _
  pub _ := ⟨rfl, rfl⟩
  plain _ _ := ⟨rfl, rfl⟩

section
variable [Wt] (hh : ∀ m, Wt.hc (.hash m) ≤ 1 ∧ Wt.hb (.hash m) ≤ m.length)
include hh

theorem W.ask (n : ℕ) (m : Final.Bytes) {k} (hk : m.length ≤ k) : W (ask n m) ⟨n + 18, k, 1, k⟩ := by
  have h : W [.hash m] ⟨1, k, 1, k⟩ := by
    have := hh m; have : Wt.w (.hash m) ≤ 1 := Wt.w_le _
    refine ⟨by simpa, fun e he => ?_, by simp; omega, by simp; omega⟩
    obtain rfl := List.mem_singleton.1 he
    exact ⟨nofun, by dsimp only; omega⟩
  exact ((W.ops le_rfl).append (h.append (W.ops le_rfl))).le
    (by simp only [Cost.Le, Cost.add]; refine ⟨by omega, by simp, by omega, by omega⟩)

theorem W.ask4 (n : ℕ) (m : ℕ → Final.Bytes) {k} (hk : ∀ l, (m l).length ≤ k) :
    W ((List.range 4).flatMap fun l => Sylvanite.Cost.ask n (m l)) ⟨4 * (n + 18), k, 4, 4 * k⟩ :=
  W.flatMap (n := 4) (fun l _ => W.ask hh n (m l) (hk l)) (by simp)

def HB.ofOracle (O : Final.Bytes → Block) : HB (Hasher.oracle O) oracleTr where
  sz := List.length
  new := B.ok (by simp) (W.op.le (by simp [Cost.Le, one]))
  absorb s x := B.ok (by simp [bytesV]) ((W.ops le_rfl).le (by simp [Cost.Le]))
  absorb_word s x := B.ok (by simp [Fips202.length_bytesOfLane]) ((W.ops le_rfl).le (by simp [Cost.Le]))
  block s := B.any _ ((W.ask hh 0 s le_rfl).le (by simp [Cost.Le]))
  finish s := B.any _ ((W.ask hh 0 s le_rfl).le (by simp [Cost.Le]))
  squeeze r o := B.ofV (fun x e => by
    dsimp only [Hasher.squeeze] at e
    split at e
    · obtain rfl := Result.ok_injective e; simp; omega
    · simp at e) ((W.ops le_rfl).le (by simp [Cost.Le]))
  hash_block t a b := B.any _ ((W.ask hh _ _ (k := 8 * a.val.length + 8 * b.val.length + 8)
    (by simp [hashIn, wordsV]; omega)).le (by simp [Cost.Le]; omega))
  hash4 t m := B.any _ ((W.ask4 hh (8 * (1 + m.val.length)) (fun l => hashIn (t.val[l]!).bv (laneV m.val l)) (k := 8 * m.val.length + 8)
    (fun l => by simp [hashIn, laneV]; omega)).le (by simp [Cost.Le]; omega))
  block4 t s i c := B.any _ ((W.ask4 hh num(digestBytes + 24) (fun l => streamIn t.bv (digestV s) (i.val[l]!).bv (c.val[l]!).bv) (k := num(digestBytes + 24)) (fun l => by
    rw [streamIn, hashIn, length_bytes, List.length_cons, List.length_append, List.length_ofFn]; rfl)).le (by simp [Cost.Le]))
end

def HB.oracle (O : Final.Bytes → Block) : @HB Wt.steps (Hasher.oracle O) oracleTr :=
  @HB.ofOracle Wt.steps (fun m => And.intro (Nat.le_refl 1) (Nat.le_refl m.length)) O

/-- What a bound says about a trace. -/
structure Within (t : Trace) (c : Cost) : Prop where
  steps : t.length ≤ c.s
  calls : (asked t).length ≤ c.h
  bytes : ((asked t).map List.length).sum ≤ c.b
  each : ∀ m ∈ asked t, m.length ≤ c.a
  alloc : ∀ n, .alloc n ∈ t → n ≤ c.a

theorem asked_sums (t : Trace) :
    (asked t).length = (t.map hashOne).sum ∧ ((asked t).map List.length).sum = (t.map hashLen).sum := by
  induction t with
  | nil => simp [asked]
  | cons e t ih => unfold asked at *; cases e <;> simp [hashOne, hashLen, ih.1, ih.2, Nat.add_comm]

theorem ones (t : Trace) : (t.map fun _ => 1).sum = t.length := by simp

theorem W.alloc_le [Wt] {t c} (h : W t c) : ∀ n, .alloc n ∈ t → n ≤ c.a := fun n hn => (h.2.1 _ hn).1 n rfl

theorem W.within {t c} (h : @W Wt.steps t c) : Within t c where
  steps := (ones t).symm.trans_le h.1
  calls := (asked_sums t).1.trans_le h.2.2.1
  bytes := (asked_sums t).2.trans_le h.2.2.2
  each m hm := by
    obtain ⟨e, he, e'⟩ := List.mem_filterMap.1 hm
    cases e <;> cases e'
    exact (h.2.1 _ he).2
  alloc := @W.alloc_le Wt.steps _ _ h

theorem B.within {α : Type} {m : Result α} {t P c a} (h : @B Wt.steps α m t P c) (e : m = .ok a) :
    P a ∧ Within t c := ⟨(h a e).1, (h a e).2.within⟩

end Sylvanite.Leak.Bound
