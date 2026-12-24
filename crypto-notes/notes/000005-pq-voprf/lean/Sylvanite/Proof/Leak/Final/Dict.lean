import Sylvanite.Spec.Traced.Final.Dict
import Meta.Instrument
import Sylvanite.Proof.Leak.Marks
import Sylvanite.Proof.Leak.Verifiers
import Sylvanite.Proof.Leak.TwinLogic
/-!
Under a `Dict`, the trace of a call is the same under `Hasher.oracle O` and `Hasher.oracle O'` when the oracles agree
on the strings it asks (`Dict.steady`). The twins `Dict.agreeing` and `Dict.counting` compare the traces with those of
`Dict.asking`, which appends the hash calls.
-/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sylvanite.Leak
open Impl Cost Final Hash

variable [δ : Dict]

/-! The same traces, followed by the hash calls. -/

def isHash : Ev → Bool | .hash _ => true | _ => false
def hashed (t : Trace) : Trace := t.filter isHash

def Dict.asking : HashTr Strings :=
  (δ.d.1, δ.d.2.1, δ.d.2.2.1, fun m => δ.d.2.2.2.1 m ++ hashed (oracleTr.2.2.2.1 m),
   fun m => δ.d.2.2.2.2.1 m ++ hashed (oracleTr.2.2.2.2.1 m), δ.d.2.2.2.2.2.1,
   fun t a b => δ.d.2.2.2.2.2.2.1 t a b ++ hashed (oracleTr.2.2.2.2.2.2.1 t a b),
   fun t a => δ.d.2.2.2.2.2.2.2.1 t a ++ hashed (oracleTr.2.2.2.2.2.2.2.1 t a),
   fun t s a b => δ.d.2.2.2.2.2.2.2.2.1 t s a b ++ hashed (oracleTr.2.2.2.2.2.2.2.2.1 t s a b), ())

omit δ in
theorem asked_calls (t : Trace) : asked (hashed t) = asked t := by
  induction t with
  | nil => rfl
  | cons e t ih => cases e <;> simp_all [hashed, asked, isHash, List.filter_cons]

omit δ in
theorem Hd.calls {t : Trace} (h : Hd t t) : hashed t = [] := by
  refine List.filter_eq_nil_iff.2 fun e he c => ?_
  have : ∀ e ∈ t, blur e = e := by simpa [Hd, hide, List.map_eq_iff, List.ext_getElem?_iff] using
    (List.map_inj_left (l := t) (f := blur) (g := id)).1 (h.trans (List.map_id _).symm)
  cases e <;> simp [isHash] at c
  cases this _ he

omit δ in
theorem Hd.others {t : Trace} (h : Hd t t) : t.filter (!isHash ·) = t :=
  List.filter_eq_self.2 fun e he => by simpa using List.filter_eq_nil_iff.1 h.calls e he

omit δ in
/-- One call under two oracles that agree on the strings in `t`. -/
theorem Tw.agree {α : Type} {O O' : Bytes → Block} {m m' : Result α} {t t₀ u}
    (k : Seq.K O O' m t m' t₀) (e : t = t₀) (tot : ∃ a, m = .ok a) :
    Tw (!isHash ·) (fun b => O b = O' b) Eq m u m' (u ++ hashed t₀) := by
  intro a' e' f
  obtain ⟨a, ha⟩ := tot
  subst e
  refine ⟨a, ha, ((k a a' ha e').resolve_left ?_).2, by simp [hashed, List.filter_filter]⟩
  rintro ⟨p, b, s, -, x, -, ne⟩
  exact ne (f b (by simp [Seq.asked_append, asked_calls, x]))

noncomputable def Dict.agreeing (O O' : Bytes → Block) : Twin where
  φ := (!isHash ·)
  A b := O b = O' b
  left := Hasher.oracle O
  right := Hasher.oracle O'
  d := δ.d
  d' := δ.asking
  RS := Eq
  RR := Eq
  new := Tw.refl _ _
  absorb _ _ _ e := e ▸ Tw.refl _ _
  absorb_word _ _ _ e := e ▸ Tw.refl _ _
  finish h _ e := e ▸ .agree (Seq.H.finish h) rfl ⟨_, rfl⟩
  block h _ e := e ▸ .agree (Seq.H.block h) rfl ⟨_, rfl⟩
  squeeze _ _ _ e := e ▸ Tw.mono (R := Eq) (fun _ _ e => e ▸ ⟨rfl, rfl⟩) (Tw.refl _ _)
  hash_block t a b := .agree (Seq.H.hash_block t a b) rfl ⟨_, rfl⟩
  hash4 t a := .agree (Seq.H.hash4 t a) rfl ⟨_, rfl⟩
  block4 t s a b := Tw.mono (R := Eq) (fun _ _ e => e ▸ fun _ _ => rfl) (.agree (Seq.H.block4 t s a b) rfl ⟨_, rfl⟩)

omit δ in
theorem Tw.counted {α : Type} (m : Result α) {t u} (h : hashed t = hashed u) :
    Tw isHash (fun _ => True) Eq m t m u := fun a e _ => ⟨a, e, rfl, h⟩

omit δ in
theorem calls_ops (n) : hashed (Prim.ops n) = [] := (Hd.ops n).calls
omit δ in
theorem calls_after {t u} (h : Hd u u) : hashed t = hashed (u ++ hashed t) := by
  have := h.calls; simp_all [hashed]

noncomputable def Dict.counting (O : Bytes → Block) : Twin :=
  have u := δ.unhashed
  { φ := isHash
    A _ := True
    left := Hasher.oracle O
    right := Hasher.oracle O
    d := oracleTr
    d' := δ.asking
    RS := Eq
    RR := Eq
    new := .counted _ u.1.calls.symm
    absorb _ _ _ e := e ▸ .counted _ ((calls_ops _).trans (u.2.1 ..).calls.symm)
    absorb_word _ _ _ e := e ▸ .counted _ ((calls_ops _).trans (u.2.2.1 ..).calls.symm)
    finish _ _ e := e ▸ .counted _ (calls_after (u.2.2.2.1 _))
    block _ _ e := e ▸ .counted _ (calls_after (u.2.2.2.2.1 _))
    squeeze _ _ _ e := e ▸ Tw.mono (R := Eq) (fun _ _ e => e ▸ ⟨rfl, rfl⟩)
      (.counted _ ((calls_ops _).trans (u.2.2.2.2.2.1 ..).calls.symm))
    hash_block _ _ _ := .counted _ (calls_after (u.2.2.2.2.2.2.1 ..))
    hash4 _ _ := .counted _ (calls_after (u.2.2.2.2.2.2.2.1 ..))
    block4 _ _ _ _ := Tw.mono (R := Eq) (fun _ _ e => e ▸ fun _ _ => rfl)
      (.counted _ (calls_after (u.2.2.2.2.2.2.2.2.1 ..))) }

/-- A call that returns under `O'` has the same trace under every oracle that agrees with `O'` on what it asks. -/
theorem Dict.steady {α : Type} {m : Hasher → Result α} {t : ∀ h : Hasher, HashTr h.toHashState → Trace}
    (tw : ∀ p : Twin, Tw p.φ p.A Eq (m p.left) (t p.left p.d) (m p.right) (t p.right p.d'))
    (hd : ∀ O, Hd (t (Hasher.oracle O) δ.d) (t (Hasher.oracle O) δ.d)) {O O' a} (e : m (Hasher.oracle O') = .ok a)
    (h : ∀ b ∈ asked (t (Hasher.oracle O') oracleTr), O b = O' b) : t (Hasher.oracle O) δ.d = t (Hasher.oracle O') δ.d := by
  obtain ⟨_, -, -, c⟩ := tw (δ.counting O') a e fun _ _ => trivial
  have c : asked (t (Hasher.oracle O') oracleTr) = asked (t (Hasher.oracle O') δ.asking) :=
    (asked_calls _).symm.trans ((congrArg asked c).trans (asked_calls _))
  obtain ⟨_, -, -, x⟩ := tw (δ.agreeing O O') a e (c ▸ h)
  obtain ⟨_, -, -, y⟩ := tw (δ.agreeing O' O') a e fun _ _ => rfl
  exact (hd O).others.symm.trans ((x.trans y.symm).trans (hd O').others)

end Sylvanite.Leak
