import Sylvanite.Proof.Math.Passwords.Enc
import Sylvanite.Proof.Math.Oracle.Basic
/-! The values of the hashing parties under a fixed hash function, for any handler that answers from it. -/
namespace Sylvanite.Pw
open Final
variable {K St SK α β σ : Type} (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes)

def hashF (n : ℕ) (l : String) (fs : List Bytes) : Bytes := first n (f (frame l fs))
def padF (l : String) (fs : List Bytes) (n : ℕ) : Bytes :=
  ((List.range ((n + 135) / 136)).map fun i => hashF f 136 l (fs ++ [le64 i])).flatten
def maskF (l : String) (fs : List Bytes) (d : Bytes) : Bytes := xor d (padF f l fs d.length)
def rwF (c : Stretch) (kref tag x y : Bytes) : Bytes :=
  let salt := hashF f 32 "salt" [kref, tag]
  hashF f num(digestBytes) "rw" [kref, tag, c.bytes, salt, x, y, hard c salt y]
/-- The envelope with a given nonce. -/
def encloseF (key : Bytes) (ctx : List Bytes) (secret nonce : Bytes) : Bytes :=
  let head := nonce ++ maskF f "envelope pad" [key, nonce] secret
  head ++ hashF f num(digestBytes) "envelope tag" (key :: head :: ctx)
def discloseF (key : Bytes) (ctx : List Bytes) (e : Bytes) : Except Err Bytes :=
  if e.length = num(64 + digestBytes) ∧ hashF f num(digestBytes) "envelope tag" (key :: e.take 64 :: ctx) = e.drop 64 then
    .ok (maskF f "envelope pad" [key, e.take 32] ((e.drop 32).take 32)) else .error .denied

theorem length_hashF {n} (h : n ≤ 136) (l fs) : (hashF f n l fs).length = n := first_length h _
theorem le_length_padF (l fs n) : n ≤ (padF f l fs n).length := by
  simp only [padF, List.length_flatten, List.map_map, Function.comp_def, length_hashF f le_rfl,
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega
@[simp] theorem length_maskF (l fs d) : (maskF f l fs d).length = d.length := by
  rw [maskF, xor_length, min_eq_left (le_length_padF ..)]
@[simp] theorem maskF_maskF (l fs d) : maskF f l fs (maskF f l fs d) = d := by
  rw [maskF, length_maskF, maskF, xor_cancel (le_length_padF ..)]
/-- Up to 136 bytes take one block. -/
theorem maskF_short {l fs} {d : Bytes} (h0 : 0 < d.length) (h : d.length ≤ 136) :
    maskF f l fs d = xor d (hashF f 136 l (fs ++ [le64 0])) := by
  have : (d.length + 135) / 136 = 1 := by omega
  simp [maskF, padF, this]
@[simp] theorem length_rwF (c k t x y) : (rwF f hard c k t x y).length = num(digestBytes) := length_hashF f (by decide) ..
theorem length_encloseF (k c s n) : (encloseF f k c s n).length = n.length + s.length + num(digestBytes) := by
  simp [encloseF, length_hashF f (show num(digestBytes) ≤ 136 by decide), add_assoc]
theorem discloseF_encloseF (k c) {s n : Bytes} (hs : s.length = 32) (hn : n.length = 32) :
    discloseF f k c (encloseF f k c s n) = .ok s := by
  have h64 : (n ++ maskF f "envelope pad" [k, n] s).length = 64 := by simp [hs, hn]
  have hm : (maskF f "envelope pad" [k, n] s).length = 32 := by simp [hs]
  rw [discloseF, if_pos ⟨by rw [length_encloseF, hs, hn], by
    simp only [encloseF, List.take_left' h64, List.drop_left' h64]⟩]
  simp only [encloseF, List.append_assoc, List.take_left' hn, List.drop_left' hn, List.take_left' hm, maskF_maskF]
theorem length_discloseF {k c e s} (h : discloseF f k c e = .ok s) : s.length = 32 := by
  unfold discloseF at h
  split_ifs at h with e
  cases h; simp [e.1]

/-- The law of a party's result and the handler's state. -/
noncomputable abbrev Party.exec (h : ∀ q : Call K St SK, σ → PMF (q.Ans × σ)) (c : Party K St SK α) (t : σ) :
    PMF (Except Err α × σ) := Comp.run h c.run t

section
variable (h : ∀ q : Call K St SK, σ → PMF (q.Ans × σ)) (t : σ)
@[simp] theorem exec_pure (a : α) : (pure a : Party K St SK α).exec h t = PMF.pure (.ok a, t) := rfl
@[simp] theorem exec_throw (e) : (throw e : Party K St SK α).exec h t = PMF.pure (.error e, t) := rfl
@[simp] theorem exec_lift (x : Except Err α) : (lift x : Party K St SK α).exec h t = PMF.pure (x, t) := rfl
theorem exec_bind (c : Party K St SK α) (k : α → Party K St SK β) : (c >>= k).exec h t =
    (c.exec h t).bind fun o => match o.1 with
      | .ok a => (k a).exec h o.2
      | .error e => PMF.pure (.error e, o.2) := by
  refine (Comp.run_bind ..).trans (congrArg _ (funext fun o => ?_))
  rcases o with ⟨_ | _, _⟩ <;> rfl
theorem exec_bind_ok {c : Party K St SK α} {a t'} (e : c.exec h t = PMF.pure (.ok a, t'))
    (k : α → Party K St SK β) : (c >>= k).exec h t = (k a).exec h t' := by rw [exec_bind, e, PMF.pure_bind]
theorem exec_map (g : α → β) (c : Party K St SK α) :
    (g <$> c).exec h t = (c.exec h t).map fun o => (o.1.map g, o.2) := by
  rw [map_eq_pure_bind, exec_bind, PMF.map]
  refine congrArg _ (funext fun o => ?_)
  rcases o with ⟨_ | _, _⟩ <;> rfl
theorem exec_call (q : Call K St SK) : (call q).exec h t = (h q t).map fun o => (.ok o.1, o.2) := by
  simp [Party.exec, call, ExceptT.lift, ExceptT.run, ExceptT.mk]
end

end Sylvanite.Pw
