import Lang.LinkDef
import Lang.KeccakProof
import Lang.Types
/-! The procedure for an input of k parts computes the stream, passes the check and calls no oracle. -/
namespace Threshold.Lang
open Kp Threshold.Keccak
variable {O : Oracle} {tr : Events}

theorem getD_last (bs : List Vec) (y A : Vec) : (bs ++ [y, A]).getD (bs.length + 1) #[] = A := by simp
theorem getD_out (bs : List Vec) (y A : Vec) : (bs ++ [y, A]).getD bs.length #[] = y := by simp
theorem set_last (bs : List Vec) (y A B : Vec) : (bs ++ [y, A]).set (bs.length + 1) B = bs ++ [y, B] := by simp
theorem set_out (bs : List Vec) (y A z : Vec) : (bs ++ [y, A]).set bs.length z = bs ++ [z, A] := by simp
theorem domRate_eq (d : Dom) : domRate d = rate d := by cases d <;> rfl
theorem domSuffix_eq (d : Dom) : domSuffix d = suffix d := by cases d <;> rfl
theorem rate_le (d : Dom) : 0 < rate d ∧ rate d ≤ 200 := by cases d <;> decide

theorem absorbs_wp (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) (n j p : Nat) (A : Vec) (hj : j + n = bs.length)
    (hA : A.size = 25) (hp : p < rate d) :
    wp O (absorbs d bs.length n j) [p] (bs ++ [y, A]) tr (fun _ as tr' => tr' = tr ∧ as.getD bs.length #[] =
      ((List.range y.size).map fun i => byte (Nat.repeat f (i / rate d + 1)
        (close (rate d) (suffix d) (feed (rate d) (A, p) ((bs.drop j).flatMap (·.toList))))) (i % rate d)).toArray) fun _ => False := by
  induction n generalizing j p A with
  | zero =>
    have e : bs.drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [e]
    refine wp_call (p := sponge_squeeze) (rs := [⟨bs.length + 1, 0, 25⟩, ⟨bs.length, 0, y.size⟩]) rfl rfl
      (.cons (Val.var rfl) (.cons Val.lit (.cons Val.lit .nil)))
      (.cons (Reg.all (getD_last ..) hA Val.lit (Val.len (getD_last ..) hA))
        (.cons (Reg.all (getD_out ..) rfl Val.lit (Val.len (getD_out ..) rfl)) .nil))
      (.fix rfl rfl (.any rfl .nil))
      (sponge_squeeze_does hA (domRate_eq d ▸ hp) (domRate_eq d ▸ (rate_le d).2) hy) ?_
    intro B hB z hz r h
    refine ⟨rfl, ?_⟩
    show (((bs ++ [y, A]).set (bs.length + 1) _).set bs.length (splice (List.getD _ bs.length #[]) 0 z)).getD bs.length #[] = _
    rw [set_last, getD_out, set_out, getD_out, splice_all rfl hz, ← domRate_eq, ← domSuffix_eq]
    exact h
  | succ n ih =>
    have hlt : j < bs.length := by omega
    have hm : (bs ++ [y, A]).getD j #[] = bs[j] := by simp [List.getElem?_append_left hlt, hlt]
    refine wp_seq (wp_call (p := sponge_absorb) (rs := [⟨bs.length + 1, 0, 25⟩, ⟨j, 0, bs[j].size⟩]) rfl rfl
      (.cons (Val.var rfl) (.cons Val.lit .nil))
      (.cons (Reg.all (getD_last ..) hA Val.lit (Val.len (getD_last ..) hA))
        (.cons (Reg.all hm rfl Val.lit (Val.len hm rfl)) .nil))
      (.fix rfl rfl (.any rfl .nil))
      (sponge_absorb_does hA (domRate_eq d ▸ hp) (domRate_eq d ▸ (rate_le d).2)) ?_)
    intro B hB r h
    show wp O _ [r] ((bs ++ [y, A]).set (bs.length + 1) (splice (List.getD _ (bs.length + 1) #[]) 0 B)) tr _ _
    rw [set_last, getD_last, splice_all hA hB, List.drop_eq_getElem_cons hlt, List.flatMap_cons, feed_append]
    have h' : (B, r) = feed (rate d) (A, p) bs[j].toList := domRate_eq d ▸ h
    rw [← h']
    refine ih (j + 1) r B (by omega) hB ?_
    have := feed_pos (rate := rate d) (A, p) bs[j].toList hp
    rw [← h'] at this
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq this) (Nat.mod_lt _ (rate_le d).1)

theorem hasher_wp (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    wp O (hasher d bs.length).body [0] (bs ++ [y, zeros 25]) tr (fun _ as tr' => tr' = tr ∧
      as.getD bs.length #[] = (stream keccakOracle d (bs.flatMap (·.toList)) y.size).toArray) fun _ => False := by
  rw [oracle_stream]
  have hs : Keccak.stream d (bs.flatMap (·.toList)) = _ := funext (stream_eq d _)
  rw [hs]
  refine wp_seq (wp_set Val.lit ?_)
  show wp O _ [0] _ _ _ _
  split
  · rename_i e
    subst e
    refine wp_seq (wp_call (p := sponge_start) (rs := [⟨bs.length + 1, 0, 25⟩]) rfl rfl .nil
      (.cons (Reg.all (getD_last ..) size_zeros Val.lit (Val.len (getD_last ..) size_zeros)) .nil) (.fix rfl rfl .nil)
      (sponge_start_does size_zeros) ?_)
    intro B hB r h
    show wp O _ [0] ((bs ++ [y, zeros 25]).set (bs.length + 1) (splice (List.getD _ (bs.length + 1) #[]) 0 B)) tr _ _
    rw [set_last, getD_last, splice_all size_zeros hB]
    have h' : B = start .cshake := h
    rw [← h']
    exact absorbs_wp .cshake bs y hy _ 0 0 B (by omega) hB (by decide)
  · rename_i e
    have : start d = zeros 25 := by
      cases d
      · rfl
      · rfl
      · exact absurd rfl e
    rw [this]
    exact absorbs_wp d bs y hy _ 0 0 _ (by omega) size_zeros (rate_le d).1

theorem level_any (ls : List Lab) (h : ∀ l ∈ ls, l = .any) (j : Nat) (hj : j < ls.length) : level true ls j = true := by
  have e : ∀ l, level true l j = decide (mask true l / 2 ^ j % 2 = 1) := fun l => by
    show Nat.beq ((mask true l >>> j) &&& 1) 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff]; simp
  rw [e, decide_eq_true_eq]
  clear e
  induction ls generalizing j with
  | nil => cases hj
  | cons l ls ih =>
    rw [h l (List.mem_cons_self ..)]
    show (2 * mask true ls + 1) / 2 ^ j % 2 = 1
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j), ← Nat.div_div_eq_div_mul, show (2 * mask true ls + 1) / 2 = mask true ls by omega]
      exact ih (fun l hl => h l (List.mem_cons_of_mem _ hl)) j (Nat.lt_of_succ_lt_succ hj)

theorem hasher_arr (d : Dom) (k j : Nat) (hj : j < k + 2) : ((hasher d k).head.env true).arr j = true :=
  level_any _ (by simp [hasher]; rintro l (⟨_, _, rfl⟩ | rfl) <;> rfl) j (by simpa [hasher] using hj)

theorem start_ok : sponge_start.body.ok (sponge_start.head.env true) = true := by decide +kernel
theorem absorb_ok : sponge_absorb.body.ok (sponge_absorb.head.env true) = true := by decide +kernel
theorem squeeze_ok : sponge_squeeze.body.ok (sponge_squeeze.head.env true) = true := by decide +kernel

theorem ok_call {Γ : Levels} {h : Head} {body : Stmt} {res : Expr} {x : Option Nat} {args : List Expr} {arrs : List Slice}
    (h1 : (anyVar Γ h.vars args || anyArr Γ h.params arrs) = true) (h2 : callOk Γ (h.env true) h res x args arrs = true)
    (h3 : body.ok (h.env true) = true) : (Stmt.call h body res x args arrs).ok Γ = true := by
  simp only [Stmt.ok, h1, h2, h3, cond_true, Bool.and_self]

theorem any_first {Γ : Levels} {vs es p ps x xs} (hp : p.lab = .any) (hx : Γ.arr x.a = true) :
    (anyVar Γ vs es || anyArr Γ (p :: ps) (x :: xs)) = true := by simp [anyArr, hp, hx]
theorem arrsOut_of {Γ Δ : Levels} : ∀ {j ps xs}, (∀ x ∈ xs, Γ.arr x.a = true) → arrsOut Γ Δ j ps xs = true
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | _, _ :: _, x :: _, h => by
    simp only [arrsOut, h x (List.mem_cons_self ..), Bool.or_true, Bool.true_and]
    exact arrsOut_of fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem absorbs_ok (d : Dom) (k n j : Nat) (hj : j + n = k) {a : Nat → Bool} (ha : ∀ i, i < k + 2 → a i = true) :
    (absorbs d k n j).ok ⟨level true [.pub], a⟩ = true := by
  induction n generalizing j with
  | zero =>
    refine ok_call (any_first rfl (ha _ (Nat.lt_succ_self _))) ?_ squeeze_ok
    unfold callOk
    rw [arrsOut_of (by simp [whole, ha])]
    show (true && ((!a (k + 1) || true) && ((!a k || true) && true)) && true && true) = true
    simp
  | succ n ih =>
    refine Bool.and_eq_true_iff.2 ⟨ok_call (any_first rfl (ha _ (Nat.lt_succ_self _))) ?_ absorb_ok, ih _ (by omega)⟩
    unfold callOk
    rw [arrsOut_of (by simp [whole, ha, ha j (by omega)])]
    show (true && ((!a (k + 1) || true) && ((!a j || true) && true)) && true && true) = true
    simp

theorem hasher_checked (d : Dom) (k : Nat) : (hasher d k).checked = true := by
  have ha := hasher_arr d k
  show Stmt.ok _ ⟨level true [.pub], ((hasher d k).head.env true).arr⟩ = true
  generalize ((hasher d k).head.env true).arr = a at ha
  refine Bool.and_eq_true_iff.2 ⟨rfl, ?_⟩
  split
  · refine Bool.and_eq_true_iff.2 ⟨ok_call (any_first rfl (ha _ (Nat.lt_succ_self _))) ?_ start_ok, absorbs_ok _ _ _ _ (Nat.zero_add _) ha⟩
    unfold callOk
    rw [arrsOut_of (by simp [whole, ha])]
    show (true && ((!a (k + 1) || true) && true) && true && true) = true
    simp
  · exact absorbs_ok _ _ _ _ (Nat.zero_add _) ha

/-- No xof. -/
def Stmt.plain : Stmt → Bool
  | .seq a b | .ite _ a b => a.plain && b.plain
  | .for _ _ _ b | .call _ b .. => b.plain
  | .xof .. => false
  | _ => true

theorem exec_plain {m : Type → Type} [Monad m] (ask ask' : XQ → m Chunk) (emit : Ev Store → m Unit) (c : Stmt) (h : c.plain = true) :
    exec ask emit c = exec ask' emit c := by
  induction c with
  | seq a b iha ihb =>
    simp only [Stmt.plain, Bool.and_eq_true] at h; funext s; simp only [exec, iha h.1, ihb h.2]
  | ite c a b iha ihb =>
    simp only [Stmt.plain, Bool.and_eq_true] at h; funext s; simp only [exec, iha h.1, ihb h.2]
  | «for» i lo hi b ih => funext s; simp only [exec, ih h]
  | call g b res x args arrs ih => funext s; simp only [exec, ih h]
  | xof => cases h
  | _ => rfl

theorem start_plain : sponge_start.body.plain = true := by decide +kernel
theorem absorb_plain : sponge_absorb.body.plain = true := by decide +kernel
theorem squeeze_plain : sponge_squeeze.body.plain = true := by decide +kernel

theorem absorbs_plain (d : Dom) (k n j : Nat) : (absorbs d k n j).plain = true := by
  induction n generalizing j with
  | zero => exact squeeze_plain
  | succ n ih => exact Bool.and_eq_true_iff.2 ⟨absorb_plain, ih _⟩

theorem hasher_plain (d : Dom) (k : Nat) : (hasher d k).body.plain = true := by
  refine Bool.and_eq_true_iff.2 ⟨rfl, ?_⟩
  split
  · exact Bool.and_eq_true_iff.2 ⟨start_plain, absorbs_plain ..⟩
  · exact absorbs_plain ..

end Threshold.Lang
