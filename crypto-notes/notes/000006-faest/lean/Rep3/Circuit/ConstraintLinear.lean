import Faest.Spec.Constraints
/-! The linear steps of the constraints preserve any property that the linear operations preserve. -/
namespace Faest.Rep3.Constraint
variable {n : Nat} {Z α β γ : Type}

structure Closed (z : ZK n Z) (P : Z → Prop) : Prop where
  add : ∀ {a b}, P a → P b → P (z.A.add a b)
  smul : ∀ {a} c, P a → P (z.A.smul c a)
  addc : ∀ {a} c, P a → P (z.A.addc a c)
  cbit : ∀ b, P (z.cbit b)

structure Eight (P : Z → Prop) (x : Byte Z) : Prop where
  (b0 : P x.b0) (b1 : P x.b1) (b2 : P x.b2) (b3 : P x.b3) (b4 : P x.b4) (b5 : P x.b5) (b6 : P x.b6) (b7 : P x.b7)

def Every (P : α → Prop) (l : List α) : Prop := ∀ x ∈ l, P x

namespace Every
variable {P : α → Prop} {l m : List α}
theorem nil : Every P [] := nofun
theorem cons {a} (h : P a) (k : Every P l) : Every P (a :: l) := List.forall_mem_cons.2 ⟨h, k⟩
theorem append (h : Every P l) (k : Every P m) : Every P (l ++ m) := List.forall_mem_append.2 ⟨h, k⟩
theorem take (h : Every P l) (k) : Every P (l.take k) := fun x hx => h x (List.mem_of_mem_take hx)
theorem drop (h : Every P l) (k) : Every P (l.drop k) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem word (h : Every P l) (j) : Every P (word l j) := (h.drop _).take _
theorem rotWord (h : Every P l) : Every P (rotWord l) := (h.drop _).append (h.take _)
theorem roundKey (h : Every P l) (N j) : Every P (roundKey N l j) := (h.drop _).take _
theorem getD (h : Every P l) {d} (hd : P d) (i) : P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact hd
  | some x => exact h x (List.mem_of_getElem? e)
theorem map {l : List β} {f : β → α} (h : ∀ x ∈ l, P (f x)) : Every P (l.map f) := List.forall_mem_map.2 h
theorem tab {f : Nat → α} {k} (h : ∀ i, P (f i)) : Every P (tab k f) := map fun i _ => h i
theorem flatten {l : List (List α)} (h : Every (Every P) l) : Every P l.flatten := fun x hx =>
  have ⟨m, a, b⟩ := List.mem_flatten.1 hx; h m a x b
theorem zipWith {Q : β → Prop} {S : γ → Prop} {m : List β} {f : α → β → γ} (h : Every P l) (k : Every Q m)
    (hf : ∀ {a b}, P a → Q b → S (f a b)) : Every S (List.zipWith f l m) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [List.getElem_zipWith]; exact hf (h _ (List.getElem_mem _)) (k _ (List.getElem_mem _))
end Every

namespace Closed
variable {z : ZK n Z} {P : Z → Prop} (h : Closed z P) {x y : Byte Z} {l m i o w k : List (Byte Z)} (p : OWF)
include h

local macro "linear" h:ident : tactic => `(tactic| repeat' with_reducible first
  | assumption | apply Closed.add $h | apply Closed.smul $h | apply Closed.addc $h | apply Closed.cbit $h)

theorem cbyte (c) : Eight P (z.cbyte c) := by constructor <;> exact h.cbit _
theorem z8 : Eight P z.z8 := h.cbyte 0
theorem addByte (a : Eight P x) (b : Eight P y) : Eight P (z.addByte x y) := by
  cases a; cases b; constructor <;> dsimp only [ZK.addByte, Byte.zipWith] <;> linear h
theorem addBits (a : Every (Eight P) l) (b : Every (Eight P) m) : Every (Eight P) (z.addBits l m) := a.zipWith b h.addByte
theorem byteCombine (a : Eight P x) : P (z.byteCombine x) := by cases a; dsimp only [ZK.byteCombine]; linear h
theorem squareBits (a : Eight P x) : Eight P (z.squareBits x) := by cases a; constructor <;> dsimp only [ZK.squareBits] <;> linear h
theorem squareAndCombine (a : Eight P x) : P (z.squareAndCombine x) := h.byteCombine (h.squareBits a)
theorem conjugates (a : Eight P x) : Eight P (z.conjugates x) := by
  constructor <;> dsimp only [ZK.conjugates] <;> apply h.byteCombine <;> repeat with_reducible first | assumption | apply h.squareBits
theorem inverseAffine (a : Eight P x) : Eight P (z.inverseAffine x) := by
  cases a; constructor <;> dsimp only [ZK.inverseAffine] <;> linear h
theorem xtimeBits (a : Eight P x) : Eight P (z.xtimeBits x) := by cases a; constructor <;> dsimp only [ZK.xtimeBits] <;> linear h

theorem mixColumnsBytes {s} (a : Every P s) (N) : Every P (z.mixColumnsBytes N s) := by
  refine .flatten (.tab fun c => .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;> linear h <;> exact a.getD (h.cbit _) _

theorem bitwiseMixColumns (a : Every (Eight P) l) (N) : Every (Eight P) (z.bitwiseMixColumns N l) := by
  refine .flatten (.tab fun c => .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;>
    repeat' with_reducible first | apply h.addByte | apply h.xtimeBits | exact a.getD h.z8 _

theorem keyExpFwd (a : Every (Eight P) w) : Every (Eight P) (z.keyExpFwd p w) := by
  refine List.foldlRecOn (motive := fun r : _ × Nat => Every (Eight P) r.1) _ _ (a.take _) fun r hr j _ => ?_
  dsimp only; split
  · exact hr.append (a.word _)
  · exact hr.append (h.addBits (hr.word _) (hr.word _))

theorem keyExpBkwd (a : Every (Eight P) l) (b : Every (Eight P) k) : Every (Eight P) (z.keyExpBkwd p l k) := by
  refine .tab fun j => h.inverseAffine ?_
  have t := h.addByte (a.getD h.z8 j) (b.getD h.z8 (4 * (p.step * (j / 4)) + j % 4))
  split
  · cases t; constructor <;> dsimp only [Byte.zipWith] <;> linear h
  · exact t

theorem encMid (ho : Every (Eight P) o) (hw : Every (Eight P) w) (hk : Every (Eight P) k) (r) : Every (Eight P) (z.encMid p o w k r) := by
  unfold ZK.encMid; split
  · exact h.addBits ho (hk.roundKey _ _)
  · exact hw.roundKey _ _

theorem encState (hi : Every (Eight P) i) (ho : Every (Eight P) o) (hw : Every (Eight P) w) (hk : Every (Eight P) k) :
    ∀ r, Every (Eight P) (z.encState p i o w k r)
  | 0 => h.addBits hi (hk.roundKey _ _)
  | r + 1 => h.addBits (h.bitwiseMixColumns (h.encMid p ho hw hk r) _) (hk.roundKey _ _)

theorem groupBytes {m : Nat} {f : Fin m → Z} (hf : ∀ i, P (f i)) : Every (Eight P) (z.groupBytes (Vector.ofFn f)) := by
  have this (j : Nat) : P ((Vector.ofFn f).getD j z.z1) := by by_cases c : j < m <;> simp [Vector.getD, c, hf, ZK.z1, h.cbit]
  exact .tab fun i => by constructor <;> exact this _

end Closed
end Faest.Rep3.Constraint
