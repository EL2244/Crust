import Moulin.Proof.Chain.DitherEval
import Moulin.Proof.Signer.U.EndBase
import Moulin.Proof.Signer.U.EndFresh
open Common Shared.Gauss
noncomputable section
namespace Moulin.Proof.Firm.End
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss (Key)
open Shared.Gauss.Core (support_fixed)
attribute [local irreducible] least moved first
variable {α β : Type} (G : Bytes → Out) (nu : Key)

def hashAt (y : Bytes) : Common.P Out := call (route nu y)
def freshAt (a : Side) : Common.P Out := call (standIn nu a.1 ++ w1Encode a.2)
def Always (p : Common.P α) (E : α → Prop) : Prop := ∀ a ∈ (fixed G p).support, E a
variable {G}
theorem always_bind {p : Common.P α} {f : α → Common.P β} {E} (h : ∀ a ∈ (fixed G p).support, Always G (f a) E) : Always G (p >>= f) E :=
  fun b hb => by
    rw [Hop.fixed_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨a, ha, hb⟩ := hb
    exact h a ha b hb
theorem always_pure {a : α} {E : α → Prop} (h : E a) : Always G (pure a) E := fun _ hb =>
  (PMF.mem_support_pure_iff _ _).1 hb ▸ h
variable (G)
def Sampled (r : Row) (A : Mat) (aw : Fin 768 → Fp) (sh : Digits) (z : Option Kept) : Prop := ∀ k ∈ z, ∀ j a, k.marks j = some a →
  k.o j = G (standIn nu a ++ w1Encode (bucket (moved A (digits k.w aw sh) (least r A (digits k.w aw sh) j))))
theorem round_sampled (r A T τ aw sh set acc k) :
    Always G (round (hashAt nu) (freshAt nu) r A T τ aw sh set acc k) (Sampled G nu r A aw sh) := by
  refine always_bind fun J _ => always_bind fun v _ => always_bind fun b _ => always_bind fun Z _ => always_bind fun w _ =>
    always_bind fun o ho => always_bind fun c _ => always_pure fun y hy j a e => ?_
  rw [Dither.fixed_each G fun _ => rfl, PMF.mem_support_pure_iff] at ho
  split_ifs at hy <;> cases hy
  dsimp only at e ⊢
  split_ifs at e with ne
  cases e
  refine Eq.trans ?_ (congrFun ho j)
  cases J with
  | none => rfl
  | some i => exact update_of_ne (fun u => ne (congrArg some u.symm)) v o
theorem again_always {f : ℕ → Common.P (Option α)} {E} (none' : E none) (h : ∀ k, Always G (f k) E) (n k) : Always G (again f n k) E := by
  induction n generalizing k with
  | zero => exact always_pure none'
  | succ n ih => exact always_bind fun
    | some y, hy => always_pure (h k _ hy)
    | none, _ => ih _
def Cell (y : Bytes) (v : Option Out) (m : Option Slot) : Prop := (v ≠ none → y.length = 832) ∧
  ∀ a, m = some a → ∃ mu w, mu.length = 64 ∧ y = mu ++ w1Encode w ∧ v = some (G (standIn nu a ++ w1Encode w))
theorem put_both {ι : Type} {i i' : DecidableEq Bytes} {E : Bytes → Option Out → Option Slot → Prop} {y : ι → Bytes}
    {o : ι → Out} {v : ι → Option Slot}
    (w : ∀ j, E (y j) (some (o j)) (v j)) (L : List ι) {set : Cover} {marks : Marks} (h : ∀ x, E x (set x) (marks x)) (x) :
    E x (L.foldl (fun T j => @update _ _ i T (y j) (some (o j))) set x) (L.foldl (fun T j => @update _ _ i' T (y j) (v j)) marks x) := by
  induction L generalizing set marks with
  | nil => exact h x
  | cons j L ih =>
    refine ih fun x => ?_
    beta_reduce
    by_cases e : x = y j
    · subst e; rw [put_at, put_at]; exact w j
    · rw [put_off e, put_off e]; exact h x
def Marked (A : Mat) (t : Vec 6 Fq) (s : State × Marks) : Prop := s.1.A = A ∧ s.1.T = t ∧ ∀ y, Cell G nu y (s.1.set y) (s.2 y)
theorem looping_marked (C : Caps) {A t} (x) {s} (h : Marked G nu A t s) :
    Always G (looping C (hashAt nu) (freshAt nu) x s) fun y => Marked G nu A t y.2 := by
  by_cases o : Other x
  · rw [looping_other _ _ C o]
    refine always_bind fun y hy => always_pure ?_
    have a := support_fixed G (Core.leaves_via _ (reply_keeps (early C) x s.1)) y hy
    have b := support_fixed G (Core.leaves_via _ (other_keeps C o s.1)) y hy
    exact ⟨a.1.trans h.1, a.2.trans h.2.1, fun z => b.1 ▸ h.2.2 z⟩
  rcases x with _ | _ | _ | ⟨no, i, m, aw, sh⟩ | _ | _ <;> try exact (o trivial).elim
  obtain ⟨s, marks⟩ := s
  simp only [looping]
  split
  · split_ifs
    · refine always_bind fun mu hm => always_bind fun gv _ => always_bind fun acc _ => always_bind fun z hz => always_pure ?_
      have len := support_fixed G (leaves_digest ..) mu hm
      have k := again_always G nofun (round_sampled G nu _ _ _ _ _ _ _ _) _ _ z hz
      cases z with
      | none => exact h
      | some z =>
        refine ⟨h.1, h.2.1, put_both (fun j => ⟨fun _ => ?_, fun a e => ⟨mu, _, len, rfl, congrArg some (k z rfl j a e)⟩⟩) _ h.2.2⟩
        rw [points, List.length_append, len, length_w1Encode]
    · exact always_pure h
  · exact always_pure h

def place : Bytes ⊕ Side → Bytes | .inl y => route nu y | .inr a => standIn nu a.1 ++ w1Encode a.2
theorem length_standIn (a) : (standIn nu a).length = 64 := by
  rw [standIn, List.length_append, List.length_ofFn, bitPack_length]
theorem route_ne (y a) : route nu y ≠ standIn nu a.1 ++ w1Encode (Prod.snd a) := fun e => by
  have l : (route nu y).length = 832 := by rw [e, List.length_append, length_standIn, length_w1Encode]
  unfold route at e l
  split_ifs at e l with h
  · refine (h.resolve_left (by omega)).2 ?_
    rw [e, standIn, List.append_assoc, List.take_left' List.length_ofFn]
  · rw [List.length_append, List.length_replicate] at l; omega
theorem place_injective : Injective (place nu) := by
  rintro (y | a) (y' | a') e
  · have l := congrArg List.length e
    simp only [place, route] at e l
    split_ifs at e l with h h' h'
    · exact congrArg _ e
    · rw [List.length_append, List.length_replicate] at l; omega
    · rw [List.length_append, List.length_replicate] at l; omega
    · exact congrArg _ (List.append_cancel_left e)
  · exact (route_ne nu y a' e).elim
  · exact (route_ne nu y' a e.symm).elim
  · obtain ⟨b, c⟩ := List.append_inj e ((length_standIn ..).trans (length_standIn ..).symm)
    have := bitPack_inj (b := 256) (by norm_num) (fun _ => a.1.2) (fun _ => a'.1.2) (List.append_cancel_left b)
    exact congrArg _ (Prod.ext (Fin.ext (congrFun this 0)) (w1_inj c))
end Moulin.Proof.Firm.End
