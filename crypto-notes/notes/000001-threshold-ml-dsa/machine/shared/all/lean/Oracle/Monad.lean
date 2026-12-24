import Lang.Eval
import Calls.AskAll
import Model.PF.Prod
import Model.PF.FilterB
/-! Laws of programs; calls of the hash functions as lists of points. -/
namespace Threshold.Orc
open Skel Skel.Prog Skel.Dist
open E2E (Y bytesOf)
open Vecs (askAll)
variable {Q A Q' α β γ : Type}

theorem ret_bind (a : α) (f : α → Prog Q A β) : (Prog.ret a).bind f = f a := rfl
theorem ask_bind (q : Q) (k : A → Prog Q A α) (f : α → Prog Q A β) : (Prog.ask q k).bind f = .ask q fun a => (k a).bind f := rfl
theorem bind_bind (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (T.bind f).bind g = T.bind fun a => (f a).bind g := bind_assoc' T f g
theorem map_bind' (T : Prog Q A α) (f : α → β) (g : β → Prog Q A γ) : (T.map f).bind g = T.bind fun a => g (f a) := bind_bind ..
theorem bind_map' (T : Prog Q A α) (f : α → Prog Q A β) (g : β → γ) : (T.bind f).map g = T.bind fun a => (f a).map g := bind_bind ..
theorem map_map' (T : Prog Q A α) (f : α → β) (g : β → γ) : (T.map f).map g = T.map fun a => g (f a) := bind_bind ..
theorem pure_eq (a : α) : (pure a : Prog Q A α) = .ret a := rfl
theorem bind_eq (T : Prog Q A α) (f : α → Prog Q A β) : T >>= f = T.bind f := rfl
theorem mapM_cons' (f : α → Prog Q A β) (a : α) (l : List α) :
    (a :: l).mapM f = (f a).bind fun b => (l.mapM f).map (b :: ·) := List.mapM_cons ..
theorem mapM_ask (e : α → Q) (l : List α) : l.mapM (fun a => (Prog.ask (e a) .ret : Prog Q A A)) = askAll (l.map e) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [mapM_cons', ih]; rfl
/-- The first k chunks of the output of d on x. -/
def pts (d : Dom) (x : Bytes) (k : Nat) : List XQ := (List.range k).map fun j => (d, x, j)
/-- The first n bytes of a list of chunks. -/
def join (n : Nat) (ys : List Y) : Bytes := (ys.flatMap bytesOf).take n
theorem hash_eq (d : Dom) (x : Bytes) (n : Nat) : hash d x n = (askAll (pts d x ((n + 63) / 64))).map (join n) := by
  unfold hash xof pts
  rw [← mapM_ask]; rfl
theorem hash_short (d : Dom) (x : Bytes) {n : Nat} (h0 : 0 < n) (h : n ≤ 64) :
    hash d x n = .ask (d, x, 0) fun y => .ret ((bytesOf y).take n) := by
  rw [hash_eq, show (n + 63) / 64 = 1 by omega]
  exact congrArg (Prog.ask (d, x, 0)) (funext fun y => congrArg Prog.ret (by simp [join]))
theorem hash_64 (d : Dom) (x : Bytes) : hash d x 64 = .ask (d, x, 0) fun y => .ret (bytesOf y) := by
  rw [hash_short d x (by decide) (Nat.le_refl _)]
  exact congrArg _ (funext fun y => by rw [List.take_of_length_le (Nat.le_of_eq (E2E.PF.bytesOf_length y))])
theorem length_pts (d : Dom) (x : Bytes) (k : Nat) : (pts d x k).length = k := by simp [pts]
theorem mem_pts {d : Dom} {x : Bytes} {k : Nat} {p : XQ} : p ∈ pts d x k ↔ p.1 = d ∧ p.2.1 = x ∧ p.2.2 < k := by
  obtain ⟨a, b, c⟩ := p
  simp only [pts, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨j, h, e⟩ => ⟨e.1.symm, e.2.1.symm, e.2.2 ▸ h⟩, fun h => ⟨c, h.2.2, h.1.symm, h.2.1.symm, rfl⟩⟩
theorem nodup_pts (d : Dom) (x : Bytes) (k : Nat) : (pts d x k).Nodup :=
  List.Pairwise.map _ (fun _ _ h e => h (congrArg (·.2.2) e)) List.nodup_range

theorem budget_map {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) (f : α → β) : Budget c (T.map f) n :=
  h.bind (m := 0) fun _ => trivial
theorem budget_mapM {c : Q → Nat} {f : α → Prog Q A β} {k : Nat} (h : ∀ a, Budget c (f a) k) (l : List α) :
    Budget c (l.mapM f) (k * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [mapM_cons']
    exact ((h a).bind fun b => budget_map ih _).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
theorem budget_askAll (l : List Q) : Budget (fun _ => 1) (askAll l : Prog Q A _) l.length := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨by simp, fun y => budget_map ih _⟩
theorem budget_hash (d : Dom) (x : Bytes) (n : Nat) : Budget (fun _ => 1) (hash d x n) ((n + 63) / 64) := by
  rw [hash_eq]
  have := budget_askAll (A := Y) (pts d x ((n + 63) / 64))
  rw [length_pts] at this
  exact budget_map this _
end Threshold.Orc
