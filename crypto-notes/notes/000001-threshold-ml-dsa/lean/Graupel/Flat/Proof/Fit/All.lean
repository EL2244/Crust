import Graupel.Flat.Proof.Fit.Lock
import Graupel.Flat.Proof.Fit.Rare
import Graupel.Flat.Proof.Fit.Sums
/-! # Flat Graupel: the shifts of all five sums lie under their caps -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Shift

namespace Shift
variable (E : Evaluator) (T : Table) (b : E.Block) (k : Fin 7) (S : Finset Party) (j : Party) (x : RQ)
theorem key_eq : keyValues E b k S j x = keyOf E b k (piece S j x) := rfl
theorem nonce_eq : nonceValues E T b k S j x = nonceOf E T b k (piece S j x) := by
  simp only [nonceValues, nonceOf, key_eq, piece]
theorem value_eq (ct) : valueValues S j x ct = valueOf (piece S j x) ct := rfl
theorem unlock_eq : unlockValues E b k S j x = unlockOf E b k (piece S j x) := rfl
theorem response_eq (c) : responseValues E T b k S j x c = responseOf E T b k (piece S j x) c := by
  unfold responseValues responseOf; rw [unlock_eq]; rfl
theorem lock_eq (B X ct) : lockValues E b k S j x B X ct = lockOf E b k (piece S j x) #S B X ct := by
  unfold lockValues lockOf lastOf signOf; rw [unlock_eq]; rfl
variable {E S j} {C : Finset Party} {d : Dealt} {α : Streams} (few : #C < #S) (h : Sound E d.κ) (ok : E.passes (E.eval j d.κ.table α))
include few h ok
theorem fit_w : Fit C d S .w (nonceValues E d.table (E.eval j d.κ.table α) k S) (d.plainW α k) := by
  rw [funext₂ (nonce_eq E d.table _ k S)]
  exact fit_of (m := .w) few (fun y => nonceOf E d.table _ k y) (fun y y' => nonceOf_add E d.table _ k y y') (near_w k h ok)
theorem fit_key : Fit C d S .key (keyValues E (E.eval j d.κ.table α) k S) (d.plainKey α k) := by
  rw [funext₂ (key_eq E _ k S)]
  exact fit_of (m := .key) few (fun y => keyOf E _ k y) (fun y y' => keyOf_add E _ k y y') (near_key k h ok)
theorem fit_value {c} (hc : GoodChallenge c) : Fit C d S .value
    (fun i s => valueValues S i s (E.value j d.κ.table (E.eval j d.κ.table α) k c)) (d.plainValue α k c) :=
  fit_of (m := .value) few (fun y => valueOf y _) (fun y y' => valueOf_add y y' _) (near_value k h ok hc)
theorem fit_z (same : d.table.toTable = d.κ.table) {c} (hc : GoodChallenge c) : Fit C d S .response
    (fun i s => responseValues E d.table (E.eval j d.κ.table α) k S i s c) (d.plainZ α k c) := by
  simp only [response_eq]
  exact fit_of (m := .response) few (fun y => responseOf E d.table _ k y c) (fun y y' => responseOf_add E d.table _ k y y' c)
    (near_z k h ok same hc)
theorem fit_lock (same : d.table.toTable = d.κ.table) {c} (hc : GoodChallenge c) (B : (Fin 4 → LockMatrix) × LastStream)
    {r : Report} (formed : r.Formed) (v') : Fit C d S .lock (fun i s => lockValues E (E.eval j d.κ.table α) k S i s B.1 B.2
      (E.products d.table (E.eval j d.κ.table α) k j c r v')) (d.plainLock α k #S B c r v') := by
  simp only [lock_eq]
  exact fit_of (m := .lock) few (fun y => lockOf E _ k y #S B.1 B.2 _) (fun y y' => lockOf_add E _ k y y' ..)
    (near_lock k h ok same #S hc B formed v')
end Shift

theorem fitted : Fitted := fun E T C d S α k j few room h same => by
  have few := few.trans_le room
  rw [same]
  exact fun ok => ⟨fit_w k few h ok, fit_key k few h ok, fun c hc => ⟨fit_value k few h ok hc, fit_z k few h ok same hc,
    fun B r v' formed => fit_lock k few h ok same hc B formed v'⟩⟩
end Graupel.Flat
