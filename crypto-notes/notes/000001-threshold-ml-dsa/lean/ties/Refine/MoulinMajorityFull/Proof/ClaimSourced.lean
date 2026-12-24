import Refine.MoulinMajorityFull.Proof.ClaimSourcedLower
import Refine.MoulinMajorityFull.Proof.ClaimSourcedRelay
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

def ptOf (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool) :
    (beside k L out last).Z → Point
  | .inl e => e.elim
  | .inr (.inl e) => e.elim
  | .inr (.inr (.inl (.inl e))) => e.elim
  | .inr (.inr (.inl (.inr (.inl e)))) => e.elim
  | .inr (.inr (.inl (.inr (.inr z)))) => .inl z
  | .inr (.inr (.inr (.inl f))) => .inr f
  | .inr (.inr (.inr (.inr e))) => e.elim

def ThreePops (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (Inv : Beside k N fin out last → Prop) : Prop :=
  ∀ x u t, x.isOra = false → Inv t →
    Law.Calls (fun z => isSource z) ((besideProg k (relayPlain k N fin) out last).step x u t) 3

theorem besideOn_good (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (x : Move G) (hx : x.isOra = false) (u : Fin 3 → Sixty)
    (t : Beside k N fin out last) :
    let H := hedgesB k N fin out last x t
    GoodThen (liftM (liftM (liftM (cSR k)))) (liftM (liftM (liftM (bSR k (srcOf u H)))))
      ((besideOn k (relayPlain k N fin) out last).host x (feedIn k (relayPlain k N fin) out last t (List.ofFn u))) 3
      fun _ _ => True := by
  intro H
  have hSR := sr_good k u H
  have hOB := good_comp (above k last) ((safeFed k).comp (kemGame k)) (good_inner _ _ hSR)
    (fun r sa hr => above_ok (H := H) k last r hr sa)
  have hGO := good_comp (approvalLayer k out) (onBytesFed k last) (good_inner _ _ hOB) (fun y d hy => gate_ok (H := H) k out y hy d)
  have hIn := good_inner (relayPlain k N fin).layer.V _ hGO
  have hH : ∀ h y f c p, x = .ask h y f c → t.1.procs h = some p → ∀ i < 4, (p.hedge, c + i) ∈ H := by
    intro h y f c p e hp i hi
    subst e
    simp only [H, hedgesB, hp, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have hI : Isafe u H (t.2.2.2.1, List.ofFn u) := ⟨0, by norm_num, by simp, t.2.2.2.1.hedge, by simp [H, hedgesB], 0, le_rfl, by simp⟩
  have := good_serve hIn ((relayPlain k N fin).layer.host x t.1) (feedIn k (relayPlain k N fin) out last t (List.ofFn u)).2
    (relay_ok k N fin x hx t.1 H hH) hI
  have e3 : (feedIn k (relayPlain k N fin) out last t (List.ofFn u)).2.2.2.1.2.length = 3 := by simp [feedIn]
  rw [e3] at this
  exact good_map _ (good_mono this fun _ _ _ => trivial)

theorem good_raise {Z γ : Type} {V : Z → Type} {c b : Empty ⊕ Z → Bool} :
    ∀ (p : Prog (Empty ⊕ Z) (Two Nothing V) γ) {n : ℕ} {P : γ → ℕ → Prop}, GoodThen c b p n P →
      GoodThen (fun z => c (.inr z)) (fun z => b (.inr z)) (raise p) n P := by
  intro p
  induction p with
  | ret a => intro n P h; exact h
  | draw d k ih => intro n P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n P h
    rcases q with e | z
    · exact e.elim
    · show GoodThen _ _ ((call z).bind fun r => raise (k r)) n P
      rcases h with h | ⟨hb, h⟩
      · exact .inl h
      · exact .inr ⟨hb, fun r => ih r (h r)⟩
theorem step_good (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (x : Move G) (hx : x.isOra = false) (u : Fin 3 → Sixty)
    (t : Beside k N fin out last) :
    GoodThen (fun z => isSource z) (fun z => isSource z && !decide (z ∈ srcB k N fin out last x t u))
      ((besideProg k (relayPlain k N fin) out last).step x u t) 3 fun _ _ => True := by
  have h0 := besideOn_good k N fin out last x hx u t
  refine good_map _ ?_
  have h1 := good_raise _ h0
  have h2 := good_via (R' := Point.Ans) (ptOf k (relayPlain k N fin) out last)
    (fun z => by rcases z with e | e | (e | e | z) | f | e <;> first | exact e.elim | rfl)
    (c' := fun z => isSource z) (b' := fun z => isSource z && !decide (z ∈ srcB k N fin out last x t u))
    (fun z => by rcases z with e | e | (e | e | z) | f | e <;> first | exact e.elim | rfl)
    (fun z => by rcases z with e | e | (e | e | z) | f | e <;> first | exact e.elim | rfl)
    (toPoint k (relayPlain k N fin) out last)
    (fun z => by rcases z with e | e | (e | e | z) | f | e <;> first | exact e.elim | rfl) _ h1
  exact good_mono h2 fun _ _ _ => trivial

theorem besideProg_sourced (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (Inv : Beside k N fin out last → Prop)
    (three : ThreePops k N fin out last Inv) :
    (besideProg k (relayPlain k N fin) out last).Sourced Inv (srcB k N fin out last) where
  reads x u t hx hI := calls_of_good (three x u t hx hI) (step_good k N fin out last x hx u t)
  spread x t z _ := spread_srcB k N fin out last x t z
end Refine.MoulinMajorityFull
