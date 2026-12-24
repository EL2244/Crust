import Frm.AdCost
import Frm.LateSumCost
import Frm.SumCost
import Frm.CmaCost
/-! Calls of the simulators with no echo, for every simulator of the MPC layer. A look at a sum may be repeated any number of times,
and only the first look at a step opens the ideal execution. Each activation of a party pays for the step that it may request. -/
namespace Frm.Ad.W
open Skel Skel.Prog Comp Classical
open Frm.Sum (Paid Owes paid_of paid_fail owes_of)
open Frm.Run (nmOf nameR)
variable {Pt Pb In Sl X O HX HY A C A' C' H B' α : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat}

/-- The credit n holds u for each entry of a list of sessions, which covers every logged step whose value is not yet known. -/
def Credit (Γ : Prg Pt Pb In Sl X O HX HY) (u : Nat) (log : List (Pt × Req Pt (Lab Sl In) X O × O)) (vals : Sl × Option In → List O)
    (n : Nat) : Prop :=
  ∃ l : List (Sl × Option In), u * l.length ≤ n ∧ ∀ e ∈ log, e.2.1.lab.2.2 ≤ (vals (nameR Γ e.2.1)).length + l.count (nameR Γ e.2.1)
theorem Credit.spend {u log vals n i r v j} (I : Credit Γ u log vals n) (m : (i, r, v) ∈ log) (s : r.lab.2.2 = j + 1)
    (e : (vals (nameR Γ r))[j]? = none) :
    u ≤ n ∧ ∀ y, Credit Γ u log (put vals (nameR Γ r) (vals (nameR Γ r) ++ [y])) (n - u) := by
  obtain ⟨l, h1, h2⟩ := I
  have a := h2 _ m
  have b := List.getElem?_eq_none_iff.1 e
  dsimp only at a
  have k : nameR Γ r ∈ l := List.count_pos_iff.1 (by omega)
  have len := List.length_erase_of_mem k
  have pos := List.length_pos_of_mem k
  have ar : u * (l.erase (nameR Γ r)).length + u = u * l.length := by rw [len, ← Nat.mul_succ]; congr 1; omega
  refine ⟨by omega, fun y => ⟨l.erase (nameR Γ r), by omega, fun x hx => ?_⟩⟩
  have c := h2 x hx
  by_cases w : nameR Γ x.2.1 = nameR Γ r
  · have := List.count_erase_self (a := nameR Γ r) (l := l)
    have := List.count_pos_iff.2 k
    rw [w] at c ⊢; rw [put_self, List.length_append, List.length_singleton]; omega
  · rw [put_ne _ _ w, List.count_erase_of_ne w]; exact c
theorem Credit.earn {u log log' vals n k} (I : Credit Γ u log vals n)
    (h : ∀ e ∈ log', e ∈ log ∨ (nameR Γ e.2.1 = k ∧ e.2.1.lab.2.2 ≤ (vals k).length + 1)) : Credit Γ u log' vals (n + u) := by
  obtain ⟨l, h1, h2⟩ := I
  refine ⟨k :: l, by rw [List.length_cons, Nat.mul_succ]; omega, fun e m => ?_⟩
  rcases h e m with m | ⟨m1, m2⟩
  · have := h2 e m; rw [List.count_cons]; omega
  · rw [m1, List.count_cons_self]; omega
theorem Credit.mono {u log vals n m} (I : Credit Γ u log vals n) (h : n ≤ m) : Credit Γ u log vals m :=
  I.imp fun _ z => ⟨Nat.le_trans z.1 h, z.2⟩
/-- A party that waits in the session k waits for the step after the values that it holds. -/
def Fits (Γ : Prg Pt Pb In Sl X O HX HY) (k : Sl × Option In) : Phase Pt Pb In Sl X O → Prop
  | .wait _ m vs r => nameR Γ r = k ∧ Γ.name k.1 m = k ∧ r.lab.2.2 = vs.length + 1
  | _ => True
theorem Fits.put {s : Sl × Option In → Phase Pt Pb In Sl X O} (h : ∀ k, Fits Γ k (s k)) {k x} (hx : Fits Γ k x) (k') :
    Fits Γ k' (put s k x k') := by
  by_cases w : k' = k
  · rw [w, put_self]; exact hx
  · rw [put_ne _ _ w]; exact h k'
theorem known {vals : List O} {n : Nat} {p : Prop} [Decidable p] {v} (h : (if p then vals[n + 1 - 1]? else none) = some v) :
    n + 1 ≤ vals.length := by
  split at h
  · exact (List.getElem?_eq_some_iff.1 h).1
  · cases h

variable (h b o : Nat) (c : A → Nat)
/-- Calls of H cost h. A request that is not for the session k, at a step up to v, costs w. -/
noncomputable def rCost (Γ : Prg Pt Pb In Sl X O HX HY) (h w : Nat) (k : Sl × Option In) (v : Nat) : RH Pt In Sl X O HX → Nat
  | .inr _ => h | .inl (.opn _ r) => if nameR Γ r = k ∧ r.lab.2.2 ≤ v then 0 else w | _ => 0
theorem infos_free (w k v) (i : Pt) : ∀ l, Budget (rCost Γ h w k v) (infos i l : RP Pt Pb In Sl X O HX HY _) 0
  | [] => trivial
  | _ :: l => budget_ask0 rfl fun y => by
    split
    · exact budget_map (infos_free w k v i l) _
    · trivial
theorem advance_paid (hL : Γ.Calls L) (w i a p W m vs) {v} (hv : vs.length + 1 ≤ v) :
    Paid (rCost Γ h w (Γ.name a m) v) (advance Γ i a p W m vs) (h * L) fun y _ => Fits Γ (Γ.name a m) y :=
  (paid_of (budget_inR (by simpa [rCost] using (hL a p m _).scale h)) 0 (Nat.le_refl _) (R := fun _ _ => True) fun _ => trivial).bind
    fun y k _ => by
      cases y with
      | none => exact ⟨k, Nat.le_refl _, trivial⟩
      | some φ => exact ⟨by simp [rCost, nameR, hv], fun _ => ⟨_, Nat.le_refl _, rfl, rfl, rfl⟩⟩
theorem impl_owes (B : BoxPar Pt X O) (w k v) (t0 : SBox Pt In Sl X O) : Owes (impl (C := C) Γ B)
    (fun t n => t.vals = t0.vals ∧ (w ≤ n ∨ ∀ e ∈ t.log, e ∈ t0.log ∨ (nameR Γ e.2.1 = k ∧ e.2.1.lab.2.2 ≤ v)))
    (rCost Γ h w k v) (iCost h b o c) := fun t q n I => by
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | x
  · exact Paid.map (paid_of (hold_budget h b o c i g) n (by omega) fun _ => I)
  · simp only [impl]; split
    · refine Paid.map (paid_of (holdAll_budget h b o c i _) _ (Nat.le_of_eq (Nat.zero_add _)) fun y => ⟨I.1, ?_⟩)
      simp only [rCost]; split
      · next z =>
        refine I.2.imp id fun u e m => ?_
        split at m
        · exact (List.mem_cons.1 m).elim (fun r => .inr (r ▸ z)) (u e)
        · exact u e m
      · exact .inl (Nat.le_add_left _ _)
    · exact ⟨n, Nat.le_add_right _ _, I⟩
  · exact ⟨n, Nat.le_add_right _ _, I⟩
  · exact Paid.map (paid_of (budget_inR (budget_inR (budget_call (fun _ => h) x))) n (by simp only [rCost]; omega) fun _ => I)
/-- What an activation in the session k leaves: no new value, and new requests only for the next step of k. -/
def Stepped (Γ : Prg Pt Pb In Sl X O HX HY) (t : SBox Pt In Sl X O) (k : Sl × Option In) (r : PSt Pt Pb In Sl X O × SBox Pt In Sl X O) : Prop :=
  (∀ k, Fits Γ k (r.1.ph k)) ∧ r.2.vals = t.vals ∧ ∀ e ∈ r.2.log, e ∈ t.log ∨ (nameR Γ e.2.1 = k ∧ e.2.1.lab.2.2 ≤ (t.vals k).length + 1)
theorem via_paid (B : BoxPar Pt X O) (t : SBox Pt In Sl X O) (k) {P : RP Pt Pb In Sl X O HX HY (PSt Pt Pb In Sl X O)}
    (hP : Paid (rCost Γ h (h * L + 1) k ((t.vals k).length + 1)) P (h * L) fun y _ => ∀ k, Fits Γ k (y.ph k)) :
    Paid (iCost h b o c) (P.via (impl (C := C) Γ B) t) (h * L) fun r _ => Stepped Γ t k r :=
  (hP.via (impl_owes h b o c B _ _ _ t) (m := 0) ⟨rfl, .inr fun _ m => .inl m⟩).frame 0 (Nat.le_refl _)
    fun r k hk ⟨_, _, e, p, v, lg⟩ => ⟨p, v, lg.resolve_left (by omega)⟩
theorem party_paid (hL : Γ.Calls L) (B : BoxPar Pt X O) (ok i) (s : PSt Pt Pb In Sl X O) (hs : ∀ k, Fits Γ k (s.ph k))
    (t : SBox Pt In Sl X O) (x) :
    Paid (iCost h b o c) ((party Γ ok i s x).via (impl (C := C) Γ B) t) (h * L) fun r _ => Stepped Γ t (nmOf Γ x) r := by
  have own := hs (nmOf Γ x)
  cases x with
  | begin a m =>
    refine via_paid h b o c B t _ (Paid.map ?_)
    refine Paid.frame (R := fun y _ => Fits Γ (Γ.name a m) y) ?_ 0 (Nat.le_refl _) fun y _ _ z => Fits.put hs z
    simp only [pstep]; split
    · refine (paid_of (infos_free h ..) (h * L) (Nat.le_of_eq (Nat.zero_add _)) (R := fun _ k => k = h * L) fun _ => rfl).bind fun y _ k => ?_
      subst k
      split
      · split
        · exact advance_paid h hL _ i a _ _ m [] (Nat.le_add_left _ _)
        · exact ⟨_, Nat.le_refl _, trivial⟩
      · exact ⟨_, Nat.le_refl _, trivial⟩
    · exact ⟨_, Nat.le_refl _, own⟩
  | next a m =>
    unfold party
    generalize e : s.ph (nmOf Γ (.next a m)) = x at own
    cases x with
    | wait p m' vs r =>
      obtain ⟨f1, f2, f3⟩ := own
      simp only [pstep, Prog.map, Prog.bind, Prog.via, impl]
      refine via_paid h b o c B t _ (Paid.map ?_)
      refine Paid.frame (R := fun y _ => Fits Γ (Γ.name a m) y) ?_ 0 (Nat.le_refl _) fun y _ _ z => Fits.put hs z
      split
      · next v z =>
        have z := BB.val.inj (Sum.inl.inj z)
        rw [f3, f1] at z
        have f : Γ.name a m' = nmOf Γ (.next a m) := f2
        have := advance_paid h hL (h * L + 1) i a p r.W m' (vs ++ [v]) (v := (t.vals (nmOf Γ (.next a m))).length + 1)
          (by have := known z; rw [List.length_append, List.length_singleton]; omega)
        rwa [f] at this
      · exact ⟨_, Nat.le_refl _, f1, f2, f3⟩
    | _ => exact ⟨_, Nat.le_refl _, Fits.put hs trivial, rfl, fun _ m => .inl m⟩
theorem value_paid {t : SBox Pt In Sl X O} {n r} (I : Credit Γ (b + o) t.log t.vals n) (m : ∃ j v, (j, r, v) ∈ t.log) :
    Paid (iCost h b o c) (value (C := C) Γ t r) n fun x k => Credit Γ (b + o) x.2.log x.2.vals k := by
  obtain ⟨j, v, m⟩ := m
  unfold value; split
  · exact ⟨n, Nat.le_refl _, I⟩
  · next s =>
    split
    · exact ⟨n, Nat.le_refl _, I⟩
    · next e =>
      obtain ⟨a, z⟩ := I.spend m s e
      refine ⟨by simp only [iCost]; omega, fun _ => ⟨by simp only [iCost]; omega, fun y => ?_⟩⟩
      dsimp only; split
      · exact ⟨n - (b + o), by simp only [iCost]; omega, z _⟩
      · exact paid_fail
theorem logged_of_all {cor} {l : List (Pt × Req Pt (Lab Sl In) X O × O)} {r} (a : All cor l r) : ∃ j v, (j, r, v) ∈ l :=
  let ⟨j, m, z⟩ := a.2; ⟨j, a.1 j m z⟩
theorem logged_of_shown {sum cor} {l : List (Pt × Req Pt (Lab Sl In) X O × O)} {r} (a : Shown sum cor l r) : ∃ j v, (j, r, v) ∈ l := by
  unfold Shown at a; split at a
  · exact logged_of_all a
  · obtain ⟨j, -, -, m⟩ := a; exact ⟨j, m⟩

def Funded (Γ : Prg Pt Pb In Sl X O HX HY) (u : Nat) (s : ST Pt Pb In Sl X O) (n : Nat) : Prop :=
  (∀ i k, Fits Γ k (s.1 i k)) ∧ Credit Γ u s.2.log s.2.vals n
/-- k for an activation of a party, h for a call of H, c at the source, and nothing at the resource for sums. -/
def aCost {E N : Type} (h k : Nat) (c : A → Nat) : E ⊕ ((N ⊕ A) ⊕ HX) → Nat :=
  Sum.elim (fun _ => k) (Sum.elim (Sum.elim (fun _ => 0) c) fun _ => h)
theorem simRun_owes (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O) :
    Owes (simRun Γ P B A C).step (Funded Γ (b + o)) (aCost h (h * L + (b + o)) c) (iCost h b o c) := fun s q n I => by
  rcases q with ⟨i, x⟩ | ((_ | ⟨i, r⟩ | r) | a) | x
  · simp only [simRun]; split
    · exact ⟨n, Nat.le_add_right _ _, I⟩
    refine ⟨Nat.zero_le _, fun y => ?_⟩
    dsimp only; split
    · next ap =>
      refine Paid.map (Paid.frame (party_paid h b o c hL B P.ok i ⟨ap, s.1 i⟩ (I.1 i) s.2 x) (n + (b + o))
        (by simp only [aCost, iCost, Sum.elim_inl]; omega) fun r k _ ⟨p, v, lg⟩ => ⟨fun j => ?_, ?_⟩)
      · show ∀ k, Fits Γ k (put s.1 i r.1.ph j k)
        by_cases w : j = i
        · rw [w, put_self]; exact p
        · rw [put_ne _ _ w]; exact I.1 j
      · show Credit Γ _ r.2.log r.2.vals _
        rw [v]; exact (I.2.earn lg).mono (by omega)
    · exact paid_fail
  · exact ⟨n, Nat.le_refl _, I⟩
  · simp only [simRun]; split
    · next k => exact Paid.map ((value_paid h b o c I.2 (logged_of_all k.2)).frame 0 (Nat.le_refl _) fun _ _ _ z => ⟨I.1, z⟩)
    · exact ⟨n, Nat.le_refl _, I⟩
  · simp only [simRun]; split
    · next k => exact Paid.map ((value_paid h b o c I.2 (logged_of_all k)).frame 0 (Nat.le_refl _) fun _ _ _ z => ⟨I.1, z⟩)
    · exact ⟨n, Nat.le_refl _, I⟩
  · exact Paid.map (paid_of (budget_inR (budget_inL (budget_call c a))) n (by simp only [aCost, Sum.elim_inl, Sum.elim_inr]; omega) fun _ => I)
  · exact Paid.map (paid_of (budget_inR (budget_inR (budget_call (fun _ => h) x))) n (by simp only [aCost, Sum.elim_inr]; omega) fun _ => I)
theorem simMix_owes (sum : Lab Sl In → Bool) (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O) :
    Owes (simMix sum Γ P B A C).step (Funded Γ (b + o)) (aCost h (h * L + (b + o)) c) (iCost h b o c) := fun s q n I => by
  have old := simRun_owes (C := C) h b o c hL P B s q n I
  rcases q with x | ((_ | _ | r) | a) | x <;> try exact old
  simp only [simMix]; split
  · next k => exact Paid.map ((value_paid h b o c I.2 (logged_of_shown k)).frame 0 (Nat.le_refl _) fun _ _ _ z => ⟨I.1, z⟩)
  · exact ⟨n, Nat.le_refl _, I⟩
theorem free {Q Y : Type} {c : Q → Nat} (z : ∀ q, c q = 0) (P : Prog Q Y α) (n : Nat) : Budget c P n :=
  (funext z : c = fun _ => 0) ▸ budget_zero P n
theorem credit_nil (u vals) : Credit Γ u [] vals 0 := ⟨[], Nat.le_refl _, nofun⟩
/-- **Calls of the simulator for sums and openings with no echo**: in all, at most L calls of H, one bind and one opn for each
activation of a party, for every simulator σ of the layer. -/
theorem mix_budget (sum : Lab Sl In → Bool) (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O)
    (σ : Simu A' C' (VN Pt (Lab Sl In) X O ⊕ A) (VD Pt (Lab Sl In) X O ⊕ C)) (cH : H → Nat)
    {T : Prog (H ⊕ ((Pt × Act Sl In) ⊕ (A' ⊕ HX))) (B' ⊕ (Unit ⊕ (C' ⊕ HY))) α} {n : Nat}
    (hT : Budget (Sum.elim cH (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (fun _ => 0) fun _ => h))) T n) :
    Budget (Sum.elim cH (iCost h b o fun _ : A => 0))
      ((((σ.left HX HY).right (Pt × Act Sl In) Unit).comp (simMix sum Γ P B A C)).absorb T) n := by
  have cost : ((σ.left HX HY).right (Pt × Act Sl In) Unit).Cost
      (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (fun _ => 0) fun _ => h)) (aCost h (h * L + (b + o)) fun _ => 0) :=
    Simu.Cost.right _ (Simu.Cost.left _ (fun t x => free (fun a => by cases a <;> rfl) _ _) fun _ => Nat.le_refl _)
      fun _ => Nat.le_refl _
  exact Owes.absorb (c := Sum.elim cH (iCost h b o fun _ : A => 0))
    (c' := Sum.elim cH (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (fun _ => 0) fun _ => h)))
    ((owes_of cost).comp (simMix_owes h b o _ sum hL P B)) ⟨0, 0, Nat.le_refl _, trivial, fun _ _ => trivial, credit_nil ..⟩
    (fun _ => Nat.le_refl _) hT

theorem paid_inL {Q Y Q' Y' : Type} {c : Q ⊕ Q' → Nat} {P : Prog Q Y α} {n R} (h : Paid (fun q => c (.inl q)) P n R) :
    Paid c (inL P : Prog (Q ⊕ Q') (Y ⊕ Y') α) n R := by
  induction P generalizing n with
  | ret x => exact h
  | ask q k ih =>
    unfold inL
    refine ⟨h.1, fun a => ?_⟩
    cases a with
    | inl y => exact ih y (h.2 y)
    | inr _ => exact paid_fail
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem simA_owes (hL : Γ.Calls L) (ok : List Pt → Prop) (B : BoxPar Pt X O) :
    Owes (simA Γ ok B A C).step (Funded Γ o) (fun q => tCost h (h * L + o) (.inr q)) fun q => qCost h o (.inr q) := fun t q n I => by
  refine ⟨Nat.zero_le _, fun a => ?_⟩
  dsimp only; split
  · next c =>
    have k := fun q => simRun_owes (A := A) (C := C) h 0 o (fun _ => 0) hL (pol ok c) (par B c) t q n (by rwa [Nat.zero_add])
    rw [Nat.zero_add] at k
    refine paid_inL ?_
    rcases q with (x | i) | (a | _) | x
    · exact Paid.map (k (.inl x))
    · exact ⟨n, Nat.le_refl _, I⟩
    · exact Paid.map ((k (.inr (.inl a))).frame 0 (by cases a <;> exact Nat.le_refl _) fun _ _ _ z => z)
    · exact ⟨n, Nat.le_refl _, I⟩
    · exact Paid.map (k (.inr (.inr x)))
  · exact paid_fail
/-- **Calls of the reduction under adaptive corruptions, with no echo.** For a program that calls H at most L times in a step and any
simulator σ of the layer for sums, the activations of parties cost at most L calls of H and one opening each. -/
theorem reduction_budget (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : BoxPar Pt X O)
    (σ : Simu A' C' ((BN Pt (Lab Sl In) X O ⊕ A) ⊕ Unit) ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ List Pt))
    {T : GP Pt Pb In HX HY _ _ α} {n : Nat} (hT : Budget (tCost h (h * L + o)) T n) :
    Budget (sCost h o) (toStill Γ ok fit ((((σ.left HX HY).right _ _).comp (simA Γ ok B A C)).absorb T)) n := by
  refine toStill_budget Γ ok fit h o (Owes.absorb ((owes_of ?_).comp (simA_owes h o hL ok B))
    ⟨0, 0, Nat.le_refl _, trivial, fun _ _ => trivial, credit_nil ..⟩ (fun x => ?_) hT)
  · exact Simu.Cost.right _ (Simu.Cost.left _ (fun t a => budget_zero _ _) fun _ => Nat.le_refl _) fun n => by cases n <;> exact Nat.le_refl _
  · rcases x with (_ | _ | _) | _ <;> exact Nat.le_refl _
end Frm.Ad.W

namespace Frm.Ad
open Skel Skel.Prog Comp
variable {Pt Pb In Sl X O Out HX HY A' C' : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {L c : Nat}
theorem cma_of_still (P : Pol Pt) (mk idx n) {sim : Sl → List Pb → In → Out → Prog HX HY (List O)}
    (hc : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c) (o0 : Out) {U qH qS} (h1 : Budget (sCost 1 c) U qH)
    (h2 : Budget (sCost 0 1) U qS) (p : Pb) :
    let Z := Ev.toCma ((Std.simStd Γ P mk idx n sim).absorb U) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) Z qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) Z qS := by
  have s := Std.simStd_cost Γ P mk idx n hc o0
  have a : (fun q => sCost 1 c (.inr q)) = Std.oHash (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) c := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have b : (fun q => sCost 0 1 (.inr q)) = Std.oOpn (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have e1 : (fun q => Ev.tHash (.inr q)) = Std.fHash (Pt := Pt) (In := In) (HX := HX) := by funext q; cases q <;> rfl
  have e2 : (fun q => Ev.tEval (.inr q)) = Std.fEval (Pt := Pt) (In := In) (HX := HX) := by funext q; cases q <;> rfl
  exact Ev.toCma_budget (Simu.Cost.absorb (e1 ▸ a ▸ s.1) (fun x => by cases x <;> simp [Ev.tHash, sCost]) h1)
    (Simu.Cost.absorb (e2 ▸ b ▸ s.2) (fun x => by cases x <;> simp [Ev.tEval, sCost]) h2) p
/-- **Calls of the EUF-CMA adversary under adaptive corruptions**, on any layer for openings: one signature and L + c calls of H for
each activation of a party, and one call of H for each call of T. -/
theorem cma_budget (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (mk idx n)
    {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} (hc : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c) (o0 : Out)
    (σ : Simu A' C' _ _) {T : GP Pt Pb In HX HY _ _ _} {qH qS} (h1 : Budget (tCost 1 (L + c)) T qH) (h2 : Budget (tCost 0 1) T qS) (p : Pb) :
    let Z := Ev.toCma ((Std.simStd Γ (pol ok []) mk idx n sim).absorb
      (toStill Γ ok fit ((((σ.left HX HY).right _ _).comp (simA Γ ok B _ _)).absorb T))) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) Z qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) Z qS :=
  cma_of_still _ mk idx n hc o0 (reduction_budget hL ok fit B σ 1 c (by rwa [Nat.one_mul]))
    (reduction_budget hL ok fit B σ 0 1 (by rwa [Nat.zero_mul, Nat.zero_add])) p
/-- **The same on any layer for sums**, however often its simulator looks at them. -/
theorem W.cma_budget (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (mk idx n)
    {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} (hc : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c) (o0 : Out)
    (σ : Simu A' C' _ _) {T : GP Pt Pb In HX HY _ _ _} {qH qS} (h1 : Budget (tCost 1 (L + c)) T qH) (h2 : Budget (tCost 0 1) T qS) (p : Pb) :
    let Z := Ev.toCma ((Std.simStd Γ (pol ok []) mk idx n sim).absorb
      (toStill Γ ok fit ((((σ.left HX HY).right _ _).comp (W.simA Γ ok B _ _)).absorb T))) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) Z qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) Z qS :=
  cma_of_still _ mk idx n hc o0 (W.reduction_budget 1 c hL ok fit B σ (by rwa [Nat.one_mul]))
    (W.reduction_budget 0 1 hL ok fit B σ (by rwa [Nat.zero_mul, Nat.zero_add])) p
end Frm.Ad

namespace Frm.Late.Sum
open Skel Skel.Prog Comp Classical
open Frm.Sum (Paid Owes paid_of paid_fail owes_of)
open Frm.Run (nameR)
open Frm.Ad.W (Credit Fits known logged_of_all logged_of_shown credit_nil)
variable {Pt Pb In Sl X O HX HY A C A' C' H B' α : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (h b o : Nat) (c : A → Nat)
noncomputable def rCost (Γ : Prg Pt Pb In Sl X O HX HY) (h w : Nat) (k : Sl × Option In) (v : Nat) : LH Pt In Sl X O HX → Nat
  | .inr _ => h | .inl (.opn _ r) => if nameR Γ r = k ∧ r.lab.2.2 ≤ v then 0 else w | _ => 0
theorem infos_free (w k v) (i : Pt) : ∀ l, Budget (rCost Γ h w k v) (infos i l : LP Pt Pb In Sl X O HX HY _) 0
  | [] => trivial
  | _ :: l => budget_ask0 rfl fun y => by
    split
    · exact budget_map (infos_free w k v i l) _
    · trivial
theorem advance_paid (hL : Γ.Calls L) (w i a p W m vs) {v} (hv : vs.length + 1 ≤ v) :
    Paid (rCost Γ h w (Γ.name a m) v) (advance Γ i a p W m vs) (h * L) fun y _ => Fits Γ (Γ.name a m) y :=
  (paid_of (budget_inR (by simpa [rCost] using (hL a p m _).scale h)) 0 (Nat.le_refl _) (R := fun _ _ => True) fun _ => trivial).bind
    fun y k _ => by
      cases y with
      | none => exact ⟨k, Nat.le_refl _, trivial⟩
      | some φ => exact ⟨by simp [rCost, nameR, hv], fun _ => ⟨_, Nat.le_refl _, rfl, rfl, rfl⟩⟩
theorem impl_owes (B : BoxPar Pt X O) (w k v) (t0 : SB' Pt In Sl X O) : Owes (impl (C := C) Γ B)
    (fun t n => t.vs = t0.vs ∧ (w ≤ n ∨ ∀ e ∈ t.log, e ∈ t0.log ∨ (nameR Γ e.2.1 = k ∧ e.2.1.lab.2.2 ≤ v)))
    (rCost Γ h w k v) (iCost h b o c) := fun t q n I => by
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, j, r⟩) | x
  · exact Paid.map (paid_of (k := 0) (budget_ask0 rfl fun _ => trivial) n (Nat.le_of_eq (Nat.zero_add _)) fun _ => I)
  · simp only [impl]; split
    · refine Paid.map (paid_of (holdAll_budget h b o c i _) _ (Nat.le_of_eq (Nat.zero_add _)) fun y => ⟨I.1, ?_⟩)
      simp only [rCost]; split
      · next z =>
        refine I.2.imp id fun u e m => ?_
        split at m
        · exact (List.mem_cons.1 m).elim (fun r => .inr (r ▸ z)) (u e)
        · exact u e m
      · exact .inl (Nat.le_add_left _ _)
    · exact ⟨n, Nat.le_add_right _ _, I⟩
  · exact ⟨n, Nat.le_add_right _ _, I⟩
  · refine ⟨Nat.le_add_left _ _, fun y => ?_⟩
    dsimp only; split
    · exact ⟨n, by simp [iCost, rCost], I⟩
    · exact paid_fail
def Stepped (Γ : Prg Pt Pb In Sl X O HX HY) (t : SB' Pt In Sl X O) (r : Phs Pt Pb In Sl X O × SB' Pt In Sl X O) : Prop :=
  (∀ k, Fits Γ k (r.1 k)) ∧ r.2.vs = t.vs ∧
    ∃ k, ∀ e ∈ r.2.log, e ∈ t.log ∨ (nameR Γ e.2.1 = k ∧ e.2.1.lab.2.2 ≤ (t.vs k).length + 1)
theorem via_paid (B : BoxPar Pt X O) (t : SB' Pt In Sl X O) (k) {P : LP Pt Pb In Sl X O HX HY (Phs Pt Pb In Sl X O)}
    (hP : Paid (rCost Γ h (h * L + 1) k ((t.vs k).length + 1)) P (h * L) fun y _ => ∀ k, Fits Γ k (y k)) :
    Paid (iCost h b o c) (P.via (impl (C := C) Γ B) t) (h * L) fun r _ => Stepped Γ t r :=
  (hP.via (impl_owes h b o c B _ _ _ t) (m := 0) ⟨rfl, .inr fun _ m => .inl m⟩).frame 0 (Nat.le_refl _)
    fun r _ hk ⟨_, _, e, p, v, lg⟩ => ⟨p, v, k, lg.resolve_left (by omega)⟩
theorem party_paid (hL : Γ.Calls L) (B : BoxPar Pt X O) (ok Z i n l) (s : Phs Pt Pb In Sl X O) (hs : ∀ k, Fits Γ k (s k))
    (t : SB' Pt In Sl X O) (x) :
    Paid (iCost h b o c) ((party Γ ok Z i n l s x).via (impl (C := C) Γ B) t) (h * L) fun r _ => Stepped Γ t r := by
  cases x with
  | begin a W m =>
    refine via_paid h b o c B t (Γ.name a m) ?_
    simp only [party]; split
    · refine (paid_of (infos_free h ..) (h * L) (Nat.le_of_eq (Nat.zero_add _)) (R := fun _ k => k = h * L) fun _ => rfl).bind
        fun y _ k => ?_
      subst k
      split
      · split
        · exact Paid.map ((advance_paid h hL _ i a _ _ m [] (Nat.le_add_left _ _)).frame 0 (Nat.le_refl _) fun _ _ _ z => Fits.put hs z)
        · exact ⟨_, Nat.le_refl _, hs⟩
      · exact ⟨_, Nat.le_refl _, hs⟩
    · exact ⟨_, Nat.le_refl _, hs⟩
  | next a m =>
    simp only [party]; split
    · next p m' vs r e =>
      have own := hs (Γ.name a m)
      rw [e] at own
      obtain ⟨f1, f2, f3⟩ := own
      simp only [Prog.bind, Prog.via, impl]
      refine via_paid h b o c B t (Γ.name a m) ?_
      split
      · next v z =>
        have z := BB.val.inj (Sum.inl.inj z)
        rw [f3, show Γ.name r.lab.1 r.lab.2.1 = Γ.name a m from f1] at z
        have f : Γ.name a m' = Γ.name a m := f2
        have := advance_paid h hL (h * L + 1) i a p r.W m' (vs ++ [v]) (v := (t.vs (Γ.name a m)).length + 1)
          (by have := known z; rw [List.length_append, List.length_singleton]; omega)
        rw [f] at this
        exact Paid.map (this.frame 0 (Nat.le_refl _) fun _ _ _ z => Fits.put hs z)
      · exact ⟨_, Nat.le_refl _, hs⟩
    · exact ⟨_, Nat.le_refl _, hs, rfl, Γ.name a m, fun _ m => .inl m⟩
theorem value_paid {log vs n r} (I : Credit Γ (b + o) log vs n) (m : ∃ j v, (j, r, v) ∈ log) :
    Paid (iCost h b o c) (value (C := C) Γ vs r.lab) n fun x k => Credit Γ (b + o) log x.2 k := by
  obtain ⟨j, v, m⟩ := m
  obtain ⟨⟨a, x, _ | k⟩, W, G, φ⟩ := r
  · exact ⟨n, Nat.le_refl _, I⟩
  · simp only [value]; split
    · exact ⟨n, Nat.le_refl _, I⟩
    · next e =>
      obtain ⟨a, z⟩ := I.spend m rfl e
      refine ⟨by simp only [iCost]; omega, fun _ => ⟨by simp only [iCost]; omega, fun y => ?_⟩⟩
      dsimp only; split
      · exact ⟨n - (b + o), by simp only [iCost]; omega, z _⟩
      · exact paid_fail
theorem sim_owes (sum : Lab Sl In → Bool) (hL : Γ.Calls L) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) :
    Owes (sim sum Γ P Z B A C).step (fun s n => (∀ i k, Fits Γ k (s.1 i k)) ∧ Credit Γ (b + o) s.2.log s.2.vs n)
      (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) c)) fun _ => h)) (iCost h b o c) :=
    fun s q n I => by
  rcases q with (⟨i, j, x⟩ | ⟨i, j, j'⟩) | (l | ((_ | ⟨i, r⟩ | r) | a)) | x
  · simp only [sim]; split
    · refine ⟨Nat.zero_le _, fun y => ?_⟩
      dsimp only; split
      · refine Paid.map ((party_paid h b o c hL B _ Z i j _ _ (I.1 (i, j)) s.2 x).frame (n + (b + o))
          (by simp only [iCost, Sum.elim_inl]; omega) fun r k _ ⟨p, v, _, lg⟩ => ⟨fun y => ?_, ?_⟩)
        · show ∀ k, Fits Γ k (put s.1 (i, j) r.1 y k)
          by_cases w : y = (i, j)
          · rw [w, put_self]; exact p
          · rw [put_ne _ _ w]; exact I.1 y
        · show Credit Γ _ r.2.log r.2.vs _
          rw [v]; exact (I.2.earn lg).mono (by omega)
      · exact paid_fail
    · exact ⟨n, Nat.le_add_right _ _, I⟩
  · refine ⟨n, Nat.le_add_right _ _, fun y => ?_, I.2⟩
    show ∀ k, Fits Γ k (copied Z.res s.1 i j j' y k)
    unfold copied; split
    · by_cases w : y = (i, j')
      · rw [w, put_self]; exact I.1 _
      · rw [put_ne _ _ w]; exact I.1 y
    · exact I.1 y
  · exact ⟨n, Nat.le_refl _, I⟩
  · exact ⟨n, Nat.le_refl _, I⟩
  · simp only [sim]; split
    · next k => exact Paid.map ((value_paid h b o c I.2 (logged_of_all k.2)).frame 0 (Nat.le_refl _) fun _ _ _ z => ⟨I.1, z⟩)
    · exact ⟨n, Nat.le_refl _, I⟩
  · simp only [sim]; split
    · next k => exact Paid.map ((value_paid h b o c I.2 (logged_of_shown k)).frame 0 (Nat.le_refl _) fun _ _ _ z => ⟨I.1, z⟩)
    · exact ⟨n, Nat.le_refl _, I⟩
  · refine ⟨Nat.le_add_left _ _, fun y => ?_⟩
    dsimp only; split
    · exact ⟨n, by simp [iCost], I⟩
    · exact paid_fail
  · refine ⟨Nat.le_add_left _ _, fun y => ?_⟩
    dsimp only; split
    · exact ⟨n, by simp [iCost], I⟩
    · exact paid_fail
/-- **Calls of the simulator for late signer sets with no echo**: in all, at most L calls of H, one bind and one opn for each event,
for every simulator σ of the layer. -/
theorem sum_budget (sum : Lab Sl In → Bool) (hL : Γ.Calls L) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O)
    (σ : Simu A' C' (Ad.VN Pt (Lab Sl In) X O ⊕ A) (Ad.VD Pt (Lab Sl In) X O ⊕ C)) (cH : H → Nat)
    {T : Prog (H ⊕ (Ev Pt Sl In ⊕ ((Dl Pt (Lab Sl In) X O ⊕ A') ⊕ HX))) (B' ⊕ (Unit ⊕ ((Unit ⊕ C') ⊕ HY))) α} {n : Nat}
    (hT : Budget (Sum.elim cH (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (fun _ => 0) fun _ => h))) T n) :
    Budget (Sum.elim cH (iCost h b o fun _ : A => 0))
      (((((σ.right (Dl Pt (Lab Sl In) X O) Unit).left HX HY).right (Ev Pt Sl In) Unit).comp (sim sum Γ P Z B A C)).absorb T) n := by
  have cost : (((σ.right (Dl Pt (Lab Sl In) X O) Unit).left HX HY).right (Ev Pt Sl In) Unit).Cost
      (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (fun _ => 0) fun _ => h))
      (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ : A => 0)) fun _ => h)) :=
    Simu.Cost.right _ (Simu.Cost.left _ (fun t x => Ad.W.free (fun a => by rcases a with _ | _ | _ <;> rfl) _ _) fun _ => Nat.le_refl _)
      fun _ => Nat.le_refl _
  exact Owes.absorb (c := Sum.elim cH (iCost h b o fun _ : A => 0))
    (c' := Sum.elim cH (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (fun _ => 0) fun _ => h)))
    ((owes_of cost).comp (sim_owes h b o _ sum hL P Z B)) ⟨0, 0, Nat.le_refl _, trivial, fun _ _ => trivial, credit_nil ..⟩
    (fun _ => Nat.le_refl _) hT
end Frm.Late.Sum
