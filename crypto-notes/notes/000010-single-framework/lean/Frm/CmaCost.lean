import Frm.Joins
namespace Frm
open Skel Skel.Prog Skel.Dist Comp
variable {Pt Pb Pp In Sl X O Out Sg HX HY A C A' C' α : Type}

/-- A call of H costs h, and an activation of a party costs a. -/
def sCost (h a : Nat) : SH Pt In HX ⊕ ((Pt × Act Sl In) ⊕ (A ⊕ HX)) → Nat
  | .inl (.hash _) => h | .inr (.inl _) => a | .inr (.inr (.inr _)) => h | _ => 0

theorem layer_cost {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O) (h o : Nat)
    (σ : Simu A' C' (BN Pt (Lab Sl In) X O ⊕ A) (BD Pt (Lab Sl In) X O ⊕ C)) :
    (((σ.left HX HY).right (Pt × Act Sl In) Unit).comp (simRun Γ P B A C)).Cost
      (fun q => sCost (In := In) h (h * L + o) (.inr q)) (iCost h 0 o fun _ => 0) := by
  refine Simu.Cost.comp (Simu.Cost.right _ (Simu.Cost.left _ (fun t a => ?_) fun _ => Nat.le_refl _) fun _ => ?_)
    (simRun_cost hL P B h 0 o fun _ => 0)
  · have e : (fun a : BN Pt (Lab Sl In) X O ⊕ A => Sum.elim (fun _ => 0) (fun _ => 0) a) = fun _ => 0 := by funext a; cases a <;> rfl
    exact e ▸ budget_zero _ _
  · simp [sCost]

/-- **Calls of the EUF-CMA adversary**, on any MPC layer: one signature and L + c calls of H for each activation of a party, if
the program calls H at most L times a step and sim at most c times, and one call of H for each call of T. -/
theorem Ev.engine_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L c : Nat} (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O) (mk idx n)
    {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} (hc : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c) (o0 : Out)
    (σ : Simu A C _ _) {T qH qS} (h1 : Budget (sCost 1 (L + c)) T qH) (h2 : Budget (sCost 0 1) T qS) (p : Pb) :
    let Z := Ev.toCma (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (Std.simStd Γ P mk idx n sim)).absorb T) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) Z qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) Z qS := by
  have s := Std.simStd_cost Γ P mk idx n hc o0
  have a : (iCost 1 0 c fun _ => 0) = Std.oHash (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) c := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have b : (iCost 0 0 1 fun _ => 0) = Std.oOpn (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have u := layer_cost hL P B 1 c σ
  have v := layer_cost hL P B 0 1 σ
  rw [a, Nat.one_mul] at u; rw [b, Nat.zero_mul, Nat.zero_add] at v
  have e1 : (fun q => Ev.tHash (.inr q)) = Std.fHash (Pt := Pt) (In := In) (HX := HX) := by funext q; cases q <;> rfl
  have e2 : (fun q => Ev.tEval (.inr q)) = Std.fEval (Pt := Pt) (In := In) (HX := HX) := by funext q; cases q <;> rfl
  exact Ev.toCma_budget (Simu.Cost.absorb (e1 ▸ u.comp s.1) (fun x => by cases x <;> simp [Ev.tHash, sCost]) h1)
    (Simu.Cost.absorb (e2 ▸ v.comp s.2) (fun x => by cases x <;> simp [Ev.tEval, sCost]) h2) p

namespace Pre
variable {c : QA Pt In HX → Nat}
theorem liftH_budget {h : Nat} (e : ∀ x, c (.hash x) = h) {U : Prog HX HY α} {n : Nat} (hU : Budget (fun _ => h) U n) :
    Budget c (liftH U : FP Pt Pb Pp In Out HX HY α) n := by
  induction U generalizing n with
  | ret x => trivial
  | ask x k ih =>
    simp only [liftH]
    exact ⟨e x ▸ hU.1, fun a => by rw [e]; cases a <;> first | exact ih _ (hU.2 _) | exact budget_fail _ _⟩
  | coin d k ih => exact fun b hb => ih b (hU b hb)
/-- Costs h, u and f for a call of H, pre and fin. -/
def qCost (h u f : Nat) : QA Pt In HX → Nat | .hash _ => h | .pre _ => u | .fin .. => f | _ => 0
def newCost (u : Nat) : Std.SA Pt → Nat | .new .. => u | _ => 0
theorem getPub_budget {h u f n} {k : Pb → FP Pt Pb Pp In Out HX HY α} (hk : ∀ p, Budget (qCost h u f) (k p) n) :
    Budget (qCost h u f) (getPub k) n := budget_ask0 rfl fun a => by cases a <;> first | exact hk _ | exact budget_fail _ _
theorem getAppr_budget {h u f n} {k : _ → FP Pt Pb Pp In Out HX HY α} (hk : ∀ p, Budget (qCost h u f) (k p) n) :
    Budget (qCost h u f) (getAppr k) n := budget_ask0 rfl fun a => by cases a <;> first | exact hk _ | exact budget_fail _ _
/-- **Calls of the simulator**: one pre for each new record, and one fin and c calls of H for each opening. -/
theorem simPre_cost (Γ : Prg Pt Pb In Nat X O HX HY) (P : Pol Pt) (mk : List Pt → Pp → Pb) (n : Nat)
    {sim : Nat → List Pb → In → Out → Prog HX HY (List O)} {c : Nat} (hc : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c)
    (h u f : Nat) : (simPre Γ P mk n sim).Cost (iCost h 0 (f + h * c) (newCost u)) (qCost h u f) := fun s q => by
  rcases q with (_ | ⟨i, g⟩ | ⟨a, x⟩ | ⟨a, x⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x <;> refine budget_map ?_ _
  · exact getAppr_budget fun _ => trivial
  · cases g <;> simp only [simE] <;> split <;> first | trivial | exact getPub_budget fun _ => trivial
  · exact getPub_budget fun _ => getAppr_budget fun _ => by split <;> trivial
  · simp only [simE]
    split
    · trivial
    · refine getPub_budget fun p => ⟨Nat.le_add_right _ _, fun z => ?_⟩
      cases z <;> first | exact budget_fail _ _ | skip
      refine budget_map (liftH_budget (h := h) (fun _ => rfl) ?_) _
      simpa [iCost, qCost] using (hc _ _ _ _).scale h
    · trivial
  · exact getPub_budget fun _ => trivial
  · exact budget_ask0 rfl fun _ => trivial
  · simp only [simS]; split
    · exact ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
    · trivial
  · simp only [simS]; split <;> trivial
  · exact liftH_budget (h := h) (fun _ => rfl) (budget_call _ x)
/-- **Calls of the adversary in the game with presignatures**, on any MPC layer: one fin and L + c calls of H for each activation
of a party, and one call of H for each call of T. -/
theorem engine_budget {Γ : Prg Pt Pb In Nat X O HX HY} {L c : Nat} (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O)
    (mk : List Pt → Pp → Pb) (n) {sim : Nat → List Pb → In → Out → Prog HX HY (List O)}
    (hc : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c) (σ : Simu A C _ _) {T : Prog _ _ (Pt × In × Sg)} {qH qF}
    (h1 : Budget (sCost 1 (L + c)) T qH) (h2 : Budget (sCost 0 1) T qF) (p : Pb) :
    let Z := toPre (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simPre Γ P mk n sim)).absorb T) p
    Budget gH Z qH ∧ Budget gF Z qF := by
  have z : newCost (Pt := Pt) 0 = fun _ => 0 := by funext q; cases q <;> rfl
  have u := (layer_cost hL P B 1 (0 + 1 * c) σ).comp (z ▸ simPre_cost Γ P mk n hc 1 0 0)
  have v := (layer_cost hL P B 0 (1 + 0 * c) σ).comp (z ▸ simPre_cost Γ P mk n hc 0 0 1)
  simp only [Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at u v
  have e1 : qCost 1 0 0 = fun q => tH (Pt := Pt) (In := In) (HX := HX) (.inr q) := by funext q; cases q <;> rfl
  have e2 : qCost 0 0 1 = fun q => tF (Pt := Pt) (In := In) (HX := HX) (.inr q) := by funext q; cases q <;> rfl
  have a := Simu.Cost.absorb (c := tH) (e1 ▸ u) (fun x => by cases x <;> simp [tH, sCost]) h1
  have b := Simu.Cost.absorb (c := tF) (e2 ▸ v) (fun x => by cases x <;> simp [tF, sCost]) h2
  constructor
  · refine budget_map (Prog.Budget.via (fun t q => ?_) a _) _
    rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩) <;>
    first | trivial | exact ⟨Nat.le_refl _, fun a => by rcases a with a | (_ | a) | (_ | a) <;> first | trivial | exact budget_fail _ _⟩
  · refine budget_map (Prog.Budget.via (fun t q => ?_) b _) _
    rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩) <;>
    first | trivial | exact ⟨Nat.le_refl _, fun a => by rcases a with a | (_ | a) | (_ | a) <;> first | trivial | exact budget_fail _ _⟩
end Pre

namespace Std
/-- Give the key to i, approve m₀, start a session, read the key from the log and sign m. -/
def stealKey (sg : X → In → Out) (x0 : X) (i : Pt) (W : List Pt) (m₀ m : In) :
    Prog (SH Pt In HX ⊕ ((Pt × Act (List Pt) In) ⊕ ((BN Pt (Lab (List Pt) In) X X ⊕ SA Pt) ⊕ HX)))
      (SB Pb HY ⊕ (Unit ⊕ ((BD Pt (Lab (List Pt) In) X X ⊕ (Pb ⊕ Bool)) ⊕ HY))) (Pt × In × Out) :=
  .ask (.inr (.inr (.inl (.inr (.give i))))) fun _ => .ask (.inl (.approve (i, m₀, none))) fun _ =>
  .ask (.inr (.inl (i, .begin W m₀))) fun _ => .ask (.inr (.inr (.inl (.inl .log)))) fun a => match a with
    | .inr (.inr (.inl (.inl (.log (e :: _))))) => .ret (i, m, sg e.2.2 m)
    | _ => .ret (i, m, sg x0 m)
/-- **The game against the parties can be won.** Against the program that opens the key, the adversary that reads the key from
one session forges on any other message, for every scheme whose signatures under generated keys verify, with a signer and a
verifier that are deterministic and do not call H. -/
theorem leak_forged (G : Prg Pt Pb In (List Pt) X X HX HY) (P : Pol Pt) (B : BoxPar Pt X X) (hc : B.cor = P.cor) (gen : Dist X)
    (pub : X → Pb) (sg : X → In → Out) (vf : Pb → In → Out → Prog HX HY Bool)
    (hv : ∀ k m, gen.Supp k → vf (pub k) m (sg k m) = .ret true) (D mk n uY) {i W} (hi : P.cor i = false) (hW : i ∈ W) (ho : P.ok W) (hQ : B.Q W) (ha : B.adm [0] fun v => v 0)
    {m₀ m : In} (hm : m ≠ m₀) :
    forge P false vf (scheme (leak G) P uY ((box B).on (stdSrc gen pub D mk n))) (stealKey sg B.x0 i W m₀ m) = gen.mass := by
  have s : ¬ P.Signed false [(i, m₀, none)] m := fun h => by
    obtain ⟨j, o, _, a⟩ := Ev.signed_free P h
    simp at a; exact hm a.2.1
  simp [forge, game, note, stealKey, Prog.out, Pr, mass, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run,
    Prog.map, Prog.bind, Prog.via, stdSrc, leak, infos, opn, advance, inR, HP.prog, read1, readAll, Prg.name, put, Approved,
    Cache.keep, Cache.val, hi, hW, ho, hQ, ha, hc, s]
  exact E_congr_supp fun k hk => by simp [hv k m hk, viaHash, Prog.run, ind]
end Std

end Frm
