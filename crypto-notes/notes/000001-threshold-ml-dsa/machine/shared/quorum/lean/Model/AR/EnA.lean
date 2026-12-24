import Model.AR.LinkDefs
import Model.AR.Frame
import Model.AX.Lost
namespace E2E.AR.En
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AX
attribute [local irreducible] unifT
variable {K : Kem1} {α β : Type}

def z0 (cap : Caps) : RW K := ⟨({}, {}), [], [], iw0 cap, []⟩
theorem stable_const (a : Rat) : Stable (K := K) fun _ => a := ⟨fun _ _ _ => rfl, fun Γ k => by
  cases h : look Γ k with
  | some y => rw [E_lazy_some h]
  | none => rw [E_lazy_none h, Fr.unif_big]; exact (PF.E_one Fr.mass_big a).symm⟩
theorem all_supp {Q A γ τ : Type} {p : γ → Prop} {T : Prog Q A γ} (h : SK.All p T) {st : Step τ Q A} {t : τ} {r : γ × τ}
    (hr : (T.run st t).Supp r) : p r.1 := by
  induction T generalizing t with
  | ret x => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, _, hr⟩ := supp_bind hr; exact ih u.1 (h u.1) hr
  | coin d f ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr
theorem up_run {bx nk cm} (T : BP K α) (x : SB K) (F : α × SB K → Rat) :
    ((up T).run (ksA bx nk cm) x).E F = (T.run (ks bx nk cm) x).E F := by
  induction T generalizing x with
  | ret a => rw [up]; simp only [run]
  | coin d k ih => rw [up]; simp only [run, E_bind]; exact E_congr _ fun b => ih b x
  | ask q k ih =>
    rw [up]; simp only [run, E_bind, ks]
    refine E_congr _ fun r => ?_
    obtain ⟨a, y⟩ := r
    cases a <;> first | (dsimp only; rw [E_pure]; exact ih _ _) | (dsimp only; rw [E_run_fail, E_zero_dist])
theorem ks_eval {bx nk cm} (y : SB K) (L : AK.LSt K) (h : Nat) (u : KCall K) (G : BA K × SB K → Rat) :
    (ks bx nk cm (setL y L) (.eval h u)).E G =
      (kx bx nk cm y (.q (.eval h u))).E fun r => match r.1 with | .a a => G (a, setL r.2 L) | _ => 0 := by
  have e : AK.boxL L (.q (.eval h u)) = AK.low (.q (.eval h u)) fun a => .ret (.a a, L) := rfl
  show (((((AK.boxL L (.q (.eval h u))).run (kx bx nk cm) (setL y L)).map _).bind _)).E G = _
  rw [e, E_bind, E_map]
  simp only [AK.low, run, E_bind, kx, E_map]
  refine E_congr _ fun r => ?_
  obtain ⟨a, t⟩ := r
  cases a <;> first | (dsimp only; rw [E_run_fail]) | (simp only [run, E_pure]; rfl)
theorem send_run {bx nk cm} (l : List AK.Await) (v : α) (L : AK.LSt K) (φ : α → AK.LSt K) (y : SB K) (F : α × SB K → Rat) :
    ((AK.sendL l (.ret v)).run (kx bx nk cm) y).E (fun r => F (r.1, setL r.2 (φ r.1))) =
      ((each (fun e : AK.Await => getBig e.call) l).run (ks bx nk cm) (setL y L)).E fun r => F (v, setL r.2 (φ v)) := by
  induction l generalizing y with
  | nil => simp only [AK.sendL, each, run, E_pure]; rfl
  | cons e l ih =>
    simp only [AK.sendL, AK.lowB, AK.low, each, getBig, Prog.bind, run, E_bind, AK.Await.call, ks_eval]
    refine E_congr _ fun r => ?_
    obtain ⟨a, t⟩ := r
    cases a with
    | a a => cases a <;> first
      | (dsimp only; rw [E_run_fail, E_run_bind, E_run_fail])
      | (dsimp only; rw [Prog.bind, E_run_map]; exact ih t)
    | _ => dsimp only; rw [E_run_fail]
theorem lift_run (cap : Caps) (E : Env) (U : Setup) (T : Prog (SQ K) (SA K) α) (s : RS K) (Γ : GT K) (F : (α × Setup × RS K) × GT K → Rat) :
    (((liftS T).via (implGA cap E) (U, s)).run lzG Γ).E F = ((T.via (implG U cap E) s).run lzG Γ).E fun r => F ((r.1.1, U, r.1.2), r.2) := by
  induction T generalizing s Γ with
  | ret a => rw [liftS]; simp only [via, run, E_pure]
  | coin d k ih => rw [liftS]; simp only [via, run, E_bind]; exact E_congr _ fun b => ih b s Γ
  | ask q k ih => rw [liftS]; simp only [via, implGA, E_run_bind, E_run_map]; exact E_congr _ fun r => ih _ _ _

def _root_.E2E.AR.Cx.at (c : Cx) (U : Setup) : Cx := { c with U := U }
variable (c : Cx)
/-- The right side; the store of the simulator is put into the state. -/
noncomputable def runA (T : PX K (α × ZS K)) (U : Setup) (z : RW K) : Dist ((α × ZS K) × Setup × RW K) :=
  ((T.via (implGA c.cap c.E) (U, z.used, z.known, z.w)).run lzG z.Γ).map fun r =>
    (r.1.1, r.1.2.1, ⟨r.1.1.2.x, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2, r.2⟩)
theorem runA_ret (v : α × ZS K) (U z g) : (runA c (.ret v) U z).E g = g (v, U, { z with x := v.2.x }) := by
  simp only [runA, via, run, E_map, E_pure]
theorem runA_lift (T : M K β) (k : β × SB K → PX K (α × ZS K)) (U) (z : RW K) (g) :
    (runA c ((liftS (T z.x)).bind k) U z).E g = (runR (c.at U) T z).E fun r => (runA c (k (r.1, r.2.x)) U r.2).E g := by
  rw [Fr.E_runR]; simp only [runA, E_map, Fr.via_bind, lift_run]; rfl
theorem runA_cor (p : Party) (k : SAA K → PX K (α × ZS K)) (U) (z : RW K) (g) : (runA c (.ask (.cor p) k) U z).E g =
    (corI U c.cap p z.w).E fun r => (runA c (k (.opened r.1)) (U.add p) { z with w := r.2 }).E g := by
  simp only [runA, E_map, via, implGA, Prog.bind, run, E_bind]
theorem runA_stable (T : PX K (α × ZS K)) (g : (α × ZS K) × Setup × RW K → Rat)
    (hg : ∀ o U (z : RW K), Stable fun Γ => g (o, U, { z with Γ := Γ })) (U) (z : RW K) : Stable fun Γ => (runA c T U { z with Γ := Γ }).E g := by
  simp only [runA, E_map]
  exact Fr.stab_run _ (fun r : ((α × ZS K) × Setup × RS K) × GT K => g (r.1.1, r.1.2.1, ⟨r.1.1.2.x, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2, r.2⟩))
    fun a => hg a.1 a.2.1 ⟨a.1.2.x, a.2.2.1, a.2.2.2.1, a.2.2.2.2, []⟩
structure Joint (a : ZA K) (x : SB K) (b : ZS K) (U : Setup) (z : RW K) : Prop where
  eq : b.U = a.U ∧ U = a.U ∧ b.met = a.met ∧ b.gone = a.gone ∧ z.x = b.x
  inv : RInv (c.at a.U) a.s x b.σ z
  lite : Lite a x b.t
/-- One command keeps the relation, for all values f, g. -/
def StepLe (d : Dist ((RAnsA K × ZA K) × SB K)) (T : PX K (RAnsA K × ZS K)) (U : Setup) (z : RW K) (ok : RAnsA K → Prop) : Prop :=
  ∀ (f : (RAnsA K × ZA K) × SB K → Rat) (g : (RAnsA K × ZS K) × Setup × RW K → Rat),
    (∀ r r', r'.1.1 = r.1.1 → ok r.1.1 → Joint c r.1.2 r.2 r'.1.2 r'.2.1 r'.2.2 → f r ≤ g r') →
    (∀ r, ¬ BorneA r.1.2.U r.1.2.s → f r ≤ 0) → (∀ r', 0 ≤ g r') → (∀ o U (z : RW K), Stable fun Γ => g (o, U, { z with Γ := Γ })) →
    d.E f ≤ (runA c T U z).E g
omit c in
theorem on_supp {γ : Type} {d : Dist γ} {p : γ → Prop} (h : ∀ r, d.Supp r → p r) (f : γ → Rat) : d.E f = d.E fun r => if p r then f r else 0 :=
  E_congr_supp fun r hr => by rw [if_pos (h r hr)]
omit c in
theorem ite_le {p : Prop} {d : Decidable p} {u v : Rat} (h : p → u ≤ v) (n : 0 ≤ v) : @ite _ p d u 0 ≤ v := by
  split
  · exact h ‹_›
  · exact n
omit c in
theorem partySlot_erase (s : RWorld K) (q : RCmd K) : partySlot (erase s) q = partySlot s q := by
  cases q <;> first | rfl | (simp only [partySlot, erase_get, Option.map_map]; rfl)
omit c in
theorem partySlot_wake (s : RWorld K) (q : RCmd K) : partySlot (s.wake q) q = partySlot s q := by cases q <;> rfl

end E2E.AR.En
