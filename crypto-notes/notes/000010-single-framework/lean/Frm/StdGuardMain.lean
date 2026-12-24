import Frm.StdGuardTill
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O Out HX HY α : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {P : Pol Pt} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d n : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} {ε : Rat} {x0 : X}
  {m : Gh Pt In Sl X O HX HY} {f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat}
  {f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat} {bad : X → In → Out → Prop}

def badE (bad : X → In → Out → Prop) (s : Ev.FS X Pt In HX HY) (q : Ev.TQ Pt In HX) (a : Ev.TA Pt Pb In Out HY) : Prop :=
  ∃ m o, q = .inr (.eval m) ∧ a = .inr (.out o) ∧ bad s.1 m o
noncomputable def butVal (uY : List HY) (ev : Prog HX HY Out) (bad : Out → Prop) (τ : Table HX HY)
    (s : Out → Prog HX HY (List O)) (G : List O × Table HX HY → Rat) : Rat :=
  (ev.run (lazy uY) τ).E fun r => if bad r.1 then 1 else ((s r.1).run (lazy uY) r.2).E G
theorem ar_but {a b c ε : Rat} (h : a ≤ b + (ε + c)) : a ≤ c + b + ε := by grind
theorem CloseBut.le {ev bad τ tr} {s : Out → Prog HX HY (List O)} (h : CloseBut uY ev bad τ ε tr s) {G} (hG : Test G) :
    tr.E G ≤ butVal uY ev bad τ s G + ε := by
  have := h G hG
  rw [E_run_bind] at this
  refine Rat.le_trans (ar_but this) (Rat.add_le_add_right.2 (le_of_eq' ?_))
  unfold Pr butVal
  rw [← E_add]
  refine E_congr _ fun r => ?_
  by_cases c : bad r.1 <;> simp [c, ind]

theorem but_first (tf : Test f') (a : Sl) (x : In) {x'} (hp : m.s.ph (Γ.name a x) = some (x', []))
    (ht : m.s.tr (Γ.name a x) = none) (sg : P.Signed Γ.once m.appr x') :
    butVal uY (F.eval m.k x') (bad m.k x') m.τ (sim a (pubsOf mk idx m.s.ws (F.pub m.k) a) x') (after m f' (Γ.name a x) x') ≤
      stepTill (simStd Γ P mk idx n sim) (F.res P Γ.once uY) (badE bad) (idl m) (.inr (.inl (.opn a x))) f' := by
  refine Rat.le_trans ?_ (le_of_eq' ((stepTill_adv _ _ _ _ _ _).trans (till_map (simE Γ P mk idx sim m.s (.opn a x)) _ _ _)).symm)
  simp only [idl, simE, hp, ht, getPub, till]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure ((.pub (F.pub m.k) : FC Pt Pb In Out HY), (m.k, m.τ, m.appr, m.s.given)) _).symm)
  rw [if_neg (by rintro ⟨_, _, e, _⟩; cases e)]
  simp only [till]
  show _ ≤ (if P.Signed Γ.once m.appr x' then ((F.eval m.k x').run (lazy uY) m.τ).map
    (fun r => ((.out r.1 : FC Pt Pb In Out HY), (m.k, r.2, m.appr, m.s.given))) else .zero).E _
  rw [if_pos sg]
  refine Rat.le_trans (E_mono _ fun r => ?_) (le_of_eq' (E_map _ _ _).symm)
  dsimp only
  by_cases c : bad m.k x' r.1
  · rw [if_pos c, if_pos ⟨_, _, rfl, rfl, c⟩]; exact Rat.le_refl
  · rw [if_neg c, if_neg (by rintro ⟨_, _, e, e', h⟩; cases e; cases e'; exact c h)]
    refine Rat.le_trans (le_of_eq' ?_) (run_le_till (fun _ => tf _) _ _)
    refine Eq.symm ((E_run_map (fAdv F P Γ.once uY) _ _ _ _).trans ?_)
    exact E_liftH F P Γ.once uY _ _ _ _ _ _

theorem but_opn (hε : 0 ≤ ε) (hs : Shape Γ idx d) (h : OutSimBut Γ F bad D mk idx d uY sim ε)
    (hf : Next Γ F P D mk idx d n ε x0 f f') (tf : Test f') (ok : Okay Γ F P D mk idx d n m) (a : Sl) (x : In)
    (good : Good uY fun u => (rStep F.gen F.pub D mk n uY Γ P x0 u (.inr (.inl (.opn a x)))).E f) :
    (hid n x0 m).E (fun es => (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) (.inr (.inl (.opn a x)))).E f) ≤
      stepTill (simStd Γ P mk idx n sim) (F.res P Γ.once uY) (badE bad) (idl m) (.inr (.inl (.opn a x))) f' + pot n ε m.op := by
  have up : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inl (.opn a x))) f f' → _ := fun g =>
    Rat.le_trans g (Rat.add_le_add_right.2 (step_le_till (simStd Γ P mk idx n sim) (F.res P Γ.once uY) (badE bad) (idl m) _ tf))
  cases hp : m.s.ph (Γ.name a x) with
  | none =>
    refine up (det hf (.inr (.inl (.val none))) m ok rfl rfl (fun es _ => (r_net ..).trans ?_) ((i_net ..).trans ?_))
    · simp only [exec, hp]; exact E_ret _ _ _ _
    · simp only [simE, hp]; exact E_ret _ _ _ _
  | some z =>
    obtain ⟨x', vs⟩ := z
    cases ht : m.s.tr (Γ.name a x) with
    | some l =>
      refine up (Rat.le_trans (replay_le hs hf ok a x hp ht) (le_of_eq' (congrArg (· + _) ((i_net ..).trans ?_).symm)))
      simp only [simE, hp, ht]
      refine (E_ret _ _ _ _).trans ?_
      simp only [idl, replay_given]
    | none =>
      obtain ⟨sg, cs, e⟩ := ok.bound _ _ _ hp
      cases e ht
      refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (but_first tf a x hp ht sg))
      have ta : Test (after m f' (Γ.name a x) x') := fun r => tf _
      unfold hid
      cases i : idx a with
      | none =>
        have p : pubsOf mk idx m.s.ws (F.pub m.k) a = [F.pub m.k] := by simp [pubsOf, i]
        refine ar3 (first_le hε hs hf ok a x hp good m.k m.lw m.op (fun g e => by rw [i] at e; cases e) (fun _ => rfl)
          (fun _ _ => ⟨rfl, rfl⟩) fun g e => by rw [i] at e; cases e) ?_
        rw [p]; exact (h.key m.k a x' m.τ ok.supp i).le ta
      | some g =>
        have p : pubsOf mk idx m.s.ws (F.pub m.k) a = [F.pub m.k, mk ((m.s.ws g).getD [])] := by simp [pubsOf, i]
        have set := ok.cached g (cs _ (by show _ ∈ Γ.G a; rw [hs.groups, i]; simp))
        have o : m.op g = false := ok.unop a g i (by rw [← ht]; simp [Prg.name, (hs.fresh a g i).1])
        rw [draw_at m.lw (ok.lt g set), ok.law g set o, pot_put ε (ok.lt g set) o]
        have c := (h.slot m.k a g ((m.s.ws g).getD []) x' m.τ ok.supp i).le ta
        rw [E_bind, ← p] at c
        refine ar4 (Rat.le_trans (E_mono _ fun y => first_le hε hs hf ok a x hp good y (setAt m.lw g (.pure y)) (put m.op g true)
          (fun g' e => by cases i.symm.trans e; exact ⟨setAt_self _ _ _, put_self _ _ _⟩) (fun e => by rw [i] at e; cases e)
          (fun g' e => have q : g' ≠ g := fun q => e (q ▸ i); ⟨setAt_ne _ _ q, put_ne _ _ q⟩)
          fun g' e => by cases i.symm.trans e; exact o) ?_) c
        rw [E_add]
        exact ar2 (E_le_const _ (f := fun _ => pot n ε (put m.op g true)) (pot_nonneg n hε _) fun _ _ => Rat.le_refl)

/-- **Simulation from the output, except on bad outputs.** The error for T is n ε plus the probability that the oracle gives a bad
output to T with the simulator inside. -/
theorem sim_but (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ idx d)
    (h : OutSimBut Γ F bad D mk idx d uY sim ε) (T : Prog (Qu Pt In Sl HX) (Ans Pt Pb In O HY) α) :
    Close (n * ε + strays F P Γ.once uY bad ((simStd Γ P mk idx n sim).absorb T))
      (T.out (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n)).sys)
      (((simStd Γ P mk idx n sim).absorb T).out (F.res P Γ.once uY).sys) := by
  refine till_ghost (M := Gh Pt In Sl X O HX HY) (I := F.res P Γ.once uY) (badE bad) (fun m => (hid n x0 m).map (real F.pub mk m))
    (fun m s c => s = idl m ∧ c = pot n ε m.op ∧ Okay Γ F P D mk idx d n m) _ (Good uY)
    (fun m s c h => h.2.1 ▸ pot_nonneg n hε _) (fun _ T g e s => stable_on (stdSrc F.gen F.pub D mk n) (exec Γ P x0) hY T g e s)
    (fun f f' hf => ?_) (fun m s c q hr f f' good _ tf hf => ?_) T
  · have p : pot n ε (fun _ => false) = n * ε := by simp [pot, lsum_const]
    have a : (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n)).init.E f = F.gen.E fun k => f ({}, ({ k := k }, [])) :=
      (E_map _ _ _).trans ((E_bind (F.gen.map fun k => ({ k := k } : SSt Pt X))
        (fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)) _).trans
        ((E_map _ _ _).trans (E_congr _ fun k => (E_map (fun t => (({ k := k } : SSt Pt X), t)) (Dist.pure ([] : Table HX HY)) _).trans
          (E_pure _ _))))
    have b : (F.res P Γ.once uY).init.E (fun s => f' ((simStd Γ P mk idx n sim).t0, s)) = F.gen.E fun k => f' ({}, (k, [], [], [])) :=
      E_map (fun k => ((k, [], [], []) : X × Table HX HY × List (Appr Pt In) × List Pt)) F.gen _
    rw [a, b]
    refine Rat.le_trans (E_mono_supp (g := fun k => f' ({}, (k, [], [], [])) + n * ε) fun k hk => ?_) ?_
    · have := hf ⟨k, {}, [], fun _ => false, fun _ => .pure x0, fun _ => false, []⟩ _ _ ⟨rfl, rfl,
        ⟨hk, fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => (by cases e),
          fun _ _ => ⟨E_pure _ _, rfl⟩, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ _ _ => rfl,
          fun _ _ e => (by cases e)⟩⟩
      refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans this (le_of_eq' (congrArg (_ + ·) p)))
      refine Eq.symm ((E_map _ _ _).trans ((E_const _ (f ({}, ({ k := k }, [])))).trans ?_))
      unfold hid; rw [prodF_mass _ fun _ => E_pure _ _]; simp
    · rw [E_add]
      exact ar2 (E_le_const _ (f := fun _ => (n : Rat) * ε) (p ▸ pot_nonneg n hε _) fun _ _ => Rat.le_refl)
  · obtain ⟨rfl, rfl, ok⟩ := hr
    have nx : Next Γ F P D mk idx d n ε x0 f f' := fun a m o =>
      Rat.le_trans (le_of_eq' (E_map (real F.pub mk m) (hid n x0 m) fun u => f (a, u)).symm) (hf a m _ _ ⟨rfl, rfl, o⟩)
    refine Rat.le_trans (le_of_eq' (E_map _ _ _)) ?_
    have up : ∀ {q}, Goal Γ F P D mk idx n uY sim ε x0 m q f f' → _ := fun {q} g =>
      Rat.le_trans g (Rat.add_le_add_right.2 (step_le_till (simStd Γ P mk idx n sim) (F.res P Γ.once uY) (badE bad) (idl m) q tf))
    rcases q with q | (_ | ⟨i, g⟩ | ⟨a, x⟩ | ⟨a, x⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x
    · exact up (step_hon hε nx ok q)
    · exact up (step_appr nx ok)
    · exact up (step_hold nx ok i g)
    · exact up (step_bind nx ok hs a x)
    · exact but_opn hε hs h nx tf ok a x good
    · exact up (step_pub nx ok)
    · exact up (step_give nx ok i)
    · exact up (step_new hs nx ok g W)
    · exact up (step_hand nx ok g i)
    · exact up (step_hash hε nx ok x)

end Frm.Std
