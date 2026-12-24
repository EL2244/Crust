import Frm.StdOpen
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O Out HX HY : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {P : Pol Pt} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d n : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} {ε : Rat} {x0 : X}
  {m : Gh Pt In Sl X O HX HY} {f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat}
  {f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat}

def Good (uY : List HY) (G : RS Pt Pb In Sl X O HX HY → Rat) : Prop := ∀ e s, Stable uY fun τ => G (e, (s, τ))
noncomputable def after (m : Gh Pt In Sl X O HX HY) (f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat) (nm : Sl × Option In)
    (x : In) (r : List O × Table HX HY) : Rat :=
  f' (.inr (.inl (replay m.s nm x [] r.1).1), ((replay (Pb := Pb) m.s nm x [] r.1).2, (m.k, r.2, m.appr, m.s.given)))
theorem replay_given (s : MSt Pt In Sl O) (nm x vs l) : (replay (Pb := Pb) s nm x vs l).2.given = s.given := by
  unfold replay; split <;> rfl

theorem first_le (hε : 0 ≤ ε) (hs : Shape Γ idx d) (hf : Next Γ F P D mk idx d n ε x0 f f') (ok : Okay Γ F P D mk idx d n m)
    (a : Sl) (x : In) {x'} (hp : m.s.ph (Γ.name a x) = some (x', []))
    (good : Good uY fun u => (rStep F.gen F.pub D mk n uY Γ P x0 u (.inr (.inl (.opn a x)))).E f) (y : X) (lw op)
    (h1 : ∀ g, idx a = some g → lw g = .pure y ∧ op g = true) (h2 : idx a = none → y = m.k)
    (h3 : ∀ g, idx a ≠ some g → lw g = m.lw g ∧ op g = m.op g) (h4 : ∀ g, idx a = some g → m.op g = false) :
    (prodF lw (fun _ => x0) (List.range n)).E
        (fun es => (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) (.inr (.inl (.opn a x)))).E f) ≤
      ((trace Γ a (pubsOf mk idx m.s.ws (F.pub m.k) a) x' (two m.k y) d []).prog.run (lazy uY) m.τ).E (after m f' (Γ.name a x) x') +
        pot n ε op := by
  refine Rat.le_trans (le_of_eq' ((E_congr _ fun es => (ghost (good (real F.pub mk m es).1 (srcOf m es))
    (trace Γ a (pubsOf mk idx m.s.ws (F.pub m.k) a) x' (two m.k y) d []) m.τ).symm).trans (E_comm _ _ _))) ?_
  refine Rat.le_trans (E_mono_supp (g := fun r => after m f' (Γ.name a x) x' r + pot n ε op) fun r hr => ?_) ?_
  · obtain ⟨sg, cs, _⟩ := ok.bound _ _ _ hp
    have set : ∀ g, idx a = some g → (m.s.ws g).isSome := fun g e =>
      ok.cached g (cs _ (by show _ ∈ Γ.G a; rw [hs.groups, e]; simp))
    have un : ∀ nm, put m.s.tr (Γ.name a x) (some r.1) nm = none → nm ≠ Γ.name a x ∧ m.s.tr nm = none := fun nm e =>
      have q : nm ≠ Γ.name a x := fun q => by rw [q, put_self] at e; cases e
      ⟨q, (put_ne m.s.tr _ q).symm.trans e⟩
    have ok' : Okay Γ F P D mk idx d n { m with s := { m.s with tr := put m.s.tr (Γ.name a x) (some r.1) }, lw := lw, op := op, τ := r.2 } := by
      refine { ok with unset := fun g e => ?_, law := fun g e o => ?_, bound := fun nm z w t => ?_, unop := fun a' g i e => ?_
                       tr := fun nm l t => ?_ }
      · have := h3 g fun i => by have := set g i; rw [show m.s.ws g = none from e] at this; cases this
        exact ⟨(congrArg Dist.mass this.1).trans (ok.unset g e).1, this.2.trans (ok.unset g e).2⟩
      · have := h3 g fun i => by have := (h1 g i).2; rw [show op g = false from o] at this; cases this
        exact this.1.trans (ok.law g e (this.2.symm.trans o))
      · obtain ⟨p, q, u⟩ := ok.bound nm z w t; exact ⟨p, q, fun e => u (un nm e).2⟩
      · obtain ⟨q, e'⟩ := un _ e
        refine (h3 g fun j => q ?_).2.trans (ok.unop a' g i e')
        obtain ⟨o, inj⟩ := hs.fresh a g j
        rw [inj a' i]; simp [Prg.name, o]
      · by_cases q : nm = Γ.name a x
        · subst q; cases (put_self m.s.tr _ _).symm.trans t
          exact ⟨x', [], y, hp, h1, h2, ev_supp _ hr⟩
        · obtain ⟨z, w, u, b, c, e, v⟩ := ok.tr nm l ((put_ne m.s.tr _ q).symm.trans t)
          refine ⟨z, w, u, b, fun g i => ?_, e, ev_ext (run_ext _ hr) v⟩
          have := h3 g fun j => by have := (c g i).2; rw [h4 g j] at this; cases this
          exact ⟨this.1.trans (c g i).1, this.2.trans (c g i).2⟩
    refine Rat.le_trans (replay_le (uY := uY) hs hf ok' a x hp (put_self _ _ _)) (le_of_eq' ?_)
    simp only [after, idl, replay_put, replay_given]
  · rw [E_add]
    exact ar2 (E_le_const _ (f := fun _ => pot n ε op) (pot_nonneg n hε _) fun _ _ => Rat.le_refl)

theorem ar3 {a b c p : Rat} (h : a ≤ b + p) (h' : b ≤ c + 0) : a ≤ c + p := by grind
theorem ar4 {a b c p ε : Rat} (h : a ≤ b + p) (h' : b ≤ c + ε) : a ≤ c + (p + ε) := by grind

theorem step_opn (hε : 0 ≤ ε) (hs : Shape Γ idx d) (h : OutSim Γ F D mk idx d uY sim ε) (hf : Next Γ F P D mk idx d n ε x0 f f')
    (tf : Test f') (ok : Okay Γ F P D mk idx d n m) (a : Sl) (x : In)
    (good : Good uY fun u => (rStep F.gen F.pub D mk n uY Γ P x0 u (.inr (.inl (.opn a x)))).E f) :
    Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inl (.opn a x))) f f' := by
  cases hp : m.s.ph (Γ.name a x) with
  | none =>
    refine det hf (.inr (.inl (.val none))) m ok rfl rfl (fun es _ => (r_net ..).trans ?_) ((i_net ..).trans ?_)
    · simp only [exec, hp]; exact E_ret _ _ _ _
    · simp only [simE, hp]; exact E_ret _ _ _ _
  | some z =>
    obtain ⟨x', vs⟩ := z
    cases ht : m.s.tr (Γ.name a x) with
    | some l =>
      refine Rat.le_trans (replay_le hs hf ok a x hp ht) (le_of_eq' (congrArg (· + _) ((i_net ..).trans ?_).symm))
      simp only [simE, hp, ht]
      refine (E_ret _ _ _ _).trans ?_
      simp only [idl, replay_given]
    | none =>
      obtain ⟨sg, cs, e⟩ := ok.bound _ _ _ hp
      cases e ht
      have hi : (iStep Γ F P mk idx n sim uY (idl m) (.inr (.inl (.opn a x)))).E f' =
          (((F.eval m.k x').bind (sim a (pubsOf mk idx m.s.ws (F.pub m.k) a) x')).run (lazy uY) m.τ).E (after m f' (Γ.name a x) x') := by
        refine (i_net ..).trans ?_
        simp only [simE, hp, ht]
        refine (E_getPub F P Γ.once uY _ _ _ _ _ _).trans ((E_eval F P Γ.once uY _ _ _ _ sg _ _).trans ?_)
        rw [E_run_bind]
        exact E_congr _ fun r => (E_run_map _ _ _ _ _).trans (E_liftH F P Γ.once uY _ _ _ _ _ _)
      have ta : Test (after m f' (Γ.name a x) x') := fun r => tf _
      unfold Goal hid
      rw [hi]
      cases i : idx a with
      | none =>
        have p : pubsOf mk idx m.s.ws (F.pub m.k) a = [F.pub m.k] := by simp [pubsOf, i]
        refine ar3 (first_le hε hs hf ok a x hp good m.k m.lw m.op (fun g e => by rw [i] at e; cases e) (fun _ => rfl)
          (fun _ _ => ⟨rfl, rfl⟩) fun g e => by rw [i] at e; cases e) ?_
        rw [p]; exact h.key m.k a x' m.τ ok.supp i _ ta
      | some g =>
        have p : pubsOf mk idx m.s.ws (F.pub m.k) a = [F.pub m.k, mk ((m.s.ws g).getD [])] := by simp [pubsOf, i]
        have set := ok.cached g (cs _ (by show _ ∈ Γ.G a; rw [hs.groups, i]; simp))
        have o : m.op g = false := ok.unop a g i (by rw [← ht]; simp [Prg.name, (hs.fresh a g i).1])
        rw [draw_at m.lw (ok.lt g set), ok.law g set o, pot_put ε (ok.lt g set) o]
        have c := h.slot m.k a g ((m.s.ws g).getD []) x' m.τ ok.supp i _ ta
        rw [E_bind, ← p] at c
        refine ar4 (Rat.le_trans (E_mono _ fun y => first_le hε hs hf ok a x hp good y (setAt m.lw g (.pure y)) (put m.op g true)
          (fun g' e => by cases i.symm.trans e; exact ⟨setAt_self _ _ _, put_self _ _ _⟩) (fun e => by rw [i] at e; cases e)
          (fun g' e => have q : g' ≠ g := fun q => e (q ▸ i); ⟨setAt_ne _ _ q, put_ne _ _ q⟩)
          fun g' e => by cases i.symm.trans e; exact o) ?_) c
        rw [E_add]
        exact ar2 (E_le_const _ (f := fun _ => pot n ε (put m.op g true)) (pot_nonneg n hε _) fun _ _ => Rat.le_refl)

/-- **A program on the standard source that is simulatable from the output realizes the single-party algorithm.** -/
theorem sim_realizes (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Shape Γ idx d) (h : OutSim Γ F D mk idx d uY sim ε) :
    Realizes (n * ε) (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n)) (simStd Γ P mk idx n sim) (F.res P Γ.once uY) := by
  refine le_ghost (M := Gh Pt In Sl X O HX HY) (fun m => (hid n x0 m).map (real F.pub mk m))
    (fun m s c => s = idl m ∧ c = pot n ε m.op ∧ Okay Γ F P D mk idx d n m) _ (Good uY)
    (fun m s c h => h.2.1 ▸ pot_nonneg n hε _) (fun _ T g e s => stable_on (stdSrc F.gen F.pub D mk n) (exec Γ P x0) hY T g e s) (fun f f' h0 hf => ?_)
    fun m s c q hr f f' good tf hf => ?_
  · have p : pot n ε (fun _ => false) = n * ε := by simp [pot, lsum_const]
    have a : (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n)).init.E f = F.gen.E fun k => f ({}, ({ k := k }, [])) :=
      (E_map _ _ _).trans ((E_bind (F.gen.map fun k => ({ k := k } : SSt Pt X))
        (fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)) _).trans
        ((E_map _ _ _).trans (E_congr _ fun k => (E_map (fun t => (({ k := k } : SSt Pt X), t)) (Dist.pure ([] : Table HX HY)) _).trans
          (E_pure _ _))))
    have b : ((simStd Γ P mk idx n sim).on (F.res P Γ.once uY)).init.E f' = F.gen.E fun k => f' ({}, (k, [], [], [])) :=
      (E_map _ _ _).trans (E_map (fun k => ((k, [], [], []) : X × Table HX HY × List (Appr Pt In) × List Pt)) F.gen _)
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
    rcases q with q | (_ | ⟨i, g⟩ | ⟨a, x⟩ | ⟨a, x⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x
    · exact step_hon hε nx ok q
    · exact step_appr nx ok
    · exact step_hold nx ok i g
    · exact step_bind nx ok hs a x
    · exact step_opn hε hs h nx tf ok a x good
    · exact step_pub nx ok
    · exact step_give nx ok i
    · exact step_new hs nx ok g W
    · exact step_hand nx ok g i
    · exact step_hash hε nx ok x

end Frm.Std
