import Model.AC.Step
import Model.AX.Lost
/-! Calm windows give the premise on sessions, at the committees of the end. -/
namespace E2E.AC
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.AX E2E.SK E2E.SK.L
open E2E.SK.N hiding box_supp lift
open E2E.SC hiding other
variable {K : Kem1} {named : Bool} {C : Clock} {c : CS} {z : ZA K} {cd : Codec} {nk cm : Nat} {σ : SL K} {α : Type} {G : List Party} (cap : Caps) (E : Env) (np : Nat)

structure CA (G : List Party) (named : Bool) (C : Clock) (c : CS) (z : ZA K) (σ : SL K) : Prop where
  ci : CJ G z.U named C c.1 z.s σ.1
  li : LI G σ.2.1
  gone : ∀ p ∈ G, Cor z.U p
  corrupted : ∀ P ∈ z.s.procs, Cor z.U P.p → P.p ∈ c.2
def Barred (z : ZA K) (x : RCmd K) : Prop := ∃ p, partySlot z.s x = some p ∧ Cor z.U p
attribute [local irreducible] rctrl in
theorem ctrl_ways (x : RCmd K) : (rctrlA cap E np named z (.c x) = .ret (.a .quiet, z) ∧ (Barred z x ∨ x.target = none ∧ ∀ h, x ≠ .copy h)) ∨
    (∃ y, x = .ro y ∧ rctrlA cap E np named z (.c x) = advA z y) ∨
    ¬ Barred z x ∧ ∃ g h l, rctrlA cap E np named z (.c x) = goA cap E np named z (z.U.recor g h) x l := by
  have f := fun d => (z.U.fit d).2.2.2
  unfold rctrlA; dsimp only
  split
  · next b => exact .inl ⟨rfl, .inl b⟩
  next b =>
  split
  · exact .inr (.inl ⟨_, rfl, rfl⟩)
  · exact .inr (.inr ⟨b, _, f, _, rfl⟩)
  · split
    · exact .inr (.inr ⟨b, _, f, _, rfl⟩)
    · exact .inl ⟨rfl, .inr ⟨rfl, nofun⟩⟩
  · split
    · exact .inr (.inr ⟨b, _, fun d => ((z.U.less z.gone).fit d).2.2.2, _, rfl⟩)
    · exact .inl ⟨rfl, .inr ⟨rfl, nofun⟩⟩
  · exact .inr (.inr ⟨b, _, f, _, rfl⟩)
attribute [local irreducible] rctrl rctrlA in
theorem ask_hr (I : CA G named C c z σ) (q : RCmd K) (ψ : RAns K → RAns K × CSt)
    (h0 : (Barred z q ∨ q.target = none ∧ ∀ h, q ≠ .copy h) → (ψ .quiet).2 = c.1 ∧ ∀ b, (ψ (.big b)).2 = c.1)
    (h2 : ∀ U, CJ G U named C c.1 z.s σ.1 → ¬ Barred z q → Hr (stL cd nk cm)
      (fun r u => Eff U named q (z.s.wake q) r.2 ∧ CJ G U named C (ψ r.1).2 r.2 u.1) (rctrl U cap E np named z.s q) σ) :
    Hr (stA cd nk cm) (fun r u => CA G named C r.1.2 r.2 u)
      (((upC (.ask q fun a => .ret (ψ a))).map fun r => (RAnsA.a r.1, r.2, c.2)).via (rctrlA cap E np named) z) σ := by
  rw [upC, Prog.map, Prog.bind, via]
  rcases ctrl_ways cap E np (z := z) (named := named) q with ⟨e, b⟩ | ⟨y, rfl, e⟩ | ⟨b, g, h, l, e⟩ <;> rw [e]
  · exact ⟨(h0 b).1 ▸ I.ci, I.li, I.gone, I.corrupted⟩
  · intro ⟨a, u⟩ hr
    cases a <;> first | exact fun b => b.elim | skip
    exact ⟨(h0 (.inr ⟨rfl, nofun⟩)).2 _ ▸ I.ci.stay (stA_aft (.refl I.ci.j.1) hr) (adv_kq I.li hr) 0, stA_li I.li hr, I.gone, I.corrupted⟩
  · rw [goA, Prog.map, bind_assoc']
    refine (hr_up (Hr.and (h2 _ (CJ.recor.2 I.ci) b) (li_hr _ I.li))).bind fun r u ⟨⟨ef, j⟩, _, k⟩ => ⟨CJ.recor.1 j, k, I.gone, fun X m x => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 m
    rcases eff_procs ef hj with ⟨P, a, f, _⟩ | ⟨_, _, _, P, _, a, _, f⟩ | ⟨_, _, rfl, _⟩
    · exact f.1 ▸ I.corrupted P (wake_procs z.s q ▸ a) (f.1 ▸ x)
    · exact f.1 ▸ I.corrupted P (wake_procs z.s q ▸ List.mem_of_getElem? a) (f.1 ▸ x)
    · exact absurd ⟨_, rfl, x⟩ b
theorem cor_add' {U : Setup} {p q : Party} (a : U.Can p) : Cor (U.add p) q ↔ Cor U q ∨ q = p := by
  simp only [Cor, Setup.add, Setup.addOn, Setup.recor, Bool.or_eq_true, decide_eq_true_iff]
  exact or_congr_right ⟨fun h => Prod.ext h.2.1 h.1, fun h => by subst h; exact ⟨rfl, rfl, a⟩⟩
theorem CJ.corruption {G U c s} {b : ISt K} (I : CJ G U named C c s b) (p : Party) : CJ G (U.add p) named C c s b :=
  (CJ.recor (U := U) (h := fun d => ((U.add p).fit d).2.2.2)).2 I
theorem clkC_hr (hC : 0 < C.per) (I : CA G named C c z σ) (x : CCmd K) :
    Hr (stA cd nk cm) (fun r u => CA G named C r.1.2 r.2 u) ((clkA C c (.c x)).via (rctrlA cap E np named) z) σ := by
  have rf : ∀ {γ : Type} (l : List γ), l ⊆ l := List.Subset.refl
  rw [clkA]; split
  · exact I
  next ns =>
  cases x with
  | tick d => exact ⟨I.ci.stay (.refl I.ci.j.1) (kq_of (.refl _)) d, I.li, I.gone, I.corrupted⟩
  | base q =>
    have nb : ∀ h, (q.target = some h ∨ q = .copy h) → partySlot z.s q = z.s.procs[h]?.map (·.p) →
        ¬ (Barred z q ∨ q.target = none ∧ ∀ h, q ≠ .copy h) := fun h t e b => by
      rcases b with ⟨p, a, b⟩ | b
      · obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 (e.symm.trans a)
        have x := List.getElem?_eq_getElem (show h < c.1.procs.length from I.ci.len ▸ (List.getElem?_eq_some_iff.1 hP).1)
        exact ns ⟨h, _, t, x, (I.ci.own h P _ ⟨hP, x⟩).1 ▸ I.corrupted P (List.mem_of_getElem? hP) b⟩
      · exact t.elim (fun t => nomatch b.1.symm.trans t) (b.2 h)
    have free : ∀ (q : RCmd K) (f : RAns K → RAns K), q.target = none → (∀ h, q ≠ .copy h) → (∀ p hd nm per sd, q ≠ .task p hd nm per sd) →
        Hr (stA cd nk cm) (fun r u => CA G named C r.1.2 r.2 u)
        (((upC (.ask q fun a => .ret (f a, c.1))).map fun r => (RAnsA.a r.1, r.2, c.2)).via (rctrlA cap E np named) z) σ := fun q f e n1 n2 =>
      ask_hr cap E np I q _ (fun _ => ⟨rfl, fun _ => rfl⟩) fun U J _ =>
        other cap E np J q n1 n2 rfl rfl rfl (rf _) (rf _) (by rw [e]) fun _ _ x => by rw [e] at x; cases x
    have tg : ∀ h, q.target = some h → partySlot z.s q = z.s.procs[h]?.map (·.p) → Hr (stA cd nk cm) (fun r u => CA G named C r.1.2 r.2 u)
        (((upC (match c.1.procs[h]? with
          | none => .ret (.quiet, c.1)
          | some X => if X.born + C.life ≤ c.1.now then .ask (.drop h) fun _ => .ret (.quiet, c.1) else .ask q fun a => .ret (a, c.1.took h X))).map
            fun r : RAns K × CSt => (RAnsA.a r.1, r.2, c.2)).via (rctrlA cap E np named) z) σ := fun h e st => by
      split
      · exact I
      next X hX =>
      split
      · exact free (.drop h) (fun _ => .quiet) rfl nofun nofun
      next lt =>
      refine ask_hr cap E np I q _ (fun b => absurd b (nb h (.inl e) st)) fun U J _ => other cap E np J q (fun _ x => by rw [x] at e; cases e)
        (fun _ _ _ _ _ x => by rw [x] at e; cases e) (c' := c.1.took h X) rfl rfl rfl ?_ ?_ (by rw [e]; rfl) fun h' X' a b => ?_
      · unfold CSt.took; dsimp only; split; exact List.subset_cons_self _ _; exact rf _
      · unfold CSt.took; dsimp only; split; exact List.subset_cons_self _ _; exact rf _
      · cases e.symm.trans a; cases hX.symm.trans b
        exact ⟨by omega, fun y => by simp [CSt.took, y], fun y => by simp [CSt.took, y]⟩
    cases q with
    | task p hd name x seed =>
      have e : clk C c.1 (.base (.task p hd name x seed)) = .ask (.task p hd name (c.1.now / C.per) seed) fun a : RAns K => .ret (a, match a with
          | .hello .. => c.1.drew p (p, hd.byte, decide (hd.kind = .reshare ∧ p.1 = hd.newDesc), c.1.now / C.per, seed) | _ => c.1) := by
        rw [clk]; congr 1; funext a; cases a <;> rfl
      rw [e]
      exact ask_hr cap E np I _ _ (fun _ => ⟨rfl, fun _ => rfl⟩) fun U J b => task_step cap E np hC J (fun m => b ⟨p, rfl, I.gone p m⟩) ..
    | copy h => exact ask_hr cap E np I _ _ (fun b => absurd b (nb h (.inr rfl) rfl)) fun U J _ => copy_step cap E np J h
    | first | reply | handed | fin | request | «unseal» | phase | check | free => exact tg _ rfl rfl
    | _ => exact free _ id rfl nofun nofun
theorem clkA_hr (hC : 0 < C.per) (I : CA G named C c z σ) (q : CCmdA K) :
    Hr (stA cd nk cm) (fun r u => ∃ G, CA G named C r.1.2 r.2 u) ((clkA C c q).via (rctrlA cap E np named) z) σ := by
  cases q with
  | c x => exact (clkC_hr cap E np hC I x).mono fun _ _ y => ⟨G, y⟩
  | corrupt p =>
    rw [clkA, via, rctrlA]; dsimp only
    split
    · refine ⟨G, (?_ : CA G named C c (z.free p) σ)⟩
      rcases free_cases z p with e | ⟨-, e⟩ <;> rw [e]
      · exact I
      · exact ⟨I.ci.eks _, I.li, I.gone, I.corrupted⟩
    next a =>
    have a := Classical.not_not.1 a
    have fl : ∀ P ∈ z.s.procs, Cor (z.U.add p) P.p → P.p ∈ p :: c.2 := fun P m x =>
      ((cor_add' a).1 x).elim (fun y => List.mem_cons_of_mem _ (I.corrupted P m y)) fun y => y ▸ List.mem_cons_self
    split
    · intro ⟨y, u⟩ hr
      cases y <;> first | exact fun b => b.elim | skip
      exact ⟨_, ((I.ci.stay (stA_aft (.refl I.ci.j.1) hr) (kq_of (stA_kp rfl (.refl _) hr)) 0).more (List.subset_cons_self ..)).corruption p,
        stA_li I.li hr, fun q m => (cor_add' a).2 ((List.mem_cons.1 m).symm.imp_left (I.gone q)), fl⟩
    · exact ⟨G, (I.ci.eks _).corruption p, I.li, fun q m => (cor_add' a).2 (.inl (I.gone q m)), fl⟩
theorem via_ca (hC : 0 < C.per) (T : Prog (CCmdA K) (RAnsA K) α) (I : CA G named C c z σ) :
    Hr (stA cd nk cm) (fun r u => ∃ G, CA G named C r.1.2 r.2 u) ((T.via (clkA C) c).via (rctrlA cap E np named) z) σ := by
  induction T generalizing c z σ G with
  | ret x => exact ⟨G, I⟩
  | coin d k ih => exact fun x => ih x I
  | ask q k ih => rw [via, SC.via_bind]; exact (clkA_hr cap E np hC I q).bind fun r u ⟨_, a⟩ => ih r.1.1 a
attribute [local irreducible] rctrlA clkA in
theorem hopCalm (K : Kem1) : StmtCalm K := fun cd U cap np nk cm named C α A fin hC => by
  unfold rplayA rprogA clockedA
  refine E_mono _ fun E => ?_
  dsimp only
  rw [Prog.map, SC.via_bind, bind_assoc', Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  obtain ⟨y, hy, rfl⟩ := supp_map hv
  cases supp_pure hy
  have j : CI U named C {} ({} : RWorld K) {} := CI.init ⟨fun _ _ ⟨_, m, _⟩ => (nomatch m), fun _ _ _ ⟨_, m, _⟩ => (nomatch m),
    fun _ _ _ _ ⟨_, m, _⟩ => (nomatch m), fun _ _ _ _ _ _ _ ⟨_, m, _⟩ => nomatch m⟩ rfl
  refine (hr_box (u := ({}, {}, {}, [])) (via_ca (G := []) (c := ({}, [])) (z := { U := U }) cap E np hC (A E)
    ⟨⟨j.j, j.w, j.r, j.len, j.idle, j.own, j.uniq, fun _ _ _ _ a => .inr (j.non _ _ _ _ a), j.rid⟩, ⟨rfl, nofun, nofun, nofun, nofun⟩, nofun, nofun⟩)).E_le
    fun x t ⟨_, a⟩ => ?_
  rw [if_pos trivial, calmOrA]
  split
  · next b => exact le_of_eq' (by rw [via, Prog.bind, if_pos (b.elim (fun w => borneA (a.ci.borne .act fun _ _ => w _)) id)])
  · rw [up]; simp only [run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _

end E2E.AC
