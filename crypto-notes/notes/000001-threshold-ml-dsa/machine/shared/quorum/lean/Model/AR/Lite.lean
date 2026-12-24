import Model.AR.FaceX
import Model.AR.LiteD
import Model.AX.Lost
import Model.AX.BudL
import Model.SK.Eff
namespace E2E.AR
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AX
variable {K : Kem1} {α : Type}
namespace Li
variable {bx : ISt K → BQ K → KP K (BA K × ISt K)} (hb : ∀ s q, KA (who q = some ·) (Nm s.names.length) (bx s q)) {nk cm : Nat}
  {A M N : Party → Prop} {p : α → Prop} {T : BP K α} {n t : Nat} {x : SB K}
theorem St.more (h : St M N x t) {u} (le : t ≤ u) : St M N x u := { h with fuel := Nat.le_trans h.fuel le }
include hb
theorem nk_up (h : NK M p T n) (g : St M N x t) : AS (ksA bx nk cm) (fun a y => p a ∧ St M N y (t + n)) (up T) x := by
  induction T generalizing n t x with
  | ret a => exact ⟨h, g.more (Nat.le_add_right ..)⟩
  | coin d k ih => exact fun b => ih b (h b) g
  | ask q k ih =>
    rw [up]
    rintro ⟨a, y⟩ hr
    have g' : St M N y (t + vkLen q) := g.step hb (q := .q q) nofun h.1 hr
    cases a <;> first | exact as_fail | skip
    rename_i b
    have := ih b (h.2.2 b) g'
    rwa [show t + vkLen q + (n - vkLen q) = t + n by have := h.2.1; omega] at this
theorem nk_lo (h : NK A p T n) {r} (hr : (T.run (ks bx nk cm) x).Supp r) : Lo A x r.2 := by
  induction T generalizing n x with
  | ret a => rw [supp_pure hr]; exact .refl ..
  | coin d k ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr
  | ask q k ih =>
    obtain ⟨u, hu, hr⟩ := supp_bind hr
    refine Lo.trans ?_ (ih _ (h.2.2 _) hr)
    obtain ⟨v, hv, hu⟩ := supp_bind hu
    obtain ⟨w, hw, rfl⟩ := supp_map hv
    have a := ((as_boxL hb x.2.L (.q q) nofun x).supp hw).1
    split at hu
    · rw [supp_pure hu]; exact ⟨a.len, a.keys.mono h.1⟩
    · exact (no_zero hu).elim
omit hb
theorem ek_made {cd} {u : Party} {r} (h : (ksA (RO.early (boxI cd true)) nk cm x (.q (.ek u))).Supp r) : (r.2.2.keys u).isSome := by
  obtain ⟨a, h5, rfl⟩ := supp_map h
  obtain ⟨b, h4, h6⟩ := supp_bind h5
  obtain ⟨c, h3, rfl⟩ := supp_map h4
  obtain ⟨d, h0, rfl⟩ := supp_map h3
  obtain ⟨e, h1, h2⟩ := supp_bind h0
  rw [supp_pure h6]
  have k := (kem_step h1).2
  obtain ⟨e, f⟩ := e
  cases e <;> first | (rw [supp_pure h2]; exact k) | (obtain ⟨_, z, _⟩ := supp_bind h2; exact (no_zero z).elim)
theorem eff_proc {U named q} {s s' : RWorld K} (h : SK.L.Eff U named q s s') {I : Party → Head → Prop} (a : ∀ P ∈ s.procs, I P.p P.hd)
    (b : ∀ u hd c d e, q = .task u hd c d e → hd.S.Pairwise (· < ·) → I u hd) : ∀ P ∈ s'.procs, I P.p P.hd := by
  have set : ∀ {i : Nat} {P P' : RProc K}, s.procs[i]? = some P → SK.L.Fix P P' → s'.procs = s.procs.set i P' → ∀ Q ∈ s'.procs, I Q.p Q.hd :=
    fun g f e Q m => by
      rcases List.mem_or_eq_of_mem_set (e ▸ m) with m | rfl
      · exact a Q m
      · rw [f.1, f.2.1]; exact a _ (List.mem_of_getElem? g)
  have app : ∀ {P : RProc K}, I P.p P.hd → s'.procs = s.procs ++ [P] → ∀ Q ∈ s'.procs, I Q.p Q.hd := fun g e Q m => by
    rcases List.mem_append.1 (e ▸ m) with m | m
    · exact a Q m
    · rw [List.mem_singleton.1 m]; exact g
  cases h with
  | same e => exact e ▸ a
  | put _ _ _ g f e => exact set g f.fix e
  | approve _ _ _ _ e => exact e ▸ a
  | task P _ _ g f _ _ _ _ _ e => exact app (b _ _ _ _ _ g f.1) e
  | copy _ _ _ g e => exact app (a _ (List.mem_of_getElem? g)) e
  | first _ _ _ _ _ _ _ g _ f _ _ _ _ e => exact set g f e
  | emit _ _ _ _ _ _ _ g _ f _ _ _ _ _ _ e => exact set g f e
  | fail _ _ _ _ _ g _ f _ _ _ e => exact set g f.fix e
  | begin _ _ _ _ _ _ _ _ _ _ g _ f _ _ _ _ _ _ _ _ _ _ _ e => exact set g f e
theorem NK.and {p' : α → Prop} (h : NK A p T n) (h' : SK.All p' T) : NK A (fun a => p a ∧ p' a) T n := by
  induction T generalizing n with
  | ret a => exact ⟨h, h'⟩
  | coin d k ih => exact fun b => ih b (h b) (h' b)
  | ask q k ih => exact ⟨h.1, h.2.1, fun a => ih a (h.2.2 a) (h' a)⟩
theorem wake_same (s : RWorld K) (q : RCmd K) : (s.wake q).procs = s.procs ∧ (s.wake q).eks = s.eks := by cases q <;> exact ⟨rfl, rfl⟩
end Li
open Li
variable {a : ZA K} {x y : SB K} {t : Nat} {p : Party}
theorem Lite.st (h : Lite a x t) : St (· ∈ a.met) (· ∈ a.met) x t := ⟨h.cool, h.lt, h.fuel, fun q => (h.met q).2, fun q => (h.met q).1⟩
theorem Lite.of (h : St (· ∈ a.met) (· ∈ a.met) x t) (e : ∀ q, ¬ Cor a.U q ∨ q ∈ a.gone → a.s.eks q = none)
    (g : ∀ P ∈ a.s.procs, P.p ∈ a.met ∧ (a.U.par P.hd).places.Nodup) : Lite a x t :=
  ⟨h.cool, h.lt, h.fuel, fun q => ⟨h.dn q, h.up q⟩, e, g⟩
theorem lite_go (c : Cx) (h : Lite a x t) (U : Setup) (pl : ∀ hd, (U.par hd).places = (a.U.par hd).places) (q : RCmd K)
    (h1 : ∀ p, q ≠ .ek p) (h2 : ∀ p a, q ≠ .setEk p a) (h3 : ∀ p hd u v w, q = .task p hd u v w → Keyed U a.met p hd) :
    AS (c.sa K) (fun r y => Lite r.2 y (t + 255 * q.isMsg)) (goA c.cap c.E c.np c.named a U q []) x := by
  obtain ⟨e1, e2⟩ := wake_same a.s q
  have w := (w_step (A := (· ∈ a.met)) (U := U) (cap := c.cap) (E := c.E) (s := a.s.wake q) c.np c.named q
    (fun P m => by rw [pl]; exact h.proc P (e1 ▸ m)) h1 h2 h3).and (SK.L.rctrl_all U c.cap c.E c.np c.named a.s q)
  refine (nk_up (ka_early c.cd true) w h.st).bind fun r y g => Lite.of g.2 (fun u v => ?_) ?_
  · show r.2.eks u = none
    rw [g.1.1, e2]; exact h.eks u v
  · exact eff_proc g.1.2 (I := fun u hd => u ∈ a.met ∧ (a.U.par hd).places.Nodup) (fun P m => h.proc P (e1 ▸ m))
      fun _ _ _ _ _ e z => ⟨(h3 _ _ _ _ _ e).1, places_nodup z⟩
attribute [local irreducible] rctrl in
theorem lite_step (c : Cx) (h : Lite a x t) (q : RCmd K) :
    AS (c.sa K) (fun r y => Lite r.2 y (t + 255 * q.isMsg)) (rctrlA c.cap c.E c.np c.named a (.c q)) x := by
  have no : Lite a x (t + 255 * q.isMsg) := { h with fuel := Nat.le_trans h.fuel (Nat.le_add_right ..) }
  unfold rctrlA; dsimp only
  refine as_ite no ?_
  split
  · rintro ⟨b, y⟩ hr
    cases b <;> first | exact as_fail | skip
    exact Lite.of (h.st.step (ka_early c.cd true) (q := .adv _) nofun nofun hr) h.eks h.proc
  · next u =>
    refine AS.bind (p := fun (r : RAns K × RWorld K) y => Lite { a with s := r.2, met := [u] ++ a.met } y (t + 255 * 1)) ?_ fun _ _ g => g
    simp only [rctrl, rstep, RWorld.wake, getEk, Prog.map, Prog.bind, up]
    rintro ⟨b, y⟩ hr
    have g := St.step (ka_early c.cd true) (M := (· ∈ u :: a.met)) { h.st with up := fun q z => List.mem_cons_of_mem _ ((h.met q).2 z) }
      (q := .q (.ek u)) nofun (fun _ e => by cases e; exact List.mem_cons_self) hr
    cases b <;> first | exact as_fail | skip
    next b =>
    cases b <;> first | exact fun b => b.elim | skip
    exact Lite.of (St.more { g with dn := fun q m => (List.mem_cons.1 m).elim (fun e => by rw [e]; exact ek_made hr) (g.dn q) } (Nat.le_add_right ..))
      h.eks fun P m => ⟨List.mem_cons_of_mem _ (h.proc P m).1, (h.proc P m).2⟩
  · next u e =>
    split
    · next z =>
      simp only [rctrl, rstep, RWorld.wake, still, up, Prog.map, Prog.bind]
      by_cases g : K.ok e = true ∧ a.s.eks u = none
      · erw [if_pos g]
        refine Lite.of no.st (fun q v => ?_) h.proc
        refine (if_neg fun w => ?_).trans (h.eks q v)
        rw [w] at v; exact v.elim (· (Bool.and_eq_true_iff.1 z).2) (@of_decide_eq_true _ (_) (Bool.and_eq_true_iff.1 z).1)
      · erw [if_neg g]; exact no
    · exact no
  · split
    · next z => exact lite_go c h (a.U.less a.gone) (fun _ => rfl) (.task ..) nofun nofun fun _ _ _ _ _ e => by cases e; exact z
    · exact no
  · next b1 b2 b3 => exact lite_go c h _ (fun _ => rfl) _ b1 b2 fun _ _ _ _ _ e => (b3 _ _ _ _ _ e).elim

theorem stLite (K : Kem1) : StLite K := fun c _ _ _ q h _ hr =>
  have g := (lite_step c h q).supp hr
  ⟨g, fun e => { g with fuel := by rw [e]; exact h.fuel }⟩
theorem lite0 (U : Setup) : Lite (K := K) { U := U } ({}, {}) 0 :=
  ⟨nofun, ⟨nofun, nofun⟩, Nat.le_refl _, fun _ => ⟨nofun, nofun⟩, fun _ _ => rfl, nofun⟩
theorem lite_claim (h : Lite a x t) : Lite { a with U := a.U.add p } x t :=
  ⟨h.cool, h.lt, h.fuel, h.met, fun q v => h.eks q (v.imp (fun v z => v (AL.cor_addOn.2 (.inl z))) id), h.proc⟩
theorem corruption_cold (f : CorruptionOut p x y) : y.2.L.cold = x.2.L.cold ∧ y.2.L.mk' = x.2.L.mk' ∧ y.1 = x.1 ∧ y.2.keys = x.2.keys := by
  rw [f.eq]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem lite_due (h : Lite a x t) (f : CorruptionOut p x y) : y.2.L.due.length ≤ t := by
  have := due_len y.2.L; have := h.fuel; have := congrArg List.length (corruption_cold f).1; omega
theorem lite_corruption {c : Cx} {r} (h : Lite a x t) (cn : a.U.Can p) (f : CorruptionOut p x y)
    (hr : ((each (fun e : AK.Await => getBig e.call) y.2.L.due).run (c.st K) y).Supp r) :
    Lite { a with U := a.U.add p, gone := p :: a.gone } (setL r.2 y.2.L.sent) (t - y.2.L.due.length) := by
  obtain ⟨e1, e2, e3, e4⟩ := corruption_cold f
  have lo := nk_lo (A := fun _ => False) (ka_early c.cd true) (z_each (fun _ => z_getBig rfl) _) hr
  refine ⟨fun e m => ?_, ⟨fun u n b => ?_, fun e m => ?_⟩, ?_, fun q => (h.met q).trans ⟨fun z => lo.keys.1 q (e4 ▸ z), fun z => ?_⟩,
    fun q v => v.elim (fun v => (lite_claim (p := p) h).eks q (.inl v)) fun v => h.eks q ((List.mem_cons.1 v).imp
      (fun e k => by have := cn.2.1; rw [← e, k] at this; cases this) id), h.proc⟩
  · exact Bool.not_eq_true' _ ▸ (List.mem_filter.1 m).2
  · exact Nat.lt_of_lt_of_le (h.lt.1 u n (e2 ▸ b)) (e3 ▸ lo.len)
  · exact e2 ▸ h.lt.2 e (e1 ▸ (List.mem_filter.1 m).1)
  · have := due_len y.2.L; have := h.fuel; have := congrArg List.length e1
    show (y.2.L.cold.filter fun e => !y.2.L.hot e.x.2).length ≤ _
    omega
  · exact e4 ▸ (lo.keys.2 q z).resolve_right id

end E2E.AR
