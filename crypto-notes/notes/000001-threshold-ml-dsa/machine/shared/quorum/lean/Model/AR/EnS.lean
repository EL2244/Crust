import Model.AR.EnA
import Model.AR.RulesX
import Model.AR.Lite
/-! One command of the game with adaptive corruption. -/
namespace E2E.AR.En
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AX
attribute [local irreducible] unifT rctrl sctrl
variable {K : Kem1} {c : Cx} {a : ZA K} {x : SB K} {b : ZS K} {U : Setup} {z : RW K} {ok : RAnsA K → Prop}

theorem no_le (J : Joint c a x b U z) (h : ok (.a .quiet)) :
    StepLe c ((Prog.ret (RAnsA.a .quiet, a)).run (c.sa K) x) (.ret (.a .quiet, b)) U z ok := fun f g H _ _ _ => by
  rw [runA_ret, ← J.eq.2.2.2.2]; simp only [run, E_pure]
  exact H _ _ rfl h J
theorem go_le (J : Joint c a x b U z) {V : Setup} {y : RCmd K} {l : List Party}
    (T : Tri (c.at a.U) (Lost a.U) (rctrl V c.cap c.E c.np c.named a.s y) (sctrl c.cd V c.cap c.E c.np c.nk c.cm c.named b.σ y) x z
      fun u y' v z' => Rel (c.at a.U) u y' v z' ∧ ok (.a u.1))
    (L : ∀ r, ((goA c.cap c.E c.np c.named a V y l).run (c.sa K) x).Supp r → Lite r.1.2 r.2 (b.t + 255 * y.isMsg)) :
    StepLe c ((goA c.cap c.E c.np c.named a V y l).run (c.sa K) x)
      ((liftS (sctrl c.cd V c.cap c.E c.np c.nk c.cm c.named b.σ y b.x)).map fun r =>
        (RAnsA.a r.1.1, { b with σ := r.1.2, x := r.2, met := l ++ b.met, t := b.t + 255 * y.isMsg })) U z ok := fun f g H HD G S => by
  obtain ⟨e1, rfl, e3, e4, e5⟩ := J.eq
  rw [on_supp L, ← e5, Prog.map, runA_lift, goA, E_run_map, Cx.sa, up_run]
  refine T _ _ (fun r r' q => ?_) (fun r d => ite_le (fun _ => HD _ d.not_borneA) Rat.le_refl) (fun _ => E_nonneg _ G)
    fun _ v => by dsimp only; exact runA_stable c _ g S _ v
  rw [runA_ret]
  exact ite_le (fun l => H _ _ (congrArg _ q.1.1) q.2 ⟨⟨e1, rfl, by rw [e3], e4, rfl⟩, q.1.2, l⟩) (G _)
theorem adv_le (St : AllSteps K) (J : Joint c a x b U z) {q : Call K} (h : ∀ v, ok (.a (.big v)))
    (L : ∀ r, ((advA a q).run (c.sa K) x).Supp r → Lite r.1.2 r.2 b.t) :
    StepLe c ((advA a q).run (c.sa K) x) ((liftS (sAdv c.cd c.nk c.cm q b.x)).map fun r => (.a (.big r.1), { b with x := r.2 })) U z ok :=
    fun f g H _ G S => by
  obtain ⟨e1, rfl, e3, e4, e5⟩ := J.eq
  rw [on_supp L, ← e5, Prog.map, runA_lift, advA, sAdv, Fr.runR_bind]
  simp only [run, E_bind]
  refine St.adv (c.at a.U) q _ _ _ _ J.inv J.lite.cool _ _ (fun r r' p => ?_) (fun _ d => d.elim) (fun _ => E_nonneg _ fun _ => E_nonneg _ G)
    fun _ v => by dsimp only; exact Fr.stable_run _ _ (fun _ v => by dsimp only; exact runA_stable c _ g S _ v) v
  obtain ⟨u, y⟩ := r; obtain ⟨u', v⟩ := r'; obtain ⟨rfl, p⟩ := p
  cases u' with
  | adv w n =>
    dsimp only; rw [Fr.runR_ret, runA_ret]; simp only [run, E_pure]
    exact ite_le (fun l => H _ _ rfl (h _) ⟨⟨e1, rfl, e3, e4, rfl⟩, p, l⟩) (G _)
  | _ => dsimp only; rw [E_run_fail]; exact E_nonneg _ fun _ => E_nonneg _ G
theorem corruption_tri (St : AllSteps K) {σ t p o w} (e : c.U = a.U) (R : RInv c a.s x σ z) (L : Lite a x t) (cn : a.U.Can p) (m : p ∈ a.met)
    (C : CorOut c p a.s x σ z.w o w) :
    TriD (c.add p) (fun _ _ => Doom (c.U.add p) a.s) (c.sa K x (.corruption p)) (sCorruption c.cd c.U c.cap c.E c.nk c.cm σ o p t) { z with w := w }
      fun u y v z' => v.1 = u ∧ RInv (c.add p) a.s y v.2.1 z' ∧ Lite { a with U := a.U.add p, gone := p :: a.gone } y v.2.2 := by
  have cn' : c.U.Can p := e ▸ cn
  refine TriD.bindR ((St.cut c p _ _ _ _ _ _ R cn' C).mono (fun _ _ _ _ q => q.2) fun _ _ d => d) fun σ' v ⟨ew, ms, es, Cu⟩ => ?_
  refine (TriD.bind' (k := fun r => ((each (fun e : AK.Await => getBig e.call) r.2.2.L.due).run (c.st K) r.2).map fun u =>
    (r.1, setL u.2 r.2.2.L.sent)) (St.corruption0 (c.add p) p x v Cu.same R.inv.sound ((L.met p).1 m)) fun u y u' v' ⟨q1, F, q3⟩ => ?_).congr
    (fun f => ?_) fun _ => rfl
  · subst q1 q3 es
    have M := St.after c p _ _ _ _ o ms v y R L.cool cn' (L.eks p (.inl fun k => by have := cn.2.1; rw [k] at this; cases this)) (ew ▸ C) Cu F
    refine (TriD.map (φ := fun r => (u', setL r.2 y.2.L.sent)) (ψ := fun r => ((u', r.1, t - y.2.L.due.length), setL r.2 y.2.L.sent))
      (TriD.post (P := fun _ u => Lite { a with U := a.U.add p, gone := p :: a.gone } (setL u y.2.L.sent) (t - y.2.L.due.length))
        (tri_iff.1 (St.loop _ _ _ _ _ M)) fun r hr => lite_corruption (c := c) L cn F hr) fun _ _ _ _ q => ⟨rfl, q.1.2, q.2⟩).same ?_
    exact if_neg (Nat.not_lt.2 (lite_due L F))
  · show (((((AK.corruption0 x.2.L p).bind fun r => AK.sendL r.2.due (.ret (r.1, r.2.sent))).run (c.kx K) x).map fun r => (r.1.1, setL r.2 r.1.2))).E f = _
    rw [E_map, E_run_bind, E_bind, E_map]
    refine E_congr _ fun r => ?_
    rw [E_map]
    exact send_run _ (r.1.1, r.1.2.sent) r.1.2 (·.2) r.2 fun u => f (u.1.1, u.2)
theorem claim_tri (St : AllSteps K) {σ t p o w} (e : c.U = a.U) (R : RInv c a.s x σ z) (L : Lite a x t) (cn : a.U.Can p) (m : p ∉ a.met)
    (C : CorOut c p a.s x σ z.w o w) :
    Tri (c.add p) (fun _ _ => Doom (c.U.add p) a.s) (.ret ()) (sCut c.U c.cap c.E σ o p) x { z with w := w }
      fun _ y v z' => y = x ∧ RInv (c.add p) a.s x v z' := fun f g H HD G S => by
  have cn' : c.U.Can p := e ▸ cn
  have nk : ¬ (x.2.keys p).isSome := fun k => m ((L.met p).2 k)
  have F : CorruptionOut p x x := by
    constructor <;> first | rfl | exact R.inv.sound | exact ⟨fun _ h => h, fun _ h => .inl h, fun k => absurd k nk⟩ | exact fun _ h => h | exact fun k => absurd k nk
  have f0 : x.2.L.cold.filter (fun e => x.2.L.hot e.x.2) = [] := List.filter_eq_nil_iff.2 fun e he => by rw [L.cool e he]; exact nofun
  have d0 : x.2.L.due = [] := by unfold AK.LSt.due; rw [f0]; rfl
  have s0 : x.2.L.sent = x.2.L := by
    unfold AK.LSt.sent; rw [List.filter_eq_self.2 fun e he => by rw [L.cool e he]; rfl]
  refine St.cut c p _ _ _ _ _ _ R cn' C f g (fun r r' ⟨q, ew, ms, es, Cu⟩ => ?_) (fun _ d => d.elim) G S
  have M := St.after c p _ _ _ _ o ms r'.2 x R L.cool cn' (L.eks p (.inl fun k => by have := cn.2.1; rw [k] at this; cases this)) (ew ▸ C) Cu F
  have T := St.loop _ _ _ _ _ M
  have ex : ∀ v : RW K, Same x v → setL v.x x.2.L = v.x := fun v hs => by rw [hs.rest]; rfl
  rw [d0, s0, ex _ Cu.same, ← es] at T
  have := T (fun u => if u.2 = x then f r else 0) (fun v => g (v.1, { v.2 with x := setL v.2.x x.2.L }))
    (fun u v k => ite_le (fun j : u.2 = x => H r (_, _) ⟨q, by have := k.2; rw [j] at this; exact this⟩) (G _))
    (fun u d => ite_le (fun _ => HD r d) Rat.le_refl) (fun _ => G _) fun o v => S o { v with x := setL v.x x.2.L }
  simp only [each, sends, run, E_pure, if_true, Fr.runR_ret, ex _ Cu.same] at this
  exact this
theorem Joint.free (J : Joint c a x b U z) (p : Party) : Joint c (a.free p) x
    { b with gone := if p ∈ b.gone ∧ Unread b.σ.w p.1 then b.gone.filter (· ≠ p) else b.gone } U z := by
  have u : Unread b.σ.w p.1 ↔ Unread a.s p.1 := by rw [J.inv.shadow]; exact List.forall_mem_map
  obtain ⟨e1, e2, e3, e4, e5⟩ := J.eq
  unfold ZA.free
  by_cases k : p ∈ a.gone ∧ Unread a.s p.1
  · have ek : upd a.s.eks p none = a.s.eks := funext fun q => by
      unfold upd; split
      · rename_i y; rw [y, J.lite.eks p (.inr k.1)]
      · rfl
    rw [if_pos k, if_pos ⟨e4 ▸ k.1, u.2 k.2⟩, ek]
    exact ⟨⟨e1, e2, e3, by rw [e4], e5⟩, J.inv, { J.lite with eks := fun q v => J.lite.eks q (v.imp id fun y => (List.mem_filter.1 y).1) }⟩
  · rw [if_neg k, if_neg fun y => k ⟨e4 ▸ y.1, u.1 y.2⟩]; exact J
theorem cor_le (St : AllSteps K) (J : Joint c a x b U z) (p : Party) (h : ∀ v, ok v) :
    StepLe c ((rctrlA c.cap c.E c.np c.named a (.corrupt p)).run (c.sa K) x)
      (sstepA c.cd c.cap c.E c.np c.nk c.cm c.named b (.corrupt p)) U z ok := by
  obtain ⟨e1, rfl, e3, e4, e5⟩ := J.eq
  by_cases cn : a.U.Can p
  case neg => simp only [rctrlA, sstepA]; rw [if_pos cn, if_pos (e1 ▸ cn)]; exact no_le (J.free p) (h _)
  simp only [rctrlA, sstepA, e1, e3]
  rw [if_neg (not_not.2 cn), if_neg (not_not.2 cn)]
  intro f g H HD G S
  obtain ⟨m1, C⟩ := St.cor (c.at a.U) p _ _ _ _ J.inv cn
  rw [runA_cor]
  refine Rat.le_trans (le_of_eq' (PF.E_one m1 _).symm) (E_mono_supp fun r hr => ?_)
  dsimp only
  by_cases m : p ∈ a.met
  · rw [if_pos m, if_pos m, ← e5]
    refine Rat.le_trans ?_ (le_of_eq' (runA_lift c _ _ (a.U.add p) { z with w := r.2 } g).symm)
    simp only [run, E_bind]
    refine corruption_tri (c := c.at a.U) St rfl J.inv J.lite cn m (C r hr) _ _ (fun u v k => ?_) (fun u d => ?_) (fun _ => E_nonneg _ G)
      fun _ v => by dsimp only; exact runA_stable c _ g S _ v
    · obtain ⟨u, y⟩ := u; obtain ⟨⟨u', σ', t'⟩, v⟩ := v; obtain ⟨rfl, k⟩ := k
      cases u' with
      | opened e d n =>
        dsimp only; rw [runA_ret]; simp only [run, E_pure]
        exact H _ _ rfl (h _) ⟨⟨rfl, rfl, rfl, by rw [e4], rfl⟩, k.1, k.2⟩
      | _ => dsimp only; rw [E_run_fail]; exact E_nonneg _ G
    · obtain ⟨u, y⟩ := u
      cases u with
      | opened e d' n => simp only [run, E_pure]; exact HD _ d.not_borneA
      | _ => dsimp only; rw [E_run_fail]; exact Rat.le_refl
  · have ek : upd a.s.eks p none = a.s.eks := funext fun q => by
      unfold upd; split
      · rename_i k; rw [k, J.lite.eks p (.inl fun k => by have := cn.2.1; rw [k] at this; cases this)]
      · rfl
    rw [if_neg m, if_neg m, ← e5, ek, Prog.map]
    refine Rat.le_trans ?_ (le_of_eq' (runA_lift c _ _ (a.U.add p) { z with w := r.2 } g).symm)
    refine Rat.le_trans (le_of_eq' ?_) (claim_tri (c := c.at a.U) St rfl J.inv J.lite cn m (C r hr)
      (fun u => f ((.opened none, { a with U := a.U.add p }), u.2)) _ (fun u v k => ?_) (fun u d => HD _ d.not_borneA) (fun _ => E_nonneg _ G)
      fun _ v => by dsimp only; exact runA_stable c _ g S _ v)
    · simp only [run, E_pure]
    · rw [runA_ret, k.1]
      exact H _ _ rfl (h _) ⟨⟨rfl, rfl, rfl, e4, rfl⟩, k.2, lite_claim J.lite⟩
theorem step_le (St : AllSteps K) (J : Joint c a x b U z) (q : RCmdA K) :
    StepLe c ((rctrlA c.cap c.E c.np c.named a q).run (c.sa K) x) (sstepA c.cd c.cap c.E c.np c.nk c.cm c.named b q) U z
      (isCutA q · = false) := by
  cases q with
  | corrupt p => exact cor_le St J p fun _ => rfl
  | c y =>
    have L := fun r hr => (St.lite c a x b.t y J.lite r hr).1
    have nq : isCutA (.c y) (.a .quiet) = false := Bool.and_false _
    obtain ⟨bU, bm, bg, σ, bx, t⟩ := b
    obtain ⟨e1, -, e3, e4, -⟩ := J.eq
    dsimp only at e1 e3 e4; subst e1 e3 e4
    have es : partySlot σ.w y = partySlot a.s y := by rw [show σ.w = _ from J.inv.shadow]; exact partySlot_erase ..
    revert L
    unfold rctrlA sstepA; dsimp only; rw [es]
    by_cases k : ∃ p, partySlot a.s y = some p ∧ Cor a.U p
    · rw [if_pos k, if_pos k]; exact fun _ => no_le J nq
    rw [if_neg k, if_neg k]
    have st : ∀ p, partySlot (a.s.wake y) y = some p → ¬ Corrupted a.U p := fun p e n => k ⟨p, partySlot_wake a.s y ▸ e, n⟩
    have use := fun (u : Usual y) l => go_le (ok := (isCutA (.c y) · = false)) (l := l) J (V := a.U) (y := y) (by
      unfold rctrl sctrl
      cases hy : y.isHear
      · exact (St.keeps (c.at a.U) y u _ _ _ _ (J.inv.wake y) J.lite.cool st).mono
          (fun _ _ _ _ p => ⟨p, by rw [isCutA, hy]; rfl⟩) fun _ _ d => d
      · cases y <;> first | (cases hy; done) | exact St.hear (c.at a.U) _ _ _ _ _ _ _ (J.inv.wake _) J.lite.cool st)
    cases y with
    | ro q => exact adv_le St J fun _ => rfl
    | setEk p e =>
      dsimp only; split
      · exact use trivial _
      · exact fun _ => no_le J nq
    | task p hd name per seed =>
      dsimp only; split
      · exact go_le (ok := (isCutA (.c (.task p hd name per seed)) · = false)) (l := []) J (V := a.U.less a.gone) (by
          unfold rctrl sctrl
          exact (St.task (c.at a.U) a.gone p hd name per seed _ _ _ _ (J.inv.wake (.task p hd name per seed)) (st p rfl)).mono
            (fun _ _ _ _ p => ⟨p, rfl⟩) fun _ _ d => d)
      · exact fun _ => no_le J nq
    | _ => exact use trivial _

end E2E.AR.En
