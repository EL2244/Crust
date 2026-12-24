import Freshet.Dealing.Proof.RealLazy.ActHold
import Freshet.Dealing.Proof.RealLazy.Read
import Freshet.Dealing.Proof.DealLaw
/-! # A step run by the preparation's own code

The lazy game brings its records up to date and runs the real step, with its own table and its drawn rows. Where the step
reads an honest holding, what is drawn is the dealer's full holding (`agrees`), so the two games run one program, and its
reads are coupled one by one (`actStep`). -/
noncomputable section
namespace Freshet.Dealing.RealLazy.ByCode
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β : Type} {A : Mat} {W : Fin G.U → Party G → Rec G} {T : Tb G}

/-! ## The preparation's state plays no part in the tables -/
theorem _root_.Freshet.Dealing.RealLazy.Bad.set_s {t : ET G} (h : Bad t) (s : State G) : Bad ({ t.1 with s := s }, t.2) :=
  ⟨h.1, h.2.imp_right fun ⟨z, hz, hn⟩ => ⟨z, Pending.mono (t := t) (t' := ({ t.1 with s := s }, t.2))
    (Grows.refl _) rfl rfl rfl rfl hz, hn⟩⟩
theorem _root_.Freshet.Dealing.RealLazy.RelE.set_s {t : ET G} (h : RelE A W T t) (s : State G) : RelE A W T ({ t.1 with s := s }, t.2) :=
  ⟨h.pre, h.shared, fun z hz hp => h.own z hz fun p => hp (Pending.mono (t := t) (t' := ({ t.1 with s := s }, t.2))
      (Grows.refl _) rfl rfl rfl rfl p),
    fun κ i snt e => (h.dealt κ i snt e).imp_right fun r => r.imp_right fun r => ⟨r.1,
      ⟨r.2.lot, r.2.seed, r.2.master, r.2.rows, r.2.lots, r.2.seeds, r.2.masters, r.2.drawnRows⟩⟩,
    fun κ i hi e => have u := h.unused κ i hi e
      ⟨u.coins, u.lot, u.seed, u.master, u.rows, u.lots, u.seeds, u.masters, u.drawnRows⟩⟩

/-! ## On any run -/
theorem mem_run_lServe {z : Point G} {t : ET G} {r : z.Ans × ET G} (hr : r ∈ (run (lServe z) t).support) :
    Same t.1 r.2.1 ∧ Grows t.2 r.2.2 ∧ Grows t.1.own r.2.1.own ∧ ∀ y, y ≠ z → r.2.1.own y = t.1.own y := by
  cases hz : z.isCoins
  · rw [lServe_of_not_coins hz] at hr
    obtain ⟨h1, h2, h3, h4, -⟩ := mem_run_lRead hr
    exact ⟨h1, h2, h3, h4⟩
  · cases z with
    | coins κ i => obtain rfl : r = (_, t) := by simpa [run, lServe, PMF.pure_map] using hr
                   exact ⟨Same.refl _, Grows.refl _, Grows.refl _, fun _ _ => rfl⟩
    | _ => simp [Point.isCoins] at hz
/-- A program that reads no root of an honest link, run by `lRun`, changes the own table alone, and not at such roots. -/
theorem mem_run_lRun {p : O G α} (hp : p.Calls Point.isLink 0) (t : ET G) : ∀ r ∈ (run (lRun p) t).support,
    Same t.1 r.2.1 ∧ Grows t.2 r.2.2 ∧ Grows t.1.own r.2.1.own ∧
      ∀ z : Point G, z.isLink = true → r.2.1.own z = t.1.own z := by
  rw [run_lRun]
  intro r hr
  obtain ⟨_, h⟩ := lawWith_inv_calls (o := Point.isLink) (Inv := fun m (t' : ET G) => m = 0 ∧ Same t.1 t'.1 ∧
      Grows t.2 t'.2 ∧ Grows t.1.own t'.1.own ∧ ∀ z : Point G, z.isLink = true → t'.1.own z = t.1.own z)
    (fun x t' m hm ⟨e, h1, h2, h3, h4⟩ y hy => by
      obtain ⟨k1, k2, k3, k4⟩ := mem_run_lServe hy
      subst e
      refine ⟨Nat.zero_sub _, h1.trans k1, h2.trans k2, h3.trans k3, fun z hz => (k4 z ?_).trans (h4 z hz)⟩
      rintro rfl; simp [hz] at hm)
    hp.law (s := t) ⟨rfl, Same.refl _, Grows.refl _, Grows.refl _, fun _ _ => rfl⟩ r hr
  exact h.2
theorem leaves_lRun {P : α → Prop} {p : O G α} (hp : Leaves P p) (t : ET G) : ∀ r ∈ (run (lRun p) t).support, P r.1 := by
  rw [run_lRun]; exact lawWith_leaves hp t
/-- The state after `sync`. -/
def synced (κ : Fin G.U) (st : LState G) : LState G :=
  { st with s := { st.s with proc := update st.s.proc κ fun l => (st.s.proc κ l).reHold fun i => holdingAt κ st i l } }
/-- `lAct` brings the records up to date, runs the step, and keeps its state. -/
theorem run_lAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) (t : ET G) :
    run (lAct κ a l x) t = (run (lRun (act (synced κ t.1).s κ l a x)) (synced κ t.1, t.2)).map
      fun r => (r.1.1, { r.2.1 with s := r.1.2 }, r.2.2) := by
  unfold lAct sync
  rw [run_modify_bind, run_get_bind, run_bind]
  simp only [run_modify_bind, run_pure]
  rfl
/-- **A step run by the preparation's code keeps what `Ext` names.** -/
theorem _root_.Freshet.Dealing.RealLazy.stepsAct : StepsAct G := by
  intro a κ l x hx t r hr
  rw [run_lAct] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨h1, h2, h3, h4⟩ := mem_run_lRun (act_links _ κ l a x hx) _ y hy
  have h5 := (leaves_lRun (act_keeps _ κ l a x hx) _ y hy).1
  exact ⟨h2, h1.pre, h1.sent, h5, h4, fun hb =>
    (Bad.mono (t := (synced κ t.1, t.2)) h1 h2 h3 (hb.set_s _)).set_s _⟩

/-! ## One program on both sides -/
/-- The real oracles and `lRun` give one result of `p`, or the eager state goes bad, from states like `st₀`. -/
def Sim (A : Mat) (W : Fin G.U → Party G → Rec G) (st₀ : LState G) {α : Type} (p : O G α) : Prop :=
  ∀ T t, RelE A W T t → Same st₀ t.1 →
    Cp (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ RelE A W r.2 r'.2 ∧ Same st₀ r'.2.1)) (lawWith orc p T) (run (lRun p) t)
theorem sim_closed (st₀ : LState G) : Closed (G := G) (fun p => Sim A W st₀ p) where
  pure a T t h hs := by
    rw [lRun_pure, run_pure]; exact Coupled.pure (Or.inr ⟨rfl, h, hs⟩)
  bind {α β p f} hp hf T t h hs := by
    rw [lRun_bind, run_bind, lawWith_seq]
    refine Cp.bind_bad (hp T t h hs) (fun r r' e => ?_) fun r' hb y hy _ => Or.inl (bad_lRun _ hb y hy)
    rw [← e.1]; exact hf r.1 r.2 r'.2 e.2.1 e.2.2
  read z hz _ T t h hs := (h.lRun (Prog.Calls.call_zero hz 0)).imp fun _ _ e =>
    e.imp_right fun e => ⟨e.1, e.2.1, hs.trans e.2.2⟩
/-- A base party's own rows: the real coins' rows, which the lazy game has drawn. -/
theorem sim_ownRow {st₀ : LState G} (s : State G) (κ : Fin G.U) (l : Party G) (d : Deal G) (v k)
    (h₀ : l ∈ d.base → st₀.sent κ l ≠ none ∧ st₀.rows κ l ≠ none) : Sim A W st₀ (ownRow s κ l d v k) := by
  unfold ownRow
  split
  · rename_i hl
    intro T t h hs
    obtain ⟨snt, e⟩ := Option.ne_none_iff_exists'.1 (h₀ hl).1
    obtain ⟨r, er⟩ := Option.ne_none_iff_exists'.1 (h₀ hl).2
    rw [← hs.sent] at e; rw [← hs.rows] at er
    obtain ⟨-, -, hR, hE⟩ := h.dealt κ l snt e
    have k1 : Knows Point.law T ((fun c : Coins G => some (c.rows v k)) <$> read (.coins κ l)) _ :=
      Knows.map _ (Knows.call hR.coins)
    rw [show lawWith orc _ T = _ from k1, lRun_map, run_map]
    have k2 : run (lRun (read (.coins κ l))) t = run (lServe (.coins κ l)) t := by
      rw [run_lRun]; exact lawWith_call _ _ _
    rw [k2]
    refine Cp.pure_left fun y hy => Or.inr ?_
    obtain rfl : y = (some (((t.1.rows κ l).getD fun _ _ _ => 0) v k), t) := by
      simpa [run, lServe, PMF.pure_map] using hy
    exact ⟨by rw [er, hE.drawnRows r er]; rfl, h, hs⟩
  · exact (sim_closed st₀).pure _

/-! ## What is drawn is the dealer's -/
section Agree
variable {u : State G × Tb G} {t : ET G} (hG : G.Valid) (h : RelW A W u t) (κ : Fin G.U) (l : Party G)
include h in
/-- What an honest party took from an honest dealer, in the two games. -/
theorem took {i : Party G} (hi : i ∉ G.C) {x} (hx : (u.1.proc κ l).got i = some x) :
    x.2.2.1 = fullHold (W κ i).c (W κ i).y l ∧ t.1.sent κ i = some (W κ i).snt ∧
      RealHas A u.2 κ i (W κ i) ∧ EagerHas t κ i (W κ i) := by
  obtain ⟨hd, e⟩ := h.got κ l i x hi hx
  obtain ⟨snt, es⟩ := Option.ne_none_iff_exists'.1 ((h.dealt κ i).1 hd)
  obtain ⟨-, rfl, hR, hE⟩ := h.tabs.dealt κ i snt es
  exact ⟨e, es, hR, hE⟩
/-- A part of a holding, read from the record of a dealer: equal in both states if it is for each honest holding taken. -/
theorem part_eq {γ : Type} (p : Process G) (H : Party G → Holding G) (f : Holding G → γ) (i : Party G) (z : γ)
    (e : i ∉ G.C → ∀ x, p.got i = some x → f (H i) = f x.2.2.1) :
    (((p.reHold H).got i).map fun t => f t.2.2.1).getD z = ((p.got i).map fun t => f t.2.2.1).getD z := by
  by_cases hi : i ∈ G.C
  · rw [reHold_got_corrupt _ _ hi]
  · rw [reHold_got_honest _ _ hi]
    rcases hx : p.got i with _ | x
    · rfl
    · exact e hi x hx
include hG h
theorem op_eq {i : Party G} {b : Lot G} (hb : LotIn t.1 κ (i, b)) :
    opOf ((u.1.proc κ l).reHold fun i => holdingAt κ t.1 i l) i b = opOf (u.1.proc κ l) i b :=
  part_eq _ _ (fun x => x.op b) i 0 fun hi x hx => by
    obtain ⟨e, es, hR, hE⟩ := took h κ l hi hx
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (hb (by rw [es]; simp))
    obtain rfl := hE.lots b y ey
    rw [e]
    simp only [holdingAt, es, fullHold, hR.held]
    split_ifs
    · rw [show t.1.lots κ i b = _ from ey]; exact poly_throughC hG _ _ _
    · rfl
theorem master_eq {i : Party G} (hb : MasterIn t.1 κ i) :
    masterOf ((u.1.proc κ l).reHold fun i => holdingAt κ t.1 i l) i = masterOf (u.1.proc κ l) i :=
  part_eq _ _ (fun x => x.master) i 0 fun hi x hx => by
    obtain ⟨e, es, hR, hE⟩ := took h κ l hi hx
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (hb (by rw [es]; simp))
    obtain rfl := hE.masters y ey
    rw [e]
    simp only [holdingAt, es, fullHold, hR.held, ey]
    exact poly_throughC hG _ _ _
theorem packed_eq {i : Party G} {b : Lot G} (hb : LotIn t.1 κ (i, b)) :
    ((u.1.proc κ l).reHold fun i => holdingAt κ t.1 i l).packed i b = (u.1.proc κ l).packed i b := by
  unfold Process.packed
  refine ite_congr' Iff.rfl (fun _ => rfl) ?_
  exact part_eq _ _ (fun x => x.packed b) i 0 fun hi x hx => by
    obtain ⟨e, es, hR, hE⟩ := took h κ l hi hx
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (hb (by rw [es]; simp))
    obtain rfl := hE.lots b y ey
    rw [e]
    simp only [holdingAt, es, fullHold, hR.held]
    have eh : (fun c : G.C => ((W κ i).snt.held c).packed b) =
        fun c : G.C => Packed.share (modq (G.shape b ((W κ i).y b).1).1) ((W κ i).c.extra b) c.1 :=
      funext fun c => by rw [hR.held]; rfl
    rw [show t.1.lots κ i b = _ from ey, Option.map_some, Option.getD_some]
    refine (congrArg (fun u => Views.shareOf (St := G.views) _ u l) eh).trans ?_
    exact (packed_eq_shareOf hG (modq (G.shape b ((W κ i).y b).1).1) ((W κ i).c.extra b) l).symm
omit hG in
theorem column_eq (hb : RowsIn t.1 κ) (d : Deal G) :
    ((u.1.proc κ l).reHold fun i => holdingAt κ t.1 i l).column d = (u.1.proc κ l).column d := by
  funext v k z
  unfold Process.column
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact part_eq _ _ (fun x => x.rows v k) i 0 fun hi x hx => by
    obtain ⟨e, es, hR, hE⟩ := took h κ l hi hx
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (hb i (by rw [es]; simp))
    obtain rfl := hE.drawnRows y ey
    rw [e]
    simp only [holdingAt, es, fullHold, ey]
    rfl
/-- **What a ready step reads of honest holdings is the same in both games.** -/
theorem agrees (x : Ask G) (hr : Ready t.1 κ l x) :
    Agrees u.1 κ l (u.1.proc κ l) ((u.1.proc κ l).reHold fun i => holdingAt κ t.1 i l) x := by
  obtain ⟨H, eH⟩ := h.state
  have hp : ∀ π, u.1.HoldsPlan κ l π → t.1.s.HoldsPlan κ l π := fun π k => by rw [eH]; exact k
  have hd : ∀ d, u.1.HoldsDeal κ l d → t.1.s.HoldsDeal κ l d := fun d k => by rw [eH]; exact k
  cases x with
  | openKeys => exact fun π k j i => op_eq hG h κ l (hr π (hp π k) j i)
  | openMasters => exact fun π k i hi => master_eq hG h κ l (hr π (hp π k) i hi)
  | columns j => exact fun d k => column_eq h κ l (hr d (hd d k)) d
  | decode senders vals => exact fun d k => column_eq h κ l (hr d (hd d k)) d
  | notarize v M => exact fun d k => column_eq h κ l (hr d (hd d k)) d
  | finalize v M φ listed chks =>
    refine ⟨fun d k => column_eq h κ l (hr.1 d (hd d k)) d, fun tab entries π n w et ep en i => ?_⟩
    obtain ⟨π', k, hE⟩ := h.inv.table κ l tab entries et
    obtain rfl : π = π' := Option.some.inj (ep.symm.trans k.1)
    obtain ⟨k1, k2⟩ := hr.2 π (hp π k)
    exact ⟨packed_eq hG h κ l (k2 n (hE.1 v n w en).1 i), packed_eq hG h κ l (k1 i)⟩
  | _ => trivial
end Agree

/-- **A step run by the preparation's own code**, once what it reads is drawn. -/
theorem _root_.Freshet.Dealing.RealLazy.actStep (hG : G.Valid) : ActStep G := by
  intro a W u t κ l x h hl hx hr
  obtain ⟨H, eH⟩ := h.state
  let H' := update H κ fun l i => holdingAt κ t.1 i l
  have es : (synced κ t.1).s = u.1.reHold H' := by
    have hm : ((), synced κ t.1, t.2) ∈ (run (sync κ) t).support := mem_run_modify.2 rfl
    rw [run_sync κ u.1 H t eH, PMF.mem_support_pure_iff] at hm
    exact congrArg (fun r : Unit × ET G => r.2.1.s) hm
  have ha : Agrees u.1 κ l (u.1.proc κ l) ((u.1.proc κ l).reHold (H' κ l)) x := by
    simp only [H', update_self]; exact agrees hG h κ l x hr
  rw [run_lAct, es, act_reHold u.1 H' κ l a x hx ha, lRun_map, run_map, PMF.map_comp]
  have sim : Sim a.2 W (synced κ t.1) (act u.1 κ l a x) :=
    act_closed u.1 κ l a (sim_closed _) x hx fun hv d v k hd => sim_ownRow u.1 κ l d v k fun hb => by
      obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (h.inv.took κ l d hd.1 l (mem_filter.1 hb).1)
      have e1 : t.1.sent κ l ≠ none := (h.dealt κ l).1 (h.got κ l l y hl ey).1
      have hd' : t.1.s.HoldsDeal κ l d := by rw [eH]; exact hd
      refine ⟨e1, ?_⟩
      rcases hv with ⟨v, M, rfl⟩ | ⟨v, M, φ, L, c, rfl⟩
      · exact hr d hd' l e1
      · exact hr.1 d hd' l e1
  refine Cp.map_right (((sim u.2 (synced κ t.1, t.2) (h.tabs.set_s _) (Same.refl _)).and_left
    (lawWith_leaves (act_keeps u.1 κ l a x hx) u.2)).imp fun r r' e => ?_)
  obtain ⟨e, hk⟩ := e
  rcases e with hb | ⟨e1, e2, e3⟩
  · exact Or.inl (hb.set_s _)
  · refine Or.inr ⟨congrArg Prod.fst e1, e2.set_s _, ⟨H', ?_⟩, fun κ' i => ?_, hk.2.1 h.inv, hk.2.2 W h.got⟩
    · show r'.1.2.reHold H' = r.1.2.reHold H'
      rw [e1]
    · show r.1.2.dealt κ' i ↔ r'.2.1.sent κ' i ≠ none
      rw [hk.1, e3.sent]; exact h.dealt κ' i
end Freshet.Dealing.RealLazy.ByCode
