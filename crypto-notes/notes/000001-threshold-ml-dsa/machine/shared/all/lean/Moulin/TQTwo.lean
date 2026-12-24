import Moulin.TQRun
import Moulin.TTop
import Moulin.QClash
/-! The model with a clock on the meaning of the adversary is the game with two oracles in superposition. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist Skel.Q E2E E2E.RO Fields MM Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Spec.Ops → Option Spec.SP → Lang.Store → Prop} {W : Num → Com} {G : Reg XQ Y} {C : Clock} {E : Env} {pad : Orc.Pad}

namespace Two
attribute [local irreducible] Orc.padLaw Orc.goodPads
section
variable {Q A Q' A' α β τ : Type}
/-- No system tells P from P'. -/
def Alike (P P' : Prog Q A α) : Prop := ∀ (σ : Type) (st : Step σ Q A) x Φ, (P.run st x).E Φ = (P'.run st x).E Φ
theorem run_via {σ : Type} (f : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (Φ : (α × τ) × σ → Rat) (P : Prog Q A α) : ∀ t x,
    ((P.via f t).run st x).E Φ = (P.run (fun (y : τ × σ) q => ((f y.1 q).run st y.2).map fun r => (r.1.1, r.1.2, r.2)) (t, x)).E
      fun r => Φ ((r.1, r.2.1), r.2.2) := by
  induction P with
  | ret a => intro t x; simp only [via, run, E_pure]
  | ask q k ih => intro t x; simp only [via, E_run_bind, run, E_bind, E_map, ih]
  | coin d k ih => intro t x; simp only [via, run, E_bind, ih]
theorem Alike.via {P P' : Prog Q A α} (h : Alike P P') (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) : Alike (P.via f t) (P'.via f t) :=
  fun _ _ _ _ => by rw [run_via, run_via, h]
theorem Alike.map {P P' : Prog Q A α} (h : Alike P P') (f : α → β) : Alike (P.map f) (P'.map f) := fun _ _ _ _ => by
  rw [E_run_map, E_run_map, h]
theorem free (P : Prog Q A α) : P.Budget (fun _ => 0) 0 := by
  induction P with
  | ret a => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun b _ => ih b
theorem threefold_budget {c : Q → Nat} {a b m : Nat} (hm : a + b ≤ m) {T : QP G Q A α} {n : Nat} (h : T.Budget c m n) :
    (threefold E pad T).Budget c a b n := by
  induction T generalizing n with
  | ret o => trivial
  | ask q k ih => exact ⟨h.1, fun x => ih x (h.2 x)⟩
  | coin d k ih => exact fun x hx => ih x (h x hx)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih =>
    have := h.1
    exact fun _ => ⟨by omega, by omega, mono2 (ih h.2) (by omega)⟩
theorem born_threefold {h : Bytes → Y} {g : RCall → Big} {t : XQ → Y} (F : Fits E pad G h g t) {σ : Type} (st : Step σ Q A)
    (Φ : α × σ → Rat) (T : QP G Q A α) (hA : Plain T) : ∀ (x : σ) (v : G.V),
    G.nrm v * ((((threefold E pad T).fixFst h).born g v).run st x).E Φ = G.nrm v * ((T.born t v).run st x).E Φ := by
  induction T with
  | ret o => intro x v; rfl
  | ask c k ih =>
    intro x v
    show G.nrm v * ((st x c).bind _).E Φ = G.nrm v * ((st x c).bind _).E Φ
    rw [E_bind, E_bind, ← E_mul_left, ← E_mul_left]
    exact E_congr _ fun r => ih r.1 (hA _) r.2 v
  | coin d k ih =>
    intro x v
    show G.nrm v * (d.bind _).E Φ = G.nrm v * (d.bind _).E Φ
    rw [E_bind, E_bind, ← E_mul_left, ← E_mul_left]
    exact E_congr _ fun b => ih b (hA b) x v
  | meas I k ih =>
    intro x v
    show G.nrm v * ((I.law v).bind _).E Φ = G.nrm v * ((I.law v).bind _).E Φ
    rw [E_bind, E_bind, I.E_law, I.E_law]
    exact Skel.lsum_congr fun o _ => ih o (hA o) x _
  | qry u k ih =>
    intro x v
    obtain ⟨rfl, hk⟩ := hA
    let I₀ : Ins G Unit := ⟨[()], fun _ => (envReg G).permM (Orc.known E pad), ((envReg G).perm (Orc.known E pad)).le⟩
    let I₁ : Ins G Unit := ⟨[()], fun _ => (reg2 G).toReg.permM (Skel.Q.over [] h), ((reg2 G).toReg.perm (Skel.Q.over [] h)).le⟩
    have e₀ : G.app (I₀.M ()) v = (envReg G).orc (Orc.known E pad) v := (envReg G).app_permM _ v
    have e₁ : ∀ w : G.V, G.app (I₁.M ()) w = (reg2 G).toReg.orc h w := fun w => (reg2 G).toReg.app_permM _ w
    have l₀ : ∀ f, G.nrm v * (I₀.law v).E f = G.nrm (G.app (I₀.M ()) v) * f () := fun f => (I₀.E_law v f).trans (Rat.add_zero _)
    have l₁ : ∀ w f, G.nrm w * (I₁.law w).E f = G.nrm (G.app (I₁.M ()) w) * f () := fun w f => (I₁.E_law w f).trans (Rat.add_zero _)
    have e₂ := (e₁ _).trans (congrArg ((reg2 G).toReg.orc h) e₀)
    have n : G.nrm (G.app (I₁.M ()) (G.app (I₀.M ()) v)) = G.nrm (G.orc t v) := (congrArg G.nrm e₂).trans
      ((((reg2 G).toReg.nrm_orc h _).trans ((envReg G).nrm_orc _ v)).trans (G.nrm_orc t v).symm)
    have e : (reg2 G).snd.orc g (G.app (I₁.M ()) (G.app (I₀.M ()) v)) = G.orc t v :=
      (congrArg ((reg2 G).snd.orc g) e₂).trans (three F v)
    show G.nrm v * ((I₀.law v).bind fun o => (Prog.coin (I₁.law (G.app (I₀.M o) v)) fun o' =>
      ((threefold E pad k).fixFst h).born g ((reg2 G).snd.orc g (G.app (I₁.M o') (G.app (I₀.M o) v)))).run st x).E Φ =
      G.nrm v * ((k.born t (G.orc t v)).run st x).E Φ
    rw [E_bind, l₀, Prog.run, E_bind, l₁, n]
    exact (congrArg (fun z => G.nrm (G.orc t v) * ((((threefold E pad k).fixFst h).born g z).run st x).E Φ) e).trans
      ((ih hk x (G.orc t v)).trans (congrArg (· * _) (G.nrm_orc t v)))
end
theorem tick_gives {α : Type} {Ω : Pt → Big} {P : Orc α} {a : α} (h : Gives (oracleOf Ω E pad) P a) (s : World Lang.Store × Time) :
    Gives Ω ((liftT P).via (ticking C (stepP code W E pad)) s) (a, s) := by
  induction P with
  | ret x => cases h; rfl
  | coin d k ih => exact h.elim
  | ask p k ih =>
    have g : Gives Ω (stepP code W E pad s.1 (.xof p)) (Threshold.Ans.y (oracleOf Ω E pad p), s.1) :=
      (gives_askE Ω E pad p).bind (f := fun y => .ret (Threshold.Ans.y y, s.1)) rfl
    rw [liftT, asXof, Prog.mapQ, Prog.via]
    exact (g.map _).bind (ih _ h)

variable (U : Setup) (L : Lim) (A : QP G (Timed XQ) Threshold.Ans Forgery)
noncomputable def modelTQ (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (C : Clock) (E : Env)
    (pad : Orc.Pad) : PP (Bool × BK) := (onto (askE E pad) (readAll G.y0 G.pts)).bind fun h =>
  (modelT code room W U C L (A.born h G.v0) E pad).via (boxP codec L.k L.r) ({}, {})
noncomputable def gameC (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (C : Clock) (E : Env)
    (h : Bytes → Y) := S2.gameT (fun _ => True) U L.cap ⟨L.n, L.k, L.r⟩ false (S2.timed2 C.model (advTQ code room W U C A))
  (either C.model U) E h
noncomputable def bothC (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (C : Clock) (E : Env) :
    PP (Bool × BK) := (onto (askBy .h Big.y) (readAll (reg2 G).y0 (reg2 G).toReg.pts)).bind fun h =>
  (onto (askBy .ro id) (readAll (reg2 G).snd.y0 (reg2 G).snd.pts)).bind fun g =>
    ((gameC U L A code room W C E h).born g (reg2 G).snd.v0).via (boxP codec L.k L.r) ({}, {})
attribute [local irreducible] rctrl clk redT either in
theorem gameC_born (h : Bytes → Y) (g : RCall → Big) (v : (reg2 G).snd.V) : (gameC U L A code room W C E h).born g v = .coin Orc.padLaw fun pad =>
    (((((((threefold E pad A).fixFst h).born g v).via (redT code room W U C E pad) (.init, {})).map fun r => forgery r.1 r.2.1).via
      (clk C.model) {}).via (rctrl U L.cap E L.n false) {}).bind fun r =>
        @ite _ True (propDecidable True) (either C.model U E r.1 r.2) (.ret false) := by
  unfold gameC S2.gameT S2.timed2
  rw [QP.born_bind_ofProg, QP.born_via, QP2.born_via]
  simp only [advTQ, QP2.fixFst, QP.born, Prog.via, Prog.bind, QP2.born_map, QP2.born_via]
attribute [local irreducible] rctrl clk redT either boxP in
theorem to_bothC (hA : Plain A) (φ : Bool × BK → Rat) :
    (Orc.padLaw.E fun pad => runP (modelTQ U L A code room W C E pad) φ) ≤ runP (bothC U L A code room W C E) φ := by
  refine Rat.le_trans (le_of_eq' (show _ = runP (.coin Orc.padLaw fun pad => modelTQ U L A code room W C E pad) φ from (E_bind ..).symm))
    (runP_le _ _ _ _ fun Ω => le_of_eq' ?_)
  have g1 : Gives Ω (onto (askBy .h Big.y) (readAll (reg2 G).y0 (reg2 G).toReg.pts)) _ :=
    gives_onto (O := fun x => (Ω (.h x)).y) (f := askBy .h Big.y) (O' := Ω) (fun _ => rfl) (gives_readAll ..)
  have g2 : Gives Ω (onto (askBy .ro id) (readAll (reg2 G).snd.y0 (reg2 G).snd.pts)) _ :=
    gives_onto (O := fun c => Ω (.ro c)) (f := askBy .ro id) (O' := Ω) (fun _ => rfl) (gives_readAll ..)
  rw [bothC, under_bind, gives_under g1, under_bind, gives_under g2, gameC_born, under_coin]
  refine Eq.trans (E_congr _ fun pad => ?_) (under_coin ..).symm
  rw [modelTQ, under_bind, gives_under (gives_onto (gives_askE Ω E pad) (gives_readAll ..))]
  have al : Alike (A.born (Br.rd G.y0 (oracleOf Ω E pad) G.pts) G.v0) (((threefold E pad A).fixFst
      (Br.rd (reg2 G).y0 (fun x => (Ω (.h x)).y) (reg2 G).toReg.pts)).born (Br.rd (reg2 G).snd.y0 (fun c => Ω (.ro c)) (reg2 G).snd.pts)
        (reg2 G).snd.v0) := fun _ st x Φ => by
    have a := born_threefold (fits (E := E) (pad := pad) (G := G) Ω) st Φ A hA x G.v0
    rw [Reg.nrm_v0, Rat.one_mul, Rat.one_mul] at a
    exact a.symm
  unfold modelT rprog timed
  exact close_eq _ _ _ _ _ _ (((al.via _ _).map _).via _ _ _)
theorem bothC_eq (φ : Bool × CT → Rat) : runP (bothC U L A code room W C E) (fun r => φ (r.1, r.2.1.ro)) =
    ((readAll (reg2 G).y0 (reg2 G).toReg.pts).run (lazy (univ Y)) []).E fun u =>
      (((stored' (kstep L.k) codec L.r (gameC U L A code room W C E u.1) u.2).den id).run (lazy (univ Big)) []).E fun r => φ (r.1.1, r.1.2.ro) := by
  unfold runP bothC
  rw [E_run_bind]
  refine read_sm (t₀ := []) (fun _ _ => Pt.h.inj) E_bigY (fun h t τ a => ?_) _ [] [] ⟨fun _ => rfl, fun _ _ => rfl⟩
  rw [den_run (Φ := fun r => φ (r.1, r.2.ro)), E_run_bind, E_run_bind]
  refine read_sm (t₀ := t) (fun _ _ => Pt.ro.inj) (fun _ => rfl) (fun g t' M b => ?_) _ t []
    ⟨fun c => by rw [a.2 _ (fun _ e => Pt.noConfusion e)]; rfl, fun _ _ => rfl⟩
  exact via2 codec L.k L.r _ _ (fun _ _ _ _ _ _ => rfl) _ ({}, {}) t' τ M ⟨fun x => by rw [b.2 _ (fun _ e => Pt.noConfusion e)]; exact a.1 x,
    fun c => (b.1 c).trans (Option.map_id_apply ..), nofun, fun p => by rw [b.2 _ (fun _ e => Pt.noConfusion e), a.2 _ (fun _ e => Pt.noConfusion e)]; rfl,
    fun p => by rw [b.2 _ (fun _ e => Pt.noConfusion e), a.2 _ (fun _ e => Pt.noConfusion e)]; rfl, rfl⟩
theorem two_leT (hA : Plain A) {qH q qR qM qA : Nat} (h : S2.Within2 (S2.timed2 C.model (advTQ code room W U C A)) qH q qR qM qA) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (modelTQ U L A code room W C E pad) fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) ≤
      S2.qsucc (fun _ => True) codec U L.cap ⟨L.n, L.k, L.r⟩ false (S2.timed2 C.model (advTQ code room W U C A)) (either C.model U) +
        4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 := by
  have one : ∀ E t τ, (((stored' (kstep L.k) codec L.r (gameC U L A code room W C E t) τ).den id).run (lazy (univ Big)) []).E
      (fun r => ind r.1.1 + ind (decide (Coll r.1.2.ro))) ≤
      Q.val (univ Big) [] (S2.realU codec L.k L.r (gameC U L A code room W C E t) { τ := τ }) +
        4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 := fun E t τ => by
    have c := S2.hopCountQ K (reg2 G) (fun _ => True) U L.cap ⟨L.n, L.k, L.r⟩ false _ _ (either C.model U) onlyH_either _ _ _ _ _ h E t
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (coll_leQ _ _ _ c.1 c.2.2.1 τ)) (Rat.add_le_add_right.2 (le_of_eq' ?_))
    refine Eq.trans ?_ (congrArg (Q.val (univ Big) []) (shut_map (st := kstep L.k) _ Prod.fst _)).symm
    unfold Q.val Dist.Pr
    rw [den_map, E_run_map]
    rfl
  generalize hc : 4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 = c at one
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)) (by decide +kernel))
  unfold S2.qsucc S2.around
  refine Rat.le_trans (E_mono _ fun E => Rat.le_trans (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _))
    (to_bothC U L A hA _)) (Rat.le_trans
    (le_of_eq' (bothC_eq U L A fun r => ind r.1 + ind (decide (Coll r.2)))) (Rat.le_trans (E_mono _ fun u => one E u.1 u.2)
      (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)))))) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
end Two

theorem game_leTQ {hW : ∀ d, (W d).Fit} {L : Lim} (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (A : QP G (Timed XQ) Threshold.Ans Forgery) (h1 : A.Budget (·.cost Cmd.isCall) 0 L.n) (h2 : A.Budget (·.cost Cmd.isMake) 0 L.k)
    (h3 : A.Budget (·.cost Cmd.isKeyRun) 0 L.r) (h4 : A.Budget (·.cost Cmd.isKeygen) 0 L.g) :
    runP (gameT code W C E pad (A.den liftT)) ind ≤ runP (Two.modelTQ (setup W hW) L A code room W C E pad)
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  have g := Two.gives_readAll (oracleOf Ω E pad) G.y0 G.pts
  rw [Two.modelTQ, under_bind, gives_under (gives_onto (gives_askE Ω E pad) g), gameT, QP.den, via_bind, bind_bind, under_bind,
    gives_under (Two.tick_gives g _)]
  exact time_under hR hE hp _ (Two.born_budget _ h1 _) (Two.born_budget _ h2 _) (Two.born_budget _ h3 _) (Two.born_budget _ h4 _) Ω
theorem advTQ_within (hR : Refines code room Rep) (U : Setup) (A : QP G (Timed XQ) Threshold.Ans Forgery) {q n : Nat}
    (hq : A.Budget (·.cost Cmd.isXof) 1 q) (hn : A.Budget (·.cost Cmd.isCall) 0 n) :
    S2.CWithin2 (advTQ code room W U C A) (q + 2 ^ 31 * n) q (q + 2 ^ 31 * n) (2 * n) n := fun E => by
  have key : ∀ {f : RCmd K → Nat} {a b x y : Nat}, (∀ pad s q, (red code room W U E pad s q).Budget f (a * q.isXof + b * q.isCall)) → x + y ≤ a →
      (advTQ code room W U C A E).Budget (CCmd.cost f) x y (a * q + b * n) := fun {_ a b _ _} h hx pad _ =>
    (QP2.Budget.viaI (I := fun _ => True) _ (fun s c _ => QP2.bi_true (redT_budget (h pad) s c))
      (Two.threefold_budget (m := a * 1 + b * 0) (by omega) ((hq.scale a).add (hn.scale b))) _ trivial).map _
  refine ⟨Two.mono2 (key (fun p s c => (red_costs hR U E p s c).1) (by omega)) (by omega), fun pad _ => ?_,
    Two.mono2 (key (fun p s c => (red_costs hR U E p s c).2.1) (by omega)) (by omega),
    Two.mono2 (key (fun p s c => (red_costs hR U E p s c).2.2.1) (by omega)) (by omega),
    Two.mono2 (key (fun p s c => (red_costs hR U E p s c).2.2.2) (by omega)) (by omega)⟩
  exact (QP2.Budget.viaI (I := fun _ => True) _ (fun s c _ => QP2.bi_true ((Two.free _).mono (Nat.zero_le _)))
    (Two.threefold_budget (a := 0) (b := 1) (Nat.le_refl 1) hq) _ trivial).map _
end Threshold.Moulin
