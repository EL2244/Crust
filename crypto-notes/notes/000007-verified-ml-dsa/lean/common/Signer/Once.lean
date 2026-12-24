import Signer.OnceDef
import Quant.CallsWise
import Target.UsesLeaky
/-! The quantum reductions run the adversary once and use their tables sparingly. -/
namespace MlDsa.Signer.Once
open Skel Skel.Q Classical Quant Spec Use
open Problems (Y Env Key Rho Mat Sb Sol)
open Modular (Fq)
open Cover (Rets)
variable {Q A Q' A' Q'' A'' τ σ C α β : Type} {G : Reg XQ Y} {k m n : Nat}

theorem map_via {R : Reg XQ Y} (T : QP R Q A α) (e : α → β) (f : τ → Q → Prog Q' A' (A × τ)) (u t) :
    (T.map e).via f u t = (T.via f u t).map fun r => (e r.1, r.2) := QP.via_bind ..
theorem map_bind {R : Reg XQ Y} {γ : Type} (T : QP R Q A α) (e : α → β) (f : β → QP R Q A γ) : (T.map e).bind f = T.bind fun a => f (e a) :=
  QP.bind_assoc ..
theorem stack_via {R : Reg XQ Y} (f : τ → Q → Prog Q' A' (A × τ)) (g : σ → Q' → Prog Q'' A'' (A' × σ)) (w : σ → Table XQ Y) (T : QP R Q A α) (t s) :
    T.via (stack f g) (fun z => w z.2) (t, s) = ((T.via f (fun _ => []) t).via g w s).map fun a => (a.1.1, a.1.2, a.2) :=
  via_via f (fun _ => []) g w T t s
theorem land_bind (E pad) (T : QP G Q A α) (f : α → QP G Q A β) : land E pad (T.bind f) = (land E pad T).bind fun a => land E pad (f a) := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
  | meas I k ih => exact congrArg (QP.meas _) (funext ih)
  | qry u k ih => exact congrArg (QP.meas _) (funext fun _ => congrArg (QP.qry []) ih)
theorem land_map (E pad) (T : QP G Q A α) (f : α → β) : land E pad (T.map f) = (land E pad T).map f := land_bind ..
theorem land_via' (E pad) (T : QP G Q A α) (f : τ → Q → Prog Q' A' (A × τ)) (t) :
    land E pad (T.via f (fun _ => []) t) = (land E pad T).via f (fun _ => []) t := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih =>
    show land E pad ((QP.ofProg _).bind _) = (QP.ofProg _).bind _
    rw [land_bind, Join.land_ofProg]
    exact congrArg _ (funext fun r => ih ..)
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b t)
  | meas I k ih => exact congrArg (QP.meas _) (funext fun o => ih o t)
  | qry u k ih => exact congrArg (QP.meas _) (funext fun _ => congrArg (QP.qry []) (ih t))
/-- The nested form. -/
theorem run_under (top : τ × World × Ans → C → Prog Cmd Ans (Ans × τ × World × Ans)) (t₀ g wr) (x : Setting) (t) (P : QP G C Ans Forgery) :
    run (under top t₀ g wr x t) x P =
      (((land x.1 x.2.1 ((P.via top (fun _ => []) (t₀, {}, .seen [])).map fun r => only g (r.1, r.2.2))).via (wr x.1 x.2.1 ⟨x.2.2, t⟩)
        (fun _ => []) {}).bind fun r => .ofProg (claim x.1 ⟨x.2.2, t⟩ r)).via (simStep (x.1.xa x.2.2) x.1.chal t) Book.ov [] := by
  unfold run under
  dsimp only
  rw [stack_via, stack_via _ _ (fun _ => []), land_map, land_via', map_via, map_bind, map_via, map_bind, map_bind, QP.via_bind]
  simp only [QP.via_ofProg]
theorem run_machine {ι : Type} (code tr g) (x t) (P : QP G (Cmd × ι × Processor.Shell Entry) Ans Forgery) :
    run (machine code tr g x t) x P =
      simulateQ (oneQ (fun e => Processor.opened (code e)) (Processor.throughQ (toMachine tr) () P) g) x t := by
  unfold machine simulateQ lowered oneQ Processor.throughQ
  rw [run_under, stack_via _ _ (fun _ => []), stack_via _ _ (fun _ => [])]
  simp only [map_via, QP.map, QP.via_bind, QP.bind_assoc, QP.via, QP.bind]
  rfl
theorem run_leaky (g) (x t) (P : QP G (Cmd × Unit) Ans Forgery) :
    run (leaky g x t) x P = Leaky.simulateQ (Leaky.oneQ (Processor.throughQ (fun _ _ a => (a, ())) () P) g) x t := by
  unfold leaky Leaky.simulateQ Leaky.lowered Leaky.oneQ Processor.throughQ
  rw [run_under, stack_via _ _ (fun _ => [])]
  simp only [map_via, QP.map, QP.via_bind, QP.bind_assoc, QP.via, QP.bind]
  rfl

instance : Inhabited (Mat × List Bytes × Cnt.Str) := ⟨fun _ _ => 0, [], fun _ => 0⟩
theorem of_vp {R : Reg XQ Y} {P : Sb → Prog Q A α} (h : Cnt.VP Cnt.any k P) : Calls k fun T : Tables => (QP.ofProg (P T.sb) : QP R ..) := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q fun a => ih a trivial
  | coin d _ ih => exact .coin d ih
  | more _ h ih => exact .more ih h
  | @read k c F _ ih =>
    refine .read (.inr c) fun v => ?_
    have e : ∀ T : Tables, Tables.sb (setAt T (.inr c) v) = setAt T.sb c v.2.2 := fun T => funext fun z => by
      unfold Tables.sb setAt
      by_cases a : z = c
      · rw [if_pos a, if_pos (congrArg _ a)]
      · rw [if_neg a, if_neg fun b => a (Sum.inr.inj b)]
    simp only [e]
    exact ih _
/-- The point of the table that answers p. -/
def point : XQ → Rho ⊕ Cnt.Key
  | (.shake128, x, _) => .inl (Fin.ofNat _ ((x.take 32).foldr (fun b a => b + 256 * a) 0))
  | (_, x, _) => .inr (key x)
variable (M : Mat) (ρ : Rho) (t : List Fq)
noncomputable def knownAt (v : Mat × List Bytes × Cnt.Str) (p : XQ) : Option Y :=
  Orc.known (Tables.setting (fun _ => v) M ρ).1 (Tables.setting (fun _ => v) M ρ).2.1 p
theorem known_at (T : Tables) (p : XQ) : Orc.known (T.setting M ρ).1 (T.setting M ρ).2.1 p = knownAt M ρ (T (point p)) p := by
  obtain ⟨d, x, i⟩ := p
  cases d <;> rfl
theorem xa_at (T : Tables) : (T.setting M ρ).1.xa ρ = M := if_pos rfl
theorem pass_at (T : Tables) : passOf (T.setting M ρ).1 ⟨ρ, t⟩ = passOf ⟨fun _ => M, T.sb⟩ ⟨ρ, t⟩ := by
  funext v; unfold passOf; rw [xa_at]; rfl
theorem claim_at (T : Tables) : claim (T.setting M ρ).1 ⟨ρ, t⟩ = claim ⟨fun _ => M, T.sb⟩ ⟨ρ, t⟩ := by
  have a : Problems.sigW1 (T.setting M ρ).1 ⟨ρ, t⟩ = Problems.sigW1 ⟨fun _ => M, T.sb⟩ ⟨ρ, t⟩ := by
    funext s; unfold Problems.sigW1; rw [xa_at]; rfl
  have b : Problems.solOf (T.setting M ρ).1 ⟨ρ, t⟩ = Problems.solOf ⟨fun _ => M, T.sb⟩ ⟨ρ, t⟩ := by
    funext s w μ; unfold Problems.solOf; rw [xa_at]; rfl
  funext r; unfold claim; rw [a, b]
theorem xof_calls {R : Reg XQ Y} (p : XQ) (F : Option Y → Prog Q A α) :
    Calls 1 fun T : Tables => (QP.ofProg (F (Orc.known (T.setting M ρ).1 (T.setting M ρ).2.1 p)) : QP R ..) :=
  .read (point p) fun v => by simp only [known_at, setAt_self]; exact .const _
theorem wrap_calls {R : Reg XQ Y} (w : Top) (c : Cmd) (h : Ok w) :
    Calls (cost c) fun T : Tables => (QP.ofProg (wrap (T.setting M ρ).1 (T.setting M ρ).2.1 ⟨ρ, t⟩ w c) : QP R ..) := by
  have e := of_vp (R := R) (wrap_vp (fun _ => M) (fun _ => []) ⟨ρ, t⟩ w c h)
  cases c with
  | xof p => exact xof_calls M ρ p fun o => (o.elim (askH p) .ret).map fun y => (Ans.y y, w)
  | sign => simp only [wrap, pass_at] at e ⊢; exact e
  | _ => exact e
theorem leaky_calls {R : Reg XQ Y} (w : Top) (c : Cmd) (h : Ok w) :
    Calls (cost c) fun T : Tables => (QP.ofProg (Leaky.wrap (T.setting M ρ).1 (T.setting M ρ).2.1 ⟨ρ, t⟩ w c) : QP R ..) := by
  have e := of_vp (R := R) (Leaky.Count.wrap_vp (fun _ => M) (fun _ => []) ⟨ρ, t⟩ w c h)
  have l : ∀ T : Tables, Leaky.loudOf (T.setting M ρ).1 ⟨ρ, t⟩ = Leaky.loudOf ⟨fun _ => M, T.sb⟩ ⟨ρ, t⟩ := fun T => by
    funext v; unfold Leaky.loudOf; rw [pass_at]
  cases c with
  | xof p => exact xof_calls M ρ p fun o => (o.elim (askH p) .ret).map fun y => (Ans.y y, w)
  | sign => simp only [Leaky.wrap, pass_at, l] at e ⊢; exact e
  | _ => exact e
theorem land_calls {P : QP G Q A α} {c : Q → Nat} (hb : P.Budget c 1 m) {I : τ → Prop}
    {f : Tables → τ → Q → Prog Q' A' (A × τ)} (hf : ∀ t q, I t → Calls (c q) fun T => (QP.ofProg (f T t q) : QP (reg G) ..))
    (hI : ∀ T t q, I t → Rets (fun r => I r.2) (f T t q)) {fin : Tables → α × τ → QP (reg G) Q' A' β} (hfin : ∀ r, Calls k (fin · r))
    {s : τ} (hs : I s) : Calls (m + k) fun T : Tables =>
      ((land (T.setting M ρ).1 (T.setting M ρ).2.1 P).via (f T) (fun _ => []) s).bind (fin T) := by
  induction P generalizing m s with
  | ret x => exact .more (hfin (x, s)) (by omega)
  | ask q g ih =>
    simp only [land, QP.via, QP.bind_assoc]
    exact .more ((hf s q hs).bindK (fun T => retsQ_of (hI T s q hs)) fun r hr => ih r.1 (hb.2 r.1) hr) (by have := hb.1; omega)
  | coin d g ih => exact .coin d fun b x => ih b (hb b x) hs
  | meas J g ih => exact .meas _ fun o => ih o (hb o) hs
  | qry u g ih =>
    have inv : ∀ (f : XQ → Option Y) (b : G.B), G.pt ((f (G.pt b)).elim b (G.act · b)) = G.pt b ∧
        (f (G.pt ((f (G.pt b)).elim b (G.act · b)))).elim ((f (G.pt b)).elim b (G.act · b))
          (G.act · ((f (G.pt b)).elim b (G.act · b))) = b := fun f b => by
      cases z : f (G.pt b) with
      | none => simp only [Option.elim, z, and_self]
      | some y => simp only [Option.elim, G.pt_act, z, G.act_act, and_self]
    simp only [land, known_at]
    exact .more (.call (R := reg G) (fun b => point (G.pt b)) (fun v b => (knownAt M ρ v (G.pt b)).elim b (G.act · b))
      (fun v b => ⟨congrArg point (inv _ b).1, (inv _ b).2⟩) (.qry [] (ih hb.2 hs))) (by have := hb.1; omega)
theorem free_vp (r) : Cnt.VP Cnt.any 2 fun sb => free ⟨fun _ => M, sb⟩ M t r := by
  unfold free
  split
  · exact .ret _
  · exact .ask _ fun y _ => .loc (keys y) (fun sb sb' e => by rw [chal_eq _ e]) (Nat.le_refl 2)
theorem gap_vp (r) : Cnt.VP Cnt.any 2 fun sb => (.ret (gap ⟨fun _ => M, sb⟩ M t r) : Orc _) := by
  unfold gap
  split
  · next e _ => exact .loc (keys e.1.2.y) (fun sb sb' z => by rw [chal_eq _ z]) (Nat.le_refl 2)
  · exact .ret _
theorem three {F : Setting → QP (reg G) XQ Y (Sol × Book)} (h : ∀ ρ, Calls m fun T : Tables => F (T.setting M ρ)) (l : m + 2 ≤ k) :
    Few k M (fun x => (F x).bind fun r => .ofProg (free x.1 M t r)) ∧ Few k M (fun x => (F x).map (·.1)) ∧
      Few k M fun x => (F x).map (gap x.1 M t) :=
  ⟨fun ρ => .more ((h ρ).bind fun r => of_vp (free_vp M t r)) l, fun ρ => .more ((h ρ).bind (n := 0) fun r => .ret r.1) (by omega),
    fun ρ => .more ((h ρ).bind fun r => of_vp (gap_vp M t r)) l⟩
theorem sim_calls (l : Book) (q : Low) : Calls (2 * q.isReq) fun T : Tables =>
    (QP.ofProg (simStep ((T.setting M ρ).1.xa ρ) (T.setting M ρ).1.chal t l q) : QP (reg G) ..) := by
  simp only [xa_at]; exact of_vp (sim_vp (fun _ => M) M t l q)
theorem last_calls (r) : Calls 1 fun T : Tables => (QP.ofProg (claim (T.setting M ρ).1 ⟨ρ, t⟩ r) : QP (reg G) ..) := by
  simp only [claim_at]; exact of_vp (claim_vp (fun _ => M) ⟨ρ, t⟩ r)
variable {P : AdvQ G} {q : Nat} (hq : P.Budget Cmd.isXof 1 q) (hn : P.Budget Cmd.isSign 0 n)
include hq hn
theorem simulate_calls : Calls (q + 4096 * n + 1 + 2 * (1024 * n)) fun T : Tables => simulateQ P (T.setting M ρ) t :=
  (land_calls M ρ (c := cost) (hq.add (hn.scale 4096)) (wrap_calls M ρ t) (fun _ => wrap_ok _ _ _) (last_calls M ρ t)
    (s := {}) fun _ m => nomatch m).via (fun _ => (lowered_req _ _ _ hn).scale 2) Book.ov (sim_calls M ρ t) []
theorem leaky_simulate_calls : Calls (q + 4096 * n + 1 + 2 * (1024 * n)) fun T : Tables => Leaky.simulateQ P (T.setting M ρ) t :=
  (land_calls M ρ (c := cost) (hq.add (hn.scale 4096)) (leaky_calls M ρ t) (fun _ => Leaky.Count.wrap_ok _ _ _) (last_calls M ρ t)
    (s := {}) fun _ m => nomatch m).via (fun _ => (Leaky.H.lowered_req _ _ _ hn).scale 2) Book.ov (sim_calls M ρ t) []
omit hq hn
noncomputable def redOf (S : Setting → List Fq → QP (reg G) XQ Y (Sol × Book)) : QRed where
  X := XQ
  inH := inH
  R := reg G
  dist M t := .coin (setUp (Problems.unifT Sb) M) fun x => (S x t).bind fun r => .ofProg (free x.1 M t r)
  solve sb M t := .coin (setUp (.pure sb) M) fun x => (S x t).map (·.1)
  short M := .coin Problems.keyLaw fun s => .coin (setUp (Problems.unifT Sb) M) fun x =>
    (S x (Problems.tOf M s)).map (gap x.1 M (Problems.tOf M s))
theorem draw_val {L : Skel.Dist Sb → Skel.Dist Tables} (w : ∀ d, Wise (2 * k) (law d) (L d)) (d) {F : Setting → QP (reg G) XQ Y Bool} (h : Few k M F) :
    val uY [] (.coin (Problems.unifT Rho) fun ρ => .coin (L d) fun T => F (T.setting M ρ)) = val uY [] (.coin (setUp d M) F) := by
  rw [Hop.Hard.coinX, Hop.Hard.coinX, Hop.Hard.setUp_E, Dist.E_congr _ fun ρ => ((h ρ).wise Join.full_uY (w d)).symm]
  simp only [Hop.Hard.coinX, law, Dist.E_bind, Dist.E_map]
  rw [Dist.E_comm]
  refine Dist.E_congr _ fun sb => ?_
  rw [Dist.E_comm]
  rfl
theorem on_adv {W : Setting → List Fq → Wrapper C} {A : QP G C Ans Forgery} (h : Sparing k W A) {L : Skel.Dist Sb → Skel.Dist Tables}
    (w : ∀ d, Wise (2 * k) (law d) (L d)) (s) : (redOn L W A).den.adv s = (red W A).den.adv s := by
  have a : ∀ M t, ((redOn L W A).den.dist M t).Pr id = ((red W A).den.dist M t).Pr id := fun M t =>
    (@Hard.den_dist (redOn L W A).toQRed (inferInstance : DecidableEq XQ) M t).trans ((draw_val M w _ (h M t).1).trans
      (@Hard.den_dist (red W A).toQRed (inferInstance : DecidableEq XQ) M t).symm)
  have b : ∀ M p, ((redOn L W A).den.short M).Pr p = ((red W A).den.short M).Pr p := fun M p =>
    (@Hop.Hard.den_short (redOn L W A) (inferInstance : DecidableEq XQ) M p).trans (Eq.trans ((Hop.Hard.coinX ..).trans ((Dist.E_congr _ fun s =>
      draw_val M w _ (F := fun x => ((run (W x (Problems.tOf M s)) x A).map (gap x.1 M (Problems.tOf M s))).map p) fun ρ =>
        ((h M _).2.2 ρ).bind (n := 0) fun a => .ret (p a)).trans (Hop.Hard.coinX ..).symm))
      (@Hop.Hard.den_short (red W A) (inferInstance : DecidableEq XQ) M p).symm)
  have z : ∀ p x, inH p = some x → p = hpt x := fun ⟨d, y, j⟩ x e => by
    cases d <;> cases j <;> cases e
    rfl
  have c : ∀ sb M t fin, ((((redOn L W A).den.solve sb M t).bind fin).out Problems.sysH).Pr id =
      ((((red W A).den.solve sb M t).bind fin).out Problems.sysH).Pr id := fun sb M t fin =>
    (@Hard.den_solve (redOn L W A).toQRed (inferInstance : DecidableEq XQ) hpt (fun _ => rfl) z fin sb M t).trans (Eq.trans
      (draw_val M w _ (F := fun x => ((run (W x t) x A).map Prod.fst).bind fun y => .ofProg ((fin y).mapQ hpt)) fun ρ =>
        ((h M t).2.1 ρ).bind (n := 0) fun y => .const (.ofProg ((fin y).mapQ hpt)))
      (@Hard.den_solve (red W A).toQRed (inferInstance : DecidableEq XQ) hpt (fun _ => rfl) z fin sb M t).symm)
  unfold Red.adv Problems.advMLWE Problems.succSTM succMSIS
  simp only [a, b, c]
theorem is_of {Z : Type} {B : ∀ G : Reg XQ Y, QP G (Cmd × Z) Ans Forgery → Nat → QRed} {W}
    (h : ∀ G A g, B G A g = red (W g) A ∧ ∀ q k n, Plain A → A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isMake) 0 k →
      A.Budget (·.1.isSign) 0 n → Sparing (all q k n) (W g) A) : Is B W := fun G A g =>
  ⟨(h G A g).1, fun q k n a b c d => ⟨(h G A g).2 q k n a b c d, fun _ w s => (h G A g).1 ▸ on_adv ((h G A g).2 q k n a b c d) w s⟩⟩
open Join in
theorem is_machine {ι : Type} {code : Entry → Lang.Proc} (F : Fine code) (tr : ι → Processor.Trs Entry) :
    Is (reduceMQ code tr) (machine code tr) := is_of fun G A g => by
  refine ⟨congrArg redOf (funext fun x => funext fun t => (run_machine code tr g x t A).symm), fun q k n hP hq hk hn M t => ?_⟩
  have b := (through_bud (toMachine tr) hP hq (sup_le hq) hk hn).one (fine_opened F) g
  simp only [run_machine]
  exact three M t (fun ρ => simulate_calls M ρ t b.xof b.sign) (by unfold all; omega)
open Join in
theorem is_leaky : Is Leaky.reduceQ leaky := is_of fun G A g => by
  refine ⟨congrArg redOf (funext fun x => funext fun t => (run_leaky g x t A).symm), fun q k n hP hq hk hn M t => ?_⟩
  have b := Leaky.J.bud_one (through_bud (fun _ _ a => (a, ())) hP hq (sup_le hq) hk hn) g
  simp only [run_leaky]
  exact three M t (fun ρ => leaky_simulate_calls M ρ t b.xof b.sign) (by unfold all; omega)

end MlDsa.Signer.Once
