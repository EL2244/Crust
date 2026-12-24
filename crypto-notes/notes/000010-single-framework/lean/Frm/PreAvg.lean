import Frm.StdKeyAt
import Frm.PreGameAbs
import Frm.RunFor
/-! Simulation from the output of fin with the distance taken over the state of a presignature, given its public part. -/
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out Sg HX HY A' C' α : Type}

/-- pre draws the public part from A and then the state from C. -/
structure Split (F : Two X Pb Pp In Out HX HY) (A : X → Dist Pp) (C : X → Pp → Dist X) : Prop where
  law : ∀ k G, (F.pre k).E G = (A k).E fun p => (C k p).E fun x => G (p, x)
  mass : ∀ k p, (A k).Supp p → (C k p).mass = 1
/-- For each public part, over the draw of the state, the opened values follow from the public data and the output of fin, up to ε. -/
def FinAvg (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (A : X → Dist Pp) (C : X → Pp → Dist X)
    (mk : List Pt → Pp → Pb) (d : Nat) (uY : List HY) (sim : Nat → List Pb → In → Out → Prog HX HY (List O)) (ε : Rat) : Prop :=
  ∀ k p g W m τ, F.gen.Supp k → (A (F.leaf g k)).Supp p →
    Close ε ((C (F.leaf g k) p).bind fun x => (trace Γ g [F.pub k, mk W p] m (two k x) d []).prog.run (lazy uY) τ)
      ((C (F.leaf g k) p).bind fun x => ((F.fin k p x m).bind (sim g [F.pub k, mk W p] m)).run (lazy uY) τ)

/-- The scheme that draws the state when fin is called. -/
def lateTwo (F : Two X Pb Pp In Out HX HY) (A : X → Dist Pp) (C : X → Pp → Dist X) : Two X Pb Pp In Out HX HY :=
  { F with pre := fun k => (A k).map (·, k), fin := fun k p k' m => .coin (C k' p) fun x => F.fin k p x m }
/-- The scheme whose output is the key and the state. -/
def bareTwo (F : Two X Pb Pp In Out HX HY) : Two X Pb Pp In (X × X) HX HY := { F with fin := fun k _ x _ => .ret (k, x) }
def filled (s : GSt Pt Pp In X HX HY) (u : Nat → X) : GSt Pt Pp In X HX HY :=
  ⟨s.k, s.τ, s.appr, s.given, fun j => (s.slot j).map fun z => (z.1, u j), s.used⟩
/-- Place j of D is drawn from μ, independently of the others. -/
def Fresh (μ : Dist X) (D : Dist (Nat → X)) (j : Nat) : Prop := ∀ G, D.E G = μ.E fun v => D.E fun u => G (setAt u j v)
theorem Fresh.set {μ : Dist X} {D j i} (h : Fresh μ D j) (n : j ≠ i) (v : X) : Fresh μ (D.map (setAt · i v)) j := fun G => by
  simp only [E_map]; rw [h]; simp only [setAt_comm _ n]
theorem fresh_new {μ : Dist X} (hμ : μ.mass = 1) (D : Dist (Nat → X)) (j) : Fresh μ (μ.bind fun v => D.map (setAt · j v)) j := fun G => by
  simp only [E_bind, E_map, setAt_setAt, E_const, hμ, Rat.one_mul]
theorem Fresh.new {μ μ' : Dist X} {D j i} (h : Fresh μ D j) (n : j ≠ i) : Fresh μ (μ'.bind fun v => D.map (setAt · i v)) j := fun G => by
  simp only [E_bind]; rw [E_comm]; exact E_congr _ fun v => h.set n v G

variable {F : Two X Pb Pp In Out HX HY} {A : X → Dist Pp} {C : X → Pp → Dist X} {uY : List HY} (P : Pol Pt)
theorem fill_k (s : GSt Pt Pp In X HX HY) (u) : (filled s u).k = s.k := rfl
theorem fill_τ (s : GSt Pt Pp In X HX HY) (u) : (filled s u).τ = s.τ := rfl
theorem late_run (h : Split F A C) (g : α → Rat) (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α) :
    ∀ (s : GSt Pt Pp In X HX HY) (D : Dist (Nat → X)), D.mass = 1 →
      (∀ j z, s.slot j = some z → j ∉ s.used → Fresh (C z.2 z.1) D j) →
      D.E (fun u => (T.run (sS F P uY) (filled s u)).E fun r => g r.1) = (T.run (sS (lateTwo F A C) P uY) s).E fun r => g r.1 := by
  induction T with
  | ret x => exact fun s D m _ => by simp only [E_ret, E_const, m, Rat.one_mul]
  | coin d k ih => intro s D a b; simp only [E_coin]; rw [E_comm]; exact E_congr _ fun c => ih c s D a b
  | ask q k ih =>
    intro s D hk hs
    simp only [E_ask]
    rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
    · simp only [s_hashL, fill_τ]; rw [E_comm]; exact E_congr _ fun r => ih _ { s with τ := r.2 } D hk hs
    · simp only [s_approve]; exact ih _ { s with appr := a :: s.appr } D hk hs
    · simp only [s_key]; exact ih (.inl (.key (if i ∈ s.given then some (F.pub s.k) else none))) s D hk hs
    · simp only [s_hashR, fill_τ]; rw [E_comm]; exact E_congr _ fun r => ih _ { s with τ := r.2 } D hk hs
    · simp only [s_appr]; exact ih (.inr (.appr s.appr)) s D hk hs
    · simp only [s_pub]; exact ih (.inr (.pub (F.pub s.k))) s D hk hs
    · simp only [s_give]; exact ih _ { s with given := i :: s.given } D hk hs
    · simp only [s_pre]
      by_cases c : s.slot j = none
      · have c' : ∀ u, (filled s u).slot j = none := fun u => by simp [filled, c]
        simp only [if_pos c, if_pos (c' _), h.law, fill_k]
        rw [E_comm]
        refine Eq.trans (E_congr_supp fun p hp => ?_) (E_map (·, F.leaf j s.k) (A (F.leaf j s.k)) _).symm
        have mc := h.mass _ p hp
        have := ih (.inr (.part p)) { s with slot := put s.slot j (some (p, F.leaf j s.k)) }
          ((C (F.leaf j s.k) p).bind fun v => D.map (setAt · j v))
          (mass_bind_supp mc fun _ _ => (E_map _ _ _).trans hk) fun i y e => by
          by_cases n : i = j
          · subst n; simp only [put_self] at e; cases e; exact fun _ => fresh_new mc D i
          · simp only [put_ne _ _ n] at e; exact fun f => (hs i y e f).new n
        rw [E_bind] at this; simp only [E_map] at this
        rw [E_comm]
        refine Eq.trans (E_congr _ fun v => E_congr _ fun u => ?_) this
        congr 2; simp only [filled]; congr 1; funext i; by_cases n : i = j <;> simp [put, setAt, n]
      · have c' : ∀ u, ¬ (filled s u).slot j = none := fun u => by simpa [filled] using c
        simp only [if_neg c, if_neg (c' _), E_zero]
    · cases z : s.slot j with
      | none =>
        have c' : ∀ u, (filled s u).slot j = none := fun u => by simp [filled, z]
        simp only [s_fin0 _ _ _ _ _ _ _ (c' _), s_fin0 _ _ _ _ _ _ _ z, E_zero]
      | some y =>
        have c' : ∀ u, (filled s u).slot j = some (y.1, u j) := fun u => by simp [filled, z]
        simp only [s_fin _ _ _ _ _ _ _ (c' _), s_fin _ _ _ _ _ _ _ z]
        by_cases c : j ∉ s.used ∧ P.Signed true s.appr m
        · have c2 : ∀ u, j ∉ (filled s u).used ∧ P.Signed true (filled s u).appr m := fun _ => c
          simp only [if_pos c, if_pos (c2 _)]
          rw [hs j y z c.1]
          refine Eq.trans (E_congr _ fun v => ?_) (E_coin (lazy uY) (C y.2 y.1) (fun x => F.fin s.k y.1 x m) s.τ _).symm
          simp only [setAt_self, fill_k, fill_τ]
          rw [E_comm]
          refine E_congr _ fun r => ?_
          have := ih (.inr (.out r.1)) { s with τ := r.2, used := j :: s.used } (D.map (setAt · j v))
            ((E_map _ _ _).trans hk) fun i x e f =>
            (hs i x e fun u => f (List.mem_cons_of_mem _ u)).set (fun n => f (n ▸ List.mem_cons_self)) v
          rw [E_map] at this; exact this
        · have c2 : ∀ u, ¬ (j ∉ (filled s u).used ∧ P.Signed true (filled s u).appr m) := fun _ => c
          simp only [if_neg c, if_neg (c2 _), E_zero]
theorem late_eqv (h : Split F A C) (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α) :
    Eqv (T.out (preRes F P uY).sys) (T.out (preRes (lateTwo F A C) P uY).sys) := fun g => by
  rw [Comp.E_out, Comp.E_out]
  refine ((E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen _).trans (E_congr _ fun k => ?_)).trans
    (E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen _).symm
  have := late_run (uY := uY) P h g T { k := k } (.pure fun _ => k) (E_pure _ _) nofun
  rw [E_pure] at this; exact this

variable {Γ : Prg Pt Pb In Nat X O HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Prog HX HY (List O)} {ε : Rat}
def Tied (F : Two X Pb Pp In Out HX HY) (A : X → Dist Pp) (mk : List Pt → Pp → Pb) (n : Nat) (t : MSt Pt Pb In O) (u : GSt Pt Pp In X HX HY) : Prop :=
  F.gen.Supp u.k ∧ ∀ g w, t.ws g = some w → g < n ∧ ∃ p, u.slot g = some (p, F.leaf g u.k) ∧ (A (F.leaf g u.k)).Supp p ∧ w.2 = mk w.1 p
theorem replay_ws (t : MSt Pt Pb In O) (g m vs l) : (replay t g m vs l).2.ws = t.ws := by unfold replay; split <;> rfl
theorem ga_fin0 (u : GSt Pt Pp In X HX HY) (j m z) (h : u.slot j = some z) (h' : ¬ (j ∉ u.used ∧ P.Signed true u.appr m)) :
    ga F P uY u (.fin j m) = .zero := by
  show (match u.slot j with | some z => _ | none => _) = _
  rw [h]; exact if_neg h'

section
variable {n : Nat} {t : MSt Pt Pb In O} {u : GSt Pt Pp In X HX HY}
theorem net_le (hε : 0 ≤ ε) (h : FinAvg Γ F A C mk d uY sim ε) (hI : Tied F A mk n t u) (q)
    (f f' : (EC Pt Pb In O × MSt Pt Pb In O) × GSt Pt Pp In X HX HY → Rat) (hT : Test f')
    (hf : ∀ a t' u', Tied F A mk n t' u' → f ((a, t'), u') ≤ f' ((a, t'), u') + left n u'.used * ε) :
    ((simE Γ P (fun a p m (z : X × X) => (trace Γ a p m (two z.1 z.2) d []).prog) t q).run (ga (lateTwo (bareTwo F) A C) P uY) u).E f ≤
      ((simE Γ P sim t q).run (ga (lateTwo F A C) P uY) u).E f' + left n u.used * ε := by
  have nn := cost_nonneg (n := n) hε u.used
  rcases q with _ | ⟨i, _ | g⟩ | ⟨g, m⟩ | ⟨g, m'⟩
  · simp only [simE, E_getAppr, E_ret]; exact hf _ _ _ hI
  · simp only [simE]; split <;> simp only [E_getPub, E_ret] <;> exact hf _ _ _ hI
  · simp only [simE]; split <;> simp only [E_ret] <;> exact hf _ _ _ hI
  · simp only [simE, E_getPub, E_getAppr]
    by_cases c : t.ph g = none ∧ (∃ w W, t.ws g = some w ∧ Γ.W g [F.pub u.k, w.2] = some W) ∧ P.Signed true u.appr m ∧
      ∃ i, P.cor i = false ∧ (i, 0) ∈ t.held ∧ (i, g + 1) ∈ t.held
    · rw [if_pos (by exact c), if_pos (by exact c), E_ret, E_ret]; exact hf _ _ _ hI
    · rw [if_neg (by exact c), if_neg (by exact c), E_ret, E_ret]; exact hf _ _ _ hI
  · cases hp : t.ph g with
    | none => simp only [simE, hp, E_ret]; exact hf _ _ _ hI
    | some x =>
      obtain ⟨m, vs⟩ := x
      cases ht : t.tr g with
      | some l => simp only [simE, hp, ht, E_ret]; exact hf (replay t g m vs l).1 (replay t g m vs l).2 u ⟨hI.1, by rw [replay_ws]; exact hI.2⟩
      | none =>
        cases hw : t.ws g with
        | none => simp only [simE, hp, ht, hw, E_ret]; exact hf _ _ _ hI
        | some w =>
          obtain ⟨lt, p, us, sp, wp⟩ := hI.2 g w hw
          simp only [simE, hp, ht, hw, E_getPub, E_ask]
          by_cases c : g ∉ u.used ∧ P.Signed true u.appr m
          · rw [ga_fin u g m _ us c, ga_fin u g m _ us c, E_map, E_map]
            simp only [E_run_map, E_liftH, lateTwo, bareTwo, E_coin, E_ret, wp]
            have cl := h u.k p g w.1 m u.τ hI.1 sp (fun r => f' (replay t g m vs r.1, { u with τ := r.2, used := g :: u.used })) fun r => hT _
            simp only [E_bind, E_run_bind] at cl
            have a1 := avg (cost_nonneg (n := n) hε (g :: u.used)) ((C (F.leaf g u.k) p).bind fun x =>
              (trace Γ g [F.pub u.k, mk w.1 p] m (two u.k x) d []).prog.run (lazy uY) u.τ) _ _ fun r _ =>
                hf (replay t g m vs r.1).1 (replay t g m vs r.1).2 { u with τ := r.2, used := g :: u.used }
                  ⟨hI.1, by rw [replay_ws]; exact hI.2⟩
            simp only [E_bind] at a1
            rw [left_cons lt c.1, Rat.natCast_add]
            refine Rat.le_trans a1 (Rat.le_trans (Rat.add_le_add_right.2 cl) (le_of_eq' ?_))
            have : ((1 : Nat) : Rat) = 1 := rfl
            rw [this, Rat.add_mul, Rat.one_mul, Rat.add_assoc, Rat.add_comm ε]
          · rw [ga_fin0 P u g m _ us c, E_zero_dist]; exact Rat.add_nonneg (E_nonneg _ fun r => E_nonneg _ fun _ => (hT _).1) nn
theorem src_le (hε : 0 ≤ ε) (hI : Tied F A mk n t u) (q)
    (f f' : (SC Pb Pp × MSt Pt Pb In O) × GSt Pt Pp In X HX HY → Rat) (hT : Test f')
    (hf : ∀ a t' u', Tied F A mk n t' u' → f ((a, t'), u') ≤ f' ((a, t'), u') + left n u'.used * ε) :
    ((simS mk n t q).run (ga (lateTwo (bareTwo F) A C) P uY) u).E f ≤ ((simS mk n t q).run (ga (lateTwo F A C) P uY) u).E f' + left n u.used * ε := by
  have nn := cost_nonneg (n := n) hε u.used
  rcases q with _ | i | ⟨g, W⟩ | ⟨g, i⟩
  · simp only [simS, E_getPub, E_ret]; exact hf _ _ _ hI
  · simp only [simS, E_ask, ga_give, E_pure, E_ret]; exact hf _ _ { u with given := i :: u.given } hI
  · simp only [simS]
    split
    · next c =>
      simp only [E_ask]
      by_cases z : u.slot g = none
      · rw [ga_pre u g z, ga_pre u g z]
        simp only [lateTwo, bareTwo, E_map, E_ret]
        refine avg nn _ _ _ fun p hp => hf _ _ { u with slot := put u.slot g (some (p, F.leaf g u.k)) } ⟨hI.1, fun j w e => ?_⟩
        by_cases n : j = g
        · subst n; simp only [put_self] at e ⊢; cases e; exact ⟨c.1, p, rfl, hp, rfl⟩
        · simp only [put_ne _ _ n] at e ⊢; exact hI.2 j w e
      · rw [show ga (lateTwo (bareTwo F) A C) P uY u (.pre g) = .zero from if_neg z, E_zero_dist]
        exact Rat.add_nonneg (E_nonneg _ fun r => E_nonneg _ fun _ => (hT _).1) nn
    · simp only [E_ret]; exact hf _ _ _ hI
  · simp only [simS]; split <;> simp only [E_ret] <;> exact hf _ _ _ hI
end

theorem avg_le (n : Nat) (hε : 0 ≤ ε) (h : FinAvg Γ F A C mk d uY sim ε) :
    Le (n * ε) ((simPre Γ P mk n fun a p m z => (trace Γ a p m (two z.1 z.2) d []).prog).on (preRes (lateTwo (bareTwo F) A C) P uY))
      ((simPre Γ P mk n sim).on (preRes (lateTwo F A C) P uY)) := by
  refine le_ghost (M := RS Pt Pb Pp In X O HX HY) (fun l => .pure l)
    (fun l (r : RS Pt Pb Pp In X O HX HY) c => l = r ∧ Tied F A mk n r.1 r.2 ∧ c = left n r.2.used * ε) _ (fun _ => True)
    (fun _ _ _ z => z.2.2 ▸ cost_nonneg hε _) (fun _ _ _ => trivial) ?_ ?_
  · intro f f' _ hf
    refine le2 ((E_map _ _ _).trans (E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen fun x => f ({}, x)))
      (congrArg (· + _) ((E_map _ _ _).trans (E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen fun x => f' ({}, x)))) ?_
    refine avg (Rat.mul_nonneg Rat.natCast_nonneg hε) _ _ _ fun k hk => ?_
    have := hf ({}, { k := k }) ({}, { k := k }) _ ⟨rfl, ⟨hk, nofun⟩, rfl⟩
    exact le2 (E_pure _ _).symm (by rw [show left n (({ k := k } : GSt Pt Pp In X HX HY).used) = n from left_nil n]) this
  · rintro _ ⟨t, u⟩ c q ⟨rfl, hI, rfl⟩ f f' - hT hf
    have hf' : ∀ a (t' : MSt Pt Pb In O) (u' : GSt Pt Pp In X HX HY), Tied F A mk n t' u' →
        f (a, (t', u')) ≤ f' (a, (t', u')) + left n u'.used * ε := fun a t' u' z =>
      Rat.le_trans (le_of_eq' (E_pure (t', u') fun u => f (a, u)).symm) (hf a (t', u') (t', u') _ ⟨rfl, z, rfl⟩)
    have nn := cost_nonneg (n := n) hε u.used
    refine Rat.le_trans (le_of_eq' (E_pure _ _)) ?_
    rcases q with q | q
    · refine le2 (E_map _ _ _) (congrArg (· + _) (E_map _ _ _)) ?_
      rcases q with x | a | i
      · exact le2 (r_hash t u _ _) (congrArg (· + _) (r_hash t u _ _)) (avg nn _ _ _ fun r _ => hf' _ _ { u with τ := r.2 } hI)
      · exact le2 (r_approve t u _ _) (congrArg (· + _) (r_approve t u _ _)) (hf' _ _ { u with appr := a :: u.appr } hI)
      · exact le2 (r_key t u _ _) (congrArg (· + _) (r_key t u _ _)) (hf' _ _ u hI)
    · refine le2 (E_map _ _ _) (congrArg (· + _) (E_map _ _ _)) ?_
      rcases q with q | q | x
      · exact le2 (r_net t u _ _) (congrArg (· + _) (r_net t u _ _))
          (net_le P hε h hI q _ _ (fun r => hT _) fun a t' u' z => hf' (.inr (.inl a)) t' u' z)
      · exact le2 (r_src t u _ _) (congrArg (· + _) (r_src t u _ _))
          (src_le P hε hI q _ _ (fun r => hT _) fun a t' u' z => hf' (.inr (.inr (.inl a))) t' u' z)
      · exact le2 (r_orc t u _ _) (congrArg (· + _) (r_orc t u _ _)) (avg nn _ _ _ fun r _ => hf' _ _ { u with τ := r.2 } hI)

/-- **The distance may be taken over the state of the presignature**, for each public part. -/
theorem avg_realizes (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ d) (hp : Split F A C)
    (h : FinAvg Γ F A C mk d uY sim ε) :
    Realizes (n * ε) (ideal Γ P x0 uY (preSrc F mk n)) (simPre Γ P mk n sim) (preRes F P uY) :=
  have f : FinSim Γ (bareTwo F) mk d uY (fun a p m z => (trace Γ a p m (two z.1 z.2) d []).prog) 0 := fun _ _ _ _ _ _ _ _ => Close.refl _
  have a := pre_realizes P x0 n hY Rat.le_refl hs f
  have b : Le 0 (preRes (bareTwo F) P uY) (preRes (lateTwo (bareTwo F) A C) P uY) :=
    fun _ T => Close.of_eqv (late_eqv (F := bareTwo F) P ⟨hp.law, hp.mass⟩ T)
  have c : Le 0 (preRes (lateTwo F A C) P uY) (preRes F P uY) := fun _ T => Close.of_eqv (late_eqv P hp T).symm
  Le.zero_trans (Le.mono a (le_of_eq' (Rat.mul_zero _))) (((Le.simu _ b).zero_trans (avg_le P n hε h)).trans0 (Le.simu _ c))
/-- **Key by key.** -/
theorem avg_realizes_key {k : X} (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ d) (hp : Split F A C)
    (h : FinAvg Γ F A C mk d uY sim ε) (hk : F.gen.Supp k) :
    Realizes (n * ε) (ideal Γ P x0 uY (preSrc (F.at k) mk n)) (simPre Γ P mk n sim) (preRes (F.at k) P uY) :=
  avg_realizes (F := F.at k) P x0 n hY hε hs ⟨hp.law, hp.mass⟩ fun k' z g W m τ e => h k' z g W m τ (supp_pure e ▸ hk)
/-- **Key by key, on any MPC layer.** -/
theorem engine_avg_key {k : X} {δ : Rat} (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Shape Γ d) (hp : Split F A C) (h : FinAvg Γ F A C mk d uY sim ε) (hk : F.gen.Supp k)
    {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A' C'} {σ} (hR : Realizes δ R σ ((box B).on (preSrc (F.at k) mk n))) :
    Realizes (δ + n * ε) (scheme Γ P uY R)
      ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simPre Γ P mk n sim)) (preRes (F.at k) P uY) :=
  master Γ P B hc hB uY hR (avg_realizes_key P B.x0 n hY hε hs hp h hk)
/-- **Forgery on any MPC layer.** -/
theorem engine_avg {δ : Rat} (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Shape Γ d) (hp : Split F A C) (h : FinAvg Γ F A C mk d uY sim ε)
    {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A' C'} {σ} (hR : Realizes δ R σ ((box B).on (preSrc F mk n)))
    (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme Γ P uY R) T ≤ preEuf F vf uY
      (toPre (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simPre Γ P mk n sim)).absorb T)) + (δ + n * ε) :=
  pre_bound _ P uY (master Γ P B hc hB uY hR (avg_realizes P B.x0 n hY hε hs hp h)) vf T
/-- **Forgery, with the error of the layer against one distinguisher.** -/
theorem engine_avg_at {δ : Rat} (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Shape Γ d) (hp : Split F A C) (h : FinAvg Γ F A C mk d uY sim ε)
    {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A' C'} {σ} (vf : Pb → In → Sg → Prog HX HY Bool) (T)
    (hR : RealizesAt (toLayer Γ P uY (game P true vf T)) δ R σ ((box B).on (preSrc F mk n))) :
    forge P true vf (scheme Γ P uY R) T ≤ preEuf F vf uY
      (toPre (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simPre Γ P mk n sim)).absorb T)) + (δ + n * ε) :=
  Ev.ar_le (master_at Γ P B hc hB uY _ hR ((avg_realizes P B.x0 n hY hε hs hp h).at _))
    (Rat.le_trans (le_of_eq' (Ev.forge_absorb P true vf _ _ T)) (forge_le_preEuf F P uY vf _))
theorem Split.supp (hp : Split F A C) {k p x} (a : (A k).Supp p) (b : (C k p).Supp x) : (F.pre k).Supp (p, x) :=
  Classical.byContradiction fun n => by
    have nn : ∀ y : Pp × X, (0 : Rat) ≤ if y = (p, x) then 1 else 0 := fun y => by split <;> decide
    have z : (A k).E (fun p' => (C k p').E fun x' => if (p', x') = (p, x) then 1 else 0) ≤ 0 := by
      rw [← hp.law k fun y => if y = (p, x) then 1 else 0,
        E_congr_supp (g := fun _ => 0) fun y hy => if_neg fun (e : y = (p, x)) => n (e ▸ hy), E_zero]; exact Rat.le_refl
    have := eq_zero_of_E_le_zero _ (fun y => nn _) (le_of_eq' (eq_zero_of_E_le_zero _ (fun y => E_nonneg _ fun _ => nn _) z p a)) x b
    rw [if_pos rfl] at this; cases this
/-- The condition for each presignature gives the condition on average. -/
theorem FinSim.avg (hε : 0 ≤ ε) (hp : Split F A C) (h : FinSim Γ F mk d uY sim ε) : FinAvg Γ F A C mk d uY sim ε :=
  fun k p g W m τ hk a G hG => by
    rw [E_bind, E_bind]
    exact Pre.avg hε _ _ _ fun x b => h k (p, x) g W m τ hk (hp.supp a b) G hG

end Frm.Pre
