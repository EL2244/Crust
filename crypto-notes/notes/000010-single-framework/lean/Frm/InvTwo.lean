import Frm.InvPre
import Frm.InvJoin
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Ky Pk Sp In X X' O Out HX HY α : Type} {C : Cls Ky Pk Sp In X O HX HY}

/-- A scheme with presignatures behind the class C: the key as the scheme stores it, the further values ext of a slot given the
state of the presignature, and a distribution fake of the opened values that reads public data and the output of fin only. -/
structure Behind (C : Cls Ky Pk Sp In X O HX HY) (F : Pre.Two X' (Pub Pt Pk Sp) Sp In Out HX HY) where
  put : Ky → X'
  key : X' → Ky
  ext : Ky → Sp × X' → Dist X
  fake : Pk → Sp → In → Out → Prog HX HY (List O)
variable {F : Pre.Two X' (Pub Pt Pk Sp) Sp In Out HX HY} (L : Behind C F)
/-- Keys and slots are those of F, and for each presignature the opened values, over the draw of ext and with the table of H,
are ε-close to those made from the output of fin. -/
structure Behind.Hides (uY : List HY) (ε : Rat) : Prop where
  back : ∀ k, L.key (L.put k) = k
  gen : Eqv F.gen (C.gen.map L.put)
  pub : ∀ k, F.pub (L.put k) = .key (C.pk k)
  slot : ∀ j k, Eqv (C.slot k) ((F.pre (F.leaf j (L.put k))).bind fun z => (L.ext k z).map (z.1, ·))
  fin : ∀ j k z m τ, C.gen.Supp k → (F.pre (F.leaf j (L.put k))).Supp z →
    Close ε ((L.ext k z).bind fun x => (lazy uY τ (C.pt m)).map fun r => (C.go k (z.1, x) m r.1 C.d [], r.2))
      (((F.fin (L.put k) z.1 z.2 m).bind (L.fake (C.pk k) z.1 m)).run (lazy uY) τ)
/-- The public part of slot a, from pre at the first call. -/
noncomputable def part (t : Nat → Option Sp) (a : Nat) (k : Sp → (Nat → Option Sp) → Pre.FP Pt (Pub Pt Pk Sp) Sp In Out HX HY α) :
    Pre.FP Pt (Pub Pt Pk Sp) Sp In Out HX HY α :=
  match t a with
  | some s => k s t
  | none => .ask (.pre a) fun b => match b with | .part s => k s (put t a (some s)) | _ => Prog.fail
noncomputable def Behind.simu (n : Nat) :
    Simu (GA Pt In HX) (GC Pt Pk Sp In O HY) (Pre.QA Pt In HX) (Pre.QC Pt (Pub Pt Pk Sp) Sp In Out HY) where
  τ := Nat → Option Sp
  t0 := fun _ => none
  step t q := match q with
    | .hash x => (Pre.liftH (call x)).map fun y => (.y y, t)
    | .appr => Pre.getAppr fun l => .ret (.appr l, t)
    | .pub => Pre.getPub fun p => match p with | .key y => .ret (.pk y, t) | _ => Prog.fail
    | .give i => .ask (.give i) fun _ => .ret (.unit, t)
    | .presign a => if a < n then part t a fun s t => .ret (.sp s, t) else .ret (.sp C.s0, t)
    | .run a m => part t a fun s t => Pre.getPub fun p => match p with
      | .key y => .ask (.fin a m) fun b => match b with
        | .out o => (Pre.liftH (L.fake y s m o)).map fun l => (.vals l, t)
        | _ => Prog.fail
      | _ => Prog.fail

variable (P : Pol Pt) (n : Nat) (uY : List HY)
noncomputable def Behind.law (k : Ky) (sl : Nat → Option (Sp × X')) (u : List Nat) (j : Nat) : Dist (Sp × X) :=
  match sl j with
  | none => C.slot k
  | some z => if j ∈ u then .pure (z.1, C.x0) else (L.ext k z).map (z.1, ·)
noncomputable def Behind.avg (k : Ky) (g : Pre.GSt Pt Sp In X' HX HY) (G : GSt Pt Ky Sp In X HX HY → Rat) : Rat :=
  (prodF (L.law k g.slot g.used) (fun _ => (C.s0, C.x0)) (List.range n)).E fun xs => G ⟨k, xs, g.τ, g.appr, g.given, g.used⟩
structure Ok (k : Ky) (t : Nat → Option Sp) (g : Pre.GSt Pt Sp In X' HX HY) : Prop where
  key : g.k = L.put k
  supp : C.gen.Supp k
  parts : ∀ j, t j = (g.slot j).map (·.1)
  z : ∀ j z, g.slot j = some z → (F.pre (F.leaf j (L.put k))).Supp z
  used : ∀ j, j ∈ g.used → g.slot j ≠ none
variable {L P n uY} {ε : Rat} {k : Ky} {t : Nat → Option Sp} {g : Pre.GSt Pt Sp In X' HX HY}

theorem law_put (a : Nat) (z : Sp × X') (e : Sp × X) :
    setAt (L.law k (put g.slot a (some z)) g.used) a (.pure e) = setAt (L.law k g.slot g.used) a (.pure e) := funext fun j => by
  by_cases c : j = a
  · rw [c, setAt_self, setAt_self]
  · rw [setAt_ne _ _ c, setAt_ne _ _ c]; simp only [Behind.law, put_ne _ _ c]
theorem part_le (h : L.Hides uY ε) (ok : Ok L k t g) {a : Nat} (ha : a < n) (G : GSt Pt Ky Sp In X HX HY → Rat)
    (κ : Sp → (Nat → Option Sp) → Pre.FP Pt (Pub Pt Pk Sp) Sp In Out HX HY α) (G' : α × Pre.GSt Pt Sp In X' HX HY → Rat) {c : Rat}
    (hc : 0 ≤ c) (step : ∀ t sl z, Ok L k t { g with slot := sl } → sl a = some z →
      L.avg n k { g with slot := sl } G ≤ ((κ z.1 t).run (Pre.ga F P uY) { g with slot := sl }).E G' + c) :
    L.avg n k g G ≤ ((part t a κ).run (Pre.ga F P uY) g).E G' + c := by
  unfold part
  cases e : g.slot a with
  | some z => rw [ok.parts a, e]; exact step t g.slot z ok e
  | none =>
    have nu : a ∉ g.used := fun u => ok.used a u e
    rw [ok.parts a, e]
    simp only [Option.map, E_ask, Pre.ga_pre _ a e, E_map]
    have hs := h.slot a k
    rw [← ok.key] at hs
    unfold Behind.avg
    rw [prodF_extract _ _ List.nodup_range (List.mem_range.2 ha) (C.s0, C.x0), show L.law k g.slot g.used a = C.slot k by
      simp only [Behind.law, e], hs, E_bind]
    refine Pre.avg hc _ _ _ fun z hz => Rat.le_trans (le_of_eq' ?_) (step (put t a (some z.1)) (put g.slot a (some z)) z
      ⟨ok.key, ok.supp, fun j => ?_, fun j y w => ?_, fun j u => ?_⟩ (put_self _ _ _))
    · unfold Behind.avg
      rw [prodF_extract (L.law k (put g.slot a (some z)) g.used) _ List.nodup_range (List.mem_range.2 ha) (C.s0, C.x0), law_put,
        show L.law k (put g.slot a (some z)) g.used a = (L.ext k z).map (z.1, ·) by simp only [Behind.law, put_self, if_neg nu]]
    · by_cases c : j = a
      · simp only [c, put_self, Option.map]
      · simp only [put_ne _ _ c]; exact ok.parts j
    · by_cases c : j = a
      · subst c; cases (put_self _ _ _).symm.trans w; exact ok.key ▸ hz
      · exact ok.z j y ((put_ne _ _ c).symm.trans w)
    · by_cases c : j = a
      · simp [c, put_self]
      · simp only [put_ne _ _ c]; exact ok.used j u

abbrev Ans (Pt Pk Sp In O HY : Type) := SB (Pub Pt Pk Sp) HY ⊕ GC Pt Pk Sp In O HY
noncomputable def pstep (L : Behind C F) (P : Pol Pt) (n : Nat) (uY : List HY) (t : Nat → Option Sp) (g : Pre.GSt Pt Sp In X' HX HY)
    (q : SH Pt In HX ⊕ GA Pt In HX) : Dist (Ans Pt Pk Sp In O HY × ((Nat → Option Sp) × Pre.GSt Pt Sp In X' HX HY)) :=
  ((L.simu n).on (Pre.preRes F P uY)).sys.step (t, g) q
theorem pstep_adv (q) (f' : Ans Pt Pk Sp In O HY × ((Nat → Option Sp) × Pre.GSt Pt Sp In X' HX HY) → Rat) :
    (pstep L P n uY t g (.inr q)).E f' = (((L.simu n).step t q).run (Pre.ga F P uY) g).E fun r => f' (.inr r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem pstep_hon (q) (f' : Ans Pt Pk Sp In O HY × ((Nat → Option Sp) × Pre.GSt Pt Sp In X' HX HY) → Rat) :
    (pstep L P n uY t g (.inl q)).E f' = ((Pre.preRes F P uY).hon g q).E fun r => f' (.inl r.1, (t, r.2)) :=
  (E_map _ _ _).trans (E_map (fun r => (r.1, (t, r.2))) ((Pre.preRes F P uY).hon g q) _)

theorem pre_step (hε : 0 ≤ ε) (h : L.Hides uY ε) (ok : Ok L k t g) (q) (f : Ans Pt Pk Sp In O HY × GSt Pt Ky Sp In X HX HY → Rat) (f')
    (tf' : Test f') (K : ∀ a t g, Ok L k t g → L.avg n k g (fun s => f (a, s)) ≤ f' (a, (t, g)) + Pre.left n g.used * ε) :
    L.avg n k g (fun s => ((C.single P n uY).sys.step s q).E f) ≤ (pstep L P n uY t g q).E f' + Pre.left n g.used * ε := by
  have p := p0 n hε g.used
  have pb : F.pub g.k = .key (C.pk k) := by rw [ok.key, h.pub]
  have hash : ∀ x (w : HY → Ans Pt Pk Sp In O HY), L.avg n k g (fun s => (lazy uY s.τ x).E fun r => f (w r.1, { s with τ := r.2 })) ≤
      (lazy uY g.τ x).E (fun r => f' (w r.1, (t, { g with τ := r.2 }))) + Pre.left n g.used * ε := fun x w =>
    fix_le (γ := Unit) (σ' := Unit) _ _ _ _ _ p fun r _ => K _ t { g with τ := r.2 } ⟨ok.key, ok.supp, ok.parts, ok.z, ok.used⟩
  rcases q with (x | a | i) | (x | _ | _ | i | a | ⟨a, m⟩)
  · rw [pstep_hon]; dsimp only [Pre.preRes]; simp only [E_map]; exact hash x fun y => .inl (.y y)
  · rw [pstep_hon]; dsimp only [Pre.preRes]; simp only [E_map, E_pure]
    exact K _ t { g with appr := a :: g.appr } ⟨ok.key, ok.supp, ok.parts, ok.z, ok.used⟩
  · rw [pstep_hon]; dsimp only [Pre.preRes]; simp only [E_map, E_pure]
    rw [pb]; exact K _ t g ok
  · rw [pstep_adv]; simp only [Behind.simu, E_map, E_run_map, Pre.E_liftH, E_call]; exact hash x fun y => .inr (.y y)
  · rw [pstep_adv]; simp only [Behind.simu, E_map, E_pure, Pre.E_getAppr, E_ret]; exact K _ t g ok
  · rw [pstep_adv]; simp only [Behind.simu, E_map, E_pure, Pre.E_getPub, pb, E_ret]; exact K _ t g ok
  · rw [pstep_adv]; simp only [Behind.simu, E_map, E_pure, E_ask, Pre.ga_give, E_ret]
    exact K _ t { g with given := i :: g.given } ⟨ok.key, ok.supp, ok.parts, ok.z, ok.used⟩
  · rw [pstep_adv]; simp only [Behind.simu, E_map, E_pure]
    by_cases c : a < n
    · rw [if_pos c]
      refine part_le h ok c _ _ _ p fun t sl z o e => Rat.le_trans (le_of_eq' (E_congr_supp fun xs hx => ?_))
        (Rat.le_trans (K (.inr (.sp z.1)) t _ o) (le_of_eq' (by rw [E_ret])))
      have := prodF_supp hx a (List.mem_range.2 c)
      simp only [Behind.law, e] at this
      have : (xs a).1 = z.1 := by
        split at this
        · rw [supp_pure this]
        · obtain ⟨y, -, w⟩ := supp_map this; rw [w]
      simp only [this]
    · rw [if_neg c, E_ret]
      refine Rat.le_trans (le_of_eq' (E_congr_supp fun xs hx => ?_)) (K (.inr (.sp C.s0)) t g ok)
      simp only [prodF_off hx fun w => c (List.mem_range.1 w)]
  · by_cases c : a < n ∧ a ∉ g.used ∧ P.Signed true g.appr m
    case neg =>
      have := E_nonneg (pstep L P n uY t g (.inr (.run a m))) fun r => (tf' r).1
      refine Rat.le_trans (le_of_eq' (b := 0) ?_) (by grind)
      simp only [Behind.avg, if_neg c, E_map, E_zero_dist, E_zero]
    rw [pstep_adv]; simp only [Behind.simu]
    refine part_le h ok c.1 _ _ _ p fun t sl z o e => ?_
    let G : List O × Table HX HY → Rat := fun r => f' (.inr (.vals r.1), (t, { g with slot := sl, τ := r.2, used := a :: g.used }))
    have cl := h.fin a k z m g.τ ok.supp (o.z a z e) G fun _ => tf' _
    rw [Pre.E_getPub]
    simp only [pb, E_ask]
    rw [← ok.key] at cl
    rw [Pre.ga_fin { g with slot := sl } a m z e ⟨c.2.1, c.2.2⟩]
    simp only [E_map, E_run_map, Pre.E_liftH, Behind.avg, if_pos c]
    simp only [E_bind, E_map, E_run_bind] at cl
    rw [prodF_extract _ _ List.nodup_range (List.mem_range.2 c.1) (z.1, C.x0),
      show L.law k sl g.used a = (L.ext k z).map (z.1, ·) by simp only [Behind.law, e, if_neg c.2.1], E_map]
    have l1 : setAt (L.law k sl g.used) a (.pure (z.1, C.x0)) = L.law k sl (a :: g.used) := funext fun j => by
      by_cases w : j = a
      · subst w; simp [Behind.law, e]
      · rw [setAt_ne _ _ w]; simp [Behind.law, w]
    have lc : (Pre.left n (a :: g.used) : Rat) * ε + ε ≤ Pre.left n g.used * ε := by
      have : ((Pre.left n (a :: g.used) + 1 : Nat) : Rat) ≤ Pre.left n g.used := by exact_mod_cast left_cons c.1 c.2.1
      have := Rat.mul_le_mul_of_nonneg_right this hε
      rw [Rat.natCast_add] at this; grind
    rw [l1]
    refine Rat.le_trans (Pre.avg (c := Pre.left n (a :: g.used) * ε) (p0 n hε _) _ _
      (fun x => (lazy uY g.τ (C.pt m)).E fun r => G (C.go k (z.1, x) m r.1 C.d [], r.2)) fun x _ => ?_) ?_
    · refine fix_le (γ := Unit) (σ' := Unit) _ _ _ _ _ (p0 n hε _) fun r _ => Rat.le_trans (le_of_eq' (E_congr_supp fun xs hx => ?_))
        (K (.inr (.vals (C.go k (z.1, x) m r.1 C.d []))) t { g with slot := sl, τ := r.2, used := a :: g.used }
          ⟨ok.key, ok.supp, o.parts, o.z, fun j u => (List.mem_cons.1 u).elim (fun w => by simp [w, e]) (o.used j)⟩)
      have := prodF_supp hx a (List.mem_range.2 c.1)
      simp only [Behind.law, e, List.mem_cons_self, if_true] at this
      have ea := supp_pure this
      have : setAt xs a (z.1, C.x0) = xs := funext fun j => by unfold setAt; split <;> simp_all
      simp only [setAt_self, setAt_setAt, this]
    · simp only [G] at cl ⊢; grind

/-- **The game of the class realizes the scheme with presignatures** of the general definition, with error ε for each slot. -/
theorem single_pre (hε : 0 ≤ ε) (h : L.Hides uY ε) (P : Pol Pt) (n : Nat) :
    Realizes (n * ε) (C.single P n uY) (L.simu n) (Pre.preRes F P uY) := by
  refine le_of_kernel (R := C.single P n uY) (R' := (L.simu n).on (Pre.preRes F P uY))
    (fun s => (prodF (L.law (L.key s.2.k) s.2.slot s.2.used) (fun _ => (C.s0, C.x0)) (List.range n)).map fun xs =>
      ⟨L.key s.2.k, xs, s.2.τ, s.2.appr, s.2.given, s.2.used⟩)
    (fun s => if Ok L (L.key s.2.k) s.1 s.2 then Pre.left n s.2.used * ε else 1) (fun s => by split; exact p0 n hε _; decide)
    (fun f f' hf => ?_) ?_
  · have e : Pre.left n [] = n := by unfold Pre.left; rw [List.filter_eq_self.2 (by simp), List.length_range]
    have r : ((L.simu n).on (Pre.preRes F P uY)).init.E f' = C.gen.E fun k => f' (fun _ => none, { k := L.put k }) :=
      (E_map _ _ _).trans ((E_map (fun k => ({ k := k } : Pre.GSt Pt Sp In X' HX HY)) F.gen _).trans ((h.gen _).trans (E_map _ _ _)))
    rw [r]
    refine Rat.le_trans (le_of_eq' (E_bind _ _ _)) (Pre.avg (e ▸ p0 n hε []) _ _ _ fun k hk => ?_)
    have := hf (fun _ => none, { k := L.put k })
    have ok : Ok L k (fun _ => none) ({ k := L.put k } : Pre.GSt Pt Sp In X' HX HY) :=
      ⟨rfl, hk, fun _ => rfl, fun _ _ w => (nomatch w), fun _ w => nomatch w⟩
    simp only [h.back, if_pos ok, e] at this; exact this
  · rintro ⟨t, g⟩ q f f' tf tf' hf
    by_cases ok : Ok L (L.key g.k) t g
    · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (pre_step (P := P) hε h ok q f f' tf' fun a t' g' o => ?_)
        (le_of_eq' (congrArg (_ + ·) (if_pos ok).symm)))
      have := hf a (t', g')
      have e : L.key g'.k = L.key g.k := by rw [o.key, h.back]
      simp only [E_map, e, if_pos o] at this; exact this
    · have := E_nonneg (((L.simu n).on (Pre.preRes F P uY)).sys.step (t, g) q) fun r => (tf' r).1
      refine Rat.le_trans (E_le_const _ (c := 1) (by decide) fun s _ => E_le_const _ (by decide) fun y _ => (tf y).2) ?_
      simp only [if_neg ok]; grind
/-- The ideal execution of the class realizes the scheme with presignatures. -/
theorem ideal_pre (hε : 0 ≤ ε) (h : L.Hides uY ε) (P : Pol Pt) (n : Nat) :
    Realizes (n * ε) (ideal C.prg P C.x0 uY (C.src n)) ((simA P n).comp (L.simu n)) (Pre.preRes F P uY) :=
  Le.mono ((ideal_single C P n uY).trans (single_pre hε h P n)) (le_of_eq' (Rat.zero_add _))

section ecdsa
open Lean.Grind
variable {K G : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)

/-- ECDSA with re-randomized presignatures: R = k g is public, and the signer draws δ and answers δ and s for the nonce k + δ. -/
noncomputable def ecdsaRe : Pre.Two K (Pub Pt G G) G In (K × K) HX HY where
  gen := unif (nz u)
  pub x := .key (x •• g)
  pre _ := (unif u).map fun k => (k •• g, k)
  fin x R k m := .ask (pt m) fun h => .coin (unif u) fun δ => .ret (δ, (k + δ)⁻¹ * (hs h + conv (R + δ •• g) * x))
/-- The values ρ (k + δ) and ρ (h + r x) are t and t s for a uniform t, with public tests of k + δ = 0 and h + r x = 0. -/
noncomputable def seedBehind : Behind (ecdsaSeed u g conv pt hs) (ecdsaRe (Pt := Pt) u g conv pt hs) where
  put := id
  key := id
  ext x z := (unif u).bind fun δ => (unif u).map fun ρ => (δ, ρ, ρ * z.2, ρ * x)
  fake y R m o := .ask (pt m) fun h => .coin (unif u) fun t => .ret [(o.1, 0, 0),
    if R + o.1 •• g = 0 then (0, if hs h •• g + conv (R + o.1 •• g) •• y = 0 then 0 else t, 0) else (t, t * o.2, 0)]
variable {u g} (hu : All u) (hg : g ≠ 0)
include hu hg
theorem seed_hides (uY : List HY) : (seedBehind (Pt := Pt) u g conv pt hs).Hides uY 0 where
  back _ := rfl
  gen G := (E_map id _ G).symm
  pub _ := rfl
  slot _ x G := by simp only [seedBehind, ecdsaSeed, ecdsaRe, E_bind, E_map, id]
  fin _ x z m τ _ hz := Close.of_eqv fun G => by
    obtain ⟨k, -, rfl⟩ := supp_map hz
    have go := fun δ ρ h => seed_go u g conv pt hs x k δ ρ m h
    simp only [seedBehind, ecdsaRe, E_bind, E_map, Prog.bind, E_ask, E_coin, E_ret, id,
      show (ecdsaSeed u g conv pt hs).d = 2 from rfl, show (ecdsaSeed u g conv pt hs).pt = pt from rfl,
      show (ecdsaSeed u g conv pt hs).pk x = x •• g from rfl, go]
    rw [E_congr _ fun δ => E_comm _ _ _, E_comm]
    refine E_congr_supp fun r hr => E_congr _ fun δ => ?_
    rw [E_lazy_some (lazy_keep uY hr).1, ← Mod.add_smul, ← Mod.mul_smul, ← Mod.add_smul]
    generalize hs r.1 + conv ((k + δ) •• g) * x = c
    generalize k + δ = w
    have z : ∀ a : K, a •• g = 0 ↔ a = 0 := fun a => ⟨free hg, fun e => by rw [e, Mod.zero_smul]⟩
    simp only [z]
    by_cases hw : w = 0
    · by_cases hc : c = 0
      · exact E_congr _ fun ρ => by simp only [hw, hc, if_true, show ρ * (0 : K) = 0 by grind]
      · simp only [if_pos hw, if_neg hc]
        rw [← unif_mul hu hc fun t => G ([(δ, 0, 0), (0, t, 0)], r.2)]
        exact E_congr _ fun ρ => by rw [hw, show ρ * (0 : K) = 0 by grind, show ρ * c = c * ρ by grind]
    · simp only [if_neg hw]
      rw [← unif_mul hu hw fun t => G ([(δ, 0, 0), (t, t * (w⁻¹ * c), 0)], r.2)]
      exact E_congr _ fun ρ => by rw [show w * ρ * (w⁻¹ * c) = ρ * c by grind, show w * ρ = ρ * w by grind]
/-- **ECDSA with public R and a seed**: the ideal execution realizes the signer with re-randomized presignatures, with no error. -/
theorem ecdsa_rerand (P : Pol Pt) (n : Nat) (uY : List HY) :
    Realizes 0 (ideal (ecdsaSeed u g conv pt hs).prg P z4 uY ((ecdsaSeed u g conv pt hs).src n))
      ((simA P n).comp ((seedBehind u g conv pt hs).simu n)) (Pre.preRes (ecdsaRe u g conv pt hs) P uY) :=
  zero_err n (ideal_pre Rat.le_refl (seed_hides conv pt hs hu hg uY) P n)
end ecdsa

end Frm.Inv
