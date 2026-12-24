import Frm.LssMutQuo
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt Pb L X O A C A' C' α : Type} {B : BoxPar Pt X O} {Z : Src Pt Pb X A C} {δ : Rat}

theorem le_zero {β : Type} (d : Dist β) {f : β → Rat} (h : ∀ x, f x ≤ 0) : d.E f ≤ 0 := E_le_const _ Rat.le_refl fun x _ => h x
theorem box_hon_any {σ : Type} (st : SS σ Pt Pb X) (N : BSt Pt Pb L X O → Prop) (ok : BH Pt L X O → Prop) (hc : ∀ s c, N s → N { s with c := c })
    (hl : ∀ s i r v, N s → ok (.opn i r) → N { s with log := (i, r, v) :: s.log }) :
    Keeps (wrap (bxH B) st) (fun s => N s.1) ok := fun ⟨b, s⟩ q f j o hf => by
  cases q with
  | info i g => simp only [wrap, bxH_info, E_map, E_run_map]; exact le_zero _ fun x => hf _ _ (hc _ _ j)
  | opn i r =>
    simp only [wrap, bxH_opn, E_map]
    split
    · simp only [E_run_map]
      refine le_zero _ fun x => hf _ _ ?_
      dsimp only; split
      · exact hl _ _ _ _ (hc _ x.1.2 j) o
      · exact hc _ x.1.2 j
    · rw [E_ret]; exact hf _ _ j
  | get i r => simp only [wrap, bxH_get, E_map, E_ret]; exact hf _ _ j
theorem box_adv_any {σ : Type} (st : SS σ Pt Pb X) (ad : Step σ A C) (N : BSt Pt Pb L X O → Prop) (h : ∀ s i r, N s → (∀ j ∈ r.W, B.cor j = false → s.Asked j r) →
    N { s with allowed := (i, r) :: s.allowed }) : Keeps (onAdv (bxN B) st ad) (fun s => N s.1) fun _ => True :=
  fun ⟨b, s⟩ q f j _ hf => by
  rcases q with q | q
  · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) ?_
    cases q with
    | log => simp only [wrap, bxN_log, E_map, E_ret]; exact hf _ _ j
    | allow i r =>
      simp only [wrap, bxN_allow, E_map]
      split
      · next y => rw [E_ret]; exact hf _ _ (h _ _ _ j y.2)
      · rw [E_ret]; exact hf _ _ j
  · exact Rat.le_trans (le_of_eq' (E_map _ _ _)) (le_zero _ fun x => hf _ _ j)
theorem get_any {σ : Type} (st : SS σ Pt Pb X) (s : BSt Pt Pb L X O × σ) (i r) (t : BB Pb O → Bool) :
    (wrap (bxH B) st s (.get i r)).E (fun x => ind (t x.1)) =
      ind (t (.val (if (i, r) ∈ s.1.allowed then some (r.fn (s.1.c.val B.x0)) else none))) := by
  simp only [wrap, bxH_get, E_map, E_ret]
variable {R : Res (BH Pt L X O) (BB Pb O) A' C'} {τ}
/-- On any source, what realizes F_open delivers on a request that the honest member j did not make with probability at most
its error. -/
theorem early_any (h : Realizes δ R τ ((box B).on Z)) {j r} (m : j ∈ r.W) (c : B.cor j = false) {P : Prog _ _ α}
    (hP : Only (Sum.elim (· ≠ .opn j r) fun _ => True) P) (i) : ((thenTest P (.get i r) isValue).out R.sys).E ind ≤ δ :=
  win_le h (fun s => ¬ s.1.Asked j r ∧ ∀ i, (i, r) ∉ s.1.allowed) _
    (fun s hs => by obtain ⟨_, _, rfl⟩ := supp_map hs; exact ⟨nofun, nofun⟩)
    (box_hon_any Z.hon (fun s => ¬ s.Asked j r ∧ ∀ i, (i, r) ∉ s.allowed) _ (fun _ _ h => h) fun s i r' v h o =>
      ⟨fun ⟨w, m⟩ => (List.mem_cons.1 m).elim (fun e => by cases e; exact o rfl) fun m => h.1 ⟨w, m⟩, h.2⟩)
    (on_adv (box B) Z ▸ box_adv_any Z.hon Z.adv (fun s => ¬ s.Asked j r ∧ ∀ i, (i, r) ∉ s.allowed) fun s i r' h a =>
      ⟨h.1, fun i' x => (List.mem_cons.1 x).elim (fun e => by cases e; exact h.1 (a j m c)) (h.2 i')⟩) hP fun s x => by
    refine Rat.le_trans (le_of_eq' (get_any Z.hon s i r _)) ?_
    rw [if_neg (x.2 i)]; exact Rat.le_refl
/-- On any source, it delivers a value other than v on a request with the constant map v with probability at most its error. -/
theorem false_any (h : Realizes δ R τ ((box B).on Z)) (P : Prog _ _ α) (i) {r : Req Pt L X O} {v : O} (hr : ∀ y, r.fn y = v) :
    ((thenTest P (.get i r) (isOther v)).out R.sys).E ind ≤ δ :=
  win_le h (fun _ => True) (fun _ => True) (fun _ _ => trivial)
    (box_hon_any Z.hon (fun _ => True) _ (fun _ _ h => h) fun _ _ _ _ h _ => h) (on_adv (box B) Z ▸ box_adv_any Z.hon Z.adv (fun _ => True) fun _ _ _ h _ => h)
    (only_all P fun q => by cases q <;> trivial) fun s _ => by
    refine Rat.le_trans (le_of_eq' (get_any Z.hon s i r _)) ?_
    rw [hr]
    split <;> simp [isOther]
theorem echo_zero {K : Type} [CommRing K] [Mod K X] [Mod K O] {φ : (Nat → X) → O} (h : Lin K [] φ) (y) : φ y = 0 :=
  (h.reads y (fun _ => 0) nofun).trans h.zero
end Frm.Lss

namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt R K Pb L X O A C N σ : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O}
  {r : Req Pt L X O} {H : List Pt} (hG : r.G = []) (ok : May K B r H)
abbrev ES (Pt R Pb L X O σ : Type) := (Pt → St Pt R Pb L X O) × (σ × List (Pt × Msg Pt R L X O))
include hG ok
theorem echo_ask {N D : Type} (st : SS σ Pt Pb (R → X)) (tc : Pt → Bool) (ad : Step (ES Pt R Pb L X O σ) N D) (y : σ) :
    ∃ ps T, (∀ j ∈ H, (j, r, fun _ => 0) ∈ T ∧ (r, fun _ => 0) ∈ (ps j).own) ∧
      ∀ G, ((calls (H.map fun j => .inl (.opn j r))).run (two (wrap (paH S B) (both st (tgH tc))) ad) ((fun _ => {}), (y, []))).E G =
        G ((), (ps, (y, T))) := by
  have e1 : ∀ j y, S.ent j r y = fun _ => 0 := fun j y => funext fun k => by
    simp only [Par.ent, echo_zero (K := K) (hG ▸ ok.2.2.2), ite_self]
  obtain ⟨⟨ps, _, T⟩, rfl, a, -, run⟩ := calls_each (st := two (wrap (paH S B) (both st (tgH tc))) ad) (fun s => s.2.1 = y)
    (fun s j => (j, r, fun _ => 0) ∈ s.2.2 ∧ (r, fun _ => 0) ∈ (s.1 j).own) (fun j => .inl (.opn j r)) H
    (fun ⟨ps, u, T⟩ j m z => by
      refine ⟨.inl (.bit true), (put ps j { ps j with own := (r, fun _ => 0) :: (ps j).own }, u, (j, r, fun _ => 0) :: T),
        z, ⟨List.mem_cons_self, ?_⟩, fun k x => ⟨List.mem_cons_of_mem _ x.1, ?_⟩, fun G => ?_⟩
      · dsimp only; rw [put_self]; exact List.mem_cons_self
      · by_cases y : k = j
        · subst y; dsimp only; rw [put_self]; exact List.mem_cons_of_mem _ x.2
        · dsimp only; rw [put_ne _ _ y]; exact x.2
      · simp only [two, wrap, paH, onCall, who, E_map, E_run_map,
          if_pos (And.intro (ok.1 j m).1 (And.intro (ok.1 j m).2 (And.intro ok.2.1 ok.2.2.1))), E_run_bind, E_bothL]
        simp only [hG, readAll, E_ret, if_true, E_run_map, E_bothR, E_call, tgH_send, E_pure, e1])
    ((fun _ => {}), (y, [])) rfl
  exact ⟨ps, T, a, run⟩
/-- If a delivery q makes i store v ≠ 0 once the members H have sent the shares 0, then i outputs a value other than 0. -/
theorem echo_false (tc : Pt → Bool) (net : (Pt → St Pt R Pb L X O) → N → Prog (LH Pt R L X O) (LB Pb R X) (Bool × (Pt → St Pt R Pb L X O)))
    {Y : Src Pt Pb (R → X) A C} (hY : Y.init.mass = 1) (q : N) (i : Pt) {v : O} (hv : v ≠ 0)
    (hq : ∀ ps y T G, (∀ j ∈ H, (j, r, fun _ => 0) ∈ T ∧ (r, fun _ => 0) ∈ (ps j).own) →
      ((net ps q).run (both Y.hon (tgH tc)) (y, T)).E G = G ((true, put ps i { ps i with got := (r, v) :: (ps i).got }), (y, T))) :
    ((thenTest (askThen H r [q]) (.get i r) (isOther 0)).out
      ((⟨_, fun _ => {}, paH S B, net⟩ : Proto _ _ _ _ _ _).on (Y.par (tags tc (Msg Pt R L X O)))).sys).E ind = 1 := by
  have e : ((⟨_, fun _ => {}, paH S B, net⟩ : Proto _ _ _ _ _ _).on (Y.par (tags tc (Msg Pt R L X O)))).sys.step =
      two (wrap (paH S B) (both Y.hon (tgH tc))) (onAdv net (both Y.hon (tgH tc)) (both Y.adv tgA)) := by
    funext s q; rcases q with q | q | q | q <;> rfl
  have fin : ∀ y : Y.σ, ((thenTest (askThen H r [q]) (.get i r) (isOther 0)).run (two (wrap (paH S B) (both Y.hon (tgH tc)))
      (onAdv net (both Y.hon (tgH tc)) (both Y.adv tgA))) ((fun _ => {}), (y, []))).E (fun x => ind x.1) = 1 := fun y => by
    obtain ⟨ps, T, a, run⟩ := echo_ask (S := S) hG ok Y.hon tc (onAdv net (both Y.hon (tgH tc)) (both Y.adv tgA)) y
    rw [thenTest, askThen, E_run_bind, E_run_bind, run]
    simp only [List.map_cons, List.map_nil, calls, E_ask, E_ret, two, onAdv, wrap, E_map, hq ps y T _ a, paH, onCall, who,
      E_run_map, put_self]
    simp [lookup, isOther, hv]
  rw [E_out, e]
  exact (E_map _ _ _).trans ((E_bind _ _ _).trans (Eq.trans (E_congr _ fun s => (E_map _ _ _).trans ((E_pure _ _).trans (fin s))) hY))
end Frm.Lss

namespace Frm.Lss
open Skel Skel.Prog Comp Classical Lean.Grind
variable {Pt F Pb L X O A C A' C' : Type} [Field F] [Mod F X] [Mod F O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → F}
  {bad : Nat → List Pt} {δ : Rat} {B : BoxPar Pt X O} (hu : ∀ i, inv i * pt i = 1)
  (hd : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {r : Req Pt L X O} (hG : r.G = []) (hq : B.Q r.W)
  (ha : B.adm r.G r.fn) (hr : Lin F r.G r.fn) {v : O} (hv : v ≠ 0) {i : Pt} (hc : B.cor i = false) {c : Nat}
  {Y : Src Pt Pb (Pt → X) A' C'} (hY : Y.init.mass = 1) {Z : Src Pt Pb X A C}
omit [Mod F X] [Mod F O] [Field F] in
theorem mem_hon {V : List Pt} {j} (m : j ∈ V) (x : B.cor j = false) : j ∈ V.filter fun j => !B.cor j := List.mem_filter.2 ⟨m, by simp [x]⟩
include hq ha hr in
theorem may_hon {V : List Pt} (hs : V ⊆ r.W) : May F B r (V.filter fun j => !B.cor j) :=
  ⟨fun j m => ⟨by simpa using (List.mem_filter.1 m).2, hs (List.mem_filter.1 m).1⟩, hq, ha, hr⟩
omit [Mod F X] in
include hu in
theorem sent_through {V H : List Pt} {T : List (Pt × Msg Pt Pt L X O)} (hH : ∀ j ∈ V, j ≠ i → B.cor j = false → j ∈ H)
    (a : ∀ j ∈ V.filter (fun j => !B.cor j), (j, r, fun _ => (0 : O)) ∈ T) :
    ∀ j ∈ V.filter (· ≠ i), B.cor j = true ∨ (j, r, through pt inv H v j) ∈ T := fun j m => by
  have m' := List.mem_filter.1 m
  cases x : B.cor j with
  | true => exact .inl rfl
  | false => rw [through_zero hu (hH j m'.1 (by simpa using m'.2) x)]; exact .inr (a j (mem_hon m'.1 x))
include hu hd hG hq ha hr hv hc hY
section
variable (hn : r.W.Nodup) (hW : ∀ j ∈ r.W, com j = c) (hl : deg c + 1 ≤ r.W.length) (hi : i ∈ r.W)
include hn hW hl hi
/-- **Lss.shamir_few on every source of shares**, the ordinary dealer included: a request with no records opens to a false value. -/
theorem few_echo (few : (r.W.filter fun j => !B.cor j).length ≤ deg c) {τ}
    (h : Realizes δ (engine (L := L) (shamir com deg pt inv bad) B Y) τ ((box B).on Z)) : 1 ≤ δ := by
  have cd := through_code (com := com) (deg := deg) (pt := pt) (inv := inv) (bad := bad) (com i) (hW i hi ▸ few) r.W v
  have ve := value_eq (all_recover hd hn hW hl) (fun j m => (hW j m).trans (hW i hi).symm) cd
  refine Rat.le_trans (le_of_eq' (echo_false hG (may_hon hq ha hr fun _ m => m) B.cor (paN _ B) hY
    (i, r, through pt inv (r.W.filter fun j => !B.cor j) v) i hv fun ps y T G a => ?_).symm)
    (false_any h _ i (echo_zero (K := F) (hG ▸ hr)))
  have own : (r, through pt inv (r.W.filter fun j => !B.cor j) v i) ∈ (ps i).own := by
    rw [through_zero hu (mem_hon hi hc)]; exact (a i (mem_hon hi hc)).2
  have tg := sent_through (v := v) (i := i) hu (fun j m _ x => mem_hon m x) fun j m => (a j m).1
  simp only [paN, hc, Bool.false_eq_true, if_false, onList, E_run_map]
  rw [if_pos ⟨own, v, cd⟩]
  simp only [E_run_map, E_bothR, E_checkEach, eq_true tg, decide_true, if_true]
  rw [show (shamir com deg pt inv bad).com i = com i from rfl, ve]
end
end Frm.Lss
