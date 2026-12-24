import Frm.LssMutEcho
import Frm.MacMutExact
import Frm.DlMac
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O} {lam n : Nat}

section run
variable {σ : Type} (st : Step σ ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K))) (ad : Step σ A C) (y : σ)
  {r : Req Pt L X O} (hG : r.G = []) {H : List Pt} (ok : May K B r H) {i : Pt} (hi : i ∈ H)
abbrev ES (Pt R Pb L X O σ : Type) := (Nat × (Pt → St Pt R Pb L X O)) × (σ × List (Pt × Msg Pt R L X O))
include hG ok hi
/-- Mac.hits for a request with no records, on any source in whose state y the keys of i are α. -/
theorem echo_hits {α} (ha : st y (.inr i) = .pure (.inr α, y)) (tc : Pt → Bool) {e : Pt → R → O} (he : e i = fun _ => 0)
    (hc : ∃ v, S.Code (S.com i) r.W e v) (ht : ∀ j ∈ r.W, j ≠ i → tc j = true ∨ (j ∈ H ∧ e j = fun _ => 0)) (As : List (Nat → K))
    (hn : As.length ≤ n) (hit : ∃ a ∈ As, ∀ j ∈ r.W, ∀ k t, t < lam → Mod.smul (a t) (e j k) = Mod.smul (α j t) (e j k))
    (t : BB Pb O → Bool) : ((thenTest (askThen H r (As.map (guess i r e))) (.get i r) t).run
      (two (wrap (paH S B) (both st (tgH tc))) (onAdv (paN S B lam) (both st (tgH tc)) (both ad tgA)))
      ((n, fun _ => {}), (y, []))).E (fun x => ind x.1) = ind (t (.val (some (S.value (S.com i) r.W e)))) := by
  generalize hv : S.value (S.com i) r.W e = v
  have z : ∀ y, r.fn y = 0 := echo_zero (K := K) (hG ▸ ok.2.2.2)
  have e1 : ∀ j y, S.ent j r y = fun _ => 0 := fun j y => funext fun k => by simp only [Par.ent, z, ite_self]
  have e2 : ∀ y : Nat → Hold Pt R X, onB r y = fun _ _ _ => 0 := fun y => by funext _ _ _; exact z _
  have e3 : ∀ y : Nat → Hold Pt R X, onM r y = fun _ _ _ => 0 := fun y => by funext _ _ _; exact z _
  have key : ∀ G, ((inR (call i)).run st y).E G = G (α, y) := fun G => by simp only [call, inR, E_ask, ha, E_pure, E_ret]
  obtain ⟨s, z, a, -, run⟩ := calls_each
    (st := two (wrap (paH S B) (both st (tgH tc))) (onAdv (paN S B lam) (both st (tgH tc)) (both ad tgA)))
    (fun s : ES Pt R Pb L X O σ => s.1.1 = n ∧ s.2.1 = y)
    (fun s j => (j, r, (fun _ => 0), none) ∈ s.2.2 ∧ (r, (fun _ => 0), fun _ _ _ => 0) ∈ (s.1.2 j).own) (fun j => .inl (.opn j r)) H
    (fun ⟨⟨m, ps⟩, u, T⟩ j mj z => by
      refine ⟨.inl (.bit true), ((m, put ps j { ps j with own := (r, (fun _ => 0), fun _ _ _ => 0) :: (ps j).own }), u,
          (j, r, (fun _ => 0), some fun _ _ _ => 0) :: (j, r, (fun _ => 0), none) :: T), z, ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩,
        fun k x => ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x.1), ?_⟩, fun G => ?_⟩
      · dsimp only; rw [put_self]; exact List.mem_cons_self
      · by_cases y : k = j
        · subst y; dsimp only; rw [put_self]; exact List.mem_cons_of_mem _ x.2
        · dsimp only; rw [put_ne _ _ y]; exact x.2
      · simp only [two, wrap, paH, onCall, who, E_map, E_run_map,
          if_pos (And.intro (ok.1 j mj).1 (And.intro (ok.1 j mj).2 (And.intro ok.2.1 ok.2.2.1))), E_run_bind, E_bothL]
        simp only [hG, readAll, inL, E_ret, if_true, E_run_map, E_run_bind, E_bothR, E_call, tgH_send, E_pure, e1, e2, e3])
    ((n, fun _ => {}), (y, [])) ⟨rfl, rfl⟩
  obtain ⟨s', got, run'⟩ := calls_try
    (st := two (wrap (paH S B) (both st (tgH tc))) (onAdv (paN S B lam) (both st (tgH tc)) (both ad tgA)))
    (fun m (s : ES Pt R Pb L X O σ) => s.1.1 = m ∧ s.2.1 = y ∧ (∀ j ∈ H, (j, r, (fun _ => 0), none) ∈ s.2.2) ∧
      (r, (fun _ => 0), fun _ _ _ => 0) ∈ (s.1.2 i).own)
    (fun s => lookup (s.1.2 i).got r = some v) (fun a => .inr (.inl (guess i r e a)))
    (fun a => ∀ j ∈ r.W, ∀ k t, t < lam → Mod.smul (a t) (e j k) = Mod.smul (α j t) (e j k))
    (fun m ⟨⟨m', ps⟩, u, T⟩ a ⟨x1, x2, x3, x4⟩ => by
      dsimp only at x1 x2 x3 x4
      subst x1 x2
      have tg : ∀ j ∈ r.W.filter (· ≠ i), tc j = true ∨ (j, r, e j, none) ∈ T := fun j m =>
        (ht j (List.mem_filter.1 m).1 (by simpa using (List.mem_filter.1 m).2)).imp id fun x => by rw [x.2]; exact x3 j x.1
      by_cases p : ∃ β, (r, e i, β) ∈ (ps i).own ∧ MacOk S lam (guess i r e a) β α
      · refine ⟨.inr (.inl true), ((m, put ps i { ps i with got := (r, v) :: (ps i).got }), u, T), ⟨rfl, rfl, x3, ?_⟩, fun _ => ?_,
          fun G => ?_⟩
        · dsimp only; rw [put_self]; exact x4
        · dsimp only; rw [put_self]; simp [lookup]
        · simp only [two, onAdv, wrap, paN, onList, E_map, Nat.add_one_ne_zero, if_false, show (guess i r e a).1 = i from rfl,
            show (guess i r e a).2.1 = r from rfl, show (guess i r e a).2.2.1 = e from rfl, (ok.1 i hi).1, Bool.false_eq_true,
            E_run_map, E_run_bind, E_bothL, key, if_pos (And.intro p hc), E_bothR, E_checkEach, eq_true tg,
            decide_true, if_true, hv, Nat.add_sub_cancel]
      · refine ⟨.inr (.inl false), ((m, ps), u, T), ⟨rfl, rfl, x3, x4⟩, fun y => y.resolve_right fun g => p ⟨fun _ _ _ => 0, ?_, ?_⟩,
          fun G => ?_⟩
        · rw [he]; exact x4
        · exact fun j w _ k _ t ht => (g j w k t ht).trans (Mod.zero_add (K := K) _).symm
        · simp only [two, onAdv, wrap, paN, onList, E_map, Nat.add_one_ne_zero, if_false, show (guess i r e a).1 = i from rfl,
            show (guess i r e a).2.1 = r from rfl, show (guess i r e a).2.2.1 = e from rfl, (ok.1 i hi).1, Bool.false_eq_true,
            E_run_map, E_run_bind, E_bothL, key, eq_false p, false_and, E_ret, put_id, Nat.add_sub_cancel])
    As n s hn ⟨z.1, z.2, fun j m => (a j m).1, (a i hi).2⟩ (.inr hit)
  rw [thenTest, askThen, E_run_bind, E_run_bind, run, List.map_map]
  refine (run' _).trans ?_
  simp only [E_ask, E_ret, two, wrap, paH, onCall, who, E_map, E_run_map, got]
end run
theorem out_any (tc : Pt → Bool) (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) (T : Prog _ _ Bool) :
    (T.out (engineT (L := L) S B tc lam n Y).sys).E ind = Y.init.E fun y => (T.run (two (wrap (paH S B) (both Y.hon (tgH tc)))
      (onAdv (paN S B lam) (both Y.hon (tgH tc)) (both Y.adv tgA))) ((n, fun _ => {}), (y, []))).E fun x => ind x.1 := by
  have e : (engineT (L := L) S B tc lam n Y).sys.step = two (wrap (paH S B) (both Y.hon (tgH tc)))
      (onAdv (paN S B lam) (both Y.hon (tgH tc)) (both Y.adv tgA)) := by
    funext s q; rcases q with q | q | q | q <;> rfl
  rw [E_out, e]
  exact (E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun s => (E_map _ _ _).trans (E_pure _ _)))
/-- **MAC openings need the tags on every dealer.** On any source Y of shares with MACs that starts and gives keys, the member i
of a request with no records (the echo) gets its value without tags although the honest member j did not make the request, and
every simulator errs by 1. -/
theorem tags_needed_echo {Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A' C'} (hY : Y.init.mass = 1)
    (hk : ∀ s i, ∃ a, Y.hon s (.inr i) = .pure (.inr a, s)) (hn : 1 ≤ n) {r : Req Pt L X O} (hG : r.G = []) {i j : Pt}
    (ok : May K B r [i]) (m : j ∈ r.W) (c : B.cor j = false) (ne : j ≠ i) {Z : Src Pt Pb X A C} {δ : Rat} {τ}
    (h : Realizes δ (untagged (L := L) S B lam n Y) τ ((box B).on Z)) : 1 ≤ δ := by
  refine Rat.le_trans (le_of_eq' (Eq.symm ?_)) (early_any h m c (only_askThen (H := [i]) (fun x => ne (List.mem_singleton.1 x)) r
    ([fun _ => (0 : K)].map (guess (R := R) i r fun _ _ => 0))) i)
  refine (out_any _ Y _).trans ((E_congr _ fun s => ?_).trans hY)
  obtain ⟨a, ha⟩ := hk s i
  exact echo_hits Y.hon Y.adv s hG ok List.mem_cons_self ha _ rfl ⟨0, fun _ => 0, fun _ _ k _ => (row_zero _ k).symm⟩
    (fun _ _ _ => .inl rfl) _ hn ⟨_, List.mem_cons_self, fun _ _ _ _ _ => by rw [smul_zero, smul_zero]⟩ isValue
/-- **The same on the ordinary dealer** of keys, shares and MACs, where the adversary sees only what corrupt parties hold. -/
theorem tags_needed_dealer {Ω : Dist (Keys Pt K)} (hΩ : Ω.mass = 1) (D : Dist (Deal Pt R X)) {Y : Src Pt Pb X A C}
    (hY : Y.init.mass = 1) (Z : Dl.Born Y.init Y.hon Y.adv) (hn : 1 ≤ n) {r : Req Pt L X O} (hG : r.G = []) {i j : Pt}
    (ok : May K B r [i]) (m : j ∈ r.W) (c : B.cor j = false) (ne : j ≠ i) {δ : Rat} {τ}
    (h : Realizes δ (untagged (L := L) S B lam n (dealer S B.cor Ω D Z)) τ ((box B).on Y)) : 1 ≤ δ :=
  tags_needed_echo (mass_bind_supp hΩ fun _ _ => (Unif.map_mass _ _).trans hY) (fun _ _ => ⟨_, rfl⟩) hn hG ok m c ne h

/-- **The error of MAC openings is attained on the ordinary dealer.** The bound k * (1/|u|)^lam for a request with no records, on the dealer
of keys, shares and MACs over any source that starts. -/
theorem attained_dealer {F : Type} [Field F] [Mod F X] [Mod F O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → F}
    {bad : Nat → List Pt} {B : BoxPar Pt X O} (hi : ∀ i, inv i * pt i = 1)
    (hd : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {r : Req Pt L X O} (hG : r.G = []) {c : Nat} (hn : r.W.Nodup)
    (hW : ∀ j ∈ r.W, com j = c) (hl : r.W.length = deg c + 1) (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Lin F r.G r.fn)
    {v : O} (hv : v ≠ 0) {i j : Pt} (mi : i ∈ r.W) (ci : B.cor i = false) (mj : j ∈ r.W) (cj : B.cor j = true)
    {all : List Pt} (hall : all.Nodup) (hm : ∀ i, i ∈ all) {u : List F} (hu : u.Nodup) (hu' : u ≠ []) {k : Nat}
    (hk : k ≤ n) (hk' : k ≤ u.length ^ lam) (D : Dist (Deal Pt Pt X)) {Y : Src Pt Pb X A C} (hY : Y.init.mass = 1)
    (Z : Dl.Born Y.init Y.hon Y.adv) {δ : Rat} {τ}
    (h : Realizes δ (engine (L := L) (shamir com deg pt inv bad) B lam n
      (dealer (shamir com deg pt inv bad) B.cor (keyLaw all u lam) D Z)) τ ((box B).on Y)) : k * ((u.length : Rat)⁻¹) ^ lam ≤ δ := by
  have ne : ∀ x, B.cor x = false → x ≠ j := fun x c e => by rw [e, cj] at c; cases c
  have he : ∀ x ∈ r.W, x ≠ j → through pt inv (r.W.erase j) v x = fun _ => 0 := fun _ m n =>
    through_zero hi ((List.mem_erase_of_ne n).2 m) v
  have cd := through_code (com := com) (deg := deg) (pt := pt) (inv := inv) (bad := bad) (com i) (H := r.W.erase j)
    (by rw [hW i mi, List.length_erase_of_mem mj, hl]; exact Nat.le_refl _) r.W v
  have ve := value_eq (all_recover hd hn hW (Nat.le_of_eq hl.symm)) (fun x m => (hW x m).trans (hW i mi).symm) cd
  refine Rat.le_trans (key_hits hall hm hu hu' hk' i j) (Rat.le_trans ?_ (false_any (R := engineT _ B B.cor lam n _) h
    (askThen (r.W.filter fun j => !B.cor j) r ((firstKeys u lam k).map (guess i r (through pt inv (r.W.erase j) v)))) i
    (echo_zero (K := F) (hG ▸ hr))))
  rw [out_any]
  refine Rat.le_trans (E_mono _ fun ω => ?_) (le_of_eq' (E_bind (keyLaw all u lam)
    (fun κ => Y.init.map fun s => ((s, κ, fun _ => none) : Y.σ × Keys Pt F × Deals Pt Pt X)) _).symm)
  refine Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm)
  refine Lss.le_E hY fun s => ?_
  by_cases x : ∃ a ∈ firstKeys u lam k, ∀ t, t < lam → ω i j t = a t
  · refine le_of_eq' (Eq.trans ?_ (echo_hits (α := ω i) _ _ _ hG (may_hon hq ha hr fun _ m => m) (mem_hon mi ci) rfl B.cor
      (he i mi (ne i ci)) ⟨v, cd⟩ (fun x m _ => by
        cases c : B.cor x with
        | true => exact .inl rfl
        | false => exact .inr ⟨mem_hon m c, he x m (ne x c)⟩) _
      (by rw [firstKeys, List.length_map, (some_words hu hk').1]; exact hk) (x.imp fun a y => ⟨y.1, fun x m k t ht => by
        by_cases z : x = j
        · rw [z, y.2 t ht]
        · rw [he x m z, smul_zero, smul_zero]⟩) _).symm)
    rw [show (shamir com deg pt inv bad).com i = com i from rfl, ve]
    simp only [isOther, decide_eq_true x, decide_eq_true hv]
  · show ind (decide _) ≤ _
    rw [decide_eq_false x]; exact E_nonneg _ fun _ => ind_nonneg _
end Frm.Mac
