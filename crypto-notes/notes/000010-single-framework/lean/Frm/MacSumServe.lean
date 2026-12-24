import Frm.MacServe
import Frm.MacSumJoin
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum Frm.Arr
open Comp (Res Simu Le Realizes inL inR call E_call E_ret E_ask E_wrap)
variable {Pt K Pb L X O A C A' C' σ : Type} [CommRing K] [Mod K X] [Mod K O] {lam : Nat}

abbrev NQ (Pt L X O A : Type) (lam : Nat) := VQ Pt L X O lam ⊕ ((Rq Pt L X O lam ⊕ A) ⊕ Unit)
abbrev NC (Pt K L X O C : Type) (lam : Nat) := VA K X lam ⊕ ((Au Pt lam O ⊕ C) ⊕ List (Pt × Req Pt L X O))
/-- Report the value, with the MAC values toward the receiver, to each party of the list. -/
def report (r : Req Pt L X O) (w : Au Pt lam O) : List Pt → Prog (NQ Pt L X O A lam) (NC Pt K L X O C lam) Unit
  | [] => .ret ()
  | i :: l => (report r w l).bind fun _ => .ask (.inl (.inl (i, r, w.1, w.2 i))) fun _ => .ret ()
/-- **An honest coordinator.** On (r, V) it gets the sum of values and MAC values, once for each request, and reports it to the
honest members of V. Calls of the source pass. -/
noncomputable def relay (cor : Pt → Bool) :
    Simu ((Req Pt L X O × List Pt) ⊕ A) (O ⊕ C) (NQ Pt L X O A lam) (NC Pt K L X O C lam) where
  τ := List (Req Pt L X O × Au Pt lam O)
  t0 := []
  step t q := match q with
    | .inl (r, V) => (match lookup t r with
        | some w => Prog.ret w
        | none => inR (inL (inL (call (low lam r))))).bind fun w => (report r w (honest cor V)).map fun _ => (.inl w.1, (r, w) :: t)
    | .inr a => (inR (inL (inR (call a)))).map fun c => (.inr c, t)

variable {B : BoxPar Pt X O} {α : Al Pt K} {β : Be Pt X lam}
def tru (α : Al Pt K) (β : Be Pt X lam) (r : Req Pt L X O) (y : O) : Au Pt lam O :=
  (y, fun j t => r.fn (fun g => β g j t) + Mod.smul (α j t) y)
structure Ok (B : BoxPar Pt X O) (α : Al Pt K) (β : Be Pt X lam) (b : BSt Pt Pb L X O) (ps : Pt → PS Pt L X O)
    (dn : List (Rq Pt L X O lam)) (t : List (Req Pt L X O × Au Pt lam O)) : Prop where
  own : ∀ i r, r ∈ (ps i).1 ↔ (i, r) ∈ names b
  got : ∀ i r, lookup (ps i).2 r = if (i, r) ∈ b.allowed then some (r.fn (b.c.val B.x0)) else none
  log : ∀ j r, b.Asked j r → Lin K r.G r.fn ∧ ∀ g ∈ r.G, (b.c g).isSome
  asked : ∀ i r, (i, r) ∈ b.allowed → b.Asked i r
  kept : ∀ r w, lookup t r = some w → (∃ j, b.Asked j r) ∧ w = tru α β r (r.fn (b.c.val B.x0))
  done : ∀ r, low lam r ∈ dn → (lookup t r).isSome
variable {b : BSt Pt Pb L X O} {ps : Pt → PS Pt L X O} {dn : List (Rq Pt L X O lam)} {t : List (Req Pt L X O × Au Pt lam O)}
theorem names_iff {i} {r : Req Pt L X O} : (i, r) ∈ names b ↔ b.Asked i r :=
  ⟨fun h => by obtain ⟨⟨_, _, y⟩, a, e⟩ := List.mem_map.1 h; cases e; exact ⟨y, a⟩, fun ⟨_, h⟩ => List.mem_map.2 ⟨_, h, rfl⟩⟩
theorem lookup_cons {γ δ : Type} (l : List (γ × δ)) (a x : γ) (y : δ) : lookup ((a, y) :: l) x = if a = x then some y else lookup l x := by
  by_cases e : a = x <;> simp [lookup, e]
theorem Ok.grow (h : Ok B α β b ps dn t) {c : Cache Pb X} (e : Ext b.c c) : Ok B α β { b with c := c } ps dn t := by
  have same : ∀ j r, b.Asked j r → r.fn (c.val B.x0) = r.fn (b.c.val B.x0) := fun j r a =>
    (h.log j r a).1.reads _ _ fun g m => e.val _ ((h.log j r a).2 g m)
  refine ⟨h.own, fun i r => ?_, fun j r a => ⟨(h.log j r a).1, fun g m => e.some ((h.log j r a).2 g m)⟩, h.asked, fun r w x => ?_, h.done⟩
  · rw [h.got]; split
    · next a => rw [same i r (h.asked i r a)]
    · rfl
  · obtain ⟨⟨j, a⟩, x⟩ := h.kept r w x
    exact ⟨⟨j, a⟩, by rw [x, same j r a]⟩
theorem Ok.ask (h : Ok B α β b ps dn t) {i r y} (lin : Lin K r.G r.fn) (hg : ∀ g ∈ r.G, (b.c g).isSome) :
    Ok B α β { b with log := (i, r, y) :: b.log } (put ps i (r :: (ps i).1, (ps i).2)) dn t := by
  have up : ∀ j r', b.Asked j r' → BSt.Asked { b with log := (i, r, y) :: b.log } j r' := fun _ _ ⟨v, m⟩ => ⟨v, List.mem_cons_of_mem _ m⟩
  refine ⟨fun j r' => ?_, fun j r' => ?_, fun j r' ⟨v, m⟩ => ?_, fun j r' a => up _ _ (h.asked j r' a),
    fun r' w x => ⟨(h.kept r' w x).1.imp fun j => up j r', (h.kept r' w x).2⟩, h.done⟩
  · have := h.own j r'
    simp only [names, List.map_cons, List.mem_cons, Prod.mk.injEq] at this ⊢
    by_cases e : j = i
    · subst e; simp only [put_self, List.mem_cons, this, true_and]
    · simp only [put_ne _ _ e, this, e, false_and, false_or]
  · rw [put_keep (·.2) ps i ?_]
    · exact h.got j r'
    · rfl
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact ⟨lin, hg⟩
    · exact h.log j r' ⟨v, m⟩
theorem Ok.take (h : Ok B α β b ps dn t) {i r} (a : b.Asked i r) :
    Ok B α β { b with allowed := (i, r) :: b.allowed } (put ps i ((ps i).1, (r, r.fn (b.c.val B.x0)) :: (ps i).2)) dn t := by
  refine ⟨fun j r' => ?_, fun j r' => ?_, h.log, fun j r' m => ?_, h.kept, h.done⟩
  · rw [put_keep (·.1) ps i ?_]
    · exact h.own j r'
    · rfl
  · by_cases e : j = i
    · subst e; rw [put_self, lookup_cons, h.got]
      by_cases e' : r = r'
      · subst e'; simp
      · simp [e', Ne.symm e']
    · rw [put_ne _ _ e, h.got]; simp only [List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact a
    · exact h.asked j r' m
theorem Ok.keep (h : Ok B α β b ps dn t) {j r} (a : b.Asked j r) {dn'} (hd : ∀ x ∈ dn', x = low lam r ∨ x ∈ dn) :
    Ok B α β b ps dn' ((r, tru α β r (r.fn (b.c.val B.x0))) :: t) := by
  refine ⟨h.own, h.got, h.log, h.asked, fun r' w x => ?_, fun r' m => ?_⟩
  · rw [lookup_cons] at x; split at x
    · next e => subst e; cases x; exact ⟨⟨j, a⟩, rfl⟩
    · exact h.kept r' w x
  · rw [lookup_cons]; split
    · rfl
    · next e => exact h.done r' ((hd _ m).resolve_left fun z => e (congrArg (·.r.lab) z).symm)
theorem Ok.sum (h : Ok B α β b ps dn t) {j r} (a : b.Asked j r) :
    (low lam r).r.fn ((lift α β b.c).val (lowB K lam B).x0) = tru α β r (r.fn (b.c.val B.x0)) := by
  obtain ⟨lin, hg⟩ := h.log j r a
  have e : ∀ g ∈ r.G, (lift α β b.c).val (lowB K lam B).x0 g = auth α β g (b.c.val B.x0 g) := fun g m => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (hg g m)
    simp only [Cache.val, lift, e, Option.map_some, Option.getD_some]
  exact Prod.ext (lin.reads _ _ fun g m => by rw [e g m]; rfl)
    (funext fun i => funext fun k => (lin.reads _ _ fun g m => by rw [e g m]; rfl).trans (lin.lin _ _ _))
theorem bind_ret' {Q Z γ : Type} (P : Prog Q Z γ) : P.bind .ret = P := by
  induction P with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind, ih]
  | coin d k ih => simp only [Prog.bind, ih]
theorem always_all {Y : Type} (i : Pt) : ∀ (l : List Nat) (c : Cache Pb Y),
    Always (fun r => Ext c r.2 ∧ (r.1 = true → ∀ g ∈ l, (r.2 g).isSome)) (readAll i l c)
  | [], _ => ⟨Ext.refl _, fun _ => nofun⟩
  | g :: l, c => by
    have : Always (fun r => Ext c r.2 ∧ (r.1.isSome → (r.2 g).isSome)) (read1 c i g) := fun a => by
      cases a with
      | none => exact ⟨Ext.refl _, nofun⟩
      | some x => exact ⟨Lss.keep_ext _ _ _, fun _ => keep_some _ _ _⟩
    refine this.bind fun x hx => ?_
    split
    · next o =>
      have := (always_all i l x.2).bind (p' := fun r => Ext c r.2 ∧ (r.1 = true → ∀ g' ∈ g :: l, (r.2 g').isSome)) (k := .ret) fun y hy =>
        ⟨hx.1.trans hy.1, fun z g' m => (List.mem_cons.1 m).elim (fun e => e ▸ hy.1.some (hx.2 o)) (hy.2 z g')⟩
      rwa [bind_ret'] at this
    · exact ⟨hx.1, nofun⟩

abbrev FT (Pt Pb L X O : Type) (lam : Nat) := GS Pt Pb L X O lam × List (Rq Pt L X O lam)
variable (γ : Rq Pt L X O lam → Nat) (n : Nat)
noncomputable def fH (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) (s : FT Pt Pb L X O lam)
    (q : GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) :
    SP Pt Pb (Au Pt lam X) (BB Pb (Au Pt lam O) × FT Pt Pb L X O lam) := (gH K B s.1 q).map fun r => (r.1, (r.2, s.2))
noncomputable def fN (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) (γ : Rq Pt L X O lam → Nat) :
    FT Pt Pb L X O lam → Rq Pt L X O lam → SP Pt Pb (Au Pt lam X) (Au Pt lam O × FT Pt Pb L X O lam) :=
  (fairSum (lowB K lam B) (lowQ B) γ).net
abbrev US (Pt Pb L X O σ : Type) (lam : Nat) := (Nat × (Pt → PS Pt L X O)) × ((FT Pt Pb L X O lam × σ) × List (Pt × Req Pt L X O))
def Link (B : BoxPar Pt X O) (α : Al Pt K) (β : Be Pt X lam) (n : Nat) (s : (BSt Pt Pb L X O × Nat) × σ)
    (s' : List (Req Pt L X O × Au Pt lam O) × US Pt Pb L X O σ lam) : Prop :=
  s'.2.1.1 + s.1.2 = n ∧ ∃ dn, s'.2.2 = ((((⟨lift α β s.1.1.c, [], []⟩, sums lam s.1.1), dn), s.2), names s.1.1) ∧
    Ok B α β s.1.1 s'.2.1.2 dn s'.1
variable (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem serve_hon (hL : Linear K B) (s s') (q : BH Pt L X O) (h : Link B α β n s s') (f : _ → Rat) (f' : _ → Rat)
    (hf : ∀ a t t', Link B α β n t t' → f (a, t) ≤ f' (a, t')) :
    (((bxH B s.1.1 q).run st s.2).E fun r => f (r.1.1, ((r.1.2, s.1.2), r.2))) ≤
      (wrap (pH B n α β) (both (wrap (fH K B) (mH α β st)) (tgH B.cor)) s'.2 q).E fun r => f' (r.1, s'.1, r.2) := by
  obtain ⟨t, ⟨m, ps⟩, y⟩ := s'
  obtain ⟨⟨b, u⟩, z⟩ := s
  obtain ⟨e, dn, e', h⟩ := h
  dsimp only at e e' h ⊢
  subst e'
  rcases q with ⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩
  · simp only [wrap, pH, parties, bxH_info, E_map, E_run_map, E_bothL, E_call, fH, gH_info, E_read]
    exact (always_read1 b.c i g).mono_run _ _ fun r x => hf _ _ _ ⟨e, dn, rfl, h.grow x⟩
  · simp only [wrap, pH, parties, bxH_opn, E_map]
    split
    · next ok =>
      have lin := hL _ _ ok.2.2.2
      have ok' : B.cor i = false ∧ i ∈ (low lam r).r.W ∧ lowQ B (low lam r) ∧ (low lam r).Ok (lowB K lam B) :=
        ⟨ok.1, ok.2.1, ⟨r, rfl, ok.2.2.1⟩, low_lin lin, nofun⟩
      simp only [E_run_map, E_run_bind, E_bothL, E_call, wrap, E_map, fH, gH_sum, if_pos ok', show (low lam r).r.G = r.G from rfl,
        E_readAll]
      refine (always_all i r.G b.c).mono_run _ _ fun ⟨⟨o, c⟩, z'⟩ x => ?_
      cases o with
      | false => simp only [E_ret, Bool.false_eq_true, if_false]; exact hf _ _ _ ⟨e, dn, rfl, h.grow x.1⟩
      | true =>
        simp only [if_true, E_run_map, E_bothR, E_call, tgH_send, E_pure]
        exact hf _ _ _ ⟨e, dn, rfl, (h.grow x.1).ask lin (x.2 rfl)⟩
    · simp only [E_ret]; exact hf _ _ _ ⟨e, dn, rfl, h⟩
  · simp only [wrap, pH, parties, bxH_get, E_map, E_ret, h.got]; exact hf _ _ _ ⟨e, dn, rfl, h⟩
theorem E_report {ρ : Type} {hon : Step ρ _ (BB Pb (Au Pt lam O))} {adv : Step ρ (Rq Pt L X O lam ⊕ A) (Au Pt lam O ⊕ C)} {y : ρ} {r}
    (all : ∀ j ∈ r.W, B.cor j = false → b.Asked j r) (h : Ok B α β b ps dn t) :
    ∀ (l : List Pt) (m : Nat), (∀ i ∈ l, b.Asked i r) → ∃ ps', Ok B α β { b with allowed := l.map (·, r) ++ b.allowed } ps' dn t ∧
      ∀ G, ((report r (tru α β r (r.fn (b.c.val B.x0))) l).run (onAdv (pN Pb B n α β) (both hon (tgH B.cor)) (both adv tgA))
        ((m + l.length, ps), (y, names b))).E G = G ((), ((m, ps'), (y, names b)))
  | [], m, _ => ⟨ps, h, fun G => E_ret _ _ _ _⟩
  | i :: l, m, hl => by
    obtain ⟨ps', h', e'⟩ := E_report all h l (m + 1) fun j x => hl j (List.mem_cons_of_mem _ x)
    have a := hl i (List.mem_cons_self ..)
    refine ⟨_, h'.take a, fun G => ?_⟩
    have r1 : r ∈ (ps' i).1 ∧ Tst α β (i, r, (tru α β r (r.fn (b.c.val B.x0))).1, (tru α β r (r.fn (b.c.val B.x0))).2 i) :=
      ⟨(h'.own i r).2 (names_iff.2 a), fun _ => rfl⟩
    have r2 : ∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r) ∈ names b := fun j x => by
      cases o : B.cor j with
      | true => exact .inl rfl
      | false => exact .inr (names_iff.2 (all j (List.mem_filter.1 x).1 o))
    rw [report, E_run_bind, List.length_cons, show m + (l.length + 1) = m + 1 + l.length by omega, e']
    simp only [E_ask, onAdv, wrap, pN, parties, Nat.succ_ne_zero, if_false, E_map, eq_true r1, if_true, E_run_map, E_bothR,
      E_checkEach, eq_true r2, decide_true, E_ret, Nat.add_sub_cancel]
    rfl
theorem serve_net (s s') (q : Req Pt L X O × List Pt) (h : Link B α β n s s') (f : _ → Rat) (f' : _ → Rat)
    (hf : ∀ a t t', Link B α β n t t' → f (a, t) ≤ f' (.inl a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    ((((fair (Pb := Pb) B Late.whole (some n)).net s.1 q).run st s.2).E fun r => f (r.1.1, (r.1.2, r.2))) ≤
      (((relay B.cor).step s'.1 (.inl q)).run (onAdv (pN Pb B n α β) (both (wrap (fH K B) (mH α β st)) (tgH B.cor))
        (both (onAdv (fN K B γ) (mH α β st) ad) tgA)) s'.2).E fun r => f' (r.1.1, r.1.2, r.2) := by
  obtain ⟨t, ⟨m, ps⟩, y⟩ := s'
  obtain ⟨⟨b, u⟩, z⟩ := s
  obtain ⟨r, V⟩ := q
  obtain ⟨e, dn, e', h⟩ := h
  dsimp only at e e' h
  subst e'
  simp only [fair]
  split
  case isFalse => rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  rename_i ok
  obtain ⟨-, rfl, ne, all, cap⟩ := ok
  have all' : ∀ i ∈ r.W, B.cor i = false → b.Asked i r := fun i a o => all i (by simp [honest, a, o])
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ne
  have := cap n rfl
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + (honest B.cor r.W).length := ⟨m - (honest B.cor r.W).length, by omega⟩
  simp only [relay, E_ret, E_run_bind]
  cases k : lookup t r with
  | some w =>
    obtain rfl := (h.kept r w k).2
    obtain ⟨ps', h', e'⟩ := E_report n (hon := wrap (fH K B) (mH α β st)) (adv := onAdv (fN K B γ) (mH α β st) ad)
      (y := (((⟨lift α β b.c, [], []⟩, sums lam b), dn), z)) all'
      (h.keep (all j hj) fun _ => .inr) _ m' all
    simp only [E_ret, E_run_map, e']
    exact hf _ ((_, u + (honest B.cor r.W).length), z) (_, (m', ps'), _) ⟨by dsimp only; omega, dn, rfl, h'⟩
  | none =>
    have up : ∀ i, b.Asked i r → (i, low lam r) ∈ sums lam b := fun i ⟨_, x⟩ => List.mem_map.2 ⟨_, x, rfl⟩
    have c : low lam r ∉ dn ∧ AllAsked B.cor (sums lam b) (low lam r) ∧
        ((low lam r).gate = true → Holds (low lam r).chk ((lift α β b.c).val (lowB K lam B).x0)) ∧ Sole γ (sums lam b) (low lam r) :=
      ⟨fun x => (by have := h.done r x; rw [k] at this; cases this), ⟨⟨j, up j (all j hj)⟩, fun i a o => up i (all' i a o)⟩,
        fun x => (nomatch x), fun x => (nomatch x)⟩
    obtain ⟨ps', h', e'⟩ := E_report n (hon := wrap (fH K B) (mH α β st)) (adv := onAdv (fN K B γ) (mH α β st) ad)
      (y := (((⟨lift α β b.c, [], []⟩, sums lam b), low lam r :: dn), z)) all'
      (h.keep (dn' := low lam r :: dn) (all j hj) fun _ => List.mem_cons.1) _ m' all
    have sm : ∀ G, ((inL (call (low lam r))).run (onAdv (fN K B γ) (mH α β st) ad)
        (((⟨lift α β b.c, [], []⟩, sums lam b), dn), z)).E G = G (tru α β r (r.fn (b.c.val B.x0)),
        (((⟨lift α β b.c, [], []⟩, sums lam b), low lam r :: dn), z)) := fun G => by
      simp only [inL, call, E_ask, onAdv, wrap, fN, fairSum, E_map, show (lowB K lam B).cor = B.cor from rfl, if_pos c, E_ret,
        h.sum (all j hj)]
    simp only [E_onAdvR, E_bothL, sm, E_run_map, e']
    exact hf _ ((_, u + (honest B.cor r.W).length), z) (_, (m', ps'), _) ⟨by dsimp only; omega, _, rfl, h'⟩
theorem serve_pass (s s') (a : A) (h : Link (L := L) B α β n s s') (f : _ → Rat) (f' : _ → Rat)
    (hf : ∀ a t t', Link B α β n t t' → f (a, t) ≤ f' (.inr a, t')) :
    ((ad s.2 a).E fun r => f (r.1, (s.1, r.2))) ≤
      (((relay B.cor).step s'.1 (.inr a)).run (onAdv (pN Pb B n α β) (both (wrap (fH K B) (mH α β st)) (tgH B.cor))
        (both (onAdv (fN K B γ) (mH α β st) ad) tgA)) s'.2).E fun r => f' (r.1.1, r.1.2, r.2) := by
  obtain ⟨t, ⟨m, ps⟩, y⟩ := s'
  obtain ⟨⟨b, u⟩, z⟩ := s
  obtain ⟨e, dn, e', h⟩ := h
  dsimp only at e e' h
  subst e'
  simp only [relay, E_run_map, E_onAdvR, E_bothL, E_call]
  exact E_mono _ fun r => hf _ _ _ ⟨e, dn, rfl, h⟩

theorem serves_fair (hL : Linear K B) (Z : Src Pt Pb X A C) : Realizes 0 ((fair (L := L) B Late.whole (some n)).on Z) (relay B.cor)
    ((parties B n α β).on (((fairSum (lowB K lam B) (lowQ B) γ).on (macSrc α β Z)).par (tags B.cor (Req Pt L X O)))) := by
  have ea : ((parties B n α β).on (((fairSum (lowB K lam B) (lowQ B) γ).on (macSrc α β Z)).par (tags B.cor (Req Pt L X O)))).adv =
      onAdv (pN Pb B n α β) (both (wrap (fH K B) (mH α β Z.hon)) (tgH B.cor)) (both (onAdv (fN K B γ) (mH α β Z.hon) Z.adv) tgA) := by
    rw [on_adv, par_adv, on_adv]; rfl
  refine Le.of_sim (R' := (relay B.cor).on ((parties B n α β).on
      (((fairSum (lowB K lam B) (lowQ B) γ).on (macSrc α β Z)).par (tags B.cor (Req Pt L X O))))) (Link (σ := Z.σ) B α β n)
    (fun f f' hf _ => ?_) (fun s s' q h f f' hf h0 => ?_) fun s s' q h f f' hf h0 => ?_
  · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (E_mono _ (g := fun z =>
      f' ([], (n, fun _ => ([], [])), (((⟨fun _ => none, [], []⟩, []), []), z), [])) fun z => hf _ _ ⟨rfl, [], rfl,
        fun _ _ => by simp [names, fair], fun _ _ => by simp [lookup, fair], fun _ _ ⟨_, x⟩ => (nomatch x), fun _ _ x => (nomatch x),
        fun _ _ x => by simp [lookup] at x, fun _ x => (nomatch x)⟩) (le_of_eq' (Eq.symm ?_)))
    exact (E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ (fun s => (Dist.pure ([] : List (Pt × Req Pt L X O))).map fun t => (s, t)) _).trans ((E_map _ Z.init _).trans
      (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _)))))
  · refine Rat.le_trans (le_of_eq' ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _))) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
    exact serve_hon n Z.hon hL s s' q h f f' hf
  · refine Rat.le_trans ?_ (le_of_eq' (E_wrap _ _ _ _ _ _).symm)
    rw [ea]
    cases q with
    | inl q =>
      refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))) ?_
      exact serve_net γ n Z.hon Z.adv s s' q h (fun r => f (.inl r.1, r.2)) f' (fun a t t' k => hf _ t t' k) h0
    | inr a =>
      refine Rat.le_trans (le_of_eq' (E_map _ _ _)) ?_
      exact serve_pass γ n Z.hon Z.adv s s' a h (fun r => f (.inr r.1, r.2)) f' fun a t t' k => hf _ t t' k

theorem serves_mix {W H D : Type} {d : Dist W} (hd : d.mass = 1) {F : Res H D A' C'} {τ : Simu A' C' A C} {I : W → Res H D A C}
    (h : ∀ ω, Realizes 0 F τ (I ω)) : Realizes 0 F τ (mix d I) := fun κ T g hg => by
  rw [Comp.out_absorb, out_mix, Rat.add_zero]
  refine Lss.le_E hd fun ω => ?_
  have := h ω κ T g hg
  rwa [Comp.out_absorb, Rat.add_zero] at this
variable (hL : Linear K B) (Z : Src Pt Pb X A C) {R : Al Pt K → Be Pt X lam → Res _ _ A' C'} {ρ}
  (h : ∀ α β, Realizes 0 ((fairSum (lowB K lam B) (lowQ B) γ).on (macSrc α β Z)) ρ (R α β))
include hL h
theorem serves_keys (α β) : Realizes 0 ((fair (L := L) B Late.whole (some n)).on Z) ((relay B.cor).comp ((ρ.left _ _).right _ _))
    ((parties B n α β).on ((R α β).par (tags B.cor (Req Pt L X O)))) :=
  ((serves_fair γ n hL Z).trans (((h α β).parL _).under _)).mono (le_of_eq' (Rat.add_zero 0))
end Frm.Mac.Vs
