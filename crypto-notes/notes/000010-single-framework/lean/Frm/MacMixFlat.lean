import Frm.MacMixDef
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (E_call)
set_option linter.unusedSectionVars false
variable {Pt K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat} (sum : L → Bool)

def mkd (b : BSt Pt Pb L X O) : BSt Pt Pb L X O :=
  ⟨b.c, b.log.filter fun x => sum x.2.1.lab, b.allowed.filter fun x => sum x.2.lab⟩
def res (p : FS Pt Pb L X O σ) : FS Pt Pb L X O σ := (p.1, p.2.1, mkd sum p.2.2.1, p.2.2.2)
def opens (b : BSt Pt Pb L X O) : List (Pt × Req Pt L X O × O) := b.log.filter fun x => !sum x.2.1.lab
noncomputable def flatM (B : BoxPar Pt X O) (α : Al Pt K) (st : SS σ Pt Pb X) (ad : Step σ A C) (β : Be Pt X lam) :
    Step (FS Pt Pb L X O σ) (BH Pt L X O ⊕ AQ Pt L X O A lam) (BB Pb O ⊕ AC Pt K L X O C lam)
  | p, .inl (.get i r) => .pure (.inl (.val (if sum r.lab then lookup (p.2.1 i) r else
      if (i, r) ∈ p.2.2.1.allowed then some (r.fn (p.2.2.1.c.val B.x0)) else none)), p)
  | p, .inl (.info i g) => (wrap (bxH B) st p.2.2 (.info i g)).map fun r => (.inl r.1, (p.1, p.2.1, r.2))
  | p, .inl (.opn i r) => (wrap (bxH B) st p.2.2 (.opn i r)).map fun r => (.inl r.1, (p.1, p.2.1, r.2))
  | p, .inr (.inr (.inl (.inl (.inl .log)))) =>
      .pure (.inr (.inr (.inl (.inl (.inl (.log ((opens sum p.2.2.1).map (opnE K lam))))))), p)
  | p, .inr (.inr (.inl (.inl (.inl (.allow i x))))) =>
      if (x = opnR K lam x.lab ∧ sum x.lab.lab = false) ∧ p.2.2.1.Asked i x.lab ∧ ∀ j ∈ x.lab.W, B.cor j = false → p.2.2.1.Asked j x.lab then
        .pure (.inr (.inr (.inl (.inl (.inl (.bit true))))),
          (p.1, p.2.1, { p.2.2.1 with allowed := (i, x.lab) :: p.2.2.1.allowed }, p.2.2.2))
      else .pure (.inr (.inr (.inl (.inl (.inl (.bit false))))), p)
  | p, .inr q => (flat B α st ad β (res sum p) (.inr q)).map fun r => (r.1, (r.2.1, r.2.2.1, p.2.2.1, r.2.2.2.2))

variable {α : Al Pt K} {β : Be Pt X lam}
theorem opn_lin {r : Req Pt L X O} (h : Lin K r.G r.fn) : Lin K r.G (opnR K lam r).fn :=
  ⟨fun a b k => Prod.ext (h.lin _ _ _) (funext fun _ => funext fun _ =>
     show (0 : O) = 0 + Mod.smul k 0 by rw [smul_zero, madd_zero (K := K)]),
   fun a b e => Prod.ext (h.reads _ _ fun g x => by rw [e g x]) rfl⟩
theorem opn_val (B : BoxPar Pt X O) (r : Req Pt L X O) (c : Cache Pb X) :
    (opnR K lam r).fn ((lift α β c).val (highB K lam B).x0) = (r.fn (c.val B.x0), fun _ _ => (0 : O)) := by
  refine Prod.ext (congrArg r.fn (funext fun g => ?_)) rfl
  simp only [Cache.val, lift]; cases c g <;> rfl
def RelM (α : Al Pt K) (β : Be Pt X lam) (s : RS Pt Pb L X O σ lam) (p : FS Pt Pb L X O σ) : Prop :=
  s.1.1 = p.1 ∧ (∀ i, (s.1.2 i).2 = p.2.1 i) ∧ (∀ i r, r ∈ (s.1.2 i).1 ↔ (i, r) ∈ names (mkd sum p.2.2.1)) ∧
    s.2 = (((⟨lift α β p.2.2.1.c, (opens sum p.2.2.1).map (opnE K lam), p.2.2.1.allowed.map fun x => (x.1, opnR K lam x.2)⟩,
      sums lam (mkd sum p.2.2.1)), p.2.2.2), names (mkd sum p.2.2.1))
noncomputable def gHM (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) : GS Pt Pb L X O lam →
    GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) → SP Pt Pb (Au Pt lam X) (BB Pb (Au Pt lam O) × GS Pt Pb L X O lam) :=
  (gbox (highB K lam B) (lowQ B)).hon
noncomputable def gNM (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) : GS Pt Pb L X O lam →
    BN Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) ⊕ GN Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) →
    SP Pt Pb (Au Pt lam X) ((BD Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) ⊕ GD Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) ×
      GS Pt Pb L X O lam) := (gbox (highB K lam B) (lowQ B)).net
noncomputable def pHM (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam) : Nat × (Pt → PS Pt L X O) → BH Pt L X O →
    Prog (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) (BB Pb O × (Nat × (Pt → PS Pt L X O))) := (partiesM sum B n α β).hon
variable (B : BoxPar Pt X O) (n : Nat)
theorem gHM_box (s : GS Pt Pb L X O lam) (q) : gHM K B s (.inl q) = (bxH (highB K lam B) s.1 q).map fun r => (r.1, (r.2, s.2)) := rfl
theorem gHM_sum (s : GS Pt Pb L X O lam) (i x) : gHM K B s (.inr (i, x)) =
    if B.cor i = false ∧ i ∈ x.r.W ∧ lowQ B x ∧ x.Ok (lowB K lam B) then (readAll i x.r.G s.1.c).map fun y =>
      (.bit y.1, ({ s.1 with c := y.2 }, if y.1 then (i, x) :: s.2 else s.2)) else .ret (.bit false, s) := rfl
theorem gNM_box (s : GS Pt Pb L X O lam) (q) : gNM K B s (.inl q) = (bxN (highB K lam B) s.1 q).map fun r => (.inl r.1, (r.2, s.2)) := rfl
noncomputable def realM (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam) (st : SS σ Pt Pb X) (ad : Step σ A C) :
    Step (RS Pt Pb L X O σ lam) (BH Pt L X O ⊕ AQ Pt L X O A lam) (BB Pb O ⊕ AC Pt K L X O C lam) :=
  two (wrap (pHM sum B n α β) (both (wrap (gHM K B) (mH α β st)) (tgH B.cor)))
    (onAdv (pN Pb B n α β) (both (wrap (gHM K B) (mH α β st)) (tgH B.cor)) (both (onAdv (gNM K B) (mH α β st) ad) tgA))
theorem realM_step (Z : Src Pt Pb X A C) :
    ((partiesM sum B n α β).on (((gbox (highB K lam B) (lowQ B)).on (macSrc α β Z)).par (tags B.cor (Req Pt L X O)))).sys.step =
      realM sum B n α β Z.hon Z.adv := by
  rw [sys_two, on_adv, par_adv, on_adv]; rfl
theorem asked_opn {b : BSt Pt Pb L X O} {i} {x : Req Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)} :
    (∃ v, (i, x, v) ∈ (opens sum b).map (opnE K lam)) ↔ (x = opnR K lam x.lab ∧ sum x.lab.lab = false) ∧ b.Asked i x.lab := by
  constructor
  · rintro ⟨v, m⟩
    obtain ⟨⟨j, r, y⟩, a, e⟩ := List.mem_map.1 m
    cases e
    exact ⟨⟨rfl, show sum r.lab = false by simpa using (List.mem_filter.1 a).2⟩, y, (List.mem_filter.1 a).1⟩
  · rintro ⟨⟨e, k⟩, y, a⟩
    rw [e]; exact ⟨_, List.mem_map.2 ⟨(i, x.lab, y), List.mem_filter.2 ⟨a, show (!sum x.lab.lab) = true by rw [k]; rfl⟩, rfl⟩⟩

theorem to_flatM (hL : Linear K B) (st : SS σ Pt Pb X) (ad : Step σ A C) (s : RS Pt Pb L X O σ lam) (p : FS Pt Pb L X O σ) (q)
    (h : RelM sum α β s p) (f : _ × RS Pt Pb L X O σ lam → Rat) (f' : _ × FS Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', RelM sum α β t t' → f (a, t) ≤ f' (a, t')) : (realM sum B n α β st ad s q).E f ≤ (flatM sum B α st ad β p q).E f' := by
  obtain ⟨⟨m, ps⟩, y⟩ := s
  obtain ⟨m', got, b, z⟩ := p
  obtain ⟨e1, e2, e3, e4⟩ := h
  simp only at e1 e2 e3 e4
  subst e1 e4
  have same : RelM sum α β ((m, ps), (((⟨lift α β b.c, (opens sum b).map (opnE K lam), b.allowed.map fun x => (x.1, opnR K lam x.2)⟩,
      sums lam (mkd sum b)), z), names (mkd sum b))) (m, got, b, z) := ⟨rfl, e2, e3, rfl⟩
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, x⟩) | _ | x) | a) | _
  · simp only [realM, two, flatM, wrap, pHM, partiesM, parties, bxH_info, E_map, E_run_map, E_bothL, E_call, gHM_box, E_read]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, e2, e3, rfl⟩
  · simp only [realM, two, flatM, wrap, pHM, partiesM, parties, bxH_opn, E_map]
    cases k : sum r.lab
    · simp only [Bool.false_eq_true, if_false]
      by_cases ad : B.adm r.G r.fn
      · have lin := opn_lin (lam := lam) (hL _ _ ad)
        simp only [ad, if_true, and_true, E_run_map, E_bothL, E_call, wrap, E_map, gHM_box, bxH_opn]
        by_cases ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W
        · rw [if_pos ok, if_pos ⟨ok.1, ok.2.1, ok.2.2, lin⟩]
          simp only [E_run_map, E_readAll, show (opnR K lam r).G = r.G from rfl]
          refine E_mono _ fun x => ?_
          rcases x with ⟨⟨_ | _, c⟩, t⟩
          · exact hf _ _ _ ⟨rfl, e2, e3, rfl⟩
          · refine hf _ _ _ ⟨rfl, e2, ?_, ?_⟩
            · simpa only [mkd, names, if_true, List.filter_cons, k, Bool.false_eq_true, if_false] using e3
            · simp only [mkd, names, sums, opens, if_true, List.filter_cons, k, Bool.false_eq_true, if_false, Bool.not_false, List.map_cons,
                opn_val]; rfl
        · rw [if_neg ok, if_neg fun w => ok ⟨w.1, w.2.1, w.2.2.1⟩]
          simp only [Prog.run, E_pure]; exact hf _ _ _ same
      · simp only [ad, if_false, and_false, Prog.run, E_pure]; exact hf _ _ _ same
    simp only [if_true]
    split
    · rename_i ok
      have : B.cor i = false ∧ i ∈ (low lam r).r.W ∧ lowQ B (low lam r) ∧ (low lam r).Ok (lowB K lam B) :=
        ⟨ok.1, ok.2.1, ⟨r, rfl, ok.2.2.1⟩, low_lin (hL _ _ ok.2.2.2), fun _ x => nomatch x⟩
      simp only [E_run_bind, E_bothL, E_call, wrap, E_map, gHM_sum, if_pos this, E_run_map, E_readAll]
      refine E_mono _ fun x => ?_
      rcases x with ⟨⟨_ | _, c⟩, t⟩
      · simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, e2, e3, rfl⟩
      · simp only [E_run_map, E_bothR, E_call, tgH_send, E_pure]
        refine hf _ _ _ ⟨rfl, fun j => ?_, fun j r' => ?_, ?_⟩
        · exact (put_keep Prod.snd ps i (t := (r :: (ps i).1, (ps i).2)) rfl j).trans (e2 j)
        · by_cases e : j = i
          · subst e; simp only [put_self, names, mkd, if_true, List.filter_cons, k, List.map_cons, List.mem_cons, Prod.mk.injEq, true_and, e3]
          · simp only [put_ne _ _ e, names, mkd, if_true, List.filter_cons, k, List.map_cons, List.mem_cons, Prod.mk.injEq, e, false_and,
              false_or, e3]
        · simp only [mkd, names, sums, opens, if_true, List.filter_cons, k, Bool.false_eq_true, if_false, Bool.not_true, List.map_cons]
    · simp only [Prog.run, E_pure]; exact hf _ _ _ same
  · simp only [realM, two, flatM, wrap, pHM, partiesM, parties, E_map, E_pure]
    cases k : sum r.lab
    · have : (i, opnR K lam r) ∈ b.allowed.map (fun x => (x.1, opnR K lam x.2)) ↔ (i, r) ∈ b.allowed :=
        ⟨fun w => by
          obtain ⟨⟨_, _⟩, a, e⟩ := List.mem_map.1 w
          have e2 := congrArg (·.2.lab) e; have e1 := congrArg (·.1) e; cases e1; cases e2; exact a, fun w => List.mem_map.2 ⟨_, w, rfl⟩⟩
      simp only [Bool.false_eq_true, if_false, E_run_map, E_bothL, E_call, wrap, E_map, gHM_box, bxH_get, Prog.run, E_pure, this, opn_val]
      by_cases w : (i, r) ∈ b.allowed <;> simp only [w, if_true, if_false] <;> exact hf _ _ _ same
    · simp only [if_true, Prog.run, E_pure, e2]; exact hf _ _ _ same
  · simp only [realM, two, onAdv, flatM, flat, res, wrap, pN, parties, E_map, e3]
    by_cases hm : m = 0
    · simp only [hm, if_true, E_run_fail, E_zero_dist]; exact Rat.le_refl
    by_cases h1 : (q.1, q.2.1) ∈ names (mkd sum b) ∧ Tst α β q
    · simp only [hm, if_false, eq_true h1, true_and, if_true, E_run_map, E_bothR, E_checkEach]
      by_cases h2 : Others B.cor (mkd sum b) q.1 q.2.1
      · simp only [if_pos h2, E_pure,
          decide_eq_true (show ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1) ∈ names (mkd sum b) from h2), if_true]
        refine hf _ _ _ ⟨rfl, fun j => ?_, fun j r' => ?_, rfl⟩
        · by_cases e : j = q.1
          · subst e; simp only [put_self, e2]
          · simp only [put_ne _ _ e, e2]
        · rw [← e3, ← put_keep Prod.fst ps q.1 (t := ((ps q.1).1, (q.2.1, q.2.2.1) :: (ps q.1).2)) rfl j]
      · simp only [if_neg h2, E_pure,
          decide_eq_false (show ¬ ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1) ∈ names (mkd sum b) from h2),
          Bool.false_eq_true, if_false]
        exact hf _ _ _ ⟨rfl, e2, e3, rfl⟩
    · simp only [hm, if_false, eq_false h1, false_and, Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, e2, e3, rfl⟩
  · simp only [realM, two, onAdv, flatM, flat, res, wrap, pN, parties, E_map, Prog.run, E_pure]; exact hf _ _ _ same
  · simp only [realM, two, onAdv, both, flatM, wrap, gNM_box, bxN_log, E_map, E_run_map, Prog.run, E_pure]; exact hf _ _ _ same
  · simp only [realM, two, onAdv, both, flatM, wrap, gNM_box, bxN_allow, E_map, E_run_map]
    by_cases c : (x = opnR K lam x.lab ∧ sum x.lab.lab = false) ∧ b.Asked i x.lab ∧ ∀ j ∈ x.lab.W, B.cor j = false → b.Asked j x.lab
    · rw [if_pos c, if_pos ⟨(asked_opn sum).2 ⟨c.1, c.2.1⟩, fun j hj w => (asked_opn sum).2 ⟨c.1, c.2.2 j (by rw [c.1.1] at hj; exact hj) w⟩⟩]
      simp only [Prog.run, E_pure]
      refine hf _ _ _ ⟨rfl, e2, e3, ?_⟩
      simp only [List.map_cons, ← c.1.1]; rfl
    · rw [if_neg c, if_neg fun w => have u := (asked_opn sum).1 w.1
        c ⟨u.1, u.2, fun j hj v => ((asked_opn sum).1 (w.2 j (by rw [u.1.1]; exact hj) v)).2⟩]
      simp only [Prog.run, E_pure]; exact hf _ _ _ same
  · simp only [realM, two, onAdv, both, flatM, flat, res, wrap, gNM, gbox, E_map, Prog.run, E_pure]; exact hf _ _ _ same
  · have : (AllAsked B.cor (sums lam (mkd sum b)) x ∧ (x.gate = true → Holds x.chk ((lift α β b.c).val (highB K lam B).x0))) ↔
        AllAsked B.cor (sums lam (mkd sum b)) x := ⟨fun a => a.1, fun a => ⟨a, fun g => by
          obtain ⟨_, w⟩ := a.1; obtain ⟨_, _, e⟩ := sums_gate w; rw [e] at g; cases g⟩⟩
    simp only [realM, two, onAdv, both, flatM, flat, res, wrap, gNM, gbox, E_map, Prog.run, E_pure,
      show (highB K lam B).cor = B.cor from rfl, this]
    exact hf _ _ _ same
  · simp only [realM, two, onAdv, both, flatM, flat, res, E_map]; exact E_mono _ fun r => hf _ _ _ ⟨rfl, e2, e3, rfl⟩
  · simp only [realM, two, onAdv, both, flatM, flat, res, tgA, E_map, E_pure]; exact hf _ _ _ same

variable {B} (α) (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem Good.mkd {b : BSt Pt Pb L X O} (h : Good K B.cor N b) : Good K B.cor N (mkd sum b) := fun x m => h x (List.mem_filter.1 m).1
theorem flatM_loc {p : FS Pt Pb L X O σ} (h : Good K B.cor N p.2.2.1) {β β' : Be Pt X lam} (e : Ag B.cor p β β') (q) :
    flatM sum B α st ad β p q = flatM sum B α st ad β' p q := by
  have k := flat_loc α st ad (p := res sum p) (h.mkd sum) e
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a) | _ <;> simp only [flatM, k]
theorem flatM_all (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {p : FS Pt Pb L X O σ} (h : Good K B.cor N p.2.2.1)
    (β : Be Pt X lam) (q) {r} (hr : (flatM sum B α st ad β p q).Supp r) : Good K B.cor N r.2.2.2.1 ∧ Ext p.2.2.1.c r.2.2.2.1.c := by
  have same : Good K B.cor N p.2.2.1 ∧ Ext p.2.2.1.c p.2.2.1.c := ⟨h, Ext.refl _⟩
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a) | _ <;> simp only [flatM] at hr
  · obtain ⟨y, hy, rfl⟩ := supp_map hr; exact box_all hL hN st _ _ _ h hy
  · obtain ⟨y, hy, rfl⟩ := supp_map hr; exact box_all hL hN st _ _ _ h hy
  · obtain rfl := supp_pure hr; exact same
  · obtain ⟨y, hy, rfl⟩ := supp_map hr; exact same
  · obtain ⟨y, hy, rfl⟩ := supp_map hr; exact same
  · obtain rfl := supp_pure hr; exact same
  · split at hr <;> (obtain rfl := supp_pure hr; exact same)
  all_goals obtain ⟨y, hy, rfl⟩ := supp_map hr; exact same
theorem shiftedM (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) {γ : Type}
    (g : γ → Rat) (T : Prog _ _ γ) (n : Nat) (z : σ) :
    D.E (fun β => (T.run (flatM sum B α st ad β) (n, fun _ => [], (⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), z)).E fun r => g r.1) =
    D.E fun m => (T.run (fun p q => flatM sum B α st ad (cv B.cor N α p m) p q) (n, fun _ => [], ⟨fun _ => none, [], []⟩, z)).E
      fun r => g r.1 := by
  have := reshift D (fun p : FS Pt Pb L X O σ => Good K B.cor N p.2.2.1) (flatM sum B α st ad) (cv B.cor N α) (Ag B.cor)
    (fun p q hp => ⟨fun u u' e => flatM_loc sum α st ad hp (fun g j t x => by simp only [cv, e g j t x]) q, fun u r hr => by
      obtain ⟨a, e⟩ := flatM_all sum α st ad hL hN hp u q hr
      refine ⟨a, fun u u' x g j t y => x g j t (y.imp_left e.some),
        fun m g j t => m g j t + if (p.2.2.1.c g).isSome then 0 else off B.cor N α r.2.2.2.1.c g j t, hD _ fun g x j t => ?_,
        fun m => ?_, fun m g j t y => ?_⟩
      · simp only [off, x, or_true, if_true, ite_self]
      · funext g j t
        by_cases c : (p.2.2.1.c g).isSome
        · simp only [cv, c, if_true, madd_zero, off, e g c]
        · simp only [cv, c, if_false, Bool.false_eq_true]
          rw [show off B.cor N α p.2.2.1.c g j t = 0 by
            simp only [off, Option.not_isSome_iff_eq_none.1 c, ite_self], madd_zero]
      · rcases y with y | y
        · simp only [y, if_true, madd_zero]
        · simp only [off, y, true_or, if_true, ite_self, madd_zero]⟩)
    g T (n, fun _ => [], ⟨fun _ => none, [], []⟩, z) (fun _ => 1) (fun _ x => nomatch x) fun _ _ _ => rfl
  simp only [Rat.one_mul] at this
  rw [← this]
  exact E_congr _ fun m => by
    rw [show cv B.cor N α ((n, fun _ => [], ⟨fun _ => none, [], []⟩, z) : FS Pt Pb L X O σ) m = m from by
      funext g j t; simp only [cv, off, ite_self, madd_zero]]

end Frm.Mac.Vs
