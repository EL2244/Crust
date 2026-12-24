import Frm.MacSumDef
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (E_call)
variable {Pt K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O] {lam : Nat}

def lift (α : Al Pt K) (β : Be Pt X lam) (c : Cache Pb X) : Cache Pb (Au Pt lam X) :=
  fun g => (c g).map fun y => (y.1, auth α β g y.2)
def sums (lam : Nat) (b : BSt Pt Pb L X O) : List (Pt × Rq Pt L X O lam) := b.log.map fun x => (x.1, low lam x.2.1)
def names (b : BSt Pt Pb L X O) : List (Pt × Req Pt L X O) := b.log.map fun x => (x.1, x.2.1)
abbrev FS (Pt Pb L X O σ : Type) := Nat × (Pt → List (Req Pt L X O × O)) × (BSt Pt Pb L X O × σ)
def Others (cor : Pt → Bool) (b : BSt Pt Pb L X O) (i : Pt) (r : Req Pt L X O) : Prop :=
  ∀ j ∈ r.W.filter (· ≠ i), cor j = true ∨ (j, r) ∈ names b
noncomputable def flat (B : BoxPar Pt X O) (α : Al Pt K) (st : SS σ Pt Pb X) (ad : Step σ A C) (β : Be Pt X lam) :
    Step (FS Pt Pb L X O σ) (BH Pt L X O ⊕ AQ Pt L X O A lam) (BB Pb O ⊕ AC Pt K L X O C lam)
  | p, .inl (.get i r) => .pure (.inl (.val (lookup (p.2.1 i) r)), p)
  | p, .inl (.info i g) => (wrap (bxH B) st p.2.2 (.info i g)).map fun r => (.inl r.1, (p.1, p.2.1, r.2))
  | p, .inl (.opn i r) => (wrap (bxH B) st p.2.2 (.opn i r)).map fun r => (.inl r.1, (p.1, p.2.1, r.2))
  | p, .inr (.inl (.inl q)) => if p.1 = 0 then .zero else
      if ((q.1, q.2.1) ∈ names p.2.2.1 ∧ Tst α β q) ∧ Others B.cor p.2.2.1 q.1 q.2.1 then
        .pure (.inr (.inl (.inl true)), (p.1 - 1, put p.2.1 q.1 ((q.2.1, q.2.2.1) :: p.2.1 q.1), p.2.2))
      else .pure (.inr (.inl (.inl false)), (p.1 - 1, p.2))
  | p, .inr (.inl (.inr j)) => .pure (.inr (.inl (.inr (if B.cor j then some (α j, fun g => β g j) else none))), p)
  | p, .inr (.inr (.inl (.inl (.inl .log)))) => .pure (.inr (.inr (.inl (.inl (.inl (.log []))))), p)
  | p, .inr (.inr (.inl (.inl (.inl (.allow ..))))) => .pure (.inr (.inr (.inl (.inl (.inl (.bit false))))), p)
  | p, .inr (.inr (.inl (.inl (.inr .log)))) => .pure (.inr (.inr (.inl (.inl (.inr (.log (sums lam p.2.2.1)))))), p)
  | p, .inr (.inr (.inl (.inl (.inr (.look x))))) => .pure (.inr (.inr (.inl (.inl (.inr (.val
      (if AllAsked B.cor (sums lam p.2.2.1) x then some (x.r.fn ((lift α β p.2.2.1.c).val (lowB K lam B).x0)) else none)))))), p)
  | p, .inr (.inr (.inl (.inr a))) => (ad p.2.2.2 a).map fun r => (.inr (.inr (.inl (.inr r.1))), (p.1, p.2.1, p.2.2.1, r.2))
  | p, .inr (.inr (.inr _)) => .pure (.inr (.inr (.inr (names p.2.2.1))), p)

variable {α : Al Pt K} {β : Be Pt X lam}
theorem lift_keep (c : Cache Pb X) (g : Nat) (x : Pb × X) : (lift α β c).keep g (x.1, auth α β g x.2) = lift α β (c.keep g x) := by
  unfold Cache.keep
  by_cases h : (c g).isSome
  · rw [if_pos h, if_pos (by simpa [lift] using h)]
  · rw [if_neg h, if_neg (by simpa [lift] using h)]
    funext y; by_cases e : y = g
    · subst e; simp [lift, put_self]
    · simp [lift, put_ne _ _ e]
def mH (α : Al Pt K) (β : Be Pt X lam) (st : SS σ Pt Pb X) : SS σ Pt Pb (Au Pt lam X) :=
  fun s q => (st s q).map fun r => (r.1.map fun x => (x.1, auth α β q.2 x.2), r.2)
theorem E_read (st : SS σ Pt Pb X) (c : Cache Pb X) (i g s G) : ((read1 (lift α β c) i g).run (mH α β st) s).E G =
    ((read1 c i g).run st s).E fun r => G ((r.1.1, lift α β r.1.2), r.2) := by
  simp only [read1, Prog.run, mH, E_bind, E_map]
  refine E_congr _ fun r => ?_
  rcases r with ⟨_ | x, t⟩
  · simp only [Option.map_none, Prog.run, E_pure]
  · simp only [Option.map_some, Prog.run, E_pure, lift_keep]; congr 3; simp only [lift, Option.map_map]; rfl
theorem E_readAll (st : SS σ Pt Pb X) (i : Pt) (l : List Nat) : ∀ (c : Cache Pb X) s G,
    ((readAll i l (lift α β c)).run (mH α β st) s).E G = ((readAll i l c).run st s).E fun r => G ((r.1.1, lift α β r.1.2), r.2) := by
  induction l with
  | nil => intro c s G; simp only [readAll, Prog.run, E_pure]
  | cons g l ih =>
    intro c s G
    simp only [readAll, E_run_bind, E_read]
    exact E_congr _ fun r => by split <;> simp only [ih, Prog.run, E_pure]
theorem low_lin {r : Req Pt L X O} (h : Lin K r.G r.fn) : Lin K r.G (low lam r).r.fn :=
  ⟨fun a b k => Prod.ext (h.lin _ _ _) (funext fun _ => funext fun _ => h.lin _ _ _),
   fun a b e => Prod.ext (h.reads _ _ fun g x => by rw [e g x]) (funext fun _ => funext fun _ => h.reads _ _ fun g x => by rw [e g x])⟩

abbrev GS (Pt Pb L X O : Type) (lam : Nat) :=
  BSt Pt Pb (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) × List (Pt × Rq Pt L X O lam)
abbrev RS (Pt Pb L X O σ : Type) (lam : Nat) := (Nat × (Pt → PS Pt L X O)) × ((GS Pt Pb L X O lam × σ) × List (Pt × Req Pt L X O))
def Rel (α : Al Pt K) (β : Be Pt X lam) (s : RS Pt Pb L X O σ lam) (p : FS Pt Pb L X O σ) : Prop :=
  s.1.1 = p.1 ∧ (∀ i, (s.1.2 i).2 = p.2.1 i) ∧ (∀ i r, r ∈ (s.1.2 i).1 ↔ (i, r) ∈ names p.2.2.1) ∧
    s.2 = (((⟨lift α β p.2.2.1.c, [], []⟩, sums lam p.2.2.1), p.2.2.2), names p.2.2.1)
variable (B : BoxPar Pt X O) (n : Nat)
noncomputable def gH (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) : GS Pt Pb L X O lam → GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) →
    SP Pt Pb (Au Pt lam X) (BB Pb (Au Pt lam O) × GS Pt Pb L X O lam) := (gbox (lowB K lam B) (lowQ B)).hon
noncomputable def gN (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) : GS Pt Pb L X O lam →
    BN Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) ⊕ GN Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) →
    SP Pt Pb (Au Pt lam X) ((BD Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) ⊕ GD Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) ×
      GS Pt Pb L X O lam) := (gbox (lowB K lam B) (lowQ B)).net
noncomputable def pH (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam) : Nat × (Pt → PS Pt L X O) → BH Pt L X O →
    Prog (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) (BB Pb O × (Nat × (Pt → PS Pt L X O))) := (parties B n α β).hon
noncomputable def pN (Pb : Type) (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam) : Nat × (Pt → PS Pt L X O) → VQ Pt L X O lam →
    Prog (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) (VA K X lam × (Nat × (Pt → PS Pt L X O))) := (parties B n α β).net
theorem gH_info (s : GS Pt Pb L X O lam) (i g) : gH K B s (.inl (.info i g)) =
    ((read1 s.1.c i g).map fun x => (BB.pub x.1, { s.1 with c := x.2 })).map fun r => (r.1, (r.2, s.2)) := rfl
theorem gH_sum (s : GS Pt Pb L X O lam) (i x) : gH K B s (.inr (i, x)) =
    if B.cor i = false ∧ i ∈ x.r.W ∧ lowQ B x ∧ x.Ok (lowB K lam B) then (readAll i x.r.G s.1.c).map fun y =>
      (.bit y.1, ({ s.1 with c := y.2 }, if y.1 then (i, x) :: s.2 else s.2)) else .ret (.bit false, s) := rfl
noncomputable def real (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam) (st : SS σ Pt Pb X) (ad : Step σ A C) :
    Step (RS Pt Pb L X O σ lam) (BH Pt L X O ⊕ AQ Pt L X O A lam) (BB Pb O ⊕ AC Pt K L X O C lam) :=
  two (wrap (pH B n α β) (both (wrap (gH K B) (mH α β st)) (tgH B.cor)))
    (onAdv (pN Pb B n α β) (both (wrap (gH K B) (mH α β st)) (tgH B.cor)) (both (onAdv (gN K B) (mH α β st) ad) tgA))
theorem real_step (Z : Src Pt Pb X A C) :
    ((parties (L := L) B n α β).on (((gbox (lowB K lam B) (lowQ B)).on (macSrc α β Z)).par (tags B.cor (Req Pt L X O)))).sys.step =
      real B n α β Z.hon Z.adv := by
  rw [sys_two, on_adv, par_adv, on_adv]; rfl

theorem sums_gate {b : BSt Pt Pb L X O} {j} {x : Rq Pt L X O lam} (h : (j, x) ∈ sums lam b) :
    ∃ y, (j, x.r.lab, y) ∈ b.log ∧ x = low lam x.r.lab := by
  obtain ⟨⟨_, r, y⟩, a, e⟩ := List.mem_map.1 h
  cases e; exact ⟨y, a, rfl⟩
theorem to_flat (hL : Linear K B) (st : SS σ Pt Pb X) (ad : Step σ A C) (s : RS Pt Pb L X O σ lam) (p : FS Pt Pb L X O σ) (q)
    (h : Rel α β s p) (f : _ × RS Pt Pb L X O σ lam → Rat) (f' : _ × FS Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Rel α β t t' → f (a, t) ≤ f' (a, t')) : (real B n α β st ad s q).E f ≤ (flat B α st ad β p q).E f' := by
  obtain ⟨⟨m, ps⟩, y⟩ := s
  obtain ⟨m', got, b, z⟩ := p
  obtain ⟨e1, e2, e3, e4⟩ := h
  simp only at e1 e2 e3 e4
  subst e1 e4
  have same : Rel α β ((m, ps), (((⟨lift α β b.c, [], []⟩, sums lam b), z), names b)) (m, got, b, z) := ⟨rfl, e2, e3, rfl⟩
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a) | _
  · simp only [real, two, flat, wrap, pH, parties, bxH_info, E_map, E_run_map, E_bothL, E_call, gH_info, E_read]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, e2, e3, rfl⟩
  · simp only [real, two, flat, wrap, pH, parties, bxH_opn, E_map]
    split
    · rename_i ok
      have : B.cor i = false ∧ i ∈ (low lam r).r.W ∧ lowQ B (low lam r) ∧ (low lam r).Ok (lowB K lam B) :=
        ⟨ok.1, ok.2.1, ⟨r, rfl, ok.2.2.1⟩, low_lin (hL _ _ ok.2.2.2), fun _ x => nomatch x⟩
      simp only [E_run_bind, E_bothL, E_call, wrap, E_map, gH_sum, if_pos this, E_run_map, E_readAll]
      refine E_mono _ fun x => ?_
      rcases x with ⟨⟨_ | _, c⟩, t⟩
      · simp only [Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, e2, e3, rfl⟩
      · simp only [E_run_map, E_bothR, E_call, tgH_send, E_pure]
        refine hf _ _ _ ⟨rfl, fun j => ?_, fun j r' => ?_, rfl⟩
        · exact (put_keep Prod.snd ps i (t := (r :: (ps i).1, (ps i).2)) rfl j).trans (e2 j)
        · by_cases e : j = i
          · subst e; simp only [put_self, names, if_true, List.map_cons, List.mem_cons, Prod.mk.injEq, true_and, e3]
          · simp only [put_ne _ _ e, names, if_true, List.map_cons, List.mem_cons, Prod.mk.injEq, e, false_and, false_or, e3]
    · simp only [Prog.run, E_pure]; exact hf _ _ _ same
  · simp only [real, two, flat, wrap, pH, parties, E_map, Prog.run, E_pure, e2]; exact hf _ _ _ same
  · simp only [real, two, onAdv, flat, wrap, pN, parties, E_map, e3]
    by_cases hm : m = 0
    · simp only [hm, if_true, E_run_fail, E_zero_dist]; exact Rat.le_refl
    by_cases h1 : (q.1, q.2.1) ∈ names b ∧ Tst α β q
    · simp only [hm, if_false, eq_true h1, true_and, if_true, E_run_map, E_bothR, E_checkEach]
      by_cases h2 : Others B.cor b q.1 q.2.1
      · simp only [if_pos h2, E_pure, decide_eq_true (show ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1) ∈ names b from h2),
          if_true]
        refine hf _ _ _ ⟨rfl, fun j => ?_, fun j r' => ?_, rfl⟩
        · by_cases e : j = q.1
          · subst e; simp only [put_self, e2]
          · simp only [put_ne _ _ e, e2]
        · rw [← e3, ← put_keep Prod.fst ps q.1 (t := ((ps q.1).1, (q.2.1, q.2.2.1) :: (ps q.1).2)) rfl j]
      · simp only [if_neg h2, E_pure, decide_eq_false (show ¬ ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1) ∈ names b from h2),
          Bool.false_eq_true, if_false]
        exact hf _ _ _ ⟨rfl, e2, e3, rfl⟩
    · simp only [hm, if_false, eq_false h1, false_and, Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, e2, e3, rfl⟩
  · simp only [real, two, onAdv, flat, wrap, pN, parties, E_map, Prog.run, E_pure]; exact hf _ _ _ same
  · simp only [real, two, onAdv, both, flat, wrap, gN, gbox, box, E_map, E_run_map, Prog.run, E_pure]; exact hf _ _ _ same
  · simp only [real, two, onAdv, both, flat, wrap, gN, gbox, box, BSt.Asked, List.not_mem_nil, exists_false, false_and, if_false,
      E_map, E_run_map, Prog.run, E_pure]
    exact hf _ _ _ same
  · simp only [real, two, onAdv, both, flat, wrap, gN, gbox, E_map, Prog.run, E_pure]; exact hf _ _ _ same
  · have : (AllAsked B.cor (sums lam b) x ∧ (x.gate = true → Holds x.chk ((lift α β b.c).val (lowB K lam B).x0))) ↔
        AllAsked B.cor (sums lam b) x := ⟨fun a => a.1, fun a => ⟨a, fun g => by
          obtain ⟨_, w⟩ := a.1; obtain ⟨_, _, e⟩ := sums_gate w; rw [e] at g; cases g⟩⟩
    simp only [real, two, onAdv, both, flat, wrap, gN, gbox, E_map, Prog.run, E_pure, show (lowB K lam B).cor = B.cor from rfl, this]
    exact hf _ _ _ same
  · simp only [real, two, onAdv, both, flat, E_map]; exact E_mono _ fun r => hf _ _ _ ⟨rfl, e2, e3, rfl⟩
  · simp only [real, two, onAdv, both, flat, tgA, E_map, E_pure]; exact hf _ _ _ same

end Frm.Mac.Vs
