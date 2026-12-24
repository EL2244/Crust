import Frm.RunLiveSweep
namespace Frm.Live
open Skel Skel.Prog Comp Classical Frm.Run Frm.Ad
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C} {a : Sl} {m : In}
  {rec : Nat → Pb × X} {W V : List Pt} {I : S.σ → Prop}

abbrev pd (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (rec : Nat → Pb × X) : List Pb := (Γ.G a).map fun g => (rec g).1
def Fr (i : Pt) (s t : Run.LS Γ S) : Prop := (∀ j, j ≠ i → t.1 j = s.1 j) ∧ CExt s.2.1.1.c t.2.1.1.c ∧
  ∀ j r, (s.2.1.1.Asked j r → t.2.1.1.Asked j r) ∧ (j ≠ i → t.2.1.1.Asked j r → s.2.1.1.Asked j r)
/-- The party i waits for o, its only request in the session with a number from j on. -/
def Pend (a : Sl) (m : In) (rec : Nat → Pb × X) (j : Nat) (vs : List O) (o : Option (Rq Pt In Sl X O)) (i : Pt) (s : Run.LS Γ S) : Prop :=
  (s.1 i).ph (Γ.name a m) = phase (pd Γ a rec) m vs o ∧ (∀ g ∈ Γ.G a, s.2.1.1.c g = some (rec g)) ∧
    (∀ r, o = some r → s.2.1.1.Asked i r) ∧ ∀ r, s.2.1.1.Asked i r → r.lab.1 = a → r.lab.2.1 = m → j ≤ r.lab.2.2 → o = some r
def Idle (a : Sl) (m : In) (W : List Pt) (i : Pt) (s : Run.LS Γ S) : Prop := (s.1 i).ph (Γ.name a m) = .idle ∧
  Approved (s.1 i).appr i W m ∧ ∀ r, s.2.1.1.Asked i r → r.lab.1 = a → r.lab.2.1 ≠ m
theorem Pend.fr {j vs o} (i k : Pt) (s t : Run.LS Γ S) (n : k ≠ i) (f : Fr i s t) (h : Pend a m rec j vs o k s) : Pend a m rec j vs o k t :=
  ⟨f.1 k n ▸ h.1, fun g x => f.2.1 _ _ (h.2.1 g x), fun r e => (f.2.2 k r).1 (h.2.2.1 r e), fun r x => h.2.2.2 r ((f.2.2 k r).2 n x)⟩
theorem Idle.fr (i k : Pt) (s t : Run.LS Γ S) (n : k ≠ i) (f : Fr i s t) (h : Idle a m W k s) : Idle a m W k t :=
  ⟨f.1 k n ▸ h.1, f.1 k n ▸ h.2.1, fun r x => h.2.2 r ((f.2.2 k r).2 n x)⟩
theorem went {i j vs o ps} {z z' : RS Γ S} (c : CExt z.1.1.c z'.1.1.c) (full : ∀ g ∈ Γ.G a, z'.1.1.c g = some (rec g))
    (w : ∀ k r, z'.1.1.Asked k r ↔ z.1.1.Asked k r ∨ (k = i ∧ o = some r))
    (old : ∀ r, z.1.1.Asked i r → r.lab.1 = a → r.lab.2.1 = m → ¬ j ≤ r.lab.2.2) :
    let t : Run.LS Γ S := (put ps i { ps i with ph := put (ps i).ph (Γ.name a m) (phase (pd Γ a rec) m vs o) }, z')
    Pend a m rec j vs o i t ∧ Fr i (ps, z) t :=
  ⟨⟨by simp only [put_self], full, fun r e => (w i r).2 (.inr ⟨rfl, e⟩), fun r x e1 e2 l =>
    ((w i r).1 x).elim (fun y => absurd l (old r y e1 e2)) (·.2)⟩, fun k n => put_ne _ _ n, c, fun k r =>
    ⟨fun x => (w k r).2 (.inl x), fun n x => ((w k r).1 x).resolve_right fun y => n y.1⟩⟩

def req (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (m : In) (W : List Pt) (j : Nat) (φ : (Nat → X) → O) : Rq Pt In Sl X O :=
  ⟨(a, m, j), W, Γ.G a, φ⟩
theorem Opens.step (H : Opens Γ P B a m rec W V) {i} (hi : i ∈ V) (j vs) : Std.All (fun o => ∀ φ, o = some φ →
    (req Γ a m W j φ).G ⊆ Γ.G a ∧ B.cor i = false ∧ i ∈ (req Γ a m W j φ).W ∧ B.Q (req Γ a m W j φ).W ∧
      B.adm (req Γ a m W j φ).G (req Γ a m W j φ).fn) (Γ.next a (pd Γ a rec) m vs) :=
  Std.all_imp (fun _ x φ e => ⟨fun _ y => y, H.cor ▸ ((H.mem i).1 hi).2, ((H.mem i).1 hi).1, H.q, x φ e⟩) (H.adm vs)
theorem advance_go (i : Pt) (p vs) : advance Γ i a p W m vs = go i p m vs (req Γ a m W (vs.length + 1)) (Γ.next a p m vs) :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)

abbrev Kept (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (rec : Nat → Pb × X) (I : S.σ → Prop) (s : Run.LS Γ S) : Prop :=
  Keep (Γ.G a) rec I s.2 s.2
theorem sweep_begin (H : Opens Γ P B a m rec W V) (h : Holds S V (Γ.G a) rec I) {mk f} (j : Nat)
    (e : ∀ i, (if Γ.once then (opn i (echoR Γ a m W)).map fun _ => .wait (pd Γ a rec) m [] (echoR Γ a m W)
      else advance Γ i a (pd Γ a rec) W m []) = go i (pd Γ a rec) m [] mk f)
    (hf : ∀ i ∈ V, Std.All (fun o => ∀ φ, o = some φ →
      (mk φ).G ⊆ Γ.G a ∧ B.cor i = false ∧ i ∈ (mk φ).W ∧ B.Q (mk φ).W ∧ B.adm (mk φ).G (mk φ).fn) f) :
    Sweep (sy Γ P B uY S) uY (·.2.2) f (act · (.begin a m)) () V (Kept Γ a rec I) (Idle a m W)
      (fun o => Pend a m rec j [] (o.map mk)) Fr := by
  refine ⟨fun i hi ⟨ps, z⟩ k ⟨p1, p2, p3⟩ F K u => ?_, Idle.fr, fun _ => Pend.fr⟩
  have hi' := (H.mem i).1 hi
  rw [E_act hi'.2]
  simp only [nmOf, pstep, show (ps i).ph (Γ.name a m) = .idle from p1]
  refine (sure_infos (uY := uY) h hi _ (fun _ x => x) k).leads (R' := fun x y z' => y = phase (pd Γ a rec) m [] (x.1.map mk) ∧ z'.2 = x.2 ∧
    (∀ g ∈ Γ.G a, z'.1.1.c g = some (rec g)) ∧ Went (Γ.G a) rec I i (x.1.map mk) z z') (fun o z' ⟨y1, y2, y3, y4, y5⟩ => ?_) _ K
      fun x y z' s ⟨y1, y2, y3, y4, y5⟩ => ?_
  · simp only [y1, Option.bind_some, H.set, Option.map_some, if_pos (⟨H.ok, hi'.1, p2⟩ : _ ∧ _ ∧ _), e]
    rw [show z.2 = z'.2 from y3.symm]
    refine (leads_go h hi (hf i hi) ⟨y2.i, y2.a, CExt.refl _, rfl⟩).imp fun x y t _ ⟨w1, w2, w3, w4⟩ =>
      ⟨w1, w2, fun g n => w3.c _ _ (y5 g n), y2.trans w3, fun k r => (w4 k r).trans (by simp only [BSt.Asked, y4])⟩
  · have := went (j := j) (vs := []) (ps := ps) y4.c y3 y5 fun r x e1 e2 _ => p3 r x e1 e2
    rw [y1]
    exact u x _ _ s ⟨rfl, y2, ⟨y4.i, y4.a, CExt.refl _, rfl⟩, this⟩

theorem found {b : BSt Pt Pb (Lab Sl In) X O} {i : Pt} {lab x}
    (e : (b.log.map fun x => (x.1, x.2.1)).find? (fun x => x.1 = i ∧ x.2.lab = lab) = some x) : b.Asked i x.2 ∧ x.2.lab = lab := by
  have z := List.find?_some e
  simp only [decide_eq_true_eq] at z
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  exact ⟨⟨y.2.2, z.1 ▸ hy⟩, z.2⟩
theorem sweep_done (j vs) : Sweep (sy Γ P B uY S) uY (·.2.2) (.ret ()) (deliver a m j) none V (Kept Γ a rec I)
    (Pend a m rec j vs none) (fun _ => Pend a m rec (j + 1) vs none) Fr := by
  refine ⟨fun i hi ⟨ps, ⟨b, s⟩, τ⟩ k p F K u => ?_, Pend.fr, fun _ => Pend.fr⟩
  rw [deliver, E_run_bind, E_layer]
  simp only [vbox, E_ret, HP.prog]
  split
  · next x e => have := found e; exact nomatch p.2.2.2 _ this.1 (by rw [this.2]) (by rw [this.2]) (by rw [this.2]; exact Nat.le_refl _)
  · exact (E_ret _ _ _ _).trans (u ((), τ) _ _ ⟨1, List.mem_singleton.2 rfl, by decide⟩ ⟨rfl, rfl, k,
      ⟨p.1, p.2.1, p.2.2.1, fun r x e1 e2 l => p.2.2.2 r x e1 e2 (Nat.le_of_succ_le l)⟩, fun _ _ => rfl, CExt.refl _,
      fun _ _ => ⟨id, fun _ => id⟩⟩)
def Fit (B : BoxPar Pt X O) (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (m : In) (W : List Pt) (j : Nat) (r : Rq Pt In Sl X O) : Prop :=
  r.lab = (a, m, j) ∧ r.W = W ∧ r.G ⊆ Γ.G a ∧ B.adm r.G r.fn
theorem sweep_wait (H : Opens Γ P B a m rec W V) (h : Holds S V (Γ.G a) rec I) {j vs vs' r} (g : Fit B Γ a m W j r)
    (hv : vs' = if j = 0 then [] else vs ++ [r.fn fun g => (rec g).2]) :
    Sweep (sy Γ P B uY S) uY (·.2.2) (Γ.next a (pd Γ a rec) m vs') (deliver a m j) (some (r.fn fun g => (rec g).2)) V
      (fun s => Kept Γ a rec I s ∧ ∀ i ∈ V, s.2.1.1.Asked i r) (Pend a m rec j vs (some r))
      (fun o => Pend a m rec (j + 1) vs' (o.map (req Γ a m W (vs'.length + 1)))) Fr := by
  refine ⟨fun i hi ⟨ps, ⟨b, s⟩, τ⟩ ⟨k, al⟩ p F K u => ?_, Pend.fr, fun _ => Pend.fr⟩
  have hi' := (H.mem i).1 hi
  have all : All B.cor b.log r := ⟨fun j x y => al j ((H.mem j).2 ⟨g.2.1 ▸ x, H.cor ▸ y⟩), i, g.2.1 ▸ hi'.1, H.cor ▸ hi'.2⟩
  have val : r.fn (b.c.val B.x0) = r.fn fun g => (rec g).2 :=
    H.reads _ _ g.2.2.2 _ _ fun x y => by simp only [Cache.val, show b.c x = _ from p.2.1 x (g.2.2.1 y)]; rfl
  rw [deliver, E_run_bind, E_layer]
  simp only [vbox, E_ret]
  split
  · next x e =>
    have := found e
    obtain rfl : r = x.2 := Option.some.inj (p.2.2.2 _ this.1 (by rw [this.2]) (by rw [this.2]) (by rw [this.2]; exact Nat.le_refl _))
    rw [E_run_bind, E_layer]
    simp only [vbox, if_pos (⟨this.1, all⟩ : _ ∧ _), E_ret]
    rw [E_run_bind, E_layer]
    simp only [vbox, if_pos all, E_ret, val]
    rw [E_run_map, E_act hi'.2]
    simp only [nmOf, pstep, show (ps i).ph (Γ.name a m) = .wait (pd Γ a rec) m vs x.2 from p.1]
    rw [ask_hon]
    simp only [bHon, box, List.mem_cons, true_or, if_true, E_ret, val, this.2, ← hv, g.2.1, advance_go]
    refine leads_go h hi (H.step hi _ vs') (z := (({ b with allowed := (i, x.2) :: b.allowed }, s), τ)) ⟨k.i, k.a, k.c, rfl⟩ _ K
      fun y w z' t ⟨y1, y2, y3, y4⟩ => ?_
    have := went (j := j + 1) (vs := vs') (ps := ps) (z := ((b, s), τ)) y3.c (fun n q => y3.c _ _ (p.2.1 n q)) y4 fun r q e1 e2 l => by
      cases p.2.2.2 r q e1 e2 (Nat.le_of_succ_le l); rw [this.2] at l; exact Nat.not_succ_le_self _ l
    rw [y1]
    exact u y _ _ t ⟨rfl, y2, ⟨⟨y3.i, y3.a, CExt.refl _, rfl⟩, fun n q => (y4 n _).2 (.inl (al n q))⟩, this⟩
  · next e =>
    obtain ⟨v, q⟩ := al i hi
    exact absurd (List.find?_eq_none.1 e _ (List.mem_map_of_mem q)) (by simp [g.1])

end Frm.Live
