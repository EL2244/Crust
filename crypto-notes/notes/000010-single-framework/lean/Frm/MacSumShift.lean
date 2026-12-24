import Frm.MacSumFlat
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
variable {Pt K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O] {lam : Nat}

theorem read_all (st : SS σ Pt Pb X) (c : Cache Pb X) (i g s) (f : (Option Pb × Cache Pb X) × σ → Rat)
    (h : ∀ o c' s', Ext c c' → (o.isSome → (c' g).isSome) → f ((o, c'), s') ≤ 0) : ((read1 c i g).run st s).E f ≤ 0 := by
  simp only [read1, Prog.run, E_bind]
  refine E_le_const _ Rat.le_refl fun r _ => ?_
  rcases r with ⟨_ | x, t⟩ <;> simp only [Prog.run, E_pure]
  · exact h _ _ _ (Ext.refl _) fun x => nomatch x
  · exact h _ _ _ (keep_ext _ _ _) fun _ => keep_some _ _ _
theorem readAll_all (st : SS σ Pt Pb X) (i : Pt) (l : List Nat) : ∀ (c : Cache Pb X) s (f : (Bool × Cache Pb X) × σ → Rat),
    (∀ b c' s', Ext c c' → (b = true → ∀ g ∈ l, (c' g).isSome) → f ((b, c'), s') ≤ 0) → ((readAll i l c).run st s).E f ≤ 0 := by
  induction l with
  | nil => intro c s f h; simp only [readAll, Prog.run, E_pure]; exact h _ _ _ (Ext.refl _) fun _ _ x => nomatch x
  | cons g l ih =>
    intro c s f h
    simp only [readAll, E_run_bind]
    refine read_all st c i g s _ fun o c' s' e ho => ?_
    cases o with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, if_false, Prog.run, E_pure]; exact h _ _ _ e fun x => nomatch x
    | some p =>
      simp only [Option.isSome_some, if_true]
      refine ih c' s' f fun b c'' s'' e' hb => h _ _ _ (e.trans e') fun x g' hg => ?_
      rcases List.mem_cons.1 hg with rfl | hg
      · exact e'.some (ho rfl)
      · exact hb x g' hg

def Logged (K : Type) [CommRing K] [Mod K X] [Mod K O] (cor : Pt → Bool) (N : Nat) (c : Cache Pb X) (x : Pt × Req Pt L X O × O) : Prop :=
  Lin K x.2.1.G x.2.1.fn ∧ cor x.1 = false ∧ x.1 ∈ x.2.1.W ∧ ∀ g ∈ x.2.1.G, (c g).isSome ∧ g < N
def Good (K : Type) [CommRing K] [Mod K X] [Mod K O] (cor : Pt → Bool) (N : Nat) (b : BSt Pt Pb L X O) : Prop :=
  ∀ x ∈ b.log, Logged K cor N b.c x
variable {B : BoxPar Pt X O} {N : Nat}
theorem Good.ext {b : BSt Pt Pb L X O} (h : Good K B.cor N b) {c : Cache Pb X} (e : Ext b.c c) : ∀ x ∈ b.log, Logged K B.cor N c x :=
  fun x hx => let ⟨a, b, c, d⟩ := h x hx; ⟨a, b, c, fun g y => ⟨e.some (d g y).1, (d g y).2⟩⟩
theorem box_all (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) (st : SS σ Pt Pb X) (b : BSt Pt Pb L X O) (z q)
    (h : Good K B.cor N b) {r} (hr : (wrap (bxH B) st (b, z) q).Supp r) : Good K B.cor N r.2.1 ∧ Ext b.c r.2.1.c := by
  refine supp_of_E (fun r : _ × (BSt Pt Pb L X O × σ) => Good K B.cor N r.2.1 ∧ Ext b.c r.2.1.c) ?_ hr
  cases q with
  | info i g =>
    simp only [wrap, bxH_info, E_map, E_run_map]
    exact read_all st _ i g z _ fun o c' s' e _ => by rw [if_pos ⟨h.ext e, e⟩]; exact Rat.le_refl
  | opn i r =>
    simp only [wrap, bxH_opn, E_map]
    split
    · rename_i ok
      simp only [E_run_map]
      refine readAll_all st i r.G _ z _ fun x c' s' e hx => ?_
      refine le_of_eq' (if_pos ⟨fun y hy => ?_, e⟩)
      · cases x with
        | false => exact h.ext e y hy
        | true =>
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨hL _ _ ok.2.2.2, ok.1, ok.2.1, fun g w => ⟨hx rfl g w, hN _ _ ok.2.2.2 g w⟩⟩
          · exact h.ext e y hy
    · simp only [Prog.run, E_pure]; rw [if_pos ⟨h, Ext.refl _⟩]; exact Rat.le_refl
  | get i r => simp only [wrap, bxH_get, E_map, Prog.run, E_pure]; rw [if_pos ⟨h, Ext.refl _⟩]; exact Rat.le_refl

noncomputable def off (cor : Pt → Bool) (N : Nat) (α : Al Pt K) (c : Cache Pb X) : Be Pt X lam := fun g j t =>
  if cor j = true ∨ N ≤ g then 0 else match c g with | some y => Mod.smul (-α j t) y.2 | none => 0
noncomputable def cv (cor : Pt → Bool) (N : Nat) (α : Al Pt K) (p : FS Pt Pb L X O σ) (m : Be Pt X lam) : Be Pt X lam :=
  fun g j t => m g j t + off cor N α p.2.2.1.c g j t
def Ag (cor : Pt → Bool) (p : FS Pt Pb L X O σ) (u u' : Be Pt X lam) : Prop :=
  ∀ g j t, ((p.2.2.1.c g).isSome ∨ cor j = true) → u g j t = u' g j t
theorem mem_names {b : BSt Pt Pb L X O} {i r} : (i, r) ∈ names b ↔ ∃ y, (i, r, y) ∈ b.log :=
  ⟨fun h => by obtain ⟨⟨_, _, y⟩, a, e⟩ := List.mem_map.1 h; cases e; exact ⟨y, a⟩, fun ⟨_, a⟩ => List.mem_map.2 ⟨_, a, rfl⟩⟩

variable (α : Al Pt K) (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem flat_loc {p : FS Pt Pb L X O σ} (h : Good K B.cor N p.2.2.1) {β β' : Be Pt X lam} (e : Ag B.cor p β β') (q) :
    flat B α st ad β p q = flat B α st ad β' p q := by
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a) | _ <;> simp only [flat]
  · have : ((q.1, q.2.1) ∈ names p.2.2.1 ∧ Tst α β q) ↔ ((q.1, q.2.1) ∈ names p.2.2.1 ∧ Tst α β' q) := and_congr_right fun w => by
      obtain ⟨y, w⟩ := mem_names.1 w
      obtain ⟨a, -, -, d⟩ := h _ w
      refine forall_congr' fun t => ?_
      rw [a.reads (fun g => β g q.1 t) (fun g => β' g q.1 t) fun g x => e g _ t (.inl (d g x).1)]
    simp only [this]
  · by_cases c : B.cor j = true
    · simp only [c, if_true, show (fun g => β g j) = fun g => β' g j from funext fun g => funext fun t => e g j t (.inr c)]
    · simp only [c, if_false, Bool.false_eq_true]
  · by_cases c : AllAsked B.cor (sums lam p.2.2.1) x
    · obtain ⟨j, w⟩ := c.1
      obtain ⟨y, w, ex⟩ := sums_gate w
      obtain ⟨a, -, -, d⟩ := h _ w
      have : x.r.fn ((lift α β p.2.2.1.c).val (lowB K lam B).x0) = x.r.fn ((lift α β' p.2.2.1.c).val (lowB K lam B).x0) := by
        rw [ex]
        refine (low_lin a).reads _ _ fun g v => ?_
        simp only [Cache.val, lift, auth, show β g = β' g from funext fun j => funext fun t => e g j t (.inl (d g v).1)]
      rw [this]
    · simp only [c, if_false]
theorem flat_all (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {p : FS Pt Pb L X O σ} (h : Good K B.cor N p.2.2.1)
    (β : Be Pt X lam) (q) {r} (hr : (flat B α st ad β p q).Supp r) : Good K B.cor N r.2.2.2.1 ∧ Ext p.2.2.1.c r.2.2.2.1.c := by
  have same : Good K B.cor N p.2.2.1 ∧ Ext p.2.2.1.c p.2.2.1.c := ⟨h, Ext.refl _⟩
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a) | _ <;> simp only [flat] at hr
  · obtain ⟨y, hy, rfl⟩ := supp_map hr; exact box_all hL hN st _ _ _ h hy
  · obtain ⟨y, hy, rfl⟩ := supp_map hr; exact box_all hL hN st _ _ _ h hy
  · obtain rfl := supp_pure hr; exact same
  · split at hr
    · obtain ⟨_, w, _⟩ := hr; cases w
    · split at hr <;> (obtain rfl := supp_pure hr; exact same)
  · obtain rfl := supp_pure hr; exact same
  · obtain rfl := supp_pure hr; exact same
  · obtain rfl := supp_pure hr; exact same
  · obtain rfl := supp_pure hr; exact same
  · obtain rfl := supp_pure hr; exact same
  · obtain ⟨y, hy, rfl⟩ := supp_map hr; exact same
  · obtain rfl := supp_pure hr; exact same

theorem shifted (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) {γ : Type}
    (g : γ → Rat) (T : Prog _ _ γ) (n : Nat) (z : σ) :
    D.E (fun β => (T.run (flat B α st ad β) (n, fun _ => [], (⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), z)).E fun r => g r.1) =
    D.E fun m => (T.run (fun p q => flat B α st ad (cv B.cor N α p m) p q) (n, fun _ => [], ⟨fun _ => none, [], []⟩, z)).E
      fun r => g r.1 := by
  have := reshift D (fun p : FS Pt Pb L X O σ => Good K B.cor N p.2.2.1) (flat B α st ad) (cv B.cor N α) (Ag B.cor)
    (fun p q hp => ⟨fun u u' e => flat_loc α st ad hp (fun g j t x => by simp only [cv, e g j t x]) q, fun u r hr => by
      obtain ⟨a, e⟩ := flat_all α st ad hL hN hp u q hr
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
