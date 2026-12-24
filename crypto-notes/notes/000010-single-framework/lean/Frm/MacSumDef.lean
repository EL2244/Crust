import Frm.MacDealer
import Frm.GatMain
import Frm.AdV
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (Res Proto Simu inL inR call E_out)
variable {Pt K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {lam : Nat}

/-- A value with its MAC values, by receiver and coordinate. -/
def Au (Pt : Type) (lam : Nat) (M : Type) := M × (Pt → Fin lam → M)
instance auMod {M : Type} [Mod K M] : Mod K (Au Pt lam M) where
  add a b := (a.1 + b.1, fun j t => a.2 j t + b.2 j t)
  zero := (0, fun _ _ => 0)
  smul r a := (Mod.smul r a.1, fun j t => Mod.smul r (a.2 j t))
  add_comm a b := Prod.ext (Mod.add_comm _ _) (funext fun _ => funext fun _ => Mod.add_comm _ _)
  add_assoc a b c := Prod.ext (Mod.add_assoc _ _ _) (funext fun _ => funext fun _ => Mod.add_assoc _ _ _)
  zero_add a := Prod.ext (Mod.zero_add _) (funext fun _ => funext fun _ => Mod.zero_add _)
  smul_add r a b := Prod.ext (Mod.smul_add _ _ _) (funext fun _ => funext fun _ => Mod.smul_add _ _ _)
  add_smul r s a := Prod.ext (Mod.add_smul _ _ _) (funext fun _ => funext fun _ => Mod.add_smul _ _ _)
  mul_smul r s a := Prod.ext (Mod.mul_smul _ _ _) (funext fun _ => funext fun _ => Mod.mul_smul _ _ _)
  one_smul a := Prod.ext (Mod.one_smul _) (funext fun _ => funext fun _ => Mod.one_smul _)
  zero_smul a := Prod.ext (Mod.zero_smul _) (funext fun _ => funext fun _ => Mod.zero_smul _)
abbrev Al (Pt K : Type) := Pt → Nat → K
abbrev Be (Pt X : Type) (lam : Nat) := Nat → Pt → Fin lam → X
def auth (α : Al Pt K) (β : Be Pt X lam) (g : Nat) (x : X) : Au Pt lam X := (x, fun j t => β g j t + Mod.smul (α j t) x)
/-- The source with MAC values. -/
def macSrc (α : Al Pt K) (β : Be Pt X lam) (Z : Src Pt Pb X A C) : Src Pt Pb (Au Pt lam X) A C :=
  ⟨Z.σ, Z.init, fun s q => (Z.hon s q).map fun r => (r.1.map fun x => (x.1, auth α β q.2 x.2), r.2), Z.adv⟩
abbrev Rq (Pt L X O : Type) (lam : Nat) := GReq Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)
/-- The sum for a request. -/
def low (lam : Nat) (r : Req Pt L X O) : Rq Pt L X O lam :=
  ⟨⟨r, r.W, r.G, fun v => (r.fn fun g => (v g).1, fun j t => r.fn fun g => (v g).2 j t)⟩, [], false⟩
/-- Below there are no verified openings. -/
def lowB (K : Type) [CommRing K] [Mod K X] [Mod K O] (lam : Nat) (B : BoxPar Pt X O) : BoxPar Pt (Au Pt lam X) (Au Pt lam O) :=
  ⟨B.cor, fun _ => False, Lin K, (B.x0, fun _ _ => B.x0)⟩
def lowQ (B : BoxPar Pt X O) (x : Rq Pt L X O lam) : Prop := ∃ r, x = low lam r ∧ B.Q r.W

/-- Receiver, request, reported value and MAC values; or a call for the keys of a corrupt receiver. -/
abbrev VQ (Pt L X O : Type) (lam : Nat) := (Pt × Req Pt L X O × O × (Fin lam → O)) ⊕ Pt
abbrev VA (K X : Type) (lam : Nat) := Bool ⊕ Option ((Nat → K) × (Nat → Fin lam → X))
abbrev VH (Pt L X O : Type) (lam : Nat) := GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) ⊕ TgH Pt (Req Pt L X O)
abbrev PS (Pt L X O : Type) := List (Req Pt L X O) × List (Req Pt L X O × O)
def Tst (α : Al Pt K) (β : Be Pt X lam) (q : Pt × Req Pt L X O × O × (Fin lam → O)) : Prop :=
  ∀ t, q.2.2.2 t = q.2.1.fn (fun g => β g q.1 t) + Mod.smul (α q.1 t) q.2.2.1
/-- The honest parties, with a cap of n deliveries. Party i reads only its own keys. -/
noncomputable def parties (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam) :
    Proto (BH Pt L X O) (BB Pb O) (VQ Pt L X O lam) (VA K X lam) (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) where
  τ := Nat × (Pt → PS Pt L X O)
  t0 := (n, fun _ => ([], []))
  hon s q := match q with
    | .info i g => (inL (call (.inl (.info i g)))).map fun a => (match a with | .pub o => .pub o | _ => .pub none, s)
    | .opn i r => if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then
        (inL (call (.inr (i, low lam r)))).bind fun a => match a with
          | .bit true => (inR (call (.send i r))).map fun _ => (.bit true, (s.1, put s.2 i (r :: (s.2 i).1, (s.2 i).2)))
          | _ => .ret (.bit false, s)
      else .ret (.bit false, s)
    | .get i r => .ret (.val (lookup (s.2 i).2 r), s)
  net s q := match q with
    | .inl q => if s.1 = 0 then Prog.fail else if q.2.1 ∈ (s.2 q.1).1 ∧ Tst α β q then
        (inR (checkEach (fun _ => q.2.1) (q.2.1.W.filter (· ≠ q.1)))).map fun b =>
          (.inl b, (s.1 - 1, if b then put s.2 q.1 ((s.2 q.1).1, (q.2.1, q.2.2.1) :: (s.2 q.1).2) else s.2))
      else .ret (.inl false, (s.1 - 1, s.2))
    | .inr j => .ret (.inr (if B.cor j then some (α j, fun g => β g j) else none), s)

/-- A resource drawn from a family. -/
def mix {Ω H B : Type} (d : Dist Ω) (R : Ω → Res H B A C) : Res H B A C where
  σ := (ω : Ω) × (R ω).σ
  init := d.bind fun ω => (R ω).init.map fun s => ⟨ω, s⟩
  hon s q := ((R s.1).hon s.2 q).map fun r => (r.1, ⟨s.1, r.2⟩)
  adv s q := ((R s.1).adv s.2 q).map fun r => (r.1, ⟨s.1, r.2⟩)
/-- Keys of corrupt receivers are a0, and the others are drawn. -/
def keyOf (cor : Pt → Bool) (a0 a : Al Pt K) : Al Pt K := fun j => if cor j then a0 j else a j
/-- **The MPC layer**: keys α by the distribution Ω and β by the distribution D, the MPC layer R α β for sums below, and tags. -/
noncomputable def engine (B : BoxPar Pt X O) (n : Nat) (a0 : Al Pt K) (Ω : Dist (Al Pt K)) (D : Dist (Be Pt X lam))
    (R : Al Pt K → Be Pt X lam → Res (GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) (BB Pb (Au Pt lam O)) A C) :
    Res (BH Pt L X O) (BB Pb O) (VQ Pt L X O lam ⊕ (A ⊕ Unit)) (VA K X lam ⊕ (C ⊕ List (Pt × Req Pt L X O))) :=
  mix Ω fun a => mix D fun β => (parties B n (keyOf B.cor a0 a) β).on ((R (keyOf B.cor a0 a) β).par (tags B.cor (Req Pt L X O)))

abbrev AQ (Pt L X O A : Type) (lam : Nat) := VQ Pt L X O lam ⊕ (JA Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) A ⊕ Unit)
abbrev AC (Pt K L X O C : Type) (lam : Nat) :=
  VA K X lam ⊕ (JC Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) C ⊕ List (Pt × Req Pt L X O))
abbrev IP (Pt L X O A C α : Type) := Prog (Ad.VN Pt L X O ⊕ A) (Ad.VD Pt L X O ⊕ C) α
def vlog : IP Pt L X O A C (List (Pt × Req Pt L X O)) :=
  .ask (.inl .log) fun a => match a with | .inl (.log l) => .ret l | _ => Prog.fail
def vlook (r : Req Pt L X O) : IP Pt L X O A C (Option O) :=
  .ask (.inl (.look r)) fun a => match a with | .inl (.val o) => .ret o | _ => Prog.fail
/-- The MAC sums for the value y: u holds the MAC values toward honest receivers and β of corrupt ones. -/
def shown (cor : Pt → Bool) (a0 : Al Pt K) (u : Be Pt X lam) (r : Req Pt L X O) (y : O) : Au Pt lam O :=
  (y, fun j t => if cor j then r.fn (fun g => u g j t) + Mod.smul (a0 j t) y else r.fn fun g => u g j t)
noncomputable def step (cor : Pt → Bool) (a0 : Al Pt K) (A C : Type) (s : Nat × Be Pt X lam) :
    AQ Pt L X O A lam → IP Pt L X O A C (AC Pt K L X O C lam × (Nat × Be Pt X lam))
  | .inl (.inl q) => if s.1 = 0 then Prog.fail else vlog.bind fun l => (vlook q.2.1).bind fun o =>
      if (q.1, q.2.1) ∈ l ∧ o = some q.2.2.1 ∧ ∀ t, q.2.2.2 t = q.2.1.fn fun g => s.2 g q.1 t then
        .ask (.inl (.allow q.1 q.2.1)) fun _ => .ret (.inl (.inl true), (s.1 - 1, s.2))
      else .ret (.inl (.inl false), (s.1 - 1, s.2))
  | .inl (.inr j) => .ret (.inl (.inr (if cor j then some (a0 j, fun g => s.2 g j) else none)), s)
  | .inr (.inl (.inl (.inl .log))) => .ret (.inr (.inl (.inl (.inl (.log [])))), s)
  | .inr (.inl (.inl (.inl (.allow ..)))) => .ret (.inr (.inl (.inl (.inl (.bit false)))), s)
  | .inr (.inl (.inl (.inr .log))) => vlog.map fun l => (.inr (.inl (.inl (.inr (.log (l.map fun x => (x.1, low lam x.2)))))), s)
  | .inr (.inl (.inl (.inr (.look x)))) => (vlook x.r.lab).map fun o => (.inr (.inl (.inl (.inr (.val
      (if x = low lam x.r.lab then o.map (shown cor a0 s.2 x.r.lab) else none))))), s)
  | .inr (.inl (.inr a)) => (inR (call a)).map fun c => (.inr (.inl (.inr c)), s)
  | .inr (.inr _) => vlog.map fun l => (.inr (.inr l), s)
noncomputable def sim (cor : Pt → Bool) (n : Nat) (a0 : Al Pt K) (D : Dist (Be Pt X lam)) (A C : Type) :
    Simu (AQ Pt L X O A lam) (AC Pt K L X O C lam) (Ad.VN Pt L X O ⊕ A) (Ad.VD Pt L X O ⊕ C) :=
  ⟨Option (Nat × Be Pt X lam), none, drawStep (step cor a0 A C) (D.map fun u => (n, u))⟩
/-- The distribution of β does not change under shifts in the records below N. -/
def Flat' (K : Type) [CommRing K] [Mod K X] (D : Dist (Be Pt X lam)) (N : Nat) : Prop :=
  ∀ a : Be Pt X lam, (∀ g, N ≤ g → ∀ j t, a g j t = 0) → Comp.Ad.Pres D fun u g j t => u g j t + a g j t
/-- A key meets lam equations α • d = μ with d ≠ 0 with probability at most ε. -/
def Sound' (O : Type) [Mod K O] (Ω : Dist (Al Pt K)) (lam : Nat) (ε : Rat) : Prop :=
  ∀ j (d : O) (μ : Fin lam → O), d ≠ 0 → Ω.Pr (fun a => decide (∀ t : Fin lam, Mod.smul (a j t) d = μ t)) ≤ ε

section
variable {Ω H B α : Type}
def mixStep (R : Ω → Res H B A C) : Step ((ω : Ω) × (R ω).σ) (H ⊕ A) (B ⊕ C) :=
  two (fun s q => ((R s.1).hon s.2 q).map fun r => (r.1, ⟨s.1, r.2⟩)) fun s q => ((R s.1).adv s.2 q).map fun r => (r.1, ⟨s.1, r.2⟩)
theorem out_mix' (d : Dist Ω) (R : Ω → Res H B A C) (T : Prog (H ⊕ A) (B ⊕ C) α) (g : α → Rat) :
    ((d.bind fun ω => (R ω).init.map fun s => (⟨ω, s⟩ : (ω : Ω) × (R ω).σ)).E fun s => (T.run (mixStep R) s).E fun r => g r.1) =
      d.E fun ω => (R ω).init.E fun s => (T.run (two (R ω).hon (R ω).adv) s).E fun r => g r.1 := by
  simp only [E_bind, E_map]
  exact E_congr _ fun ω => E_congr _ fun s => Prog.run_map (st := two (R ω).hon (R ω).adv) (st' := mixStep R) (fun s => ⟨ω, s⟩)
    (fun x q G => by cases q <;> simp only [mixStep, two, E_map]) T s _
theorem out_mix (d : Dist Ω) (R : Ω → Res H B A C) (T : Prog (H ⊕ A) (B ⊕ C) α) (g : α → Rat) :
    (T.out (mix d R).sys).E g = d.E fun ω => (T.out (R ω).sys).E g := by
  simp only [E_out, sys_two]
  exact out_mix' d R T g
variable {U P Q : Type}
theorem reshift (D : Dist U) (Good : P → Prop) (Kn : U → P → Q → Dist (A × P)) (cv : P → U → U) (Ag : P → U → U → Prop)
    (h : ∀ p q, Good p → (∀ u u', Ag p u u' → Kn (cv p u) p q = Kn (cv p u') p q) ∧ ∀ u r, (Kn u p q).Supp r → Good r.2 ∧
      (∀ u u', Ag r.2 u u' → Ag p u u') ∧ ∃ s, Comp.Ad.Pres D s ∧ (∀ m, cv p (s m) = cv r.2 m) ∧ ∀ m, Ag p (s m) m)
    (g : α → Rat) (T : Prog Q A α) : ∀ (p : P) (w : U → Rat), Good p → (∀ u u', Ag p u u' → w u = w u') →
      D.E (fun m => w m * (T.run (Kn (cv p m)) p).E fun r => g r.1) =
      D.E fun m => w m * (T.run (fun p q => Kn (cv p m) p q) p).E fun r => g r.1 := by
  induction T with
  | ret x => intro p w _ _; simp only [Prog.run, E_pure]
  | coin d k ih =>
    intro p w hp hw
    simp only [Prog.run, E_bind]
    rw [E_congr D fun u => (E_mul_left d (w u) _).symm, E_comm, E_congr D fun u => (E_mul_left d (w u) _).symm, E_comm D]
    exact E_congr _ fun b => ih b p w hp hw
  | ask q k ih =>
    intro p w hp hw
    simp only [Prog.run, E_bind]
    obtain ⟨cov, e⟩ := Comp.Ad.E_split D fun m => Kn (cv p m) p q
    rw [e, e]
    refine Skel.lsum_congr fun y _ => ?_
    by_cases hy : ∃ u, (Kn (cv p u) p q).Supp y
    · obtain ⟨u, hu⟩ := hy
      obtain ⟨h1, h2⟩ := h p q hp
      obtain ⟨a1, a2, s, b1, b2, b3⟩ := h2 _ y hu
      rw [← ih y.1 y.2 _ a1 fun u u' x => by rw [hw u u' (a2 _ _ x), h1 u u' (a2 _ _ x)], ← b1]
      exact E_congr _ fun m => by rw [hw _ _ (b3 m), h1 _ _ (b3 m), b2]
    · exact E_congr _ fun u => by rw [Comp.Ad.pmf_zero fun x => hy ⟨u, x⟩]; simp only [Rat.mul_zero, Rat.zero_mul]
end

end Frm.Mac.Vs
