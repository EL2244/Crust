import Frm.RunLiveTop
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb In Sl X O HX HY A' C' Y σ γ : Type} {δ : Rat}

/-- Read the public key, give the key to V, when given some g, draw record g for the set W and hand it to V. The result is the public key. -/
def setup (V W : List Pt) : Option Nat → Prog (SA Pt) Y Y
  | none => .ask .pub fun p => (each (fun i => call (.give i)) V).map fun _ => p
  | some g => .ask .pub fun p => (each (fun i => call (.give i)) V).bind fun _ => (call (.new g W)).bind fun _ =>
      (each (fun i => call (.hand g i)) V).map fun _ => p
def recs (k x : Pb × X) : Nat → Pb × X | 0 => k | _ + 1 => x
theorem E_each {Q : Type} {st : Step σ Q Y} (q : Pt → Q) (u : List Pt → σ) (V : List Pt)
    (h : ∀ l, ∀ i ∈ V, ∃ y, ∀ G, (st (u l) (q i)).E G = G (y, u (i :: l))) (G : σ → Rat) : ∀ l ⊆ V, ∀ acc,
    ((each (fun i => call (q i)) l).run st (u acc)).E (fun r => G r.2) = G (u (l.reverse ++ acc))
  | [], _, _ => E_ret _ _ _ _
  | i :: l, hl, acc => by
    obtain ⟨y, e⟩ := h acc i (hl List.mem_cons_self)
    rw [each, E_run_bind, E_call, e, E_run_map, List.reverse_cons, List.append_assoc]
    exact E_each q u V h G l (fun _ m => hl (List.mem_cons_of_mem _ m)) _

variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {a : Sl} {m : In} {W V : List Pt}
  {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n g : Nat}
theorem std_ready_slot (hG : Γ.G a = [0, g + 1]) (hg : g < n)
    (H : ∀ k x, gen.Supp k → (D k).Supp x → Opens Γ P B a m (recs (pub k, k) (mk W, x)) W V) :
    Ready Γ P B (stdSrc gen pub D mk n) (setup V W (some g)) a m (gen.bind fun k => (D k).map (k, ·))
      (fun y => .inl (pub y.1)) (fun y => recs (pub y.1, y.1) (mk W, y.2)) W V := by
  refine ⟨fun y => ⟨y.1, V.reverse ++ [], put (fun _ => none) g (some (W, y.2)), (V.reverse ++ []).map (g, ·)⟩, fun G => ?_,
    fun y u => ⟨by obtain ⟨k, w, v⟩ := supp_bind u; obtain ⟨x, z, rfl⟩ := supp_map v; exact H k x w z, (· = _), rfl, fun s e i hi j hj => ?_⟩⟩
  · refine (E_bind _ _ _).trans (Eq.trans ?_ ((E_map _ _ G).trans (E_bind gen _ _)).symm)
    refine (E_map (fun k => ({ k := k } : SSt Pt X)) gen _).trans (E_congr_supp fun k u => ?_)
    refine (E_ask _ _ _ _ _).trans ((E_pure _ _).trans ((E_run_bind _ _ _ _ _).trans ?_))
    refine (E_each (st := (stdSrc gen pub D mk n).adv) SA.give (fun l => { k := k, given := l }) V (fun _ _ _ => ⟨_, fun _ => E_pure _ _⟩)
      (fun s => (Prog.run _ _ s).E _) V (fun _ => id) []).trans ?_
    refine (E_run_bind _ _ _ _ _).trans ((E_call _ _ _ _).trans ?_)
    simp only [stdSrc, hg, and_self, if_true, E_map]
    refine E_congr_supp fun x v => (E_run_map _ _ _ _ _).trans ?_
    refine E_each (st := (stdSrc gen pub D mk n).adv) (SA.hand g)
      (fun l => ⟨k, V.reverse ++ [], put (fun _ => none) g (some (W, x)), l.map (g, ·)⟩) V (fun _ i q => ⟨.inr true, fun _ => ?_⟩)
      (fun s => G (.inl (pub k), s)) V (fun _ => id) []
    simp only [stdSrc]; rw [if_pos ⟨_, put_self _ _ _, (((H k x u v).mem i).1 q).1⟩]; exact E_pure _ _
  · subst e; rw [hG] at hj
    refine ⟨mass_pure _, fun r x => ?_⟩
    cases supp_pure x
    refine ⟨?_, rfl⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · simp [hi, recs]
    · cases List.mem_singleton.1 hj; simp [hi, recs, put_self]

variable {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {o : Option (List Pt)}
/-- **Completeness on the standard source**, for a slot with a drawn record: each honest member gets the list tr of the definition
of simulation from the output. -/
theorem std_complete {ρ} (c : Complete δ B (stdSrc gen pub D mk n) R ρ) (hG : Γ.G a = [0, g + 1]) (hg : g < n)
    (H : ∀ k x, gen.Supp k → (D k).Supp x → Opens Γ P B a m (recs (pub k, k) (mk W, x)) W V) {d : Nat}
    (hd : ∀ p vs, d ≤ vs.length → Γ.next a p m vs = .ret none) (ho : o = none ∨ o = some W) (K : _ → _ → Prog HX HY γ) :
    Close δ (gen.bind fun k => (D k).bind fun x => (((trace Γ a [pub k, mk W] m (two k x) d []).prog.bind fun l =>
        K (.inl (pub k)) (delivered Γ V d l)).run (lazy uY) []).map (·.1))
      ((((ρ.left HX HY).right _ _).absorb (honestRun (setup V W (some g)) Γ.once V o a m d K)).out (scheme Γ P uY R).sys) := by
  refine (complete c (std_ready_slot hG hg H) hd ho K).congr (fun G => ?_) (Eqv.refl _)
  have e : ∀ k x, (fun j => (recs (pub k, k) (mk W, x) j).2) = two k x := fun k x => funext fun j => by cases j <;> rfl
  simp only [law, E_bind, E_map, hG, e]; rfl

end Frm.Live
