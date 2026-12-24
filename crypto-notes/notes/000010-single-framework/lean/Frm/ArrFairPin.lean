import Frm.LssMutBase
import Frm.ArrRule
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Frm.Lss
variable {Pt Pb L X O A C A' C' α : Type} {B : BoxPar Pt X O} {quo : List Pt → List Pt → Prop} {cap : Option Nat}

abbrev FQ (Pt L X O A : Type) := BH Pt L X O ⊕ ((Req Pt L X O × List Pt) ⊕ A)
/-- Prepare the source by U, let the honest members of V request r, and ask the network for its value. -/
def request (cor : Pt → Bool) (U : Prog A C α) (r : Req Pt L X O) (V : List Pt) : Prog (FQ Pt L X O A) (BB Pb O ⊕ (O ⊕ C)) α :=
  (inR (inR U)).bind fun x => (calls ((honest cor V).map fun j => .inl (.opn j r))).bind fun _ =>
    .ask (.inr (.inl (r, V))) fun _ => .ret x
/-- The request may open, and V is a quorum inside r.W whose honest members are within the cap. -/
structure MayOpen (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (cap : Option Nat) (r : Req Pt L X O) (V : List Pt) : Prop where
  set : B.Q r.W
  adm : B.adm r.G r.fn
  reads : ∀ u v, (∀ g ∈ r.G, u g = v g) → r.fn u = r.fn v
  sub : V ⊆ r.W
  quo : quo r.W V
  cap : Within cap (honest B.cor V).length
/-- After the request, party i asks for the value, and the test t sees the result of U and the answer. -/
def obtain (cor : Pt → Bool) (U : Prog A C α) (r : Req Pt L X O) (V : List Pt) (i : Pt) (t : α → O → Bool) :
    Prog (FQ Pt L X O A) (BB Pb O ⊕ (O ⊕ C)) Bool :=
  (request cor U r V).bind fun x => .ask (.inl (.get i r)) fun a => .ret (match a with | .inl (.val (some v)) => t x v | _ => false)

variable {Z : Src Pt Pb X A C} {r : Req Pt L X O} {V : List Pt} {i : Pt} {U : Prog A C α} {rc : Z.σ → Nat → Pb × X}
theorem request_run (h : MayOpen B quo cap r V) (hi : i ∈ honest B.cor V) (z : Z.σ) (hz : Hold Z.hon z (honest B.cor V) r.G (rc z)) :
    ∃ s : BSt Pt Pb L X O × Nat, (i, r) ∈ s.1.allowed ∧ r.fn (s.1.c.val B.x0) = r.fn (fun g => (rc z g).2) ∧ ∀ (x : α) G,
      (((calls ((honest B.cor V).map fun j => .inl (.opn j r))).bind fun _ => .ask (.inr (.inl (r, V))) fun _ => .ret x :
        Prog (FQ Pt L X O A) (BB Pb O ⊕ (O ⊕ C)) α).run ((fair B quo cap).on Z).sys.step ((⟨fun _ => none, [], []⟩, 0), z)).E G =
        G (x, (s, z)) := by
  obtain ⟨⟨⟨b, n⟩, z'⟩, ⟨e1, e2, ag⟩, done, -, run⟩ := calls_each (st := ((fair (L := L) B quo cap).on Z).sys.step)
    (fun s => s.2 = z ∧ s.1.2 = 0 ∧ Agrees s.1.1.c (rc z)) (fun s j => s.1.1.Asked j r ∧ ∀ g ∈ r.G, (s.1.1.c g).isSome)
    (fun j => .inl (.opn j r)) (honest B.cor V) (fun ⟨⟨b, n⟩, z'⟩ j m ⟨e1, e2, ag⟩ => by
      dsimp only at e1 e2 ag; subst e1 e2
      obtain ⟨c, a, ext, k, rd⟩ := readAll_hold j r.G b.c (hz j m) ag
      refine ⟨.inl (.bit true), (({ b with c := c, log := (j, r, r.fn (c.val B.x0)) :: b.log }, 0), z'), ⟨rfl, rfl, a⟩,
        ⟨⟨_, List.mem_cons_self⟩, k⟩, fun _ ⟨⟨v, x⟩, _⟩ => ⟨⟨v, List.mem_cons_of_mem _ x⟩, k⟩, fun G => ?_⟩
      refine (sys_inl ..).trans ((E_wrap ..).trans ?_)
      have ok : B.cor j = false ∧ j ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn := ⟨(mem_honest.1 m).2, h.sub (mem_honest.1 m).1, h.set, h.adm⟩
      simp only [fair, box, if_pos ok, E_run_map, rd, if_true, id])
    ((⟨fun _ => none, [], []⟩, 0), z) ⟨rfl, rfl, nofun⟩
  dsimp only at e1 e2 ag done; subst e1 e2
  refine ⟨({ b with allowed := (honest B.cor V).map (·, r) ++ b.allowed }, 0 + (honest B.cor V).length),
    List.mem_append_left _ (List.mem_map_of_mem hi), h.reads _ _ fun g m => ?_, fun x G => ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((done i hi).2 g m)
    simp only [Cache.val, hy, Option.map_some, Option.getD_some, ag g y hy]
  · refine (E_run_bind ..).trans ((run _).trans ((E_ask ..).trans ((sys_inr ..).trans ?_)))
    refine (E_map (fun y : O × ((BSt Pt Pb L X O × Nat) × Z.σ) => ((Sum.inl y.1 : O ⊕ C), y.2))
      (wrap (fair B quo cap).net Z.hon ((b, 0), z') (r, V)) _).trans ((E_wrap ..).trans ?_)
    simp only [fair]
    rw [if_pos ⟨h.sub, h.quo, List.ne_nil_of_mem hi, fun j m => (done j m).1, by rw [Nat.zero_add]; exact h.cap⟩]
    exact (E_ret ..).trans (E_ret ..)
/-- **Behind a network that delivers, an honest member gets the true value.** If the honest members of V hold the records of r
after U, with contents rc, party i obtains the value of r on these contents. -/
theorem fair_gives (h : MayOpen B quo cap r V) (hi : i ∈ honest B.cor V)
    (hz : ∀ x, (Z.init.bind (U.run Z.adv)).Supp x → Hold Z.hon x.2 (honest B.cor V) r.G (rc x.2)) (t : α → O → Bool) :
    ((obtain B.cor U r V i t).out ((fair B quo cap).on Z).sys).E ind =
      (Z.init.bind (U.run Z.adv)).E fun x => ind (t x.1 (r.fn fun g => (rc x.2 g).2)) := by
  have u : ∀ z G, ((inR (inR U) : Prog (FQ Pt L X O A) (BB Pb O ⊕ (O ⊕ C)) α).run ((fair B quo cap).on Z).sys.step
      ((⟨fun _ => none, [], []⟩, 0), z)).E G = (U.run Z.adv z).E fun x => G (x.1, ((⟨fun _ => none, [], []⟩, 0), x.2)) := fun z G =>
    (run_inR ..).trans (E_inR (st := ((fair B quo cap).on Z).adv) (s1 := Z.adv) (fun z => ((⟨fun _ => none, [], []⟩, 0), z))
      (fun _ _ _ => E_map ..) U z G)
  refine (E_out ..).trans ((E_map ..).trans (Eq.trans (E_congr _ fun z => (E_run_bind ..).trans ((E_run_bind ..).trans (u z _)))
    ((E_bind ..).symm.trans (E_congr_supp fun x hx => ?_))))
  obtain ⟨s, al, v, run⟩ := request_run (α := α) h hi x.2 (hz x hx)
  refine (run _ _).trans ((E_ask ..).trans ((sys_inl ..).trans ((E_wrap ..).trans ?_)))
  simp only [fair, box, E_run_map, E_ret, al, if_true, v]
variable {δ : Rat} {R : Res (BH Pt L X O) (BB Pb O) A' C'} {net} (h : MayOpen B quo cap r V) (hi : i ∈ honest B.cor V)
  (hz : ∀ x, (Z.init.bind (U.run Z.adv)).Supp x → Hold Z.hon x.2 (honest B.cor V) r.G (rc x.2))
  (hm : (Z.init.bind (U.run Z.adv)).mass = 1) (k : Realizes δ ((fair B quo cap).on Z) net R)
include h hi hz hm k
/-- **A layer that serves delivers the true value**: a test that the true value passes is passed, up to δ, by what the honest
member i gets from the layer R under the network. -/
theorem serves_gives {t : α → O → Bool} (ht : ∀ x, (Z.init.bind (U.run Z.adv)).Supp x → t x.1 (r.fn fun g => (rc x.2 g).2) = true) :
    1 ≤ ((obtain B.cor U r V i t).out (net.on R).sys).E ind + δ := by
  have := k _ (obtain B.cor U r V i t) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
  rwa [fair_gives h hi hz, E_congr_supp (g := fun _ => 1) fun x m => by rw [ht x m]; rfl, E_const, hm, Rat.mul_one] at this
/-- **An idle layer does not serve**: if R gives party i no value for r, each network errs by 1. -/
theorem idle_fails (idle : ∀ s y, (R.hon s (.get i r)).Supp y → isValue y.1 = false) : 1 ≤ δ := by
  have a := serves_gives h hi hz hm k (t := fun _ _ => true) fun _ _ => rfl
  have z : ((obtain B.cor U r V i fun _ _ => true).out (net.on R).sys).E ind ≤ 0 := by
    rw [E_out]
    refine E_le_const _ Rat.le_refl fun s _ => ?_
    rw [obtain, E_run_bind]
    refine E_le_const _ Rat.le_refl fun x _ => ?_
    simp only [E_ask, E_map, E_ret]
    refine E_le_const _ Rat.le_refl fun y m => ?_
    have := idle _ y m
    rcases y with ⟨_ | _ | _ | _, _⟩ <;> first | exact Rat.le_refl | cases this
  grind
end Frm.Arr
