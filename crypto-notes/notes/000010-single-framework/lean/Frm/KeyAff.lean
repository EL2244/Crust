import Frm.KeyMod
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt Pb L X O A C : Type} (K : Type) [CommRing K] [Mod K X] [Mod K O]

def linPart (φ : (Nat → X) → O) : (Nat → X) → O := fun v => sub K (φ v) (φ fun _ => 0)
/-- φ less its value at 0 is linear and reads only the records G. -/
def Aff (G : List Nat) (φ : (Nat → X) → O) : Prop := Lin K G (linPart K φ)
def linBox (cor : Pt → Bool) (Q : List Pt → Prop) : BoxPar Pt X O := ⟨cor, Q, Lin K, 0⟩
def affBox (cor : Pt → Bool) (Q : List Pt → Prop) : BoxPar Pt X O := ⟨cor, Q, Aff K, 0⟩
/-- The request below: the linear part, under a label that holds the request above. -/
def low (r : Req Pt L X O) : Req Pt (Req Pt L X O) X O := ⟨r, r.W, r.G, linPart K r.fn⟩

/-- **The parties' code.** It keeps no state and sends nothing of its own. -/
def affine : Proto (BH Pt L X O) (BB Pb O) Empty Empty (BH Pt (Req Pt L X O) X O) (BB Pb O) where
  τ := Unit
  t0 := ()
  hon _ q := match q with
    | .info i g => (call (.info i g)).map fun a => (a, ())
    | .opn i r => (call (.opn i (low K r))).map fun a => (a, ())
    | .get i r => (call (.get i (low K r))).map fun a =>
        (match a with | .val o => .val (o.map (· + r.fn fun _ => 0)) | a => a, ())
  net _ q := q.elim

def lowEnt (e : Pt × Req Pt L X O × O) : Pt × Req Pt (Req Pt L X O) X O × O := (e.1, low K e.2.1, sub K e.2.2 (e.2.1.fn fun _ => 0))
noncomputable def simAff (A C : Type) : Simu (Empty ⊕ (BN Pt (Req Pt L X O) X O ⊕ A)) (Empty ⊕ (BD Pt (Req Pt L X O) X O ⊕ C))
    (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl e => e.elim
    | .inr (.inl .log) => (inL (call .log)).map fun a =>
        (.inr (.inl (match a with | .log l => .log (l.map (lowEnt K)) | .bit b => .bit b)), ())
    | .inr (.inl (.allow i r)) => if r = low K r.lab then (inL (call (.allow i r.lab))).map fun a =>
        (.inr (.inl (match a with | .log _ => .bit false | .bit b => .bit b)), ()) else .ret (.inr (.inl (.bit false)), ())
    | .inr (.inr a) => (inR (call a)).map fun c => (.inr (.inr c), ())

attribute [local irreducible] Dist.bind
variable {K}
def lowSt (t : BSt Pt Pb L X O) : BSt Pt Pb (Req Pt L X O) X O :=
  ⟨t.c, t.log.map (lowEnt K), t.allowed.map fun x => (x.1, low K x.2)⟩
theorem low_inj {r r' : Req Pt L X O} (h : low K r = low K r') : r = r' := congrArg Req.lab h
theorem asked_low (t : BSt Pt Pb L X O) (i : Pt) (r : Req Pt L X O) : (lowSt (K := K) t).Asked i (low K r) ↔ t.Asked i r := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨⟨j, r', w⟩, he, e⟩ := List.mem_map.1 hv
    simp only [lowEnt, Prod.mk.injEq] at e
    obtain ⟨rfl, e, -⟩ := e
    exact ⟨w, low_inj e ▸ he⟩
  · rintro ⟨v, hv⟩; exact ⟨_, List.mem_map.2 ⟨_, hv, rfl⟩⟩
theorem asked_form {t : BSt Pt Pb L X O} {i : Pt} {r} (h : (lowSt (K := K) t).Asked i r) : r = low K r.lab := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨⟨j, r', w⟩, -, e⟩ := List.mem_map.1 hv
  simp only [lowEnt, Prod.mk.injEq] at e
  obtain ⟨-, rfl, -⟩ := e; rfl
theorem allowed_low (t : BSt Pt Pb L X O) (i : Pt) (r : Req Pt L X O) :
    (i, low K r) ∈ (lowSt (K := K) t).allowed ↔ (i, r) ∈ t.allowed := by
  constructor
  · intro h
    obtain ⟨⟨j, r'⟩, he, e⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact low_inj e ▸ he
  · intro h; exact List.mem_map.2 ⟨_, h, rfl⟩

variable (K)
/-- **Affine openings are free**: on any source, F_open for linear maps realizes F_open for affine maps. -/
theorem affine_realizes (cor : Pt → Bool) (Q : List Pt → Prop) (S : Src Pt Pb X A C) :
    Realizes 0 ((affine (L := L) (O := O) K).on ((box (linBox K cor Q)).on S)) (simAff K A C) ((box (affBox K cor Q)).on S) := by
  refine Le.of_map' (R := (simAff K A C).on ((box (affBox K cor Q)).on S)) (fun s => ((), (lowSt (K := K) s.2.1, s.2.2))) ?_ ?_ ?_
  · intro G; simp only [E_map]; rfl
  · rintro ⟨u, t, s⟩ q G
    refine (E_wrap _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (E_map _ _ _).symm
    cases q with
    | info i g =>
      refine (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((box_info _ _ _ _ _ _ _).trans ?_))
      refine Eq.trans ?_ (box_info (affBox K cor Q) S.hon t s i g _).symm; rfl
    | opn i r =>
      refine (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((box_opn _ _ _ _ _ _ _).trans ?_))
      refine Eq.trans ?_ (box_opn (affBox K cor Q) S.hon t s i r _).symm
      by_cases c : cor i = false ∧ i ∈ r.W ∧ Q r.W ∧ Aff K r.G r.fn
      · refine (if_pos c).trans (Eq.trans ?_ (if_pos c).symm)
        refine E_congr _ fun x => ?_
        obtain ⟨⟨_ | _, c'⟩, s'⟩ := x <;> rfl
      · exact (if_neg c).trans (if_neg c).symm
    | get i r =>
      refine (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((box_get _ _ _ _ _ _ _).trans ?_))
      refine Eq.trans ?_ (box_get (affBox K cor Q) S.hon t s i r _).symm
      by_cases c : (i, r) ∈ t.allowed
      · dsimp only; rw [if_pos ((allowed_low t i r).2 c), if_pos c]
        exact congrArg (fun v => G (.val (some v), _)) (sub_add (K := K) _ _)
      · dsimp only; rw [if_neg (fun h => c ((allowed_low t i r).1 h)), if_neg c]; rfl
  · rintro ⟨u, t, s⟩ q G
    refine Eq.trans ?_ (E_wrap _ _ _ _ _ _).symm
    rcases q with e | ((_ | ⟨i, r⟩) | a)
    · exact e.elim
    · refine (E_map2 _ _ _ _).trans ((box_log _ _ _ _ _).trans ?_)
      refine Eq.trans ?_ ((E_run_map _ _ _ _ _).trans ((adv_net _ S _ _ _).trans (box_log (affBox K cor Q) S.hon t s _))).symm
      rfl
    · refine (E_map2 _ _ _ _).trans ((box_allow _ _ _ _ _ _ _).trans ?_)
      simp only [simAff]
      by_cases c : r = low K r.lab
      · rw [if_pos c]
        refine Eq.trans ?_ ((E_run_map _ _ _ _ _).trans ((adv_net _ S _ _ _).trans
          (box_allow (affBox K cor Q) S.hon t s i r.lab _))).symm
        obtain ⟨r, rfl⟩ : ∃ r', r = low K r' := ⟨_, c⟩
        by_cases d : t.Asked i r ∧ ∀ j ∈ r.W, cor j = false → t.Asked j r
        · refine (if_pos ⟨(asked_low t i r).2 d.1, fun j hj hc => (asked_low t j r).2 (d.2 j hj hc)⟩).trans ?_
          exact Eq.trans rfl (if_pos d).symm
        · refine (if_neg fun h => d ⟨(asked_low t i r).1 h.1, fun j hj hc => (asked_low t j r).1 (h.2 j hj hc)⟩).trans ?_
          exact Eq.trans rfl (if_neg d).symm
      · rw [if_neg c]; rw [E_ret]; exact if_neg fun h => c (asked_form h.1)
    · refine (E_map2 _ _ _ _).trans ?_
      refine Eq.trans ?_ ((E_run_map _ _ _ _ _).trans (adv_src _ S a t s _)).symm
      rfl

theorem affine_of {δ : Rat} {A' C' : Type} {cor : Pt → Bool} {Q : List Pt → Prop} {S : Src Pt Pb X A C}
    {R : Res (BH Pt (Req Pt L X O) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((box (linBox K cor Q)).on S)) :
    Realizes δ ((affine K).on R) ((σ.right Empty Empty).comp (simAff K A C)) ((box (affBox K cor Q)).on S) :=
  (h.serial _ (affine_realizes K cor Q S)).mono (by grind)

def HP.map {HX HY α β : Type} (f : α → β) : HP HX HY α → HP HX HY β
  | .ret a => .ret (f a)
  | .ask x k => .ask x fun y => HP.map f (k y)
/-- Every value that the computation may return has the property p. -/
def HP.All {HX HY α : Type} (p : α → Prop) : HP HX HY α → Prop
  | .ret a => p a
  | .ask _ k => ∀ y, HP.All p (k y)
variable {In Sl HX HY : Type}
def Maps (Γ : Prg Pt Pb In Sl X O HX HY) (adm : List Nat → ((Nat → X) → O) → Prop) : Prop :=
  ∀ a p m vs, HP.All (fun o => ∀ φ, o = some φ → adm (Γ.G a) φ) (Γ.next a p m vs)

end Frm.Key
