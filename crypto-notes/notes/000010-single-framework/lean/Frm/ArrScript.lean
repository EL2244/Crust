import Frm.ArrFair
import Frm.EvTwo
import Frm.SumBase
import Frm.KeyAff
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C A' C' H B α σ : Type}

/-- What a distinguisher obtains from I without stopping it, it obtains from R through the network. -/
theorem obtains {I : Res H B A C} {R : Res H B A' C'} {net : Simu A C A' C'} (h : Realizes 0 I net R)
    {T : Prog (H ⊕ A) (B ⊕ C) α} (hT : (T.out I.sys).mass = 1) (g : α → Rat) (hg : Test g) :
    ((net.absorb T).out R.sys).E g = (T.out I.sys).E g := by
  have a := h α T g hg
  have b := Ev.le_back h hT g hg
  rw [Rat.add_zero, out_absorb] at a b
  exact Rat.le_antisymm b a

abbrev AQ (Pt Pb In Sl O HX A : Type) := SH Pt In HX ⊕ (Call Pt Pb In Sl O ⊕ (A ⊕ HX))
abbrev AB (Pb O HY C : Type) := SB Pb HY ⊕ (List O ⊕ (C ⊕ HY))
def approveAll : List (Appr Pt In) → Prog (AQ Pt Pb In Sl O HX A) (AB Pb O HY C) Unit
  | [] => .ret ()
  | x :: l => .ask (.inl (.approve x)) fun _ => approveAll l
/-- Prepare the source by U, which returns the public data p of the slot, give the approvals l, and run the session q p. -/
def script (U : Prog A C (List Pb)) (l : List (Appr Pt In)) (q : List Pb → Call Pt Pb In Sl O) :
    Prog (AQ Pt Pb In Sl O HX A) (AB Pb O HY C) (List O) :=
  (inR (inR (inL U))).bind fun p => (approveAll l).bind fun _ => .ask (.inr (.inl (q p))) fun b => match b with
    | .inr (.inl vs) => .ret vs
    | _ => Prog.fail
/-- In the state s the parties V read the records G, with the contents rc. -/
def Hold (st : Step σ (Pt × Nat) (Option (Pb × X))) (s : σ) (V : List Pt) (G : List Nat) (rc : Nat → Pb × X) : Prop :=
  ∀ i ∈ V, ∀ g ∈ G, st s (i, g) = .pure (some (rc g), s)

def Agrees (c : Cache Pb X) (rc : Nat → Pb × X) : Prop := ∀ g z, c g = some z → z = rc g
theorem Agrees.keep {c : Cache Pb X} {rc} (h : Agrees c rc) (g : Nat) : Agrees (c.keep g (rc g)) rc := fun g' z e => by
  unfold Cache.keep at e; split at e
  · exact h _ _ e
  · by_cases k : g' = g
    · subst k; rw [put_self] at e; exact (Option.some.inj e).symm
    · rw [put_ne _ _ k] at e; exact h _ _ e
theorem readAll_hold {st : Step σ (Pt × Nat) (Option (Pb × X))} {s rc} (i : Pt) : ∀ (G : List Nat) (c : Cache Pb X),
    (∀ g ∈ G, st s (i, g) = .pure (some (rc g), s)) → Agrees c rc → ∃ c', Agrees c' rc ∧ CExt c c' ∧
      (∀ g ∈ G, (c' g).isSome) ∧ ∀ F, ((readAll i G c).run st s).E F = F ((true, c'), s)
  | [], c, _, a => ⟨c, a, CExt.refl c, nofun, fun F => E_ret ..⟩
  | g :: G, c, h, a => by
    obtain ⟨c', a', e, k, r⟩ := readAll_hold i G (c.keep g (rc g)) (fun x m => h x (List.mem_cons_of_mem _ m)) (a.keep g)
    have sg := keep_some c g (rc g)
    refine ⟨c', a', (Run.keep_ext c g _).trans e, fun x m => ?_, fun F => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 sg; rw [e _ _ hz]; rfl
      · exact k x m
    · simp only [readAll, read1, E_run_bind, E_ask, h g List.mem_cons_self, E_pure, E_ret, Option.isSome_map, sg, if_true, r]
theorem loadAll_hold {st : Step σ (Pt × Nat) (Option (Pb × X))} {s rc} {G : List Nat} : ∀ (V : List Pt) (c : Cache Pb X),
    Hold st s V G rc → Agrees c rc → ∃ c', Agrees c' rc ∧ CExt c c' ∧ (V ≠ [] → ∀ g ∈ G, (c' g).isSome) ∧
      ∀ F, ((loadAll G V c).run st s).E F = F ((true, c'), s)
  | [], c, _, a => ⟨c, a, CExt.refl c, fun h => absurd rfl h, fun F => E_ret ..⟩
  | i :: V, c, h, a => by
    obtain ⟨c₁, a₁, e₁, k₁, r₁⟩ := readAll_hold i G c (h i List.mem_cons_self) a
    obtain ⟨c₂, a₂, e₂, -, r₂⟩ := loadAll_hold V c₁ (fun j m => h j (List.mem_cons_of_mem _ m)) a₁
    refine ⟨c₂, a₂, e₁.trans e₂, fun _ g m => ?_, fun F => by simp only [loadAll, E_run_bind, r₁, if_true, r₂]⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (k₁ g m); rw [e₂ _ _ hz]; rfl
theorem pubs_agree {c : Cache Pb X} {rc} (a : Agrees c rc) : ∀ G : List Nat, (∀ g ∈ G, (c g).isSome) →
    pubs c G = some (G.map fun g => (rc g).1)
  | [], _ => rfl
  | g :: G, h => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (h g List.mem_cons_self)
    simp only [pubs, hz, Option.bind_some, pubs_agree a G fun x m => h x (List.mem_cons_of_mem _ m), Option.map_some,
      List.map_cons, a g z hz]
theorem trace_congr {Γ : Prg Pt Pb In Sl X O HX HY} (h : Key.Maps Γ fun G φ => ∀ u v, (∀ g ∈ G, u g = v g) → φ u = φ v)
    (a p m) {u v : Nat → X} (e : ∀ g ∈ Γ.G a, u g = v g) : ∀ d vs, Std.trace Γ a p m u d vs = Std.trace Γ a p m v d vs
  | 0, _ => rfl
  | d + 1, vs => by
    have := h a p m vs
    simp only [Std.trace]
    generalize Γ.next a p m vs = n at this
    induction n with
    | ret o => cases o with
      | none => rfl
      | some φ => simp only [Std.hbind]; rw [this φ rfl u v e]; exact trace_congr h a p m e d _
    | ask x k ih => simp only [Std.hbind]; exact congrArg _ (funext fun y => ih y (this y))

variable {Γ : Prg Pt Pb In Sl X O HX HY} {cor : Pt → Bool} {ρ : Rule Pt Pb In Sl O} {x0 : X} {uY : List HY} {S : Src Pt Pb X A C}
theorem run_approve (l : List (Appr Pt In)) (t : ASt Pt Pb In Sl X) (z) (F) :
    ((approveAll l).run (sessions Γ cor ρ x0 uY S).sys.step (t, z)).E F = F ((), ({ t with appr := l.reverse ++ t.appr }, z)) := by
  induction l generalizing t with
  | nil => exact E_ret ..
  | cons x l ih =>
    refine (E_ask ..).trans ((sys_inl ..).trans ((E_wrap ..).trans ((E_ret ..).trans ((ih _).trans ?_))))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem run_call (t : ASt Pt Pb In Sl X) (z) (c : Call Pt Pb In Sl O) (G) :
    ((sessions Γ cor ρ x0 uY S).sys.step (t, z) (.inr (.inl c))).E G =
      (((auto Γ cor ρ x0).net t c).run (S.par (oracle uY)).hon z).E fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) :=
  (E_map ..).trans ((E_map (fun r : List O × (ASt Pt Pb In Sl X × (S.σ × Table HX HY)) => ((Sum.inl r.1 : List O ⊕ (C ⊕ HY)), r.2))
    (wrap (auto Γ cor ρ x0).net (S.par (oracle uY)).hon (t, z) c) fun x => G (.inr x.1, x.2)).trans (E_wrap ..))
/-- **The machine runs.** If after U the honest members of the session hold the records, with contents rc, and the rule lets the
session run on the approvals l, the script returns the values of the maps of Γ on these contents if the rule accepts them, and
stops otherwise. -/
theorem sessions_run (hΓ : Key.Maps Γ fun G φ => ∀ u v, (∀ g ∈ G, u g = v g) → φ u = φ v) (U : Prog A C (List Pb))
    (l : List (Appr Pt In)) (q : List Pb → Call Pt Pb In Sl O) (rc : S.σ → Nat → Pb × X)
    (h : ∀ r, (S.init.bind (U.run S.adv)).Supp r → let c := q r.1
      Hold S.hon r.2 (honest cor c.V) (Γ.G c.a) (rc r.2) ∧ c.p = (Γ.G c.a).map (fun g => (rc r.2 g).1) ∧ honest cor c.V ≠ [] ∧
      ρ.may c l.reverse ∧ Within ρ.cap ((honest cor c.V).length * (c.d + 1))) (F : List O → Rat) :
    ((script U l q).out (sessions Γ cor ρ x0 uY S).sys).E F = (S.init.bind (U.run S.adv)).E fun r =>
      ((Std.trace Γ (q r.1).a (q r.1).p (q r.1).m (fun g => (rc r.2 g).2) (q r.1).d []).prog.run (lazy uY) []).E fun x =>
        if ρ.ends (q r.1) x.1 then F x.1 else 0 := by
  have i0 : ∀ G : ASt Pt Pb In Sl X × (S.σ × Table HX HY) → Rat,
      (sessions Γ cor ρ x0 uY S).init.E G = S.init.E fun s => G ({}, (s, [])) := fun G => by
    refine (E_map ..).trans ((E_bind ..).trans (E_congr _ fun s => (E_map ..).trans (E_pure ..)))
  have u : ∀ s (G : List Pb × (ASt Pt Pb In Sl X × (S.σ × Table HX HY)) → Rat),
      ((inR (inR (inL U))).run (sessions Γ cor ρ x0 uY S).sys.step ({}, (s, []))).E G =
        (U.run S.adv s).E fun r => G (r.1, ({}, (r.2, []))) := fun s G =>
    (run_inR ..).trans ((E_inR (st := (sessions Γ cor ρ x0 uY S).adv) (s1 := (S.par (oracle uY)).adv) (fun z => ({}, z))
      (fun _ _ _ => E_map ..) _ (s, []) G).trans
      (E_inL (st := (S.par (oracle uY)).adv) (s1 := S.adv) (fun z => (z, [])) (fun _ _ _ => E_map ..) U s _))
  refine (E_out ..).trans ((i0 _).trans ?_)
  refine (E_congr _ fun s => (E_run_bind ..).trans (u s _)).trans ((E_bind S.init (U.run S.adv) _).symm.trans ?_)
  refine E_congr_supp fun r hr => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := h r hr
  obtain ⟨c, a, -, k, ld⟩ := loadAll_hold _ (fun _ => none) h1 nofun
  have pb := pubs_agree a _ (k h3)
  have tc := trace_congr hΓ (q r.1).a (q r.1).p (q r.1).m (u := c.val x0) (v := fun g => (rc r.2 g).2) (fun g m => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (k h3 g m)
    simp only [Cache.val, hz, Option.map_some, Option.getD_some, a g z hz]) (q r.1).d []
  refine (E_run_bind ..).trans <| (run_approve ..).trans ((E_ask ..).trans ((run_call ..).trans ?_))
  simp only [auto, List.append_nil, Nat.zero_add]
  rw [if_pos ⟨List.not_mem_nil, h3, h4, h5⟩]
  refine (E_run_bind ..).trans <| (E_inL (st := (S.par (oracle uY)).hon) (s1 := S.hon) (fun z => (z, [])) (fun _ _ _ => E_map ..) _ r.2 _).trans ?_
  refine (ld _).trans ?_
  dsimp only
  rw [if_pos ⟨rfl, h2 ▸ pb⟩, tc]
  refine (E_run_bind ..).trans <| (E_inR (st := (S.par (oracle uY)).hon) (s1 := lazy uY) (fun z => (r.2, z)) (fun _ _ _ => E_map ..) _ [] _).trans ?_
  generalize Std.trace Γ _ _ _ _ _ [] = T
  generalize ([] : Table HX HY) = τ
  induction T generalizing τ with
  | ret vs =>
    simp only [HP.prog, E_ret]
    split
    · exact (E_ret ..).trans (E_ret ..)
    · exact E_run_fail ..
  | ask x k ih => simp only [HP.prog, E_ask]; exact E_congr _ fun y => ih y.1 _

end Frm.Arr
