import Frm.ArrTrace
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Std
section
variable {Pt Pb Pp In X Out HX HY : Type}
/-- Read the public key and give the key to the parties V. -/
def handKey (V : List Pt) : Prog (SA Pt) (Pb ⊕ Bool) (List Pb) :=
  .ask .pub fun k => match k with
    | .inl k => (askAll .give V).map fun _ => [k]
    | _ => Prog.fail
theorem run_handKey {gen : Dist X} {pub : X → Pb} {D mk n} (V : List Pt) :
    Eqv ((stdSrc gen pub D mk n).init.bind ((handKey V).run (stdSrc gen pub D mk n).adv))
      (gen.map fun k => ([pub k], ({ k := k, given := V.reverse ++ [] } : SSt Pt X))) := fun F =>
  (E_bind ..).trans ((E_map (fun k => ({ k := k } : SSt Pt X)) gen _).trans (Eq.trans (E_congr _ fun k =>
    (E_ask ..).trans ((E_pure ..).trans ((E_run_map ..).trans (run_give ..)))) (E_map ..).symm))

/-- Read the public key, give the key to the parties V, draw presignature g for the set H, and hand it to V. -/
def preparePre (mk : List Pt → Pp → Pb) (g : Nat) (H V : List Pt) : Prog (SA Pt) (Pre.SC Pb Pp) (List Pb) :=
  .ask .pub fun k => (askAll .give V).bind fun _ => .ask (.new g H) fun r => match k, r with
    | .pub k, .part (some r) => (askAll (.hand g) V).map fun _ => [k, mk H r]
    | _, _ => Prog.fail
variable {F : Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {n g : Nat}
theorem pre_give (V : List Pt) (s : Pre.PSt Pt Pp X) (G) : ((askAll .give V).run (Pre.preSrc F mk n).adv s).E G =
    G ((), { s with given := V.reverse ++ s.given }) := by
  induction V generalizing s with
  | nil => exact E_ret ..
  | cons i V ih =>
    refine (E_ask ..).trans ((E_pure ..).trans ((ih _).trans ?_))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem pre_hand {H : List Pt} {x : Pp × X} (V : List Pt) (h : V ⊆ H) (s : Pre.PSt Pt Pp X) (hs : s.slot g = some (H, x)) (G) :
    ((askAll (.hand g) V).run (Pre.preSrc F mk n).adv s).E G = G ((), { s with handed := (V.map (g, ·)).reverse ++ s.handed }) := by
  induction V generalizing s with
  | nil => exact E_ret ..
  | cons i V ih =>
    refine (E_ask ..).trans ?_
    simp only [Pre.preSrc]
    rw [if_pos ⟨_, hs, h List.mem_cons_self⟩]
    refine (E_pure ..).trans ((ih (fun _ m => h (List.mem_cons_of_mem _ m)) { s with handed := (g, i) :: s.handed } hs).trans ?_)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; rfl
noncomputable def preparedPre (g : Nat) (H V : List Pt) (k : X) (x : Pp × X) : Pre.PSt Pt Pp X :=
  ⟨k, V.reverse ++ [], put (fun _ => none) g (some (H, x)), (V.map (g, ·)).reverse ++ []⟩
theorem run_preparePre (hg : g < n) {H V : List Pt} (h : V ⊆ H) :
    Eqv ((Pre.preSrc F mk n).init.bind ((preparePre mk g H V).run (Pre.preSrc F mk n).adv))
      (F.gen.bind fun k => (F.pre (F.leaf g k)).map fun x => ([F.pub k, mk H x.1], preparedPre g H V k x)) := fun G => by
  refine (E_bind ..).trans ((E_map (fun k => ({ k := k } : Pre.PSt Pt Pp X)) F.gen _).trans (Eq.trans ?_ (E_bind ..).symm))
  refine E_congr _ fun k => (E_ask ..).trans ((E_pure ..).trans ((E_run_bind ..).trans ((pre_give ..).trans ((E_ask ..).trans ?_))))
  simp only [Pre.preSrc]
  rw [if_pos ⟨hg, trivial⟩]
  refine (E_map ..).trans (Eq.trans ?_ (E_map ..).symm)
  exact E_congr _ fun x => (E_run_map ..).trans (pre_hand (F := F) (mk := mk) (x := x) V h _ (put_self (fun _ => none) g (some (H, x))) _)
end

variable {K Pb Pp In Sl X O Out HX HY : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O}
  {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} {G : a.form = .gated → Gate a K In Sl X O E.pad} {s : Sl} {H W V : List (Fin a.N)}
  (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ) (hU : uY ≠ []) (hW : Sets a H W V) (m : In) {d : Nat} (hd : 0 < d)
  (said : List O → O) (hc : Within (cap a) ((honest (cor a w) V).length * (d + 1))) (hE : E.Total)
  (h1 : ∀ e, OneGate Γ (G e).kind (G e).at') {u : List X} (hu : ∀ x, x ∈ u) {uM : ∀ h, List (X × (G h).M)} (hM : ∀ h x, x ∈ uM h)
include hv hΓ hU hW hd hc hE h1 hu hM
/-- **Trace for a slot that names the key only: the session obtains the values from the generated key whenever its
claims are true.** -/
theorem trace_key {gen : Dist X} {pub : X → Pb} {D mk n} (hk : gen.mass = 1) (hs : Γ.G s = [0])
    (hH : ∀ k, gen.Supp k → Γ.W s [pub k] = some H) (hG : ∀ k, gen.Supp k → Covered G Γ ⟨s, [pub k], m, W, V, d, said⟩) :
    ObtainsIf (fullDealt a w E Γ uY _ (Dl.stdBorn gen pub D mk n) u G uM) (session w (handKey (honest (cor a w) V)) s W V m d said)
      (values Γ uY (gen.map fun k => ([pub k], fun _ => k)) s m d) (Kept G said) := by
  have e := run_handKey (gen := gen) (pub := pub) (D := D) (mk := mk) (n := n) (honest (cor a w) V)
  refine (session_opens hv hΓ hU hW m hd said hc (complete_dealt hv _ hu hM hE hΓ h1) _ (fun s : SSt _ X => fun _ => (pub s.k, s.k))
    ((e _).trans ((Unif.map_mass _ _).trans hk)) fun r hr => ?_).congr m fun F => (E_map ..).trans ((e _).trans (by simp only [E_map]))
  obtain ⟨k, c, rfl⟩ := supp_map (supp_eqv e hr)
  refine ⟨fun i hi j hj => ?_, by simp only [hs, List.map_cons, List.map_nil], hH k c, hG k c⟩
  simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hj
  subst hj; simp [stdSrc, hi]
/-- **Trace on the source with presignatures: the session obtains the values from the key and presignature g whenever its
claims are true.** -/
theorem trace_pre {F : Pre.Two X Pb Pp In Out HX HY} {mk : List (Fin a.N) → Pp → Pb} {n g : Nat} (hk : F.gen.mass = 1)
    (hD : ∀ k, F.gen.Supp k → (F.pre (F.leaf g k)).mass = 1) (hg : g < n) (hs : Γ.G s = [0, g + 1])
    (hH : ∀ k z, F.gen.Supp k → (F.pre (F.leaf g k)).Supp z → Γ.W s [F.pub k, mk H z.1] = some H)
    (hG : ∀ k z, F.gen.Supp k → (F.pre (F.leaf g k)).Supp z → Covered G Γ ⟨s, [F.pub k, mk H z.1], m, W, V, d, said⟩) :
    ObtainsIf (fullDealt a w E Γ uY _ (Dl.preBorn F mk n) u G uM) (session w (preparePre mk g H (honest (cor a w) V)) s W V m d said)
      (values Γ uY (F.gen.bind fun k => (F.pre (F.leaf g k)).map fun x => ([F.pub k, mk H x.1], two k x.2)) s m d) (Kept G said) := by
  let rc : Pre.PSt (Fin a.N) Pp X → Nat → Pb × X := fun s j => match j with
    | 0 => (F.pub s.k, s.k)
    | _ + 1 => ((s.slot g).map fun z => (mk H z.2.1, z.2.2)).getD (F.pub s.k, s.k)
  have tw : ∀ k x, (fun j => (rc (preparedPre g H (honest (cor a w) V) k x) j).2) = two k x.2 := fun k x => funext fun j => by
    cases j <;> simp only [rc, preparedPre, two, put_self, Option.map_some, Option.getD_some]
  have e := run_preparePre (F := F) (mk := mk) hg fun _ x => hW.sub (mem_honest.1 x : _ ∧ cor a w _ = false).1
  refine (session_opens hv hΓ hU hW m hd said hc (complete_dealt hv _ hu hM hE hΓ h1) _ rc
    ((e _).trans (mass_bind_supp hk fun k c => (Unif.map_mass _ _).trans (hD k c))) fun r hr => ?_).congr m fun F =>
      (E_map ..).trans ((e _).trans (by simp only [E_bind, E_map, tw]))
  obtain ⟨k, c, hr⟩ := supp_bind (supp_eqv e hr)
  obtain ⟨x, c', rfl⟩ := supp_map hr
  refine ⟨fun i hi j hj => ?_, by simp only [hs, List.map_cons, List.map_nil, rc, preparedPre, put_self, Option.map_some,
    Option.getD_some], hH k x c c', hG k x c c'⟩
  simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> simp [Pre.preSrc, preparedPre, rc, put_self, hi]

end Frm.Arr
