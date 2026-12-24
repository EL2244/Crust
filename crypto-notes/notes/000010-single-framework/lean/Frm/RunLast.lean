import Frm.ArrRunEchoMain
import Frm.MacServeBare
import Frm.RunMain
namespace Frm.Last
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Arr Frm.Lss
variable {Pt Pb L In Sl X O HX HY A C σ α : Type}

/-- R, but the requests outside V are never delivered to a party. -/
noncomputable def mute (V : Req Pt L X O → Prop) (R : Res (BH Pt L X O) (BB Pb O) A C) : Res (BH Pt L X O) (BB Pb O) A C :=
  { R with hon := fun s q => match q with
    | .get i r => if V r then R.hon s (.get i r) else .pure (.val none, s)
    | q => R.hon s q }

section
variable {Γ : Prg Pt Pb In Sl X O HX HY} {st st' : Step σ (RH Pt In Sl X O HX) (BB Pb O ⊕ HY)}
  (e : ∀ s q G, (∀ i r, q ≠ .inl (.get i r)) → (st s q).E G = (st' s q).E G)
include e
theorem same_inR (U : Prog HX HY α) : ∀ s G, ((inR U).run st s).E G = ((inR U).run st' s).E G := by
  induction U with
  | ret x => intro s G; simp only [inR, E_ret]
  | ask x k ih =>
    intro s G; simp only [inR, E_ask]; rw [e _ _ _ fun _ _ x => by cases x]
    exact E_congr _ fun r => by cases r.1 <;> simp only [E_run_fail, ih]
  | coin d k ih => intro s G; simp only [inR, E_coin, ih]
theorem same_infos (i : Pt) : ∀ l s G, ((infos i l).run st s).E G = ((infos i l).run st' s).E G
  | [], _, _ => by simp only [infos, E_ret]
  | g :: l, s, G => by
    simp only [infos, E_ask]; rw [e _ _ _ fun _ _ x => by cases x]
    refine E_congr _ fun r => ?_
    split <;> simp only [E_run_map, E_ret, same_infos i l]
/-- A party waits, in an allowed set, for the echo or for the value after those that it has. -/
def Good (once : Bool) (ok : List Pt → Prop) (x : Phase Pt Pb In Sl X O) : Prop :=
  ∀ p m vs r, x = .wait p m vs r → ok r.W ∧ (r.lab.2.2 = 0 ∧ once = true ∨ r.lab.2.2 = vs.length + 1)
theorem le_advance {ok} (i a p) {W} (w : ok W) (m vs s) {f f'} (h : ∀ x t, Good Γ.once ok x → f (x, t) ≤ f' (x, t)) :
    ((advance Γ i a p W m vs).run st s).E f ≤ ((advance Γ i a p W m vs).run st' s).E f' := by
  rw [advance, E_run_bind, E_run_bind, same_inR e]
  refine E_mono _ fun ⟨o, t⟩ => ?_
  cases o with
  | none => simp only [E_ret]; exact h _ _ nofun
  | some φ =>
    simp only [E_run_map, opn, E_ask, E_ret]; rw [e _ _ _ fun _ _ x => by cases x]
    exact E_mono _ fun _ => h _ _ fun _ _ _ _ x => by cases x; exact ⟨w, .inr rfl⟩
end

variable {Γ : Prg Pt Pb In Sl X O HX HY} {V : Req Pt (Lab Sl In) X O → Prop} {once : Bool} {ok : List Pt → Prop}
/-- V holds for the requests before the step d among allowed sets, the echo included if there is one. -/
def Before (d : Nat) (once : Bool) (ok : List Pt → Prop) (V : Req Pt (Lab Sl In) X O → Prop) : Prop :=
  ∀ r, ok r.W → r.lab.2.2 < d → once = true ∨ 0 < r.lab.2.2 → V r
def Near (once : Bool) (ok : List Pt → Prop) (V : Req Pt (Lab Sl In) X O → Prop) (s s' : PSt Pt Pb In Sl X O) : Prop := s.appr = s'.appr ∧ ∀ k,
  (s.ph k = s'.ph k ∧ Good once ok (s.ph k)) ∨ (s.ph k = .done ∧ ∃ p m vs r, s'.ph k = .wait p m vs r ∧ ¬ V r)
theorem Near.put {s s' : PSt Pt Pb In Sl X O} (h : Near once ok V s s') (k) {x} (g : Good once ok x) :
    Near once ok V { s with ph := put s.ph k x } { s' with ph := put s'.ph k x } := ⟨h.1, fun j => by
  by_cases c : j = k
  · subst c; simp only [put_self]; exact .inl ⟨trivial, g⟩
  · simp only [put_ne _ _ c]; exact h.2 j⟩
theorem near_put {ps ps' : Pt → PSt Pt Pb In Sl X O} (n : ∀ j, Near once ok V (ps j) (ps' j)) (i) {t t'} (h : Near once ok V t t') (j) :
    Near once ok V (put ps i t j) (put ps' i t' j) := by
  by_cases c : j = i
  · subst c; simp only [put_self]; exact h
  · simp only [put_ne _ _ c]; exact n j
section
variable {d : Nat} {P : Pol Pt} (hd : ∀ a p m vs, d ≤ vs.length → Γ.next a p m vs = .ret none) (pos : 0 < d)
    (hV : Before d Γ.once P.ok V) {st st' : Step σ (RH Pt In Sl X O HX) (BB Pb O ⊕ HY)}
    (e : ∀ s q G, (∀ i r, q ≠ .inl (.get i r)) → (st s q).E G = (st' s q).E G)
    (g : ∀ s i r, ∃ o, ∀ G, (st s (.inl (.get i r))).E G = G (.inl (.val o), s) ∧
      (st' s (.inl (.get i r))).E G = G (.inl (.val (if V r then o else none)), s))
include hd pos hV e g
theorem le_party (i) {s s'} (h : Near Γ.once P.ok V s s') (x z) {f f'} (hf : ∀ t t' y, Near Γ.once P.ok V t t' → f (t, y) ≤ f' (t', y)) :
    ((party Γ P.ok i s x).run st z).E f ≤ ((party Γ P.ok i s' x).run st' z).E f' := by
  cases x with
  | begin a m =>
    simp only [party]
    rcases h.2 (Γ.name a m) with ⟨u, _⟩ | ⟨u, _, _, _, _, v, _⟩
    · rw [← u, ← h.1]; split
      · rw [E_run_bind, E_run_bind, same_infos e]
        refine E_mono _ fun ⟨o, t⟩ => ?_
        dsimp only; split
        · split
          · next w =>
            rw [E_run_map, E_run_map]; split
            · next on =>
              simp only [E_run_map, opn, E_ask, E_ret]; rw [e _ _ _ fun _ _ x => by cases x]
              exact E_mono _ fun _ => hf _ _ _ (h.1 ▸ h.put (Γ.name a m) fun _ _ _ _ x => by cases x; exact ⟨w.1, .inl ⟨rfl, on⟩⟩)
            · exact le_advance e _ _ _ w.1 _ _ _ fun _ _ y => hf _ _ _ (h.1 ▸ h.put (Γ.name a m) y)
          · simp only [E_ret]; exact hf _ _ _ h
        · simp only [E_ret]; exact hf _ _ _ h
      · simp only [E_ret]; exact hf _ _ _ h
    · simp only [u, v, E_ret]; exact hf _ _ _ h
  | next a m =>
    simp only [party]
    rcases h.2 (Γ.name a m) with ⟨u, w⟩ | ⟨u, _, _, _, r, v, n⟩
    · rw [← u]; split
      · next p m' vs r y =>
        obtain ⟨o, g⟩ := g z i r
        rw [E_ask, E_ask, (g _).1, (g _).2]
        by_cases c : V r
        · rw [if_pos c]
          cases o with
          | none => simp only [E_ret]; exact hf _ _ _ h
          | some v =>
            simp only [E_run_map]
            exact le_advance e _ _ _ (w _ _ _ _ y).1 _ _ _ fun _ _ y => hf _ _ _ (h.put (Γ.name a m) y)
        · rw [if_neg c]
          cases o with
          | none => simp only [E_ret]; exact hf _ _ _ h
          | some v =>
            obtain ⟨j, k⟩ := w _ _ _ _ y
            have l : d ≤ r.lab.2.2 := Nat.le_of_not_lt fun x => c (hV r j x (k.imp (·.2) (by omega)))
            have k := k.resolve_left (by omega)
            simp only [E_run_map, advance, if_neg (show ¬ r.lab.2.2 = 0 by omega), hd a p m' (vs ++ [v]) (by simp; omega),
              HP.prog, inR, Prog.bind, E_ret]
            refine hf _ _ _ ⟨h.1, fun j => ?_⟩
            by_cases x : j = Γ.name a m
            · subst x; simp only [put_self]; exact .inr ⟨trivial, _, _, _, _, u ▸ y, c⟩
            · simp only [put_ne _ _ x]; exact h.2 j
      · simp only [E_ret]; exact hf _ _ _ h
    · obtain ⟨o, g⟩ := g z i r
      simp only [u, v, E_ret, E_ask, (g _).2, if_neg n]; exact hf _ _ _ h

theorem le_net {ps ps' : Pt → PSt Pt Pb In Sl X O} (n : ∀ j, Near Γ.once P.ok V (ps j) (ps' j)) (i x z) {f f'}
    (hf : ∀ t t' y, (∀ j, Near Γ.once P.ok V (t j) (t' j)) → f (((), t), y) ≤ f' (((), t'), y)) :
    (((Frm.run Γ P).net ps (i, x)).run st z).E f ≤ (((Frm.run Γ P).net ps' (i, x)).run st' z).E f' := by
  simp only [Frm.run]; split
  · exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf _ _ _ n)
  · exact le2 (E_run_map _ _ _ _ _) (E_run_map _ _ _ _ _)
      (le_party hd pos hV e g _ (n i) x z fun t t' y h => hf _ _ _ (near_put n i h))
end
/-- The parties lose nothing that shows if the requests from the step d on are not delivered to them. -/
theorem scheme_mute {d : Nat} {P : Pol Pt} (hd : ∀ a p m vs, d ≤ vs.length → Γ.next a p m vs = .ret none) (pos : 0 < d)
    (hV : Before d Γ.once P.ok V) (uY : List HY) (R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C)
    (g : ∀ s i r, ∃ o, ∀ G, (R.hon s (.get i r)).E G = G (.val o, s)) : Le 0 (scheme Γ P uY R) (scheme Γ P uY (mute V R)) := by
  have e : ∀ s q G, (∀ i r, q ≠ .inl (.get i r)) →
      ((R.par (oracle (HX := HX) uY)).hon s q).E G = (((mute V R).par (oracle uY)).hon s q).E G := fun s q G n => by
    rcases q with (_ | _ | _) | _ <;> first | rfl | exact absurd rfl (n _ _)
  refine Le.of_sim (R := scheme Γ P uY R) (R' := scheme Γ P uY (mute V R)) (fun s s' => s.2 = s'.2 ∧ ∀ i, Near Γ.once P.ok V (s.1 i) (s'.1 i))
    (fun f f' h _ => ?_) (fun ⟨ps, z⟩ ⟨ps', _⟩ q ⟨x, n⟩ f f' k _ => ?_) fun ⟨ps, z⟩ ⟨ps', _⟩ q ⟨x, n⟩ f f' k _ => ?_
  · exact le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun s => h _ _ ⟨rfl, fun _ => ⟨rfl, fun _ => .inl ⟨rfl, nofun⟩⟩⟩)
  · cases x
    refine le2 (E_wrap (Frm.run Γ P).hon (R.par (oracle uY)).hon ps z q f)
      (E_wrap (Frm.run Γ P).hon ((mute V R).par (oracle uY)).hon ps' z q f') ?_
    cases q with
    | hash x =>
      exact le2 ((E_run_map _ _ _ _ _).trans (same_inR e _ _ _)) (E_run_map _ _ _ _ _)
        (E_mono _ fun ⟨_, y⟩ => k _ (ps, y) (ps', y) ⟨rfl, n⟩)
    | key i =>
      exact le2 ((E_ask _ _ _ _ _).trans (e _ _ _ fun _ _ x => by cases x)) (E_ask _ _ _ _ _)
        (E_mono _ fun ⟨_, y⟩ => le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (k _ (ps, y) (ps', y) ⟨rfl, n⟩))
    | approve a =>
      refine le2 (E_ret _ _ _ _) (E_ret _ _ _ _) ?_
      exact k _ (_, z) (_, z) ⟨rfl, near_put n a.1 ⟨congrArg (a :: ·) (n _).1, (n _).2⟩⟩
  · cases x
    rcases q with ⟨i, x⟩ | q
    · refine le2 (on_l (Frm.run Γ P) _ ps z _ f) (on_l (Frm.run Γ P) ((mute V R).par (oracle uY)) ps' z _ f') ?_
      refine le_net hd pos hV e (fun s j r => ?_) n i x z fun t t' y h => k _ (t, y) (t', y) ⟨rfl, h⟩
      obtain ⟨o, g⟩ := g s.1 j r
      refine ⟨o, fun G => ⟨(E_map _ _ _).trans (g _), (E_map _ _ _).trans ?_⟩⟩
      show (if V r then R.hon s.1 (.get j r) else .pure (.val none, s.1)).E _ = _
      split
      · exact g _
      · exact E_pure _ _
    · exact le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun ⟨_, y⟩ => k _ (ps, y) (ps', y) ⟨rfl, n⟩)

/-- Pass on the request, without the list of its receivers. -/
def drop (Pt L X O A C : Type) : Simu ((Req Pt L X O × List Pt) ⊕ A) (O ⊕ C) (Req Pt L X O ⊕ A) (O ⊕ C) :=
  ⟨Unit, (), fun _ q => (call (q.map Prod.fst id)).map fun a => (a, ())⟩
abbrev Net (Pt Pb L X O : Type) := BSt Pt Pb L X O × Nat → Req Pt L X O → SP Pt Pb X (O × (BSt Pt Pb L X O × Nat))
noncomputable def mix (B : BoxPar Pt X O) (net : Net Pt Pb L X O) :
    Proto (BH Pt L X O) (BB Pb O) (Req Pt L X O) O (Pt × Nat) (Option (Pb × X)) := ⟨_, (⟨fun _ => none, [], []⟩, 0), fairH B, net⟩
def Hands (V : Req Pt L X O → Prop) (B : BoxPar Pt X O) (cap : Option Nat) (net : Net Pt Pb L X O) : Prop :=
  ∀ s r, honest B.cor r.W ≠ [] → (∀ j ∈ honest B.cor r.W, s.1.Asked j r) → Within cap (s.2 + (honest B.cor r.W).length) →
    ∃ n, n ≤ s.2 + (honest B.cor r.W).length ∧ net s r =
      .ret (r.fn (s.1.c.val B.x0), ({ s.1 with allowed := (getters B.cor V r).map (·, r) ++ s.1.allowed }, n))
theorem mute_fair {V : Req Pt L X O → Prop} (B : BoxPar Pt X O) (cap) (S : Src Pt Pb X A C) (net) (h : Hands V B cap net) :
    Realizes 0 (mute V ((fair B Late.whole cap).on S)) (drop Pt L X O A C)
      ((mix B net).on S) := by
  refine Le.of_sim (R := mute V ((fair B Late.whole cap).on S))
    (R' := (drop Pt L X O A C).on ((mix B net).on S))
    (fun s s' => s.2 = s'.2.2 ∧ s.1.1.c = s'.2.1.1.c ∧ s.1.1.log = s'.2.1.1.log ∧ s'.2.1.2 ≤ s.1.2 ∧
      ∀ i r, (i, r) ∈ s'.2.1.1.allowed ↔ V r ∧ (i, r) ∈ s.1.1.allowed)
    (fun f f' k _ => ?_) (fun ⟨⟨⟨c, l, a⟩, n⟩, z⟩ ⟨_, ⟨⟨_, _, a'⟩, n'⟩, _⟩ q ⟨x1, x2, x3, le, al⟩ f f' k _ => ?_)
    fun ⟨⟨⟨c, l, a⟩, n⟩, z⟩ ⟨_, ⟨⟨_, _, a'⟩, n'⟩, _⟩ q ⟨x1, x2, x3, le, al⟩ f f' k p => ?_
  · exact le2 (E_map _ _ _) ((E_map _ _ _).trans (E_map _ _ _)) (E_mono _ fun s => k _ _ ⟨rfl, rfl, rfl, Nat.le_refl _, by simp [fair, mix]⟩)
  · cases x1; cases x2; cases x3
    refine Run.leR ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)).symm ?_
    cases q with
    | info i g =>
      refine leL (E_wrap _ _ _ _ _ _) ?_
      simp only [fair, mix, fairH, bxH, box, E_run_map]; exact E_mono _ fun _ => k _ _ _ ⟨rfl, rfl, rfl, le, al⟩
    | opn i r =>
      refine leL (E_wrap _ _ _ _ _ _) ?_
      simp only [fair, mix, fairH, bxH, box]; split
      · simp only [E_run_map]; exact E_mono _ fun _ => k _ _ _ ⟨rfl, rfl, rfl, le, al⟩
      · simp only [E_run_map, E_ret]; exact k _ _ _ ⟨rfl, rfl, rfl, le, al⟩
    | get i r =>
      dsimp only at al
      simp only [mute]; split
      · next v =>
        refine leL (E_wrap _ _ _ _ _ _) ?_
        simp only [fair, mix, fairH, bxH, box, E_run_map, E_ret, al, v, true_and]; exact k _ _ _ ⟨rfl, rfl, rfl, le, al⟩
      · next v =>
        refine leL (E_pure _ _) ?_
        simp only [mix, fairH, bxH, box, E_run_map, E_ret, al, v, false_and, if_false]; exact k _ _ _ ⟨rfl, rfl, rfl, le, al⟩
  · cases x1; cases x2; cases x3
    refine Run.leR ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _))).symm ?_
    rcases q with ⟨r, W⟩ | q
    · refine le2 (on_l (fair B Late.whole cap) S _ z _ f) (on_l (mix B net) S _ z r _) ?_
      simp only [fair]; split
      · next y =>
        obtain ⟨-, w, y1, y2, y3⟩ := y
        cases w
        obtain ⟨m, u, v⟩ := h (⟨c, l, a'⟩, n') r y1 y2 fun q e => Nat.le_trans (Nat.add_le_add_right le _) (y3 q e)
        simp only [mix, v, E_ret]
        refine k _ _ _ ⟨rfl, rfl, rfl, Nat.le_trans u (Nat.add_le_add_right le _), fun i r' => ?_⟩
        dsimp only at al
        simp only [List.mem_append, List.mem_map, Prod.mk.injEq, al, getters]
        by_cases c : r = r'
        · subst c; by_cases v : V r <;> simp [v]
        · simp [c]
      · rw [E_run_fail]; exact E_nonneg _ fun _ => p _
    · exact le2 (E_map _ _ _) (on_r (mix B net) S _ z q _) (E_mono _ fun _ => k _ _ _ ⟨rfl, rfl, rfl, le, al⟩)

variable {P : Pol Pt} {B : BoxPar Pt X O} {ρ : Rule Pt Pb In Sl O} {uY : List HY} {S : Src Pt Pb X A C} {d : Nat} {A' C' : Type}
  {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {κ} {δ : Rat}
  (hc : B.cor = P.cor) (hm : Key.Maps Γ B.adm) (he : B.adm [] fun _ => Γ.o0) (hS : Still S)
  (hρ : ∀ q l, ρ.may q l → Echo.May Γ P B.Q q l) (hd : ∀ a p m vs, d ≤ vs.length → Γ.next a p m vs = .ret none) (pos : 0 < d)
  (hV : Before d Γ.once P.ok V)
include hc hm he hS hρ hd pos hV
theorem complete_of {net} (h : Hands V B ρ.cap net) (k : Realizes δ ((mix B net).on S) κ R) :
    Realizes δ (sessions Γ P.cor ρ B.x0 uY S)
      ((Echo.net Γ P.cor A C).comp ((((drop Pt _ X O A C).comp κ).left HX HY).right _ _)) (scheme Γ P uY R) := by
  have a := Le.realizes (scheme_mute hd pos hV uY ((fair B Late.whole ρ.cap).on S) fun s i r => ⟨_, fun G =>
    (E_wrap _ _ _ _ _ _).trans (by simp only [fair, box, E_run_map, E_ret]; rfl)⟩)
    ((((mute_fair (V := V) B ρ.cap S net h).trans k).parL (oracle uY)).under (Frm.run Γ P))
  exact ((Echo.echo_complete hc hm he hS hρ).trans a).mono (by grind)
/-- **Sessions complete with an unchecked last opening.** The program has depth d, and the layer R delivers the requests in V,
among them those before the step d, and gives the network the value of the others. Then the network obtains the values of
every session that the one machine runs. -/
theorem complete (cap : ρ.cap = none) (k : Realizes δ ((fairMixed B V).on S) κ R) :
    Realizes δ (sessions Γ P.cor ρ B.x0 uY S)
      ((Echo.net Γ P.cor A C).comp ((((drop Pt _ X O A C).comp κ).left HX HY).right _ _)) (scheme Γ P uY R) :=
  complete_of hc hm he hS hρ hd pos hV (fun s r a b _ => ⟨s.2, Nat.le_add_right _ _, if_pos ⟨a, b⟩⟩) k
/-- The same for a layer with at most n deliveries. -/
theorem complete_cap {n} (cap : ρ.cap = some n) (k : Realizes δ ((Mac.fairV B V n).on S) κ R) :
    Realizes δ (sessions Γ P.cor ρ B.x0 uY S)
      ((Echo.net Γ P.cor A C).comp ((((drop Pt _ X O A C).comp κ).left HX HY).right _ _)) (scheme Γ P uY R) :=
  complete_of hc hm he hS hρ hd pos hV (fun s r a b c =>
    have l : (getters B.cor V r).length ≤ (honest B.cor r.W).length := by unfold getters; split <;> simp
    ⟨_, Nat.add_le_add_left l _, if_pos ⟨a, b, Nat.le_trans (Nat.add_le_add_left l _) (c n cap)⟩⟩) k

omit hV in
/-- **Instance on a linear sharing.** The last opening is unchecked among any sets whose rows determine the secret. The earlier
ones, if there are any, are verified among sets whose honest rows determine it. -/
theorem lss_complete {R K : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K O] {M : Par Pt R K} {co Y} {Q₂ : List Pt → Prop}
    (cap : ρ.cap = none) (D : Deals M B.cor B.x0 S Y) (hQ : M.Quorum B.cor Q₂) (hL : Linear K B)
    (hco : ∀ W, B.Q W → ∃ c, (∀ j ∈ W, M.com j = c) ∧ M.Recovers c (Sum.allRows M W) (co W))
    (h₂ : Γ.once = true ∨ 1 < d → ∀ W, P.ok W → Q₂ W) :
    let V := fun r : Req Pt (Lab Sl In) X O => ¬ d ≤ r.lab.2.2 ∧ Q₂ r.W
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S)
      ((Echo.net Γ P.cor A C).comp ((((drop Pt _ X O A C).comp (combiner M co B.cor V A C)).left HX HY).right _ _))
      (scheme Γ P uY (engineV M B V Y)) :=
  complete hc hm he hS hρ hd pos (fun r o l k => ⟨Nat.not_le.2 l, h₂ (k.imp_right (by omega)) _ o⟩) cap
    (mixed_serves D (fun _ x _ e => hQ _ (e ▸ x.2)) hL hco)

omit hV in
/-- **Instance with MACs**, with any members corrupt: the openings before the step d are tested, the last one is not. -/
theorem mac_complete {R K A₂ C₂ : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K O] {M : Par Pt R K} {lam n : Nat} {Y own}
    {pass : A → Prog A₂ C₂ C} (cap : ρ.cap = some n) (D : Mac.Gives M B.cor B.x0 S Y own pass) (hM : M.Hides B.cor)
    (hQ : Mac.Sets M B.Q) (hL : Linear K B) {U : List Pt → Prop} (hU : ∀ W, P.ok W → U W) :
    let V := fun r : Req Pt (Lab Sl In) X O => ¬ d ≤ r.lab.2.2 ∧ U r.W
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S)
      ((Echo.net Γ P.cor A C).comp ((((drop Pt _ X O A C).comp (Mac.relayV M B.cor V own pass)).left HX HY).right _ _))
      (scheme Γ P uY (Mac.engineV M B lam n V Y)) :=
  complete_cap hc hm he hS hρ hd pos (fun _ o l _ => ⟨Nat.not_le.2 l, hU _ o⟩) cap (Mac.mixed_serves D hM hQ hL n)

end Frm.Last
