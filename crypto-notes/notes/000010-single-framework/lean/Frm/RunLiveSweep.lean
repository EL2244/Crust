import Frm.RunLiveLow
import Frm.RunRel
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run Frm.Ad
variable {Pt Pb In Sl X O HX HY A C Q Y σ α β : Type}

theorem supp_ev {uY : List HY} {τ : Table HX HY} {h : HP HX HY α} {o} (e : Std.ev τ h = some o) {x}
    (u : (h.prog.run (lazy uY) τ).Supp x) : x = (o, τ) := by
  have := eq_zero_of_E_le_zero (h.prog.run (lazy uY) τ) (f := fun y => ind (decide (y ≠ (o, τ)))) (fun _ => ind_nonneg _)
    (by rw [Std.run_ev e]; simp [ind]) x u
  refine Classical.byContradiction fun n => ?_
  simp [n, ind] at this

section sweep
variable {st : Step σ Q Y} {uY : List HY} {tb : σ → Table HX HY} {h : HP HX HY α} {f : Pt → Prog Q Y β} {b : β} {V : List Pt}
  {Glob : σ → Prop} {Pre : Pt → σ → Prop} {Post : α → Pt → σ → Prop} {Fr : Pt → σ → σ → Prop}
structure Sweep (st : Step σ Q Y) (uY : List HY) (tb : σ → Table HX HY) (h : HP HX HY α) (f : Pt → Prog Q Y β) (b : β) (V : List Pt)
    (Glob : σ → Prop) (Pre : Pt → σ → Prop) (Post : α → Pt → σ → Prop) (Fr : Pt → σ → σ → Prop) : Prop where
  step : ∀ i ∈ V, ∀ s, Glob s → Pre i s → Leads st (f i) s (h.prog.run (lazy uY) (tb s)) fun x y t =>
    y = b ∧ tb t = x.2 ∧ Glob t ∧ Post x.1 i t ∧ Fr i s t
  pre : ∀ i j s t, j ≠ i → Fr i s t → Pre j s → Pre j t
  post : ∀ o i j s t, j ≠ i → Fr i s t → Post o j s → Post o j t
theorem Sweep.tail (w : Sweep st uY tb h f b V Glob Pre Post Fr) {o} : ∀ (l : List Pt), l.Nodup → l ⊆ V → ∀ s, Glob s →
    (∀ i ∈ l, Pre i s) → Std.ev (tb s) h = some o → Sure st (each f l) s fun y t => y = l.map (fun _ => b) ∧ tb t = tb s ∧ Glob t ∧
      ∀ j, j ∈ l ∨ Post o j s → Post o j t
  | [], _, _, s, g, _, _ => .ret ⟨rfl, rfl, g, fun _ x => x.elim nofun id⟩
  | i :: l, n, v, s, g, p, e => by
    have n' := List.nodup_cons.1 n
    have one : Sure st (f i) s fun y t => y = b ∧ tb t = tb s ∧ Glob t ∧ Post o i t ∧ Fr i s t := fun F k z =>
      (w.step i (v List.mem_cons_self) s g (p i List.mem_cons_self) F (fun _ => k) fun x a t u r => by
        cases supp_ev e u; exact z a t r).trans (Std.run_ev e _)
    refine one.bind fun y t ⟨y1, y2, y3, y4, y5⟩ => Sure.map ((w.tail l n'.2 (fun _ m => v (List.mem_cons_of_mem _ m)) t y3
      (fun j m => w.pre i j s t (fun x => n'.1 (x ▸ m)) y5 (p j (List.mem_cons_of_mem _ m))) (y2 ▸ e)).imp
        fun y' t' ⟨z1, z2, z3, z4⟩ => ⟨by rw [y1, z1]; rfl, z2.trans y2, z3, fun j x => z4 j ?_⟩)
    by_cases c : j = i
    · exact .inr (c ▸ y4)
    · exact x.elim (fun x => .inl ((List.mem_cons.1 x).resolve_left c)) fun x => .inr (w.post o i j s t c y5 x)
/-- The first party draws the result of h, and the others find it in the table. -/
theorem Sweep.all (w : Sweep st uY tb h f b V Glob Pre Post Fr) (n : V.Nodup) (ne : V ≠ []) {s} (g : Glob s) (p : ∀ i ∈ V, Pre i s) :
    Leads st (each f V) s (h.prog.run (lazy uY) (tb s)) fun x y t =>
      y = V.map (fun _ => b) ∧ tb t = x.2 ∧ Glob t ∧ ∀ j ∈ V, Post x.1 j t := by
  cases V with
  | nil => exact absurd rfl ne
  | cons i l =>
    have n' := List.nodup_cons.1 n
    refine (w.step i List.mem_cons_self s g (p i List.mem_cons_self)).sure fun x y t u ⟨y1, y2, y3, y4, y5⟩ =>
      Sure.map ((w.tail l n'.2 (fun _ m => List.mem_cons_of_mem _ m) t y3
        (fun j m => w.pre i j s t (fun x => n'.1 (x ▸ m)) y5 (p j (List.mem_cons_of_mem _ m))) (y2 ▸ Std.ev_supp h u)).imp
          fun y' t' ⟨z1, z2, z3, z4⟩ => ⟨by rw [y1, z1]; rfl, z2.trans y2, z3, fun j m => z4 j ?_⟩)
    exact (List.mem_cons.1 m).elim (fun c => .inr (c ▸ y4)) .inl
end sweep

noncomputable def sy (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C) :
    Step (Run.LS Γ S) (NQ Pt In Sl X O HX A) (NA Pt Pb In Sl X O HY C) := (scheme Γ P uY ((vbox B).on S)).sys.step
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
theorem sy_adv (s : Run.LS Γ S) (q G) : (sy Γ P B uY S s (.inr q)).E G =
    (((run Γ P).on (((vbox B).on S).par (oracle uY))).adv s q).E fun r => G (.inr r.1, r.2) :=
  sys_inr ((run Γ P).on (((vbox B).on S).par (oracle uY))) s q G
theorem E_act {i : Pt} (hi : P.cor i = false) (x : Act Sl In) (ps z F) : ((act i x).run (sy Γ P B uY S) (ps, z)).E F =
    ((pstep Γ P.ok i (Approved (ps i).appr i) ((ps i).ph (nmOf Γ x)) x).run (stR Γ B uY S) z).E fun r =>
      F ((), (put ps i { ps i with ph := put (ps i).ph (nmOf Γ x) r.1 }, r.2)) := by
  refine (E_ask _ _ _ _ _).trans ((sy_adv _ _ _).trans ((on_l (run Γ P) (((vbox B).on S).par (oracle uY)) ps z (i, x) _).trans ?_))
  have e : (run Γ P).net ps (i, x) = (party Γ P.ok i (ps i) x).map fun t => ((), put ps i t) := by simp only [run, hi]; rfl
  rw [e, party_eq]
  exact (E_run_map (stR Γ B uY S) _ _ z _).trans ((E_run_map (stR Γ B uY S) _ _ z _).trans (E_congr _ fun r => E_ret _ _ _ _))
theorem E_layer (q : VN Pt (Lab Sl In) X O) (ps) (b : BSt Pt Pb (Lab Sl In) X O) (s : S.σ) (τ F) :
    ((layer q).run (sy Γ P B uY S) (ps, ((b, s), τ))).E F =
      (((vbox B).net b q).run S.hon s).E fun r => F (r.1.1, (ps, ((r.1.2, r.2), τ))) := by
  refine (E_ask _ _ _ _ _).trans ((sy_adv _ _ _).trans ((on_r (run Γ P) (((vbox B).on S).par (oracle uY)) ps ((b, s), τ) _ _).trans
    ((padv_l ((vbox B).on S) (oracle uY) (b, s) τ _ _).trans ((on_l (vbox B) S b s q _).trans ?_))))
  exact E_congr _ fun r => E_ret _ _ _ _

end Frm.Live
