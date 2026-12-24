import Frm.LateJ
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P P' : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
  {w : Wd Pt Pb In Sl X O HX HY S.σ}

def logged {σ : Type} (t : SB' Pt In Sl X O) (i : Pt) (r : Req Pt (Lab Sl In) X O) (v : O) (vs : Sl × Option In → List O)
    (e : ESt Pt Pb In Sl X O) (s : σ)
    (τ : Table HX HY) : Wd Pt Pb In Sl X O HX HY σ := ({ t with log := (i, r, v) :: t.log, vs := vs }, (e, (s, τ)))
theorem J.opn (hc : B.cor = P.cor) (i : Pt) (r : Req Pt (Lab Sl In) X O) {Q : Wd Pt Pb In Sl X O HX HY S.σ → Prop}
    (no : ∀ e s, Grew w.2.1 e → Q (w.1, (e, (s, w.2.2.2))))
    (yes : ∀ e s, Grew w.2.1 e → P.cor i = false → B.adm r.G r.fn → (∀ g ∈ r.G, (e.c g).isSome) → ∃ vs e', e'.c = e.c ∧
      Q (logged w.1 i r (r.fn (e.c.val B.x0)) vs e' s w.2.2.2) ∧ ∀ F, ((value Γ w.1.vs r.lab).run (iad Γ P' B uY S)
        (e, (s, w.2.2.2))).E F = F ((r.fn (e.c.val B.x0), vs), (e', (s, w.2.2.2)))) :
    J Γ P' Z B uY S w (call (.inl (.opn i r))) fun _ w' => Q w' := fun f f' hf _ => by
  obtain ⟨t, e, s, τ⟩ := w
  rw [E_call, E_call, real, rst_box _ _ _ _ _ (.opn i r) rfl, ist, E_wrap]
  simp only [box, impl, SB'.box]
  split
  · next c =>
    rw [E_run_map, E_run_bind]
    refine reads_le i τ r.G e s _ _ fun b e' s' gr all => ?_
    cases b with
    | false => simp only [Bool.false_eq_true, if_false, E_ret]; exact hf _ (t, (e', (s', τ))) (no e' s' gr)
    | true =>
      obtain ⟨vs, e'', ec, q, v⟩ := yes e' s' gr (hc ▸ c.1) c.2.2.2 (all rfl)
      simp only [if_true, E_run_map]
      rw [v]
      have := hf (.inl (.bit true)) _ q
      simp only [real, logged, SB'.box, ec] at this ⊢; exact this
  · rw [E_ret, E_ret]; exact hf _ (t, (e, (s, τ))) (no e s (.refl e))

theorem J.get (h : Inv Γ P Z B w) (i : Pt) (n : Nat) (r : Req Pt (Lab Sl In) X O) :
    J Γ P' Z B uY S w (call (.inl (.get i n r))) fun x w' => w' = w ∧ (x = .inl (.val none) ∨
      ∃ v, x = .inl (.val (some v)) ∧ (i, r) ∈ w.1.allowed ∧ (i, r, v) ∈ w.1.log) := fun f f' hf _ => by
  obtain ⟨t, e, s, τ⟩ := w
  rw [E_call, E_call, real, ist, E_wrap, impl, E_ret]
  by_cases d : (i, n, r) ∈ t.dl
  · rw [rst_box t.dl _ _ _ (.get i n r) (.get i r) (if_pos d)]
    simp only [box, SB'.box, E_ret, d, true_and]
    split
    · next a =>
      obtain ⟨-, ⟨v, m⟩, -⟩ := h.allow i r a
      cases hx : t.log.find? fun e => e.1 = i ∧ e.2.1 = r with
      | none => exact absurd (List.find?_eq_none.1 hx _ m) (by simp)
      | some x =>
        have m' := List.mem_of_find?_eq_some hx
        have c := List.find?_some hx
        obtain ⟨j, r', v'⟩ := x
        obtain ⟨rfl, rfl⟩ : j = i ∧ r' = r := by simpa using c
        rw [← (h.log _ _ _ m').2.1]
        exact hf _ (t, (e, (s, τ))) ⟨rfl, .inr ⟨v', rfl, a, m'⟩⟩
    · exact hf _ (t, (e, (s, τ))) ⟨rfl, .inl rfl⟩
  · refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_))) (?_ : f (.inl (.val none), real (t, (e, (s, τ)))) ≤ _)
    · have : (proc (Pb := Pb)).hon t.dl (.get i n r) = .ret (.val none, t.dl) := if_neg d
      rw [this]; exact E_ret _ _ _ _
    · simp only [d, false_and, if_false]; exact hf _ (t, (e, (s, τ))) ⟨rfl, .inl rfl⟩

def Post (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type} (w : Wd Pt Pb In Sl X O HX HY σ)
    (N : Pt → Req Pt (Lab Sl In) X O → Prop) (w' : Wd Pt Pb In Sl X O HX HY σ) : Prop :=
  Inv Γ P Z B w' ∧ Ext w w' ∧ w'.2.1.appr = w.2.1.appr ∧ ∀ j r v, (j, r, v) ∈ w'.1.log → r.lab.2.2 = 0 → (j, r, v) ∈ w.1.log ∨ N j r
theorem Post.grew (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) {e s N} (g : Grew w.2.1 e) : Post Γ P Z B w N (w.1, (e, (s, w.2.2.2))) :=
  ⟨h.quiet hB (g.ext _ _ _) rfl rfl rfl g.ph, g.ext _ _ _, g.appr, fun _ _ _ m _ => .inl m⟩

theorem J.echo (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) {i a W m p H} (ok : P.ok W) (ap : Z.Approved w.2.1.appr i W m)
    (hp : pubs w.2.1.c (Γ.G a) = some p) (hH : Γ.W a p = some H) (u : Z.use H W)
    (fresh : Z.res i = false → ∀ r v, (i, r, v) ∈ w.1.log → r.lab.2.2 = 0 → r.lab.1 ≠ a) :
    J Γ P' Z B uY S w (call (.inl (.opn i (echo Γ a W m)))) fun _ => Post Γ P Z B w fun j r => j = i ∧ r.lab.1 = a :=
  J.opn hc i _ (fun _ _ g => .grew hB h g) fun e s g ci ad all => by
    have h' := (Post.grew (s := s) (N := fun _ _ => True) hB h g).1
    have sub : w.1.log ⊆ (i, Late.echo Γ a W m, Γ.o0) :: w.1.log := fun _ x => List.mem_cons_of_mem _ x
    refine ⟨w.1.vs, e, rfl, ⟨⟨h'.vs, fun j r v x => ?_, fun j r x => ?_, fun j r v x z => ?_, fun j r v r' v' rj x x' z z' y => ?_,
      fun j r v a' m' k x y => ?_, fun n m' u x => ?_⟩, ⟨sub, g.c, g.held, fun _ _ x => x, (g.ext s s w.2.2.2 (t := w.1)).appr,
      (g.ext s s w.2.2.2 (t := w.1)).ph⟩, g.appr, fun j r v x _ => ?_⟩, fun F => E_ret _ _ _ _⟩
    · rcases List.mem_cons.1 x with x | x
      · cases x; exact ⟨ci, rfl, ad, all⟩
      · exact h'.log j r v x
    · obtain ⟨V, y, z⟩ := h'.allow j r x
      exact ⟨V, y.imp fun _ q => sub q, z.1, z.2.1, z.2.2.1, fun k b c => (z.2.2.2 k b c).imp fun _ q => sub q⟩
    · rcases List.mem_cons.1 x with x | x
      · cases x; exact ⟨rfl, ok, by rw [show (logged _ _ _ _ _ e s _).2.1.appr = e.appr from rfl, g.appr]; exact ap, p, H,
          Run.pubs_mono g.c hp, hH, u⟩
      · exact h'.echo j r v x z
    · rcases List.mem_cons.1 x with x | x <;> rcases List.mem_cons.1 x' with x' | x'
      · cases x; cases x'; rfl
      · cases x; exact absurd y.symm (fresh rj _ _ x' z')
      · cases x'; exact absurd y (fresh rj _ _ x z)
      · exact h'.one j r v r' v' rj x x' z z' y
    · rcases List.mem_cons.1 x with x | x
      · cases x; cases y
      · exact h'.step j r v a' m' k x y
    · obtain ⟨b, c, d⟩ := h'.line n m' u x; exact ⟨b, c.mono sub, d⟩
    · rcases List.mem_cons.1 x with x | x
      · cases x; exact .inr ⟨rfl, rfl⟩
      · exact .inl x

end Frm.Late
