import Frm.SumBase
import Frm.LateInv
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α β : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)

abbrev RS (Pt Pb In Sl X O HX HY σ : Type) := (Dl Pt (Lab Sl In) X O × (BSt Pt Pb (Lab Sl In) X O × σ)) × Table HX HY
noncomputable def rst : Step (RS Pt Pb In Sl X O HX HY S.σ) (LH Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  ((proc.on ((qbox B Z.quo).on S)).par (oracle uY)).hon
noncomputable def iad : Step (ESt Pt Pb In Sl X O × (S.σ × Table HX HY)) (EA Pt In Sl ⊕ (A ⊕ HX)) (EC Pt Pb In O ⊕ (C ⊕ HY)) :=
  (ideal Γ P' B.x0 uY S).adv
noncomputable def ist : Step (Wd Pt Pb In Sl X O HX HY S.σ) (LH Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  wrap (impl Γ B) (iad Γ P' B uY S)
def real {σ : Type} (w : Wd Pt Pb In Sl X O HX HY σ) : RS Pt Pb In Sl X O HX HY σ := ((w.1.dl, (w.1.box w.2.1.c, w.2.2.1)), w.2.2.2)

def J (w : Wd Pt Pb In Sl X O HX HY S.σ) (T : LP Pt Pb In Sl X O HX HY α) (Q : α → Wd Pt Pb In Sl X O HX HY S.σ → Prop) : Prop :=
  ∀ (f : α × RS Pt Pb In Sl X O HX HY S.σ → Rat) (f' : α × Wd Pt Pb In Sl X O HX HY S.σ → Rat),
    (∀ x w', Q x w' → f (x, real w') ≤ f' (x, w')) → (∀ r, 0 ≤ f' r) →
    (T.run (rst Z B uY S) (real w)).E f ≤ (T.run (ist Γ P' B uY S) w).E f'
variable {Γ P' Z B uY S} {w : Wd Pt Pb In Sl X O HX HY S.σ}
theorem J.ret {x : α} {Q} (h : Q x w) : J Γ P' Z B uY S w (.ret x) Q := fun f f' hf _ => by
  rw [E_ret, E_ret]; exact hf _ _ h
theorem J.bind {T : LP Pt Pb In Sl X O HX HY α} {k : α → LP Pt Pb In Sl X O HX HY β} {Q Q'} (h : J Γ P' Z B uY S w T Q)
    (hk : ∀ x w', Q x w' → J Γ P' Z B uY S w' (k x) Q') : J Γ P' Z B uY S w (T.bind k) Q' := fun f f' hf h0 => by
  rw [E_run_bind, E_run_bind]
  exact h _ _ (fun x w' q => hk x w' q f f' hf h0) fun r => E_nonneg _ h0
theorem J.map {T : LP Pt Pb In Sl X O HX HY α} {g : α → β} {Q Q'} (h : J Γ P' Z B uY S w T Q)
    (hk : ∀ x w', Q x w' → Q' (g x) w') : J Γ P' Z B uY S w (T.map g) Q' := h.bind fun x w' q => .ret (hk x w' q)
theorem J.ask {q} {k : _ → LP Pt Pb In Sl X O HX HY β} {Q Q'} (h : J Γ P' Z B uY S w (call q) Q)
    (hk : ∀ x w', Q x w' → J Γ P' Z B uY S w' (k x) Q') : J Γ P' Z B uY S w (.ask q k) Q' := h.bind hk

noncomputable def rd (e : ESt Pt Pb In Sl X O) (i : Pt) (g : Nat) : Option (Pb × X) → ESt Pt Pb In Sl X O
  | some x => { e with c := e.c.keep g x, held := (i, g) :: e.held }
  | none => e
noncomputable def ans (c : Cache Pb X) (g : Nat) : Option (Pb × X) → Option Pb
  | some x => (c.keep g x g).map (·.1)
  | none => none
theorem E_read1 (e : ESt Pt Pb In Sl X O) (i : Pt) (g : Nat) (s : S.σ) (G) :
    ((read1 e.c i g).run S.hon s).E G = (S.hon s (i, g)).E fun r => G ((ans e.c g r.1, (rd e i g r.1).c), r.2) := by
  rw [read1, E_ask]; refine E_congr _ fun r => ?_
  obtain ⟨a, s'⟩ := r; cases a <;> exact E_ret _ _ _ _
theorem low_inL (T : SP Pt Pb X α) (s : S.σ) (τ : Table HX HY) (G) :
    ((inL T).run (Sum.low S uY) (s, τ)).E G = (T.run S.hon s).E fun r => G (r.1, (r.2, τ)) :=
  E_inL (st := Sum.low S uY) (fun s => (s, τ)) (fun _ _ _ => E_map _ _ _) T s G
theorem low_inR (T : Prog HX HY α) (s : S.σ) (τ : Table HX HY) (G) :
    ((inR T).run (Sum.low S uY) (s, τ)).E G = (T.run (lazy uY) τ).E fun r => G (r.1, (s, r.2)) :=
  E_inR (st := Sum.low S uY) (s1 := lazy uY) (fun τ => (s, τ)) (fun _ _ _ => E_map _ _ _) T τ G
theorem iad_net (e s τ q G) : (iad Γ P' B uY S (e, (s, τ)) (.inl q)).E G =
    (((exec Γ P' B.x0).net e q).run (Sum.low S uY) (s, τ)).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem iad_src (e s τ a G) : (iad Γ P' B uY S (e, (s, τ)) (.inr (.inl a))).E G =
    (S.adv s a).E fun r => G (.inr (.inl r.1), (e, (r.2, τ))) :=
  (E_map _ _ _).trans (E_map (fun r : C × S.σ => ((.inl r.1 : C ⊕ HY), (r.2, τ))) (S.adv s a) _)
theorem iad_hash (e s τ x G) : (iad Γ P' B uY S (e, (s, τ)) (.inr (.inr x))).E G =
    (lazy uY τ x).E fun r => G (.inr (.inr r.1), (e, (s, r.2))) :=
  (E_map _ _ _).trans (E_map (fun r : HY × Table HX HY => ((.inr r.1 : C ⊕ HY), (s, r.2))) (lazy uY τ x) _)
theorem E_hold (e s τ i g G) : ((hold i g).run (iad Γ P' B uY S) (e, (s, τ))).E G =
    (S.hon s (i, g)).E fun r => G (ans e.c g r.1, (rd e i g r.1, (r.2, τ))) := by
  rw [hold, E_ask, iad_net]
  simp only [exec, E_run_map, low_inL, E_read1, E_ret]
  refine E_congr _ fun r => ?_
  obtain ⟨a, s'⟩ := r
  cases a with
  | none => rfl
  | some x => simp only [ans, rd, Option.isSome_map, keep_some, if_true]
structure Grew (e e' : ESt Pt Pb In Sl X O) : Prop where
  c : CExt e.c e'.c
  held : e.held ⊆ e'.held
  appr : e'.appr = e.appr
  ph : e'.ph = e.ph
theorem Grew.refl (e : ESt Pt Pb In Sl X O) : Grew e e := ⟨fun _ _ h => h, fun _ h => h, rfl, rfl⟩
theorem Grew.trans {e e' e'' : ESt Pt Pb In Sl X O} (a : Grew e e') (b : Grew e' e'') : Grew e e'' :=
  ⟨fun _ _ h => b.c _ _ (a.c _ _ h), fun _ h => b.held (a.held h), b.appr.trans a.appr, b.ph.trans a.ph⟩
theorem grew_rd (e : ESt Pt Pb In Sl X O) (i g) : ∀ a, Grew e (rd e i g a)
  | some x => ⟨Run.keep_ext _ _ x, fun _ h => List.mem_cons_of_mem _ h, rfl, rfl⟩
  | none => .refl e
theorem rd_some {e : ESt Pt Pb In Sl X O} {i g a p} (h : ans e.c g a = some p) :
    (i, g) ∈ (rd e i g a).held ∧ ∃ x, (rd e i g a).c g = some (p, x) := by
  cases a with
  | none => cases h
  | some x =>
    obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨List.mem_cons_self, y.2, e'⟩
theorem Grew.ext {σ : Type} {t : SB' Pt In Sl X O} {e e' : ESt Pt Pb In Sl X O} (h : Grew e e') (s s' : σ) (τ : Table HX HY) :
    Ext (t, (e, (s, τ))) (t, (e', (s', τ))) :=
  ⟨fun _ x => x, h.c, h.held, fun _ _ x => x, by rw [h.appr]; exact fun _ x => x, fun n m u x => ⟨u, by rw [h.ph]; exact x, List.prefix_refl _⟩⟩
theorem reads_le (i : Pt) (τ : Table HX HY) : ∀ (G : List Nat) (e : ESt Pt Pb In Sl X O) (s : S.σ) (F F'),
    (∀ b e' s', Grew e e' → (b = true → ∀ g ∈ G, (e'.c g).isSome) → F ((b, e'.c), s') ≤ F' (b, (e', (s', τ)))) →
    ((readAll i G e.c).run S.hon s).E F ≤ ((holdAll i G).run (iad Γ P' B uY S) (e, (s, τ))).E F'
  | [], e, s, F, F', h => by rw [readAll, holdAll, E_ret, E_ret]; exact h _ _ _ (.refl e) fun _ _ x => nomatch x
  | g :: G, e, s, F, F', h => by
    rw [readAll, holdAll, E_run_bind, E_run_bind, E_read1, E_hold]
    refine E_mono _ fun r => ?_
    dsimp only; split
    · next c =>
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 c
      obtain ⟨-, x, hx⟩ := rd_some (i := i) hp
      refine reads_le i τ G _ _ F F' fun b e' s' gr all => h b e' s' ((grew_rd e i g _).trans gr) fun t g' m => ?_
      rcases List.mem_cons.1 m with rfl | m
      · rw [gr.c _ _ hx]; rfl
      · exact all t _ m
    · rw [E_ret, E_ret]; exact h _ _ _ (grew_rd e i g _) fun x => nomatch x

theorem rst_box (d : Dl Pt (Lab Sl In) X O) (b : BSt Pt Pb (Lab Sl In) X O) (s : S.σ) (τ : Table HX HY) (q : PH Pt (Lab Sl In) X O) (q' : BH Pt (Lab Sl In) X O)
    (hq : (proc (Pb := Pb)).hon d q = (call q').map fun a => (a, d)) (G) : (rst Z B uY S ((d, (b, s)), τ) (.inl q)).E G =
    (((box B).hon b q').run S.hon s).E fun r => G (.inl r.1.1, ((d, (r.1.2, r.2)), τ)) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
  rw [hq]; exact (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_wrap _ _ _ _ _ _))
theorem J.info (i : Pt) (g : Nat) : J Γ P' Z B uY S w (call (.inl (.info i g))) fun x w' =>
    ∃ a s', x = .inl (.pub (ans w.2.1.c g a)) ∧ w' = (w.1, (rd w.2.1 i g a, (s', w.2.2.2))) := fun f f' hf _ => by
  obtain ⟨t, e, s, τ⟩ := w
  rw [E_call, E_call, real, rst_box _ _ _ _ _ (.info i g) rfl, ist, E_wrap]
  simp only [box, impl, SB'.box, E_run_map, E_read1, E_hold]
  exact E_mono _ fun r => hf _ _ ⟨r.1, r.2, rfl, rfl⟩
theorem J.hash (T : HP HX HY α) : J Γ P' Z B uY S w (inR T.prog) fun x w' =>
    ∃ τ', At τ' T x ∧ TExt w.2.2.2 τ' ∧ w' = (w.1, (w.2.1, (w.2.2.1, τ'))) := by
  induction T generalizing w with
  | ret a => exact .ret ⟨_, rfl, fun _ _ h => h, rfl⟩
  | ask x k ih =>
    intro f f' hf h0
    obtain ⟨t, e, s, τ⟩ := w
    have l : ∀ G, (rst Z B uY S (real (t, (e, (s, τ)))) (.inr x)).E G =
        (lazy uY τ x).E fun r => G (.inr r.1, real (t, (e, (s, r.2)))) := fun G => E_map _ _ _
    have r : ∀ G, (ist Γ P' B uY S (t, (e, (s, τ))) (.inr x)).E G = (lazy uY τ x).E fun r => G (.inr r.1, (t, (e, (s, r.2)))) := fun G => by
      rw [ist, E_wrap, impl, E_ask, iad_hash]
      exact E_congr _ fun r => E_ret _ _ _ _
    rw [HP.prog, inR, E_ask, E_ask, l, r]
    refine E_mono_supp fun u hu => ih u.1 f f' (fun y w' ⟨τ', a, b, c⟩ => hf y w' ⟨τ', ⟨u.1, b _ _ (Run.lazy_ext hu).1, a⟩,
      fun _ _ z => b _ _ ((Run.lazy_ext hu).2 _ _ z), c⟩) h0

end Frm.Late
