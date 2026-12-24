import Frm.RunInv
namespace Frm.Run
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α β : Type}

noncomputable def rd (c : Cache Pb X) (g : Nat) : Option (Pb × X) → Option Pb × Cache Pb X
  | some x => ((c.keep g x g).map (·.1), c.keep g x)
  | none => (none, c)
theorem E_read1 {σ : Type} (st : Step σ (Pt × Nat) (Option (Pb × X))) (c : Cache Pb X) (i : Pt) (g : Nat) (s : σ) (G) :
    ((read1 c i g).run st s).E G = (st s (i, g)).E fun r => G (rd c g r.1, r.2) := by
  unfold read1; rw [E_ask]
  refine E_congr _ fun r => ?_
  obtain ⟨_ | x, s'⟩ := r <;> exact E_ret _ _ _ _
theorem rd_ext (c : Cache Pb X) (g o) : CExt c (rd c g o).2 := by
  cases o with
  | none => exact CExt.refl _
  | some x => exact keep_ext _ _ _
theorem rd_some {c : Cache Pb X} {g o p} (h : (rd c g o).1 = some p) : ∃ x, (rd c g o).2 g = some (p, x) := by
  cases o with
  | none => cases h
  | some y =>
    simp only [rd] at h ⊢
    cases e : c.keep g y g with
    | none => rw [e] at h; cases h
    | some z => rw [e] at h; cases h; exact ⟨z.2, rfl⟩
noncomputable def after (e : ESt Pt Pb In Sl X O) (i : Pt) (g : Nat) (o : Option (Pb × X)) : ESt Pt Pb In Sl X O :=
  { e with c := (rd e.c g o).2, held := if (rd e.c g o).1.isSome then (i, g) :: e.held else e.held }
theorem after_grow (e : ESt Pt Pb In Sl X O) (i g o) : Grow e (after e i g o) :=
  ⟨rd_ext _ _ _, fun _ h => h, fun _ h => by unfold after; dsimp only; split; exact List.mem_cons_of_mem _ h; exact h,
   fun _ _ V h => ⟨V, h, List.prefix_refl _⟩⟩

variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)
abbrev ES (_ : Prg Pt Pb In Sl X O HX HY) (S : Src Pt Pb X A C) := ESt Pt Pb In Sl X O × (S.σ × Table HX HY)
abbrev IS := SBox Pt In Sl X O × ES Γ S
abbrev RS (_ : Prg Pt Pb In Sl X O HX HY) (S : Src Pt Pb X A C) := (BSt Pt Pb (Lab Sl In) X O × S.σ) × Table HX HY
noncomputable def stR : Step (RS Γ S) (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) := (((box B).on S).par (oracle uY)).hon
noncomputable def iadv : Step (ES Γ S) (IA Pt In Sl HX A) (IC Pt Pb In O HY C) := (ideal Γ P B.x0 uY S).adv
noncomputable def stI : Step (IS Γ S) (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) := wrap (impl Γ B) (iadv Γ P B uY S)
noncomputable def parH : Step (S.σ × Table HX HY) ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) := (S.par (oracle uY)).hon
noncomputable def eNet (e : ESt Pt Pb In Sl X O) (q : EA Pt In Sl) :
    Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (EC Pt Pb In O × ESt Pt Pb In Sl X O) := (exec Γ P B.x0).net e q
noncomputable def bHon (b : BSt Pt Pb (Lab Sl In) X O) (q : BH Pt (Lab Sl In) X O) : SP Pt Pb X (BB Pb O × BSt Pt Pb (Lab Sl In) X O) :=
  (box B).hon b q
def rs (s : IS Γ S) : RS Γ S := ((⟨s.2.1.c, s.1.log, s.1.allowed⟩, s.2.2.1), s.2.2.2)

theorem par_l (τ : Table HX HY) (σ : S.σ) (q G) : (parH uY S (σ, τ) (.inl q)).E G =
    (S.hon σ q).E fun r => G (.inl r.1, (r.2, τ)) := E_map _ _ _
theorem par_r (σ : S.σ) (τ : Table HX HY) (q G) : (parH uY S (σ, τ) (.inr q)).E G =
    (lazy uY τ q).E fun r => G (.inr r.1, (σ, r.2)) := E_map _ _ _
theorem E_net (e : ESt Pt Pb In Sl X O) (w : S.σ × Table HX HY) (q : EA Pt In Sl) (G) :
    (iadv Γ P B uY S (e, w) (.inl q)).E G = ((eNet Γ P B e q).run (parH uY S) w).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem E_hold (e : ESt Pt Pb In Sl X O) (σ : S.σ) (τ : Table HX HY) (i g G) :
    ((hold i g).run (iadv Γ P B uY S) (e, (σ, τ))).E G =
      (S.hon σ (i, g)).E fun r => G ((rd e.c g r.1).1, (after e i g r.1, (r.2, τ))) := by
  unfold hold; rw [E_ask, E_net]
  simp only [eNet, exec]
  rw [E_run_map, E_inL (fun s => (s, τ)) (par_l uY S τ), E_read1]
  exact E_congr _ fun r => E_ret _ _ _ _
theorem E_hashI (e : ESt Pt Pb In Sl X O) (σ : S.σ) (τ : Table HX HY) (x : HX) (G) :
    ((inR (inR (call x)) : IP Pt Pb In Sl O HX HY A C HY).run (iadv Γ P B uY S) (e, (σ, τ))).E G =
      (lazy uY τ x).E fun r => G (r.1, (e, (σ, r.2))) := by
  have k : ∀ G, (iadv Γ P B uY S (e, (σ, τ)) (.inr (.inr x))).E G =
      (lazy uY τ x).E fun r => G (.inr (.inr r.1), (e, (σ, r.2))) := fun G => (E_map _ _ _).trans (E_map (fun r : HY × Table HX HY => ((.inr r.1 : C ⊕ HY), (σ, r.2))) (lazy uY τ x) _)
  simp only [inR, call]
  rw [E_ask, k]
  exact E_congr _ fun r => by simp only [inR]; exact E_ret _ _ _ _

structure Quiet (s s' : IS Γ S) : Prop where
  t : s'.1 = s.1
  g : Grow s.2.1 s'.2.1
  ph : s'.2.1.ph = s.2.1.ph
  ap : s'.2.1.appr = s.2.1.appr
  x : TExt s.2.2.2 s'.2.2.2
variable {Γ S} in
theorem Quiet.refl (s : IS Γ S) : Quiet Γ S s s :=
  ⟨rfl, Grow.refl, rfl, rfl, TExt.refl _⟩
variable {Γ S} in
theorem Quiet.trans {a b c : IS Γ S} (h : Quiet Γ S a b) (h' : Quiet Γ S b c) :
    Quiet Γ S a c := ⟨h'.t.trans h.t, h.g.trans h'.g, h'.ph.trans h.ph, h'.ap.trans h.ap, h.x.trans h'.x⟩

theorem all_le (i : Pt) (t : SBox Pt In Sl X O) (τ : Table HX HY) : ∀ (l : List Nat) (e : ESt Pt Pb In Sl X O) (σ : S.σ) (F F'),
    (∀ b e' σ', Quiet Γ S (t, (e, (σ, τ))) (t, (e', (σ', τ))) → F ((b, e'.c), σ') ≤ F' (b, (e', (σ', τ)))) →
    ((readAll i l e.c).run S.hon σ).E F ≤ ((holdAll i l).run (iadv Γ P B uY S) (e, (σ, τ))).E F'
  | [], e, σ, F, F', h => by simp only [readAll, holdAll, E_ret]; exact h _ _ _ (Quiet.refl _)
  | g :: l, e, σ, F, F', h => by
    simp only [readAll, holdAll]
    rw [E_run_bind, E_run_bind, E_read1, E_hold]
    refine E_mono _ fun r => ?_
    have q : Quiet Γ S (t, (e, (σ, τ))) (t, (after e i g r.1, (r.2, τ))) := ⟨rfl, after_grow _ _ _ _, rfl, rfl, TExt.refl _⟩
    dsimp only
    split
    · exact all_le i t τ l (after e i g r.1) r.2 F F' fun b e' σ' q' => h b e' σ' (q.trans q')
    · rw [E_ret, E_ret]; exact h _ _ _ q

def Sim (p : RP Pt Pb In Sl X O HX HY α) (s : IS Γ S) (Post : α → IS Γ S → Prop) : Prop :=
  ∀ f f', (∀ a s', Post a s' → f (a, rs Γ S s') ≤ f' (a, s')) → (∀ r, 0 ≤ f' r) →
    (p.run (stR Γ B uY S) (rs Γ S s)).E f ≤ (p.run (stI Γ P B uY S) s).E f'
variable {Γ P B uY S}
theorem Sim.ret {x : α} {s Post} (h : Post x s) : Sim Γ P B uY S (.ret x) s Post := fun f f' e _ => by
  rw [E_ret, E_ret]; exact e _ _ h
theorem Sim.bind {p : RP Pt Pb In Sl X O HX HY α} {k : α → RP Pt Pb In Sl X O HX HY β} {s Q Post} (h : Sim Γ P B uY S p s Q)
    (hk : ∀ a s', Q a s' → Sim Γ P B uY S (k a) s' Post) : Sim Γ P B uY S (p.bind k) s Post := fun f f' e n => by
  rw [E_run_bind, E_run_bind]
  exact h _ _ (fun a s' q => hk a s' q f f' e n) fun _ => E_nonneg _ n
theorem Sim.map {p : RP Pt Pb In Sl X O HX HY α} {k : α → β} {s Post} (h : Sim Γ P B uY S p s fun a => Post (k a)) :
    Sim Γ P B uY S (p.map k) s Post := h.bind fun _ _ q => Sim.ret q
theorem Sim.ask {q} {k : _ → RP Pt Pb In Sl X O HX HY β} {s Q Post} (h : Sim Γ P B uY S (call q) s Q)
    (hk : ∀ a s', Q a s' → Sim Γ P B uY S (k a) s' Post) : Sim Γ P B uY S (.ask q k) s Post := h.bind hk
theorem Sim.imp {p : RP Pt Pb In Sl X O HX HY α} {s Q Post} (h : Sim Γ P B uY S p s Q) (i : ∀ a s', Q a s' → Post a s') :
    Sim Γ P B uY S p s Post := fun f f' e n => h f f' (fun a s' q => e a s' (i a s' q)) n

theorem E_hon (b : BSt Pt Pb (Lab Sl In) X O) (σ : S.σ) (τ : Table HX HY) (q G) :
    ((call (.inl q)).run (stR Γ B uY S) ((b, σ), τ)).E G =
      ((bHon B b q).run S.hon σ).E fun r => G (.inl r.1.1, ((r.1.2, r.2), τ)) :=
  (E_call _ _ _ _).trans ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))
theorem E_impl (t e w q G) : ((call q).run (stI Γ P B uY S) (t, (e, w))).E G =
    ((impl Γ B t q).run (iadv Γ P B uY S) (e, w)).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  (E_call _ _ _ _).trans (E_wrap _ _ _ _ _ _)

theorem sim_info (i : Pt) (g : Nat) (s) : Sim Γ P B uY S (call (.inl (.info i g))) s fun a s' => ∃ o, a = .inl (.pub o) ∧
    Quiet Γ S s s' ∧ ∀ p, o = some p → (i, g) ∈ s'.2.1.held ∧ ∃ x, s'.2.1.c g = some (p, x) := fun f f' h _ => by
  obtain ⟨t, e, σ, τ⟩ := s
  unfold rs; rw [E_hon, E_impl]
  simp only [bHon, box, impl]
  rw [E_run_map, E_run_map, E_read1, E_hold]
  refine E_mono _ fun r => h _ (t, (after e i g r.1, (r.2, τ))) ⟨_, rfl, ⟨rfl, after_grow _ _ _ _, rfl, rfl, TExt.refl _⟩, fun p hp => ?_⟩
  have hp' : (rd e.c g r.1).1 = some p := hp
  exact ⟨by simp [after, hp'], rd_some hp'⟩
theorem sim_infos (i : Pt) : ∀ (l : List Nat) (s), Sim Γ P B uY S (infos i l) s fun o s' =>
    Quiet Γ S s s' ∧ ∀ p, o = some p → pubs s'.2.1.c l = some p ∧ ∀ g ∈ l, (i, g) ∈ s'.2.1.held
  | [], s => Sim.ret ⟨Quiet.refl _, fun p h => by cases h; exact ⟨rfl, fun _ h => nomatch h⟩⟩
  | g :: l, s => Sim.ask (sim_info i g s) fun a s' ⟨o, ea, q, ho⟩ => by
    subst ea
    cases o with
    | none => exact Sim.ret ⟨q, fun _ h => nomatch h⟩
    | some p =>
      refine Sim.map ((sim_infos i l s').imp fun o s'' ⟨q', k⟩ => ⟨q.trans q', fun p' hp => ?_⟩)
      cases o with
      | none => cases hp
      | some l' =>
        cases hp
        obtain ⟨hh, x, hx⟩ := ho p rfl
        obtain ⟨u, v⟩ := k l' rfl
        refine ⟨by simp only [pubs, q'.g.c _ _ hx, u]; rfl, fun g' m => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact q'.g.held _ hh
        · exact v _ m
theorem sim_hp (h : HP HX HY α) (s) : Sim Γ P B uY S (inR h.prog) s fun o s' => Quiet Γ S s s' ∧ det s'.2.2.2 h = some o :=
  fun f f' k _ => by
  obtain ⟨t, e, σ, τ⟩ := s
  have a := E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => ((⟨e.c, t.log, t.allowed⟩, σ), τ)) (fun s q G => E_map _ _ _) h.prog τ f
  have b := E_inR (st := stI Γ P B uY S) (s1 := lazy uY) (fun τ => (t, (e, (σ, τ)))) (fun s q G => by
      refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [impl]; rw [E_run_map, E_hashI]) h.prog τ f'
  refine a ▸ b ▸ ?_
  exact E_hp h τ fun o τ' d x => k o (t, (e, (σ, τ'))) ⟨⟨rfl, Grow.refl, rfl, rfl, x⟩, d⟩
theorem logged_mem {t : SBox Pt In Sl X O} {i r} (h : t.Asked i r) : ∃ v, logged t i r = some v ∧ (i, r, v) ∈ t.log := by
  obtain ⟨v, m⟩ := h
  unfold logged
  cases e : t.log.find? fun x => x.1 = i ∧ x.2.1 = r with
  | none => exact absurd (List.find?_eq_none.1 e _ m) (by simp)
  | some y =>
    have a := List.find?_some e
    obtain ⟨j, r', v'⟩ := y
    simp only [decide_eq_true_eq] at a
    obtain ⟨rfl, rfl⟩ := a
    exact ⟨v', rfl, List.mem_of_find?_eq_some e⟩
theorem sim_get (i : Pt) (r) (s) (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) :
    Sim Γ P B uY S (call (.inl (.get i r))) s fun a s' => s' = s ∧ ∃ o, a = .inl (.val o) ∧
      ∀ v, o = some v → (i, r, v) ∈ s.1.log ∧ ∀ j ∈ r.W, P.cor j = false → s.1.Asked j r := fun f f' h _ => by
  obtain ⟨t, e, σ, τ⟩ := s
  unfold rs; rw [E_hon, E_impl]
  simp only [bHon, box, impl, E_ret]
  by_cases a : (i, r) ∈ t.allowed
  · obtain ⟨v, ev, m⟩ := logged_mem (c.allowed i r a).1
    obtain ⟨_, _, val, _⟩ := c.entry _ m
    rw [if_pos a, if_pos a, ev, ← show v = r.fn (e.c.val B.x0) from val]
    exact h _ (t, (e, (σ, τ))) ⟨rfl, _, rfl, fun v' x => by cases x; exact ⟨m, (c.allowed i r a).2⟩⟩
  · rw [if_neg a, if_neg a]
    exact h _ (t, (e, (σ, τ))) ⟨rfl, _, rfl, fun _ x => nomatch x⟩

end Frm.Run
