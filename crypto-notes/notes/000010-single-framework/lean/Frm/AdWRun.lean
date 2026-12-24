import Frm.AdWInv
namespace Frm.Ad.W
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Run
variable {Pt Pb In Sl X O HX HY A C α β : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)
noncomputable def stI : Step (IS Γ S) (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) := wrap (impl Γ B) (iadv Γ P B uY S)
def Names (l l' : Lg Pt In Sl X O) : Prop := (l.map fun x => (x.1, x.2.1)) = l'.map fun x => (x.1, x.2.1)
def rv (l : Lg Pt In Sl X O) (s : IS Γ S) : RS Γ S := ((⟨s.2.1.c, l, s.1.allowed⟩, s.2.2.1), s.2.2.2)
def Sim (p : RP Pt Pb In Sl X O HX HY α) (s : IS Γ S) (Post : α → IS Γ S → Prop) : Prop :=
  ∀ l, Names l s.1.log → ∀ f f', (∀ a l' s', Names l' s'.1.log → Post a s' → f (a, rv Γ S l' s') ≤ f' (a, s')) → (∀ r, 0 ≤ f' r) →
    (p.run (stR Γ B uY S) (rv Γ S l s)).E f ≤ (p.run (stI Γ P B uY S) s).E f'
variable {Γ P B uY S}
theorem Sim.ret {x : α} {s Post} (h : Post x s) : Sim Γ P B uY S (.ret x) s Post := fun l n f f' e _ => by
  rw [E_ret, E_ret]; exact e _ _ _ n h
theorem Sim.bind {p : RP Pt Pb In Sl X O HX HY α} {k : α → RP Pt Pb In Sl X O HX HY β} {s Q Post} (h : Sim Γ P B uY S p s Q)
    (hk : ∀ a s', Q a s' → Sim Γ P B uY S (k a) s' Post) : Sim Γ P B uY S (p.bind k) s Post := fun l nm f f' e n => by
  rw [E_run_bind, E_run_bind]
  exact h l nm _ _ (fun a l' s' n' q => hk a s' q l' n' f f' e n) fun _ => E_nonneg _ n
theorem Sim.map {p : RP Pt Pb In Sl X O HX HY α} {k : α → β} {s Post} (h : Sim Γ P B uY S p s fun a => Post (k a)) :
    Sim Γ P B uY S (p.map k) s Post := h.bind fun _ _ q => Sim.ret q
theorem Sim.ask {q} {k : _ → RP Pt Pb In Sl X O HX HY β} {s Q Post} (h : Sim Γ P B uY S (call q) s Q)
    (hk : ∀ a s', Q a s' → Sim Γ P B uY S (k a) s' Post) : Sim Γ P B uY S (.ask q k) s Post := h.bind hk
theorem Sim.imp {p : RP Pt Pb In Sl X O HX HY α} {s Q Post} (h : Sim Γ P B uY S p s Q) (i : ∀ a s', Q a s' → Post a s') :
    Sim Γ P B uY S p s Post := fun l nm f f' e n => h l nm f f' (fun a l' s' n' q => e a l' s' n' (i a s' q)) n
theorem E_impl (t e w q G) : ((call q).run (stI Γ P B uY S) (t, (e, w))).E G =
    ((impl Γ B t q).run (iadv Γ P B uY S) (e, w)).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  (E_call _ _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem sim_info (i : Pt) (g : Nat) (s) : Sim Γ P B uY S (call (.inl (.info i g))) s fun a s' => ∃ o, a = .inl (.pub o) ∧
    Quiet Γ S s s' ∧ ∀ p, o = some p → (i, g) ∈ s'.2.1.held ∧ ∃ x, s'.2.1.c g = some (p, x) := fun l nm f f' h _ => by
  obtain ⟨t, e, σ, τ⟩ := s
  unfold rv; rw [E_hon, E_impl]
  simp only [bHon, Frm.box, impl]
  rw [E_run_map, E_run_map, E_read1, E_hold]
  refine E_mono _ fun r => h _ l (t, (after e i g r.1, (r.2, τ))) nm
    ⟨_, rfl, ⟨rfl, after_grow _ _ _ _, rfl, rfl, TExt.refl _⟩, fun p hp => ?_⟩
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
  fun l nm f f' k _ => by
  obtain ⟨t, e, σ, τ⟩ := s
  have a := E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => ((⟨e.c, l, t.allowed⟩, σ), τ)) (fun s q G => E_map _ _ _) h.prog τ f
  have b := E_inR (st := stI Γ P B uY S) (s1 := lazy uY) (fun τ => (t, (e, (σ, τ)))) (fun s q G => by
      refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [impl]; rw [E_run_map, E_hashI]) h.prog τ f'
  refine a ▸ b ▸ ?_
  exact E_hp h τ fun o τ' d x => k o l (t, (e, (σ, τ'))) nm ⟨⟨rfl, Grow.refl, rfl, rfl, x⟩, d⟩
theorem sim_get (i : Pt) (r) (s) (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) :
    Sim Γ P B uY S (call (.inl (.get i r))) s fun a s' => s' = s ∧ ∃ o, a = .inl (.val o) ∧
      ∀ v, o = some v → ∃ V, s.2.1.ph (nameR Γ r) = some (r.lab.2.1, V) ∧ V[r.lab.2.2 - 1]? = some v := fun l nm f f' h _ => by
  obtain ⟨t, e, σ, τ⟩ := s
  unfold rv; rw [E_hon, E_impl]
  simp only [bHon, Frm.box, impl, E_ret]
  by_cases a : (i, r) ∈ t.allowed
  · obtain ⟨V, _, h1, h2, -⟩ := c.allowed i r a
    have : (t.vals (nameR Γ r))[r.lab.2.2 - 1]? = some (r.fn (e.c.val B.x0)) := by rw [c.vals, h1]; exact h2
    rw [if_pos a, if_pos a, this]
    exact h _ l (t, (e, (σ, τ))) nm ⟨rfl, _, rfl, fun v' x => by cases x; exact ⟨V, h1, h2⟩⟩
  · rw [if_neg a, if_neg a]; exact h _ l (t, (e, (σ, τ))) nm ⟨rfl, _, rfl, fun _ x => nomatch x⟩

structure Acted (i : Pt) (nm : Sl × Option In) (s : IS Γ S) (y : Phase Pt Pb In Sl X O) (s' : IS Γ S) : Prop where
  core : Core Γ P B.x0 s'.2.1 s'.2.2.2 s'.1
  g : Grow s.2.1 s'.2.1
  ap : s'.2.1.appr = s.2.1.appr
  x : TExt s.2.2.2 s'.2.2.2
  log : s'.1.log = s.1.log ∨ ∃ r v, s'.1.log = (i, r, v) :: s.1.log ∧ nameR Γ r = nm
  ph : PhOk Γ P s'.2.1 s'.2.2.2 s'.1.log i nm y
theorem Acted.after {i nm s s1 x s'} (q : Quiet Γ S s s1) (h : Acted (P := P) (B := B) i nm s1 x s') : Acted (P := P) (B := B) i nm s x s' :=
  ⟨h.core, q.g.trans h.g, h.ap.trans q.ap, q.x.trans h.x, q.t ▸ h.log, h.ph⟩
theorem quiet_core {s s' : IS Γ S} (q : Quiet Γ S s s') (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) : Core Γ P B.x0 s'.2.1 s'.2.2.2 s'.1 :=
  q.t ▸ c.mono q.g q.x q.ph
theorem sim_send (hB : B.Reads) {i a p m vs r} {s : IS Γ S} (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1)
    (w : Waits Γ P s.2.1 s.2.2.2 i a p m vs r) (mine : ∀ r' v, (i, r', v) ∈ s.1.log → nameR Γ r' = Γ.name a m → r'.lab.2.1 = m) :
    Sim Γ P B uY S ((opn i r).map fun _ => Phase.wait p m vs r) s (Acted (P := P) (B := B) i (Γ.name a m) s) := by
  have lab := w.2.1.1
  have n1 : nameR Γ r = Γ.name a m := by rw [nameR, lab]
  have n2 : r.lab.2.1 = m := by rw [lab]
  refine Sim.map (Sim.ask (Q := fun _ s' => Acted (P := P) (B := B) i (Γ.name a m) s (.wait p m vs r) s')
    (fun l nm f f' h _ => ?_) fun _ _ q => Sim.ret q)
  obtain ⟨t, e, σ, τ⟩ := s
  unfold rv; rw [E_hon, E_impl]
  simp only [bHon, Frm.box, impl]
  split
  · next adm =>
    rw [E_run_map, E_run_map]
    refine all_le Γ P B uY S i t τ r.G e σ _ _ fun b e' σ' q => ?_
    have c' := c.mono q.g q.x q.ph
    have w' := w.mono q.g q.x
    cases b with
    | false => exact h _ l (t, (e', (σ', τ))) nm ⟨c', q.g, q.ap, q.x, .inl rfl, ⟨a, rfl, w'⟩, mine⟩
    | true =>
      refine h _ ((i, r, r.fn (e'.c.val B.x0)) :: l) ({ t with log := (i, r, Γ.o0) :: t.log }, (e', (σ', τ)))
        (congrArg (List.cons (i, r)) nm) ⟨c'.log ⟨a, p, m, vs, w', w.2.1.2.2.1 ▸ hB _ _ adm.2.2.2⟩
          fun r' v' x y => n2 ▸ mine r' v' x (y.trans n1), q.g, q.ap, q.x, .inr ⟨r, _, rfl, n1⟩, ⟨a, rfl, w'⟩, fun r' v x y => ?_⟩
      rcases List.mem_cons.1 x with z | z
      · cases z; exact n2
      · exact mine _ _ z y
  · rw [E_ret, E_ret]; exact h _ l (t, (e, (σ, τ))) nm ⟨c, Grow.refl, rfl, TExt.refl _, .inl rfl, ⟨a, rfl, w⟩, mine⟩
theorem sim_advance (hB : B.Reads) {i a p W m vs} {s : IS Γ S} (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1)
    (k : Ctx Γ P s.2.1 i a p W m) (pr : Pre Γ s.2.1 a m vs)
    (mine : ∀ r' v, (i, r', v) ∈ s.1.log → nameR Γ r' = Γ.name a m → r'.lab.2.1 = m) :
    Sim Γ P B uY S (advance Γ i a p W m vs) s (Acted (P := P) (B := B) i (Γ.name a m) s) :=
  (sim_hp _ s).bind fun o _ ⟨q, d⟩ => match o, d with
    | none, _ => Sim.ret (Acted.after q ⟨quiet_core q c, Grow.refl, rfl, TExt.refl _, .inl rfl, trivial⟩)
    | some _, d => (sim_send hB (quiet_core q c) ⟨k.mono q.g, ⟨rfl, rfl, rfl, d⟩, pr.mono q.g⟩ (q.t ▸ mine)).imp fun _ _ h => h.after q
theorem sim_pstep (hB : B.Reads) {i x} (q : Act Sl In) {s : IS Γ S} (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1)
    (h : PhOk Γ P s.2.1 s.2.2.2 s.1.log i (nmOf Γ q) x) :
    Sim Γ P B uY S (pstep Γ P.ok i (Approved s.2.1.appr i) x q) s (Acted (P := P) (B := B) i (nmOf Γ q) s) := by
  have stay : ∀ s', Quiet Γ S s s' → Acted (P := P) (B := B) i (nmOf Γ q) s x s' := fun s' k =>
    ⟨quiet_core k c, k.g, k.ap, k.x, .inl (by rw [k.t]), by rw [k.t]; exact h.mono k.g k.x fun _ _ h _ => h⟩
  cases q with
  | begin a m =>
    cases x with
    | wait p m' vs r => exact Sim.ret (stay _ (Quiet.refl _))
    | done => exact Sim.ret (stay _ (Quiet.refl _))
    | idle =>
      refine (sim_infos i _ s).bind fun o s' ⟨k, ho⟩ => ?_
      cases o with
      | none => exact Sim.ret (stay _ k)
      | some p =>
        cases w : Γ.W a p with
        | none => simp only [Option.bind, w, Option.map]; exact Sim.ret (stay _ k)
        | some W =>
          simp only [Option.bind, w, Option.map]
          split
          · next t =>
            exact (sim_advance hB (quiet_core k c) ⟨(ho p rfl).1, w, t.1, t.2.1, k.ap ▸ t.2.2, (ho p rfl).2⟩ (.inl rfl)
              fun r' v y n => absurd n (h r' v (k.t ▸ y))).imp fun _ _ h => h.after k
          · exact Sim.ret (stay _ k)
  | next a m =>
    cases x with
    | idle => exact Sim.ret (stay _ (Quiet.refl _))
    | done => exact Sim.ret (stay _ (Quiet.refl _))
    | wait p m' vs r =>
      refine Sim.ask (sim_get i r s c) fun b s' ⟨e, o, eb, ho⟩ => ?_
      subst e eb
      cases o with
      | none => exact Sim.ret (stay _ (Quiet.refl _))
      | some v =>
        obtain ⟨⟨a', n, cx, ⟨lab, -⟩, pr⟩, mine⟩ := h
        obtain rfl : a = a' := name_fst n
        obtain ⟨V, hp, hv⟩ := ho v rfl
        show Sim _ _ _ _ _ (advance ..) _ (Acted i (Γ.name a m) _)
        have n' : Γ.name a m = Γ.name a m' := n
        rw [n']
        refine sim_advance hB c cx ?_ (n' ▸ mine)
        dsimp only [nameR] at hp; rw [lab] at hp hv
        have pre : vs <+: V := pr.elim (fun z => z ▸ List.nil_prefix) fun ⟨_, x, y⟩ => by cases hp.symm.trans x; exact y
        refine .inr ⟨V, hp, ?_⟩
        obtain ⟨u, rfl⟩ := pre
        dsimp only at hv
        rw [Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hv
        cases u with
        | nil => cases hv
        | cons y u => cases hv; exact ⟨u, by simp⟩

end Frm.Ad.W
