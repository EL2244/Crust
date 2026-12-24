import Model.SR.FrD
namespace E2E.SR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1}

def Rest (z : RW K) (plan : List (GK K × Sl)) (r : List (GK K × Big)) : Prop :=
  (∀ e ∈ fresh z.used plan, ∀ v, look z.Γ e.1 = some v → look r e.1 = some (blank e.2 v)) ∧
    ∀ k, k ∉ (fresh z.used plan).map (·.1) → look r k = none
theorem rest_gen {Γ : GT K} : ∀ {pl : List (GK K × Sl)} {zs : List Big}, (pl.map (·.1)).Nodup → zs.length = pl.length →
    (∀ e ∈ (pl.map (·.1)).zip zs, look Γ e.1 = some e.2) →
    (∀ e ∈ pl, ∀ v, look Γ e.1 = some v → look ((pl.zip zs).map fun e => (e.1.1, blank e.1.2 e.2)) e.1 = some (blank e.2 v)) ∧
      ∀ k, k ∉ pl.map (·.1) → look ((pl.zip zs).map fun e => (e.1.1, blank e.1.2 e.2)) k = none
  | [], _, _, _, _ => ⟨nofun, fun _ _ => rfl⟩
  | _ :: _, [], _, h, _ => nomatch h
  | a :: pl, u :: zs, nd, hl, hz => by
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := rest_gen (Γ := Γ) nd.2 (Nat.succ.inj hl) fun e he => hz e (List.mem_cons_of_mem _ he)
    have h0 : look Γ a.1 = some u := hz (a.1, u) List.mem_cons_self
    refine ⟨fun e he v hv => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · rw [h0] at hv; cases hv; simp [look]
      · have : a.1 ≠ e.1 := fun q => nd.1 (q ▸ List.mem_map_of_mem he)
        simp only [List.zip_cons_cons, List.map_cons, look, if_neg this]; exact ih.1 e he v hv
    · rw [List.map_cons, List.mem_cons, _root_.not_or] at hk
      simp only [List.zip_cons_cons, List.map_cons, look, if_neg (Ne.symm hk.1)]; exact ih.2 k hk.2
theorem rest_zip {z : RW K} {plan : List (GK K × Sl)} {zs : List Big} (nd : ((fresh z.used plan).map (·.1)).Nodup)
    (hl : zs.length = (fresh z.used plan).length) (hz : ∀ e ∈ ((fresh z.used plan).map (·.1)).zip zs, look z.Γ e.1 = some e.2) :
    Rest z plan (((fresh z.used plan).zip zs).map fun e => (e.1.1, blank e.1.2 e.2)) := rest_gen nd hl hz

namespace Tri
variable {c : Cx} {α β γ δ : Type} {x : SB K} {z : RW K} {D D' : α → SB K → Prop} {Q Q' : α → SB K → β → RW K → Prop}
theorem ret {a : α} {b : β} (h : Q a x b z) : Tri c D (.ret a) (.ret b) x z Q := fun f g H _ _ _ => by
  rw [Fr.runR_ret]; simp only [Prog.run, E_pure]; exact H (a, x) (b, z) h
theorem fail {T' : M K β} : Tri c D (Prog.fail : BP K α) T' x z Q := fun f g _ _ H _ => by
  rw [E_run_fail]; exact E_nonneg _ H
theorem doom {T : BP K α} {T' : M K β} (h : Post c T x D) : Tri c D T T' x z Q := fun _ _ _ HD H _ =>
  Rat.le_trans (E_le_const _ Rat.le_refl fun r hr => HD r (h r hr)) (E_nonneg _ H)
theorem mono {T : BP K α} {T' : M K β} (h : Tri c D T T' x z Q) (H : ∀ a y b v, Q a y b v → Q' a y b v)
    (HD : ∀ a y, D a y → D' a y) : Tri c D' T T' x z Q' := fun f g H1 H2 H3 H4 =>
  h f g (fun r r' q => H1 r r' (H _ _ _ _ q)) (fun r d => H2 r (HD _ _ d)) H3 H4
theorem bind {T : BP K α} {T' : M K β} {k : α → BP K γ} {k' : β → M K δ} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}
    (h : Tri c (fun a y => Post c (k a) y F) T T' x z Q) (H : ∀ a y b v, Q a y b v → Tri c F (k a) (k' b) y v S) :
    Tri c F (T.bind k) (T'.bind k') x z S := fun f g H1 H2 H3 H4 => by
  rw [Prog.E_run_bind, Fr.runR_bind]
  exact h _ _ (fun r r' q => H _ _ _ _ q f g H1 H2 H3 H4) (fun r d => E_le_const _ Rat.le_refl fun u hu => H2 u (d u hu))
    (fun _ => E_nonneg _ H3) fun b z => Fr.stable_run (k' b) g H4 z
theorem bindR {T : BP K γ} {T' : M K β} {k' : β → M K δ} {F : γ → SB K → Prop} {R : β → RW K → Prop}
    {S : γ → SB K → δ → RW K → Prop} (h : Tri c No (.ret ()) T' x z fun _ y b v => y = x ∧ R b v)
    (H : ∀ b v, R b v → Tri c F T (k' b) x v S) : Tri c F T (T'.bind k') x z S :=
  bind (T := .ret ()) (k := fun _ => T) (h.mono (fun _ _ _ _ q => q) fun _ _ d => d.elim) fun _ _ b v q => by
    obtain ⟨rfl, q⟩ := q; exact H b v q
theorem bindL {T : BP K α} {k : α → BP K γ} {T' : M K δ} {F : γ → SB K → Prop} {R : α → SB K → RW K → Prop}
    {S : γ → SB K → δ → RW K → Prop} (h : Tri c No T (.ret ()) x z fun a y _ v => R a y v)
    (H : ∀ a y v, R a y v → Tri c F (k a) T' y v S) : Tri c F (T.bind k) T' x z S :=
  bind (T' := .ret ()) (k' := fun _ => T') (h.mono (fun _ _ _ _ q => q) fun _ _ d => d.elim) fun a y _ v q => H a y v q
theorem post {T : BP K α} {T' : M K β} (h : Tri c D T T' x z Q) {P : α → SB K → Prop} (hP : Post c T x P) :
    Tri c D T T' x z fun a y b v => Q a y b v ∧ P a y := fun f g H1 H2 H3 H4 => by
  have := h (fun r => if P r.1 r.2 then f r else 0) g (fun r r' q => by
    by_cases p : P r.1 r.2
    · simp only [p, if_true]; exact H1 r r' ⟨q, p⟩
    · simp only [p, if_false]; exact H3 r') (fun r d => by
    by_cases p : P r.1 r.2
    · simp only [p, if_true]; exact H2 r d
    · simp only [p, if_false]; exact Rat.le_refl) H3 H4
  rwa [E_congr_supp (g := f) fun r hr => by simp only [hP r hr, if_true]] at this
theorem get {T : BP K α} {k : ISt K → M K β} (h : Tri c D T (k z.x.1) x z Q) : Tri c D T (.get k) x z Q := h
theorem gamR {k : GK K} {v : Big} (hr : readable k = true) (h : look z.Γ k = some v) :
    Tri c No (.ret ()) (gam k) x z fun _ y b z' => y = x ∧ b = v ∧ z' = z := fun f g H _ _ _ => by
  rw [Fr.E_runR]
  simp only [gam, Prog.via, implG, if_pos (Or.inl hr : readable k = true ∨ k ∈ z.known), Prog.bind, Prog.run, E_bind, E_pure]
  rw [E_lazy_some h]
  exact H ((), x) (v, z) ⟨rfl, rfl, rfl⟩
theorem gamK {k : GK K} {v : Big} (hr : readable k = true ∨ k ∈ z.known) (h : look z.Γ k = some v) :
    Tri c No (.ret ()) (gam k) x z fun _ y b z' => y = x ∧ b = v ∧ z' = z := fun f g H _ _ _ => by
  rw [Fr.E_runR]
  simp only [gam, Prog.via, implG, if_pos hr, Prog.bind, Prog.run, E_bind, E_pure]
  rw [E_lazy_some h]
  exact H ((), x) (v, z) ⟨rfl, rfl, rfl⟩
theorem freeR {k : GK K} (h : k ∈ z.used → k ∈ z.known) :
    Tri c No (.ret ()) (free k) x z fun _ y _ z' => y = x ∧ z' = { z with known := k :: z.known } := fun f g H _ _ _ => by
  rw [Fr.E_runR]
  simp only [free, Prog.via, implG, if_neg (fun a : k ∈ z.used ∧ k ∉ z.known => a.2 (h a.1)), Prog.bind, Prog.run, E_pure]
  exact H ((), x) ((), _) ⟨rfl, rfl⟩
theorem learnR {k : GK K} {v : Big} (hu : k ∈ z.used) (h : look z.Γ k = some v) :
    Tri c No (.ret ()) (learn k v) x z fun _ y _ z' => y = x ∧ z' = { z with known := k :: z.known } := fun f g H _ _ _ => by
  rw [Fr.E_runR]
  simp only [learn, Prog.via, implG, if_pos hu, Prog.bind, Prog.run, E_bind]
  rw [E_lazy_some h]
  simp only [if_true, Prog.bind, Prog.run, E_pure]
  exact H ((), x) ((), _) ⟨rfl, rfl⟩
theorem lookR {k : GK K} {v : Big} (hk : readable k = true ∨ (k ∈ z.used → k ∈ z.known)) (h : look z.Γ k = some v) :
    Tri c No (.ret ()) (look' k) x z fun _ y b z' => y = x ∧ b = v ∧
      z' = if readable k then z else { z with known := k :: z.known } := by
  unfold look'
  by_cases r : readable k = true
  · rw [if_pos r, if_pos r]; exact gamR r h
  · rw [if_neg r, if_neg r]
    refine bindR (freeR (hk.resolve_left r)) fun _ v e => ?_
    subst e; exact gamK (.inr List.mem_cons_self) h
theorem idlP {plan : List (GK K × Sl)} {q : Cmd} {R : Ans → IW → Prop}
    (nd : ((fresh z.used plan).map (·.1)).Nodup ∧ ((fresh z.used plan).map (·.2)).Nodup ∧
      ∀ e ∈ fresh z.used plan, readable e.1 = false ∧ e.1 ∉ z.known)
    (hΓ : ∀ e ∈ fresh z.used plan, (look z.Γ e.1).isSome)
    (h : ∀ ω : Om, (∀ e ∈ fresh z.used plan, ∀ v, look z.Γ e.1 = some v → Has e.2 ω v) →
      ∃ a w', R a w' ∧ Eqv (ist c.U c.cap c.E (.pure ω) z.w q) (.pure (a, w'))) :
    Tri c No (.ret ()) (idlP plan q) x z fun _ y a z' =>
      y = x ∧ z' = { z with used := (fresh z.used plan).map (·.1) ++ z.used, w := z'.w } ∧ R a.1 z'.w ∧ Rest z plan a.2 :=
    fun f g H _ _ _ => by
  rw [Fr.E_runR]
  simp only [SR.idlP, Prog.via, implG, if_neg (Classical.not_not.2 nd), Prog.run, E_pure]
  obtain ⟨zs, hl, hz, e⟩ := Fr.run_asks ((fresh z.used plan).map (·.1)) z.Γ (fun k hk => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk; exact hΓ e he) (α := SA K × RS K) (fun zs => .coin (unifT Om) fun c₀ =>
      .coin (ist c.U c.cap c.E (.pure ((((fresh z.used plan).map (·.2)).zip zs).foldr (fun e ω => put e.1 e.2 ω) c₀)) z.w q) fun r =>
        .ret (.ans r.1 (((fresh z.used plan).zip zs).map fun e => (e.1.1, blank e.1.2 e.2)),
          ((fresh z.used plan).map (·.1) ++ z.used, z.known, r.2))) _
  rw [Prog.E_run_bind, e]
  simp only [Prog.run, E_bind, E_pure, Prog.via]
  rw [← PF.E_one Fr.mass_om (f ((), x))]
  refine E_mono _ fun c₀ => ?_
  obtain ⟨a, w', hR, he⟩ := h _ fun e he v hv => Fr.has_plan nd.2.1 hl hz c₀ e he v hv
  rw [he, E_pure]
  exact H ((), x) ((a, _), ⟨z.x, _, _, w', z.Γ⟩) ⟨rfl, rfl, hR, rest_zip nd.1 (by simpa using hl) hz⟩
theorem idl {q : Cmd} {R : Ans → IW → Prop} (h : ∀ ω : Om, ∃ a w', R a w' ∧ Eqv (ist c.U c.cap c.E (.pure ω) z.w q) (.pure (a, w'))) :
    Tri c No (.ret ()) (idl q) x z fun _ y a z' => y = x ∧ z' = { z with w := z'.w } ∧ R a z'.w := by
  have e : fresh z.used ([] : List (GK K × Sl)) = [] := rfl
  have a := idlP (c := c) (x := x) (z := z) (plan := []) (q := q) (R := R) (by rw [e]; exact ⟨.nil, .nil, fun _ h => nomatch h⟩)
    (by rw [e]; exact fun _ h => nomatch h) fun ω _ => h ω
  rw [e] at a
  unfold SR.idl
  refine bindR (R := fun a z' => z' = { z with w := z'.w } ∧ R a.1 z'.w) (a.mono (fun _ _ _ _ q => ⟨q.1, q.2.1, q.2.2.1⟩) fun _ _ d => d)
    fun _ _ q => ret ⟨rfl, q⟩
theorem idlMsg {plan : List (GK K × Sl)} {q : Cmd} {R : Msg → IW → Prop}
    (nd : ((fresh z.used plan).map (·.1)).Nodup ∧ ((fresh z.used plan).map (·.2)).Nodup ∧
      ∀ e ∈ fresh z.used plan, readable e.1 = false ∧ e.1 ∉ z.known)
    (hΓ : ∀ e ∈ fresh z.used plan, (look z.Γ e.1).isSome)
    (h : ∀ ω : Om, (∀ e ∈ fresh z.used plan, ∀ v, look z.Γ e.1 = some v → Has e.2 ω v) →
      ∃ m w', R m w' ∧ Eqv (ist c.U c.cap c.E (.pure ω) z.w q) (.pure (.out (.msg m), w'))) :
    Tri c No (.ret ()) (idlMsg plan q) x z fun _ y a z' =>
      y = x ∧ z' = { z with used := (fresh z.used plan).map (·.1) ++ z.used, w := z'.w } ∧ R a.1 z'.w ∧ Rest z plan a.2 :=
  bindR (R := fun a z' => z' = { z with used := (fresh z.used plan).map (·.1) ++ z.used, w := z'.w } ∧
      (∃ m, a.1 = .out (.msg m) ∧ R m z'.w) ∧ Rest z plan a.2)
    (idlP (R := fun a w => ∃ m, a = .out (.msg m) ∧ R m w) nd hΓ fun ω hω =>
      let ⟨m, w', a, b⟩ := h ω hω; ⟨_, w', ⟨m, rfl, a⟩, b⟩) fun a _ ⟨q1, ⟨m, q2, q3⟩, q4⟩ => by
    obtain ⟨a1, a2⟩ := a; cases q2; exact ret ⟨rfl, q1, q3, q4⟩
end Tri

theorem stable_runR (c : Cx) {β : Type} (T' : M K β) (g : β × RW K → Rat) (hg : ∀ b (z : RW K), Stable fun Γ => g (b, { z with Γ := Γ }))
    (z : RW K) : Stable fun Γ => (runR c T' { z with Γ := Γ }).E g := Fr.stable_run T' g hg z
def iw0 (cap : Caps) : IW := ({}, .init, [], List.replicate cap.run none)
theorem stageS (U : Setup) (cap : Caps) (E : Env) {α : Type} (T : Prog (SQ K) (SA K) α) (g : α → IW → Rat) (hg : ∀ a w, 0 ≤ g a w) :
    ((T.via (implG U cap E) ([], [], iw0 cap)).run lzG []).E (fun r => g r.1.1 r.1.2.2.2) ≤
      ((T.via implS ([], [])).run (ist U cap E (unifT Om)) (iw0 cap)).E fun r => g r.1.1 r.2 :=
  Fr.stage U cap E T g hg [] [] _ [] [] ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
theorem play_lazy (U : Setup) (cap : Caps) {α : Type} (A : Adv α) (fin : Env → α → World → Prog VQ VA Bool) :
    play U cap false A fin engL ≤ play U cap false A fin eng := Fr.lazy_le U cap A fin
theorem play_eq (U : Setup) (cap : Caps) {α : Type} (A : Adv α) (fin : Env → α → World → Prog VQ VA Bool) :
    play (wide U cap) cap false A fin engL = envLaw.E fun E => ((A E).run (ist U cap E (unifT Om)) (iw0 cap)).E fun r =>
      ((fin E r.1 r.2.1).run (vst E cap (unifT Om)) r.2.2).Pr (·.1) := by
  unfold play
  refine E_congr _ fun E => ?_
  have i0 : ∀ (n : Nat) (G : List LSt → Rat), (iid (Dist.pure (none : LSt)) n).E G = G (List.replicate n none) := fun n => by
    induction n with
    | zero => intro G; simp [iid]
    | succ n ih => intro G; simp only [iid, E_bind, E_pure, E_map, ih]; rfl
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  have i2 : ∀ G : VSt × Table Bytes Y × List LSt → Rat, (vaultSys E engL cap.run).init.E G = G (iw0 cap).2 := fun G =>
    (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (i0 _ _))))
  refine (i2 _).trans ((Prog.E_run_bind (vst E cap (unifT Om)) _ _ _ _).trans ?_)
  exact Prog.E_run_via (ctrl (wide U cap) cap E false) (vst E cap (unifT Om)) (A E) {} (VSt.init, [], List.replicate cap.run none)
    fun r => ((fin E r.1 r.2.1).run (vst E cap (unifT Om)) r.2.2).E fun u => ind u.1

end E2E.SR
