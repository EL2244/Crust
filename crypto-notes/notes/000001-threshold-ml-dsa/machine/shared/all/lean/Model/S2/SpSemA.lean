import Model.S2.SpDefs
import Model.S2.Join
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.RO E2E.QM
open E2E.TR (GK SB Sh hid isVal kst)
variable {K : Kem1}
attribute [local irreducible] unifT tabs

abbrev TD (K : Kem1) := Table (IX K) Big
def EE (D : TD K) (a : Rat) (b : (IX K → Big) → Rat) : Prop := Ev fun zs => a = spare₂ zs fun g => b (Q.over D g)
theorem fullB : Skel.Q.Full (univ Big) := ⟨nodup_univ, mem_univ⟩
namespace EE
variable {D : TD K} {a a' : Rat} {b b' : (IX K → Big) → Rat}
theorem const (h : ∀ g, b g = a) : EE D a b := ⟨[], fun zs _ _ => by
  show a = (tabs _ _ zs).E fun g => b (Q.over D g)
  rw [E_congr _ fun g => h (Q.over D g), E_const, tabs_mass fullB, Rat.one_mul]⟩
theorem to (h : EE D a' b') (e : a = a') (e' : ∀ g, b (Q.over D g) = b' (Q.over D g)) : EE D a b :=
  Ev.mono h fun zs _ x => by rw [e, x]; exact E_congr _ fun g => (e' g).symm
theorem E {ι : Type} (d : Dist ι) {a : ι → Rat} {b : ι → (IX K → Big) → Rat} (h : ∀ i, EE D (a i) (b i)) :
    EE D (d.E a) fun g => d.E fun i => b i g :=
  (Ev.supp h d).mono fun zs _ x => by unfold spare₂ at *; rw [E_comm]; exact E_congr_supp x
theorem fresh {k : IX K} (hk : look D k = none) {a : Big → Rat} (h : ∀ y, EE ((k, y) :: D) (a y) b) : EE D ((unifT Big).E a) b := by
  have z : Ev fun zs : List (IX K) => k ∈ zs := ⟨[k], fun _ _ h => h k List.mem_cons_self⟩
  refine ((Ev.supp h (unif (univ Big))).and z).mono fun zs n x => ?_
  unfold spare₂ at *
  rw [tabs_resample fullB _ n x.2, E_comm, show unifT Big = unif (univ Big) by unfold unifT; rfl]
  refine E_congr_supp fun y hy => (x.1 y hy).trans (E_congr _ fun g => ?_)
  rw [over_cons, Skel.Q.over_set D g y hk]
theorem pair {ι : Type} {d d' : Dist ι} {p : ι → ι → Prop} {a : ι → Rat} {b : ι → (IX K → Big) → Rat}
    (c : ∀ F F' : ι → Rat, (∀ r r', d.Supp r → d'.Supp r' → p r r' → F r = F' r') → d.E F = d'.E F')
    (h : ∀ r r', p r r' → EE D (a r) (b r')) : EE D (d.E a) fun g => d'.E fun i => b i g := by
  have one : ∀ r r', Ev fun zs => p r r' → a r = spare₂ zs fun g => b r' (Q.over D g) := fun r r' => by
    by_cases e : p r r'
    · exact Ev.mono (h r r' e) fun _ _ x _ => x
    · exact ⟨[], fun _ _ _ x => absurd x e⟩
  refine (Ev.supp (fun r => Ev.supp (one r) d') d).mono fun zs _ x => ?_
  unfold spare₂ at *
  rw [E_comm]
  exact c _ _ fun r r' s s' q => x r s r' s' q
end EE

abbrev Z (K : Kem1) := Table (GK K) Big × List (GK K)
structure Inv (D : TD K) (A B : GK K → Option Big) (Γ' Γ : Table (GK K) Big) : Prop where
  gam : ∀ k, look Γ' k = (look Γ k).or (if isVal k.1 then none else look D (.inl k))
  priv : ∀ k : GK K, isW k.2 → A k = (B k).or (look D (.inr k))
theorem look_cons' {X Y : Type} [DecidableEq X] (x : X) (y : Y) (t : Table X Y) (z : X) :
    look ((x, y) :: t) z = if x = z then some y else look t z := rfl
theorem Inv.both {D : TD K} {A B Γ' Γ} (h : Inv D A B Γ' Γ) (k : GK K) (y : Big) : Inv D A B ((k, y) :: Γ') ((k, y) :: Γ) :=
  ⟨fun z => by rw [look_cons', look_cons']; split; rfl; exact h.gam z, h.priv⟩
theorem Inv.right {D : TD K} {A B Γ' Γ} (h : Inv D A B Γ' Γ) {k : GK K} {y : Big} (e : look Γ' k = some y) : Inv D A B Γ' ((k, y) :: Γ) :=
  ⟨fun z => by rw [look_cons']; split; (next c => subst c; exact e); exact h.gam z, h.priv⟩
theorem Inv.left {D : TD K} {A B Γ' Γ} (h : Inv D A B Γ' Γ) {k : GK K} (v : isVal k.1 = false) (e : look Γ' k = none) (y : Big) :
    Inv ((.inl k, y) :: D) A B ((k, y) :: Γ') Γ := by
  refine ⟨fun z => ?_, fun z w => by rw [look_cons', if_neg nofun]; exact h.priv z w⟩
  rw [look_cons', look_cons']
  by_cases c : k = z
  · subst c
    have := h.gam k; rw [e] at this
    rw [if_pos rfl, if_pos rfl, v, (Option.or_eq_none_iff.1 this.symm).1]; rfl
  · rw [if_neg c, if_neg fun q => c (Sum.inl.inj q)]; exact h.gam z
theorem Inv.miss {D : TD K} {A B Γ' Γ} (h : Inv D A B Γ' Γ) {k : GK K} (e : look Γ' k = none) :
    look Γ k = none ∧ (isVal k.1 = false → look D (.inl k) = none) := by
  have := h.gam k; rw [e] at this
  have t := Option.or_eq_none_iff.1 this.symm
  exact ⟨t.1, fun v => by have := t.2; rwa [v] at this⟩
noncomputable def upd1 (A : GK K → Option Big) (k : GK K) (y : Big) : GK K → Option Big := fun z => if k = z then some y else A z
theorem Inv.new {D : TD K} {A B Γ' Γ} (h : Inv D A B Γ' Γ) {k : GK K} (w : isW k.2) (e : A k = none) (y : Big) :
    Inv ((.inr k, y) :: D) (upd1 A k y) B Γ' Γ := by
  refine ⟨fun z => by rw [look_cons', if_neg (show ¬ (Sum.inr k : IX K) = .inl z from nofun)]; exact h.gam z, fun z q => ?_⟩
  rw [look_cons']; unfold upd1
  by_cases c : k = z
  · subst c
    have := h.priv k w; rw [e] at this
    rw [if_pos rfl, if_pos rfl, (Option.or_eq_none_iff.1 this.symm).1]; rfl
  · rw [if_neg c, if_neg fun q => c (Sum.inr.inj q)]; exact h.priv z q
theorem Inv.got {D : TD K} {A B Γ' Γ} (h : Inv D A B Γ' Γ) {k : GK K} {y : Big} (e : A k = some y) : Inv D A (upd1 B k y) Γ' Γ :=
  ⟨h.gam, fun z q => by unfold upd1; split; (next c => subst c; exact e); exact h.priv z q⟩
theorem Wr.left {A B} {x y : SB K} (h : Wr A B x y) {k : GK K} (w : isW k.2) (b : Big) : Wr (upd1 A k b) B (addP x k b) y :=
  ⟨by rw [h.1]; rfl, fun z q => by
      show look ((k, b) :: x.1.priv) z = _
      rw [look_cons', if_neg fun c : k = z => q (c ▸ w)]; exact h.2.1 z q,
   fun z q => ⟨by show look ((k, b) :: x.1.priv) z = _; rw [look_cons', (h.2.2 z q).1]; rfl, (h.2.2 z q).2⟩⟩
theorem Wr.right {A B} {x y : SB K} (h : Wr A B x y) {k : GK K} (w : isW k.2) (b : Big) : Wr A (upd1 B k b) x (addP y k b) :=
  ⟨h.1, fun z q => by
      show _ = look ((k, b) :: y.1.priv) z
      rw [look_cons', if_neg fun c : k = z => q (c ▸ w)]; exact h.2.1 z q,
   fun z q => ⟨(h.2.2 z q).1, by show look ((k, b) :: y.1.priv) z = _; rw [look_cons', (h.2.2 z q).2]; rfl⟩⟩
theorem Wr.wkey {A B} {x y : SB K} (h : Wr A B x y) (q : BQ K) : wkey x.1 q = wkey y.1 q := by rw [h.1]; rfl
theorem wkey_w {s : ISt K} {q : BQ K} {k : GK K} (h : wkey s q = some k) : isW k.2 := by
  have := (Option.filter_eq_some_iff.1 h).2; simpa using this
theorem over_some {D : TD K} {k : IX K} {y : Big} (h : look D k = some y) (g : IX K → Big) : Q.over D g k = y := by
  unfold Q.over; rw [h]; rfl
theorem over_top (D : TD K) (k : IX K) (y : Big) (g : IX K → Big) : Q.over ((k, y) :: D) g k = y :=
  over_some ((look_cons' k y D k).trans (if_pos rfl)) g

section
variable [Tb K] {cd : Codec} {nk cm : Nat} {σ : Type} {st : Step σ Cmd Ans}
noncomputable def stL (st : Step σ Cmd Ans) : Step (Z K × σ) (TR.SQ K) (TR.SA K) := Prog.wrap TR.implS st
noncomputable def stR (cd : Codec) (nk cm : Nat) (st : Step σ Cmd Ans) (g : IX K → Big) : Step (Z K × σ) (TS.SQ K) (TS.SA K) :=
  Prog.wrap (implE g cd nk cm) st
theorem L_gam (Γ u s k) (φ : TR.SA K × (Z K × σ) → Rat) :
    (stL st ((Γ, u), s) (.gam k)).E φ = (TR.lzG Γ k).E fun r => φ (.big r.1, ((r.2, u), s)) := by
  simp only [stL, Prog.wrap, TR.implS, run, E_map, E_bind, E_pure]
theorem R_gam (g Γ u s k) (φ : TS.SA K × (Z K × σ) → Rat) :
    (stR cd nk cm st g ((Γ, u), s) (.gam k)).E φ = (TR.lz (law₂ g) Γ k).E fun r => φ (.big r.1, ((r.2, u), s)) := by
  simp only [stR, Prog.wrap, implE, run, E_map, E_bind, E_pure]
theorem lawG_unif {k : GK K} (v : isVal k.1 = false) : TR.lawG k = unifT Big := by
  obtain ⟨n, c⟩ := k; cases n <;> first | rfl | cases v

theorem bis_sem (hS : StmtStore K) {α : Type} {A B} {P : Prog (TR.SQ K) (TR.SA K) (α × SB K)} {P'} (b : Bis cd nk cm A B P P')
    {F : (α × SB K) × (Z K × σ) → Rat} {F' : (α × SB K) × (Z K × σ) → (IX K → Big) → Rat}
    (hF : ∀ a A B x y D Γ' Γ u s, Wr A B x y → Inv D A B Γ' Γ → EE D (F ((a, x), ((Γ', u), s))) (F' ((a, y), ((Γ, u), s)))) :
    ∀ D Γ' Γ u s, Inv D A B Γ' Γ →
      EE D ((P.run (stL st) ((Γ', u), s)).E F) fun g => (P'.run (stR cd nk cm st g) ((Γ, u), s)).E fun r => F' r g := by
  induction b with
  | ret a w => exact fun D Γ' Γ u s I => (hF a _ _ _ _ D Γ' Γ u s w I).to (E_pure _ _) fun _ => E_pure _ _
  | coin d _ ih => exact fun D Γ' Γ u s I => (EE.E d fun b => ih b D Γ' Γ u s I).to (E_bind _ _ _) fun _ => E_bind _ _ _
  | @ask A B q k k' _ ih =>
    intro D Γ' Γ u s I
    cases q with
    | gam x =>
      refine EE.to (b' := fun g => (TR.lz (law₂ g) Γ x).E fun r => ((k' (.big r.1)).run (stR cd nk cm st g) ((r.2, u), s)).E fun r => F' r g) ?_
        ((E_bind _ _ _).trans (L_gam ..)) fun g => (E_bind _ _ _).trans (R_gam ..)
      cases e : look Γ' x with
      | some y =>
        rw [TR.lz_some e]
        cases e' : look Γ x with
        | some y' =>
          have := I.gam x; rw [e, e'] at this; cases this
          exact (ih (.big y) D Γ' Γ u s I).to rfl fun g => TR.lz_some e' _
        | none =>
          have t := I.gam x; rw [e, e', Option.none_or] at t
          cases v : isVal x.1 with
          | true => rw [v] at t; cases t
          | false =>
            rw [v] at t
            refine (ih (.big y) D Γ' _ u s (I.right e)).to rfl fun g => (TR.lz_none e' _).trans ?_
            unfold law₂; rw [v, if_neg Bool.false_ne_true, E_pure, over_some t.symm]; rfl
      | none =>
        rw [TR.lz_none e]
        have n := I.miss e
        cases v : isVal x.1 with
        | true =>
          refine (EE.E (TR.lawG x) fun y => ih (.big y) D _ _ u s (I.both x y)).to rfl fun g => (TR.lz_none n.1 _).trans ?_
          unfold law₂; rw [v, if_pos rfl]; rfl
        | false =>
          rw [lawG_unif v]
          refine EE.fresh (n.2 v) fun y => (ih (.big y) _ _ _ u s ((I.left v e y).right (k := x) (y := y) (if_pos rfl))).to rfl
            fun g => (TR.lz_none n.1 _).trans ?_
          unfold law₂; rw [v, if_neg Bool.false_ne_true, E_pure, over_top]; rfl
    | free x =>
      refine (ih .ok D Γ' Γ u s I).to ?_ fun g => ?_
      · simp only [stL, Prog.wrap, TR.implS, run, E_map, E_bind, E_pure]
      · simp only [stR, upQ, upA, Prog.wrap, implE, run, E_map, E_bind, E_pure]
    | learn x v =>
      refine (ih .ok D _ _ u s (I.both x v)).to ?_ fun g => ?_
      · simp only [stL, Prog.wrap, TR.implS, run, E_map, E_bind, E_pure]
      · simp only [stR, upQ, upA, Prog.wrap, implE, run, E_map, E_bind, E_pure]
    | idl pl c =>
      refine (EE.E (iid (unifT Big) (TR.fresh u pl).length) fun zs => EE.E (st s c) fun r =>
        ih (.ans r.1 (((TR.fresh u pl).zip zs).map fun e => (e.1.1, TR.blank e.1.2 e.2))) D Γ' Γ ((TR.fresh u pl).map (·.1) ++ u) r.2 I).to ?_ fun g => ?_
      · simp only [stL, Prog.wrap, TR.implS, run, E_map, E_bind, E_pure]
      · simp only [stR, upQ, upA, Prog.wrap, implE, run, E_map, E_bind, E_pure]
  | @box A B x y q k k' w ok _ ih =>
    intro D Γ' Γ u s I
    have go : ∀ {A B x y D}, Wr A B x y → Inv D A B Γ' Γ → (∀ k, wkey y.1 q = some k → A k ≠ none ∧ A k = B k) →
        EE D ((kst K cd nk cm x q).E fun r => ((k r).run (stL st) ((Γ', u), s)).E F) fun g =>
          (kst K cd nk cm y q).E fun r => ((k' (.res r)).run (stR cd nk cm st g) ((Γ, u), s)).E fun r => F' r g := fun {A B x y D} w I c =>
      EE.pair (p := fun r r' => r.1 = r'.1 ∧ Wr A B r.2 r'.2)
        (fun G G' h => (hS cd nk cm q).2 A B x y w ok c G G' fun r r' a b e z => h r r' a b ⟨e, z⟩)
        fun r r' h => by
          obtain ⟨a, x'⟩ := r; obtain ⟨a', y'⟩ := r'; obtain ⟨e, z⟩ := h
          cases e; exact ih a A B x' y' z D Γ' Γ u s I
    refine EE.to (b' := fun g => (kst K cd nk cm (pre g y q) q).E fun r => ((k' (.res r)).run (stR cd nk cm st g) ((Γ, u), s)).E fun r => F' r g) ?_
      (E_bind _ _ _) fun g => by simp only [stR, Prog.wrap, implE, run, E_map, E_bind, E_pure]
    rcases e : wkey y.1 q with _ | κ
    · exact (go w I fun k h => by rw [e] at h; cases h).to rfl fun g => by unfold pre; rw [e]
    · skip
      have iw := wkey_w e
      have smk : ∀ b, wkey (addP y κ b).1 q = some κ := fun b => e
      have up : ∀ (C : GK K → Option Big) b, upd1 C κ b κ = some b := fun _ _ => if_pos rfl
      cases eB : B κ with
      | some b =>
        have eA : A κ = some b := by rw [I.priv κ iw, eB]; rfl
        refine (go w I fun k h => by rw [e] at h; cases h; rw [eA, eB]; exact ⟨nofun, rfl⟩).to rfl fun g => ?_
        unfold pre; rw [e]; dsimp only; rw [if_neg (by rw [(w.2.2 κ iw).2, eB]; nofun)]
      | none =>
        have pr : ∀ g, pre g y q = addP y κ (g (.inr κ)) := fun g => by
          unfold pre; rw [e]; dsimp only; rw [if_pos (by rw [(w.2.2 κ iw).2, eB])]
        cases eA : A κ with
        | some b =>
          have t := I.priv κ iw; rw [eA, eB, Option.none_or] at t
          refine (go (w.right iw b) (I.got eA) fun k h => by
            rw [smk] at h; cases h; rw [eA, up]; exact ⟨nofun, rfl⟩).to rfl fun g => ?_
          rw [pr, over_some t.symm]
        | none =>
          have t := I.priv κ iw; rw [eA, eB, Option.none_or] at t
          rw [(hS cd nk cm q).1 x κ ((w.wkey q).trans e) ((w.2.2 κ iw).1.trans eA)]
          refine EE.fresh t.symm fun b => (go ((w.left iw b).right iw b) ((I.new iw eA b).got (up _ _)) fun k h => by
            rw [smk] at h; cases h; rw [up, up]; exact ⟨nofun, rfl⟩).to rfl fun g => ?_
          rw [pr, over_top]
end

end E2E.S2.Sp
