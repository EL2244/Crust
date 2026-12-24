import Frm.ArrMutBase
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt In K Z D : Type} [CommRing K]

abbrev Rq (Pt In K : Type) := Req Pt (Lab Unit In) K K
abbrev Ps (Pt In K : Type) := Pt → Lss.St Pt Pt Unit (Lab Unit In) K K
abbrev Tg (Pt In K : Type) := List (Pt × Msg Pt Pt (Lab Unit In) K K)
abbrev Es (Pt In K Z : Type) := Ps Pt In K × (((Cache Unit K × Vis K) × (Z × Option Z)) × Tg Pt In K)
abbrev Net (Pt In K D : Type) := Ps Pt In K → D → Prog (LH Pt Pt (Lab Unit In) K K) (LB Unit Pt K) (Bool × Ps Pt In K)
variable (S : Par Pt Pt K) (B : BoxPar Pt K K) (d : Dist Z) (val : Z → Nat → K)
/-- Shamir openings on Sh, with the test net of a delivered list. -/
noncomputable def layer (net : Net Pt In K D) :=
  (⟨Ps Pt In K, fun _ => {}, paH S B, net⟩ : Proto (BH Pt (Lab Unit In) K K) (BB Unit K) D Bool _ _).on
    (((deal S B.cor B.x0).on (vault Pt d val)).par (tags B.cor (Msg Pt Pt (Lab Unit In) K K)))
noncomputable def vh : SS (Z × Option Z) Pt Unit K := (vault Pt d val).hon
noncomputable def below : Step (((Cache Unit K × Vis K) × (Z × Option Z)) × Tg Pt In K) (LH Pt Pt (Lab Unit In) K K) (LB Unit Pt K) :=
  both (wrap (dlH S B.cor B.x0) (vh d val)) (tgH B.cor)
/-- The opening share of j when all sharings of 0 are 0. -/
noncomputable def ent0 (x : Z) (j : Pt) (r : Rq Pt In K) : Pt → K := S.ent j r fun g => S.share (fun _ => 0) (val x g) j
structure At (s : Z × Option Z) (got : Pt → List (Rq Pt In K × K)) (T : Tg Pt In K) (t : Es Pt In K Z) : Prop where
  src : t.2.1.2 = s
  tag : t.2.2 = T
  c : ∀ g y, t.2.1.1.1 g = some y → y.2 = val s.1 g
  v : ∀ k, t.2.1.1.2.at K k = fun _ => 0
  sh : ∀ i g y, (t.1 i).sh g = some y → y.2 = S.share (fun _ => 0) (val s.1 g) i
  own : ∀ i m, (i, m) ∈ T → m ∈ (t.1 i).own
  got : ∀ i, (t.1 i).got = got i
variable {S B d val}
theorem keep_all {Y : Type} {c : Cache Unit Y} {p : Nat → Y} (h : ∀ g y, c g = some y → y.2 = p g) (g : Nat) :
    ∀ k y, c.keep g ((), p g) k = some y → y.2 = p k := fun k y e => by
  by_cases w : k = g
  · subst w
    by_cases z : (c k).isSome
    · rw [Cache.keep, if_pos z] at e; exact h _ _ e
    · rw [keep_new _ z] at e; cases e; rfl
  · rw [keep_ne _ _ w] at e; exact h _ _ e
theorem read_at {s : Z × Option Z} {c : Cache Unit K} {v : Vis K} {a : Cache Unit (Pt → K)} {i : Pt} {g : Nat}
    (hg : g ≠ 0 ∨ s.2 = some s.1) (hc : ∀ g y, c g = some y → y.2 = val s.1 g) (hv : ∀ k, v.at K k = fun _ => 0) (F) :
    ((read1 a i g).run (wrap (dlH S B.cor B.x0) (vh d val)) ((c, v), s)).E F =
      F ((some (), a.keep g ((), S.share (fun _ => 0) (val s.1 g) i)), ((c.keep g ((), val s.1 g), v.fix K (g, S.com i)), s)) := by
  have r : rd val s g = some ((), val s.1 g) := if_neg fun z => hg.elim (· z.1) z.2
  have k : ∀ {Y : Type} (c : Cache Unit Y) y, (c.keep g y g).map (·.1) = some () := fun c y => by
    have := keep_some c g y; cases e : c.keep g y g <;> simp_all
  have z : (c.keep g ((), val s.1 g)).val B.x0 g = val s.1 g := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (keep_some c g ((), val s.1 g))
    simp only [Cache.val, e, Option.map_some, Option.getD_some]; exact keep_all hc g g y e
  simp only [read1, E_ask, E_wrap, dlH_eq, E_run_map, vh, vault, E_pure, r, E_ret, k, z, hv]
theorem fix_zero {v : Vis K} (hv : ∀ k, v.at K k = fun _ => 0) (k) : ∀ k', (v.fix K k).at K k' = fun _ => 0 := fun k' => by
  by_cases e : k' = k
  · subst e; simp only [Vis.fix, Vis.at, put_self, Option.getD_some]; exact hv _
  · simp only [Vis.fix, Vis.at, put_ne _ _ e]; exact hv _
theorem readAll_at {s : Z × Option Z} {i : Pt} : ∀ {G : List Nat} {c : Cache Unit K} {v : Vis K} {a : Cache Unit (Pt → K)}, 0 ∉ G →
    (∀ g y, c g = some y → y.2 = val s.1 g) → (∀ k, v.at K k = fun _ => 0) →
    (∀ g y, a g = some y → y.2 = S.share (fun _ => 0) (val s.1 g) i) →
    ∃ c' v' a', (∀ g y, c' g = some y → y.2 = val s.1 g) ∧ (∀ k, Vis.at K v' k = fun _ => 0) ∧
      (∀ g y, a' g = some y → y.2 = S.share (fun _ => 0) (val s.1 g) i) ∧ Ext a a' ∧ (∀ g ∈ G, (a' g).isSome) ∧
      ∀ F, ((readAll i G a).run (wrap (dlH S B.cor B.x0) (vh d val)) ((c, v), s)).E F = F ((true, a'), ((c', v'), s))
  | [], c, v, a, _, hc, hv, ha => ⟨c, v, a, hc, hv, ha, Ext.refl _, nofun, fun F => E_ret _ _ _ _⟩
  | g :: l, c, v, a, h, hc, hv, ha => by
    obtain ⟨c', v', a', h1, h2, h3, h4, h5, h6⟩ := readAll_at (G := l) (fun m => h (List.mem_cons_of_mem _ m)) (keep_all hc g)
      (fix_zero hv (g, S.com i)) (keep_all (p := fun g => S.share (fun _ => 0) (val s.1 g) i) ha g)
    refine ⟨c', v', a', h1, h2, h3, (keep_ext _ _ _).trans h4, fun k m => (List.mem_cons.1 m).elim
      (fun e => e ▸ h4.some (keep_some _ _ _)) (h5 k), fun F => ?_⟩
    simp only [readAll, E_run_bind, read_at (.inl fun e => h (e ▸ List.mem_cons_self ..)) hc hv, Option.isSome_some, if_true, h6]
variable {s : Z × Option Z} {got : Pt → List (Rq Pt In K × K)} {T : Tg Pt In K} {t : Es Pt In K Z}
theorem At.put (h : At S val s got T t) {i : Pt} {p c v T'} (hc : ∀ g y, c g = some y → y.2 = val s.1 g) (hv : ∀ k, Vis.at K v k = fun _ => 0)
    (ha : ∀ g y, p.sh g = some y → y.2 = S.share (fun _ => 0) (val s.1 g) i)
    (ho : ∀ j m, (j, m) ∈ T' → (j = i → m ∈ p.own) ∧ (j ≠ i → (j, m) ∈ T)) :
    At S val s (put got i p.got) T' (put t.1 i p, ((c, v), s), T') := by
  refine ⟨rfl, rfl, hc, hv, fun j => ?_, fun j m k => ?_, fun j => ?_⟩ <;> by_cases e : j = i
  · subst e; simp only [put_self]; exact ha
  · simp only [put_ne _ _ e]; exact h.sh j
  · subst e; simp only [put_self]; exact (ho _ _ k).1 rfl
  · simp only [put_ne _ _ e]; exact h.own _ _ ((ho _ _ k).2 e)
  · subst e; simp only [put_self]
  · simp only [put_ne _ _ e]; exact h.got j
noncomputable def eH (S : Par Pt Pt K) (B : BoxPar Pt K K) (d : Dist Z) (val : Z → Nat → K) :
    Step (Es Pt In K Z) (BH Pt (Lab Unit In) K K) (BB Unit K) := wrap (paH S B) (below S B d val)
theorem e_info (h : At S val s got T t) (i : Pt) {g : Nat} (hg : g ≠ 0 ∨ s.2 = some s.1) :
    ∃ t', At S val s got T t' ∧ ∀ F, (eH S B d val t (.info i g)).E F = F (.pub (some ()), t') := by
  obtain ⟨ps, ⟨⟨c, v⟩, s'⟩, T'⟩ := t
  obtain rfl : s = s' := h.src.symm
  obtain rfl : T = T' := h.tag.symm
  have := h.put (i := i) (p := { ps i with sh := (ps i).sh.keep g ((), S.share (fun _ => 0) (val s.1 g) i) }) (keep_all h.c g) (fix_zero h.v (g, S.com i))
    (keep_all (p := fun g => S.share (fun _ => 0) (val s.1 g) i) (h.sh i) g) fun j m k => ⟨fun e => e ▸ h.own j m k, fun _ => k⟩
  rw [show ({ ps i with sh := _ } : Lss.St ..).got = got i from h.got i, put_id] at this
  exact ⟨_, this, fun F => by simp only [eH, below, E_wrap, paH, onCall, who, E_run_map, E_bothL, read_at hg h.c h.v]⟩
theorem e_opn (h : At S val s got T t) {i : Pt} {r : Rq Pt In K} (ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn)
    (hr : Rd r.G r.fn) (h0 : 0 ∉ r.G) : ∃ t', At S val s got ((i, r, ent0 S val s.1 i r) :: T) t' ∧
      ∀ F, (eH S B d val t (.opn i r)).E F = F (.bit true, t') := by
  obtain ⟨ps, ⟨⟨c, v⟩, s'⟩, T'⟩ := t
  obtain rfl : s = s' := h.src.symm
  obtain rfl : T = T' := h.tag.symm
  obtain ⟨c', v', a', h1, h2, h3, -, h5, h6⟩ := readAll_at (S := S) (B := B) (d := d) h0 h.c h.v (h.sh i)
  have e : S.ent i r (Cache.val a' fun _ => 0) = ent0 S val s.1 i r := funext fun k => by
    unfold ent0 Par.ent; split
    · refine hr _ _ fun g m => ?_
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h5 g m)
      simp only [Cache.val, e, Option.map_some, Option.getD_some, h3 g y e]
    · rfl
  have := h.put (i := i) (p := { ps i with sh := a', own := (r, ent0 S val s.1 i r) :: (ps i).own })
    (T' := (i, r, ent0 S val s.1 i r) :: T) h1 h2 h3 fun j m k => by
      rcases List.mem_cons.1 k with z | z
      · cases z; exact ⟨fun _ => List.mem_cons_self .., fun n => absurd rfl n⟩
      · exact ⟨fun e => List.mem_cons_of_mem _ (e ▸ h.own j m z), fun _ => z⟩
  rw [show ({ ps i with sh := a', own := _ } : Lss.St ..).got = got i from h.got i, put_id] at this
  refine ⟨_, this, fun F => ?_⟩
  simp only [eH, below, E_wrap, paH, onCall, who, E_run_map, if_pos ok, E_run_bind, E_bothL]
  rw [show ∀ F, ((readAll i r.G (ps i).sh).run (wrap (dlH S B.cor B.x0) (vh d val)) ((c, v), s)).E F = _ from h6]
  simp only [if_true, E_run_map, E_bothR, call, E_ask, tgH_send, E_pure, E_ret, e]
theorem e_get (h : At S val s got T t) (i : Pt) (r : Rq Pt In K) (F) :
    (eH S B d val t (.get i r)).E F = F (.val (lookup (got i) r), t) := by
  obtain ⟨ps, z⟩ := t
  simp only [eH, E_wrap, paH, onCall, who, E_run_map, E_ret, put_id, show (ps i).got = got i from h.got i]
/-- A delivery q that party i accepts with the value y for r. -/
def Takes (S : Par Pt Pt K) (B : BoxPar Pt K K) (net : Net Pt In K D) (q : D) (i : Pt) (r : Rq Pt In K) (V : List Pt)
    (e : Pt → Pt → K) (y : K) : Prop := ∀ ps, (r, e i) ∈ (ps i).own → net ps q =
  (inR (checkEach (fun j => (r, e j)) (V.filter (· ≠ i)))).map fun b => (b, if b then put ps i { ps i with got := (r, y) :: (ps i).got } else ps)
theorem takes_lss {i r e} (hi : B.cor i = false) (hc : ∃ v, S.Code (S.com i) r.W e v) :
    Takes (In := In) S B (paN S B) (i, r, e) i r r.W e (S.value (S.com i) r.W e) := fun ps h => by
  simp only [paN, hi, Bool.false_eq_true, if_false, onList, h, hc, and_self, if_true]
  generalize inR (checkEach (fun j => (r, e j)) (r.W.filter (· ≠ i))) = p
  induction p with
  | ret b => cases b <;> simp only [Prog.map, Prog.bind, if_true, Bool.false_eq_true, if_false, put_id]
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
theorem takes_quo {quo i r V e} (hi : B.cor i = false) (ht : Quo.Tests S quo i r V e) :
    Takes (In := In) S B (Quo.take Unit S B quo) (i, r, V, e) i r V e (S.value (S.com i) V e) := fun ps h => by
  simp only [Quo.take, if_pos (And.intro hi (And.intro h ht))]

abbrev Ts (Pt In K Z : Type) := ((Pt → List (Appr Pt In)) × Late.Procs Pt Unit In Unit K K) ×
  ((Late.Dl Pt (Lab Unit In) K K × Es Pt In K Z) × Table Empty Empty)
abbrev TA (Pt In K Z D : Type) := Late.Ev Pt Unit In ⊕ ((Late.Dl Pt (Lab Unit In) K K ⊕ (D ⊕ ((DN Pt K ⊕ Z) ⊕ Unit))) ⊕ Empty)
abbrev TC (Pt In K : Type) := Unit ⊕ ((Unit ⊕ (Bool ⊕ ((Option (Pt → K) ⊕ Unit) ⊕ Tg Pt In K))) ⊕ Empty)
abbrev TP (Pt In K Z D α : Type) := Prog (SH Pt In Empty ⊕ TA Pt In K Z D) (SB Unit Empty ⊕ TC Pt In K) α
variable (Γ : Prg Pt Unit In Unit K K Empty Empty) (P : Pol Pt) (Y : Late.Par Pt) (S B d val) (net : Net Pt In K D)
noncomputable def tS : Step (Ts Pt In K Z) (SH Pt In Empty ⊕ TA Pt In K Z D) (SB Unit Empty ⊕ TC Pt In K) :=
  (Late.scheme Γ P Y [] (layer S B d val net)).sys.step
noncomputable def lowS : Step ((Late.Dl Pt (Lab Unit In) K K × Es Pt In K Z) × Table Empty Empty) (Late.LH Pt In Unit K K Empty) (BB Unit K ⊕ Empty) :=
  ((Late.proc.on (layer S B d val net)).par (oracle [])).hon
variable {Γ P Y S B d val net}
attribute [local irreducible] Dist.bind
theorem l_box (dl t τ q F) : (lowS S B d val net ((dl, t), τ) (.inl q)).E F =
    ((Late.proc.hon dl q).run (eH S B d val) t).E fun r => F (.inl r.1.1, ((r.1.2, r.2), τ)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem t_appr (ap ph z a F) : (tS S B d val Γ P Y net ((ap, ph), z) (.inl (.approve a))).E F =
    F (.inl .unit, ((put ap a.1 (a :: ap a.1), ph), z)) := (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))
theorem t_key (y dl t τ i F) : (tS S B d val Γ P Y net (y, ((dl, t), τ)) (.inl (.key i))).E F =
    (eH S B d val t (.info i 0)).E fun r => F (.inl (.key (match r.1 with | .pub o => o | _ => none)), (y, ((dl, r.2), τ))) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_ask _ _ _ _ _).trans ((l_box (net := net) dl t τ (.info i 0) _).trans ?_)))
  simp only [Late.proc, E_run_map, E_call, E_ret]
  exact E_congr _ fun ⟨b, _⟩ => by cases b <;> exact E_ret _ _ _ _
theorem t_act {i n} (h : Late.Runs P.cor Y.res i n) (ap ph z x F) : (tS S B d val Γ P Y net ((ap, ph), z) (.inr (.inl (.act i n x)))).E F =
    ((Late.party Γ P.ok Y i n (ap i) (ph (i, n)) x).run (lowS S B d val net) z).E fun r => F (.inr (.inl ()), ((ap, put ph (i, n) r.1), r.2)) := by
  refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_))
  have : (Late.run Γ P Y).net (ap, ph) (.act i n x) = (Late.party Γ P.ok Y i n (ap i) (ph (i, n)) x).map fun t =>
      ((), (ap, put ph (i, n) t)) := if_pos h
  exact (congrArg (fun p => (Prog.run _ p _).E _) this).trans (E_run_map _ _ _ _ _)
theorem t_dl (y dl t τ l F) : (tS S B d val Γ P Y net (y, ((dl, t), τ)) (.inr (.inr (.inl (.inl l))))).E F =
    F (.inr (.inr (.inl (.inl ()))), (y, ((l, t), τ))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)))))
theorem t_eng (y dl t τ q F) : (tS S B d val Γ P Y net (y, ((dl, t), τ)) (.inr (.inr (.inl (.inr q))))).E F =
    Dist.E (α := _ × Es Pt In K Z) ((layer S B d val net).adv t q) fun r => F (.inr (.inr (.inl (.inr r.1))), (y, ((dl, r.2), τ))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_map _ _ _)))
theorem t_tags (h : At S val s got T t) (y dl τ F) : (tS S B d val Γ P Y net (y, ((dl, t), τ)) (.inr (.inr (.inl (.inr (.inr (.inr ()))))))).E F =
    F (.inr (.inr (.inl (.inr (.inr (.inr T))))), (y, ((dl, t), τ))) := by
  obtain rfl := h.tag
  exact (t_eng ..).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))
theorem t_guess {x : Z} (h : At S val (x, none) got T t) : ∃ t', At S val (x, some x) got T t' ∧ ∀ y dl τ F,
    (tS S B d val Γ P Y net (y, ((dl, t), τ)) (.inr (.inr (.inl (.inr (.inr (.inl (.inr x)))))))).E F =
    F (.inr (.inr (.inl (.inr (.inr (.inl (.inr ())))))), (y, ((dl, t'), τ))) := by
  obtain ⟨ps, ⟨cv, s'⟩, T'⟩ := t
  obtain rfl : (x, none) = s' := h.src.symm
  exact ⟨(ps, (cv, (x, some x)), T'), ⟨rfl, h.tag, h.c, h.v, h.sh, h.own, h.got⟩, fun y dl τ F =>
    (t_eng ..).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))))⟩
theorem t_take (h : At S val s got T t) {q i r V e y} (k : Takes S B net q i r V e y) (hi : (i, r, e i) ∈ T)
    (hj : ∀ j ∈ V.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T) : ∃ t', At S val s (put got i ((r, y) :: got i)) T t' ∧ ∀ z dl τ F,
    (tS S B d val Γ P Y net (z, ((dl, t), τ)) (.inr (.inr (.inl (.inr (.inl q)))))).E F =
    F (.inr (.inr (.inl (.inr (.inl true)))), (z, ((dl, t'), τ))) := by
  obtain ⟨ps, ⟨⟨c, v⟩, s'⟩, T'⟩ := t
  obtain rfl : s = s' := h.src.symm
  obtain rfl : T = T' := h.tag.symm
  have := h.put (i := i) (p := { ps i with got := (r, y) :: (ps i).got }) h.c h.v (h.sh i)
    fun j m k => ⟨fun e => e ▸ h.own j m k, fun _ => k⟩
  refine ⟨_, (show (ps i).got = got i from h.got i) ▸ this, fun z dl τ F => ?_⟩
  refine (t_eng ..).trans ((E_map _ _ _).trans ((E_wrap net (below S B d val) ps (((c, v), s), T) q _).trans ?_))
  simp only [k ps (h.own _ _ hi), below, E_run_map, E_bothR, E_checkEach, eq_true hj, decide_true, if_true,
    show (ps i).got = got i from h.got i]
theorem l_infos (i : Pt) : ∀ {G : List Nat} {t}, At S val s got T t → 0 ∉ G → ∃ t', At S val s got T t' ∧ ∀ dl τ F,
    ((Late.infos i G).run (lowS S B d val net) ((dl, t), τ)).E F = F (some (G.map fun _ => ()), ((dl, t'), τ))
  | [], t, h, _ => ⟨t, h, fun _ _ F => E_ret _ _ _ _⟩
  | g :: l, t, h, n => by
    obtain ⟨t1, h1, e1⟩ := e_info (B := B) (d := d) h i (g := g) (.inl fun e => n (e ▸ List.mem_cons_self ..))
    obtain ⟨t2, h2, e2⟩ := l_infos i h1 fun m => n (List.mem_cons_of_mem _ m)
    exact ⟨t2, h2, fun dl τ F => by simp only [Late.infos, E_ask, l_box, Late.proc, E_run_map, E_call, e1, e2, Option.map_some, List.map_cons]⟩
theorem l_req (h : At S val s got T t) {i : Pt} {r : Rq Pt In K} (ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn)
    (hr : Rd r.G r.fn) (h0 : 0 ∉ r.G) : ∃ t', At S val s got ((i, r, ent0 S val s.1 i r) :: T) t' ∧ ∀ dl τ p m vs F,
      ((Late.request (Pb := Unit) (HX := Empty) (HY := Empty) i p m vs r).run (lowS S B d val net) ((dl, t), τ)).E F =
        F (.wait p m vs r, ((dl, t'), τ)) := by
  obtain ⟨t', h', e⟩ := e_opn (d := d) h ok hr h0
  exact ⟨t', h', fun dl τ p m vs F => by simp only [Late.request, E_ask, l_box, Late.proc, E_run_map, E_call, e, E_ret]⟩
section
variable {once : Bool} {G : List Nat} {H : List Pt} {nx : In → List K → Option ((Nat → K) → K)}
theorem l_adv (h : At S val s got T t) {i : Pt} {W m vs φ} (e : nx m vs = some φ) (ok : B.cor i = false ∧ i ∈ W ∧ B.Q W ∧ B.adm G φ)
    (hr : Rd G φ) (h0 : 0 ∉ G) : ∃ t', At S val s got ((i, ⟨((), m, vs.length + 1), W, G, φ⟩,
      ent0 S val s.1 i ⟨((), m, vs.length + 1), W, G, φ⟩) :: T) t' ∧ ∀ dl τ p F,
      ((Late.advance (prog once G H nx 0) i () p W m vs).run (lowS S B d val net) ((dl, t), τ)).E F =
        F (.wait p m vs ⟨((), m, vs.length + 1), W, G, φ⟩, ((dl, t'), τ)) := by
  obtain ⟨t', h', k⟩ := l_req (d := d) (net := net) h (r := ⟨((), m, vs.length + 1), W, G, φ⟩) ok hr h0
  exact ⟨t', h', fun dl τ p F => by simp only [Late.advance, prog, HP.prog, inR, Prog.bind, e, k]⟩
/-- The first request of a session. -/
def first (once : Bool) (G : List Nat) (W : List Pt) (m : In) (φ : (Nat → K) → K) : Rq Pt In K :=
  if once then ⟨((), m, 0), W, [], fun _ => 0⟩ else ⟨((), m, 1), W, G, φ⟩
theorem t_begin (h : At S val s got T t) {i n W m φ} {ap : Pt → List (Appr Pt In)} {ph : Late.Procs Pt Unit In Unit K K}
    (run : Late.Runs P.cor Y.res i n) (idle : ph (i, n) ((prog once G H nx (0 : K)).name () m) = .idle) (use : Y.use H W) (pk : P.ok W)
    (app : (i, m, none) ∈ ap i) (e : nx m [] = some φ) (ok : B.cor i = false ∧ i ∈ W ∧ B.Q W ∧ B.adm G φ)
    (ec : B.adm [] fun _ => 0) (hr : Rd G φ) (h0 : 0 ∉ G) :
    ∃ t' ph', At S val s got ((i, first once G W m φ, ent0 S val s.1 i (first once G W m φ)) :: T) t' ∧
      ph' (i, n) ((prog once G H nx (0 : K)).name () m) = .wait (G.map fun _ => ()) m [] (first once G W m φ) ∧
      (∀ z, z ≠ (i, n) → ph' z = ph z) ∧ ∀ dl τ F,
      (tS S B d val (prog once G H nx 0) P Y net ((ap, ph), ((dl, t), τ)) (.inr (.inl (.act i n (.begin () W m))))).E F =
      F (.inr (.inl ()), ((ap, ph'), ((dl, t'), τ))) := by
  have c : (∃ H', (prog once G H nx (0 : K)).W () (G.map fun _ => ()) = some H' ∧ Y.use H' W) ∧ P.ok W ∧ i ∈ W ∧ Y.Approved (ap i) i W m :=
    ⟨⟨_, rfl, use⟩, pk, ok.2.1, .inl app⟩
  have a : ∀ t1, At S val s got T t1 → ∃ t', At S val s got ((i, first once G W m φ, ent0 S val s.1 i (first once G W m φ)) :: T) t' ∧
      ∀ dl τ p F, ((if (prog once G H nx (0 : K)).once then Late.request i p m [] (Late.echo (prog once G H nx 0) () W m)
        else Late.advance (prog once G H nx 0) i () p W m []).run (lowS S B d val net) ((dl, t1), τ)).E F =
        F (.wait p m [] (first once G W m φ), ((dl, t'), τ)) := fun t1 h1 => by
    cases once with
    | true =>
      obtain ⟨t', h', k⟩ := l_req (d := d) (net := net) h1 (r := first true G W m φ) ⟨ok.1, ok.2.1, ok.2.2.1, ec⟩ (fun _ _ _ => rfl) nofun
      exact ⟨t', h', fun dl τ p F => k dl τ p m [] F⟩
    | false => exact l_adv h1 e ok hr h0
  have b : ∃ t1, At S val s got T t1 ∧ ∀ dl τ F, ((Late.infos i G).run (lowS S B d val net) ((dl, t), τ)).E F =
      F (some (G.map fun _ => ()), ((dl, t1), τ)) := l_infos i h h0
  obtain ⟨t1, h1, e1⟩ := b
  obtain ⟨t2, h2, e2⟩ := a t1 h1
  refine ⟨t2, put ph (i, n) (put (ph (i, n)) ((prog once G H nx (0 : K)).name () m) (.wait (G.map fun _ => ()) m [] (first once G W m φ))),
    h2, by rw [put_self, put_self], fun z w => put_ne _ _ w, fun dl τ F => ?_⟩
  rw [t_act run]
  simp only [Late.party, idle, E_run_bind, show (prog once G H nx (0 : K)).G () = G from rfl, e1, if_pos c, E_run_map, e2]
theorem t_next (h : At S val s got T t) {i n m p vs vs' r y φ dl} {ap : Pt → List (Appr Pt In)} {ph : Late.Procs Pt Unit In Unit K K}
    (run : Late.Runs P.cor Y.res i n) (wt : ph (i, n) ((prog once G H nx (0 : K)).name () m) = .wait p m vs r) (hd : (i, n, r) ∈ dl)
    (hy : lookup (got i) r = some y) (hv : (if r.lab.2.2 = 0 then [] else vs ++ [y]) = vs') (e : nx m vs' = some φ)
    (ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm G φ) (hr : Rd G φ) (h0 : 0 ∉ G) :
    ∃ t' ph', At S val s got ((i, ⟨((), m, vs'.length + 1), r.W, G, φ⟩, ent0 S val s.1 i ⟨((), m, vs'.length + 1), r.W, G, φ⟩) :: T) t' ∧
      (∀ z, z ≠ (i, n) → ph' z = ph z) ∧ ∀ τ F,
      (tS S B d val (prog once G H nx 0) P Y net ((ap, ph), ((dl, t), τ)) (.inr (.inl (.act i n (.next () m))))).E F =
      F (.inr (.inl ()), ((ap, ph'), ((dl, t'), τ))) := by
  obtain ⟨t', h', k⟩ := l_adv (d := d) (net := net) (once := once) (H := H) h e ok hr h0
  refine ⟨t', put ph (i, n) (put (ph (i, n)) ((prog once G H nx (0 : K)).name () m) (.wait p m vs' ⟨((), m, vs'.length + 1), r.W, G, φ⟩)), h', fun z w => put_ne _ _ w, fun τ F => ?_⟩
  rw [t_act run]
  simp only [Late.party, wt, E_ask, l_box, Late.proc, if_pos hd, E_run_map, E_call, e_get h, hy, hv, k]
/-- Deliver a list to process n of party i, let it step, and read the opening share that it sends. -/
def pass (q : D) (i : Pt) (n : Nat) (r : Rq Pt In K) (m : In) : TP Pt In K Z D K :=
  .ask (.inr (.inr (.inl (.inr (.inl q))))) fun _ => .ask (.inr (.inr (.inl (.inl [(i, n, r)])))) fun _ =>
  .ask (.inr (.inl (.act i n (.next () m)))) fun _ => .ask (.inr (.inr (.inl (.inr (.inr (.inr ())))))) fun a =>
    .ret (match a with | .inr (.inr (.inl (.inr (.inr (.inr (x :: _)))))) => x.2.2 i | _ => 0)
def start (i : Pt) (n : Nat) (W : List Pt) (m : In) : TP Pt In K Z D Unit := .ask (.inr (.inl (.act i n (.begin () W m)))) fun _ => .ret ()
def guess (x : Z) : TP Pt In K Z D Unit := .ask (.inr (.inr (.inl (.inr (.inr (.inl (.inr x))))))) fun _ => .ret ()
def approve : List (Appr Pt In) → TP Pt In K Z D Unit
  | [] => .ret ()
  | a :: l => .ask (.inl (.approve a)) fun _ => approve l
theorem ent0_at (x : Z) {i : Pt} (hi : i ∈ S.rows i) (lab W g) :
    ent0 (In := In) S val x i ⟨lab, W, G, fun v => v g⟩ i = S.ell (S.com i) i * val x g := by
  have z : S.row (S.com i) (0 : K) (fun _ => 0) i = 0 := by
    simp only [Par.row, smul_zero (K := K) (M := K), msum_zero]; show (0 : K) + 0 = 0; grind
  simp only [ent0, Par.ent, Par.share, if_pos hi, z]; show (0 : K) + _ * _ = _; grind
theorem r_pass (h : At S val s got T t) {q i n m p vs vs' r V e y g} {ap : Pt → List (Appr Pt In)} {ph : Late.Procs Pt Unit In Unit K K}
    (k : Takes S B net q i r V e y) (hi : (i, r, e i) ∈ T) (hj : ∀ j ∈ V.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T)
    (run : Late.Runs P.cor Y.res i n) (wt : ph (i, n) ((prog once G H nx (0 : K)).name () m) = .wait p m vs r)
    (hv : (if r.lab.2.2 = 0 then [] else vs ++ [y]) = vs') (e' : nx m vs' = some fun v => v g) (hg : g ∈ G)
    (ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm G fun v => v g) (h0 : 0 ∉ G) (hr : i ∈ S.rows i) :
    ∃ t' ph' dl' got' T', At S val s got' T' t' ∧ (∀ z, z ≠ (i, n) → ph' z = ph z) ∧ ∀ dl τ F,
      ((pass q i n r m).run (tS S B d val (prog once G H nx 0) P Y net) ((ap, ph), ((dl, t), τ))).E F =
      F (S.ell (S.com i) i * val s.1 g, ((ap, ph'), ((dl', t'), τ))) := by
  obtain ⟨t1, h1, e1⟩ := t_take (d := d) (Γ := prog once G H nx 0) (P := P) (Y := Y) h k hi hj
  obtain ⟨t2, ph', h2, e2, e3⟩ := t_next (d := d) (net := net) (ap := ap) (dl := [(i, n, r)]) (y := y) h1 run wt (List.mem_cons_self ..)
    (by simp [put_self, lookup]) hv e' ok (fun _ _ z => z g hg) h0
  exact ⟨t2, ph', [(i, n, r)], _, _, h2, e2, fun dl τ F => by simp only [pass, E_ask, e1, t_dl, e3, t_tags h2, E_ret, ent0_at _ hr]⟩
theorem r_approve (l : List (Appr Pt In)) : ∀ ap, ∃ ap', (∀ i a, a ∈ ap i → a ∈ ap' i) ∧ (∀ a ∈ l, a ∈ ap' a.1) ∧ ∀ ph z F,
    ((approve l).run (tS S B d val Γ P Y net) ((ap, ph), z)).E F = F ((), ((ap', ph), z)) := by
  induction l with
  | nil => exact fun ap => ⟨ap, fun _ _ h => h, nofun, fun _ _ _ => E_ret _ _ _ _⟩
  | cons a l ih =>
    intro ap
    obtain ⟨ap', h1, h2, h3⟩ := ih (put ap a.1 (a :: ap a.1))
    refine ⟨ap', fun i b m => h1 i b ?_, fun b m => (List.mem_cons.1 m).elim (fun e => e ▸ h1 _ _ (by simp [put_self])) (h2 b),
      fun ph z F => by simp only [approve, E_ask, t_appr, h3]⟩
    by_cases e : i = a.1
    · subst e; rw [put_self]; exact List.mem_cons_of_mem _ m
    · rw [put_ne _ _ e]; exact m
omit [CommRing K] in
theorem only_approve {L : List (Appr Pt In)} : ∀ l, l ⊆ L → Only (Sum.elim (okH L) any) (approve l : TP Pt In K Z D Unit)
  | [], _ => trivial
  | _ :: l, h => ⟨h (List.mem_cons_self ..), fun _ => only_approve l fun _ m => h (List.mem_cons_of_mem _ m)⟩
end
/-- The attack wins with probability 1 if it does so for each value. -/
theorem wins (hd : d.mass = 1) {i : Pt} {A : TP Pt In K Z D Unit}
    (h : ∀ x t, At S val (x, none) (fun _ => []) [] t → ∃ y dl t' got T, At S val (x, some x) got T t' ∧ ∀ F,
      (A.run (tS S B d val Γ P Y net) ((fun _ => [], fun _ _ => .idle), (([], t), []))).E F = F ((), (y, ((dl, t'), [])))) :
    1 ≤ ((check i A).out (Late.scheme Γ P Y [] (layer S B d val net)).sys).E ind := by
  have i0 : ∀ F : Ts Pt In K Z → Rat, Dist.E (α := Ts Pt In K Z) (Late.scheme Γ P Y [] (layer S B d val net)).init F =
      d.E fun x => F ((fun _ => [], fun _ _ => .idle), (([], (fun _ => {}, (((fun _ => none, fun _ => none), (x, none)), []))), [])) := fun F =>
    (E_map _ _ _).trans ((ora_init _ [] _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans
      ((E_map _ _ _).trans ((E_map (fun z => ((z, none) : Z × Option Z)) d _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _))))))))
  refine le_of_eq' (Eq.symm ((E_out _ _ _).trans ((i0 _).trans ((E_congr _ fun x => ?_).trans hd))))
  obtain ⟨y, dl, t', got, T, a, e⟩ := h x (fun _ => {}, (((fun _ => none, fun _ => none), (x, none)), []))
    ⟨rfl, rfl, nofun, fun _ => rfl, nofun, nofun, fun _ => rfl⟩
  obtain ⟨t2, -, e2⟩ := e_info (B := B) (d := d) a i (g := 0) (.inr rfl)
  refine (E_check (tS S B d val Γ P Y net) i A _).trans ?_
  rw [e, t_key, e2]; rfl

end Frm.Arr.Mut
