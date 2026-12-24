import Model.S2.SpSemA
import Model.S2.Link
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.RO E2E.QM
open E2E.TR (GK SB Sh hid isVal kst)
variable {K : Kem1}
attribute [local irreducible] unifT tabs

theorem owner_spec {s : ISt K} {v c n} (h : s.owner v c = some n) : n.opens ≠ none ∧ n.opens = c.kind := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some he
  exact (of_decide_eq_true this).2
theorem opens_kind {n : KN K} {c : KCall K} (h : n.opens ≠ none ∧ n.opens = c.kind) :
    isVal n = false ∧ TR.readable (n, c) = false ∧ (hid c = false → isW c) := by
  obtain ⟨a, b⟩ := h
  cases n with
  | der m d =>
    cases d <;> first | exact absurd rfl a | skip
    all_goals
      cases c <;> first | (cases b; done) | exact ⟨rfl, rfl, fun _ => trivial⟩ | exact ⟨rfl, rfl, fun h => nomatch h⟩
  | _ => exact absurd rfl a

section
variable [Tb K] {cd : Codec} {U : Setup} {cap : Caps} {E : Env} {np nk cm : Nat} {named : Bool} {σ : Type} {st : Step σ Cmd Ans}
theorem step_ro (τ : Sh K) (x : SB K) (c : Call K) (w : Z K × σ) (Φ : (RAns K × (Sh K × SB K)) × (Z K × σ) → Rat) :
    ((TR.sstep cd U cap E np nk cm named (τ, x) (.ro c)).run (stL st) w).E Φ =
      ((TR.locImpl cd nk cm τ.shown x (.ro c)).run (stL st) w).E fun r =>
        match r.1.1 with | .big b => Φ ((.big b, (τ, r.1.2)), r.2) | _ => 0 := by
  simp only [TR.sstep, TR.sctrl, TR.sstep0, TR.asIs, TR.loc, TR.M.bind, TR.M.ret, rstep, getBig, Prog.map, Prog.bind, Prog.via, E_run_bind,
    RWorld.wake]
  refine E_congr _ fun r => ?_
  obtain ⟨⟨a, y⟩, w'⟩ := r
  cases a <;> simp [Prog.via, Prog.bind, Prog.fail, run]
theorem kst_ro (x : SB K) (c : Call K) (hc : ¬ isApart c) (F : BA K × SB K → Rat) : (kst K cd nk cm x (.ro c)).E F =
    match own x.1 c with
    | none => F (.big (x.1.peek c), x)
    | some k => (lazy (univ Big) x.1.priv k).E fun r => F (.big r.1, ({ x.1 with priv := r.2 }, x.2)) := by
  show (Prog.wrap (boxG cd true) _ x (.ro c)).E F = _
  cases e : own x.1 c with
  | none => simp only [Prog.wrap, boxG, E_map, if_pos (show ¬ isApart c ∧ own x.1 c = none from ⟨hc, e⟩), run, E_pure]
  | some k =>
    simp only [Prog.wrap, boxG, E_map, if_neg (show ¬ (¬ isApart c ∧ own x.1 c = none) from fun h => by rw [e] at h; cases h.2)]
    simp only [ISt.callG, e, ISt.under, run, E_bind, E_pure]
def Det (D : TD K) (y : SB K) (Γ : Table (GK K) Big) (c : Call K) (b : Big) : Prop := ∀ g, tabE (Q.over D g) y.1 Γ c = b
theorem Det.more {D : TD K} {y : SB K} {Γ c b} (h : Det D y Γ c b) {k : IX K} (e : look D k = none) (z : Big) : Det ((k, z) :: D) y Γ c b :=
  fun g => by rw [over_cons, ← Skel.Q.over_set D g z e]; exact h _
theorem read_one (τ : Sh K) {c : Call K} (hc : ¬ isApart c) {A B D Γ' Γ u s} {x y : SB K} (w : Wr A B x y) (I : Inv D A B Γ' Γ)
    {Φ : (RAns K × (Sh K × SB K)) × (Z K × σ) → Rat} {b : (IX K → Big) → Rat}
    (h : ∀ z A x D' Γ', Wr A B x y → Inv D' A B Γ' Γ → Det D' y Γ c z → (∀ c z, Det D y Γ c z → Det D' y Γ c z) →
      EE D' (Φ ((.big z, (τ, x)), ((Γ', u), s))) b) :
    EE D (((TR.sstep cd U cap E np nk cm named (τ, x) (.ro c)).run (stL st) ((Γ', u), s)).E Φ) b := by
  rw [step_ro]
  have ow : own x.1 c = own y.1 c := by rw [w.1]; cases c <;> rfl
  have smk : TR.locImpl cd nk cm τ.shown x (.ro c) = .coin (kst K cd nk cm x (.ro c)) .ret → (∀ k, own x.1 c = some k → hid k.2 = false ∧ isW k.2) →
      EE D (((TR.locImpl cd nk cm τ.shown x (.ro c)).run (stL st) ((Γ', u), s)).E fun r =>
        match r.1.1 with | .big b => Φ ((.big b, (τ, r.1.2)), r.2) | _ => 0) b := fun e hk => by
    rw [e]
    simp only [run, E_bind, E_pure]
    rw [kst_ro x c hc]
    cases o : own x.1 c with
    | none =>
      refine h _ A x D Γ' w I (fun g => ?_) fun _ _ q => q
      unfold tabE; rw [← ow, o, w.1]; rfl
    | some k =>
      obtain ⟨nh, iw⟩ := hk k o
      have t := I.priv k iw
      have det : ∀ {D : TD K} {z}, some z = (B k).or (look D (.inr k)) → Det D y Γ c z := fun {D z} q g => by
        unfold tabE; rw [← ow, o]; dsimp only
        rw [nh, if_neg Bool.false_ne_true, (w.2.2 k iw).2]
        cases eB : B k with
        | some b => rw [eB] at q; cases q; rfl
        | none => rw [eB, Option.none_or] at q; exact over_some q.symm g
      dsimp only
      cases eA : A k with
      | some z => rw [E_lazy_some ((w.2.2 k iw).1.trans eA)]; exact h z A x D Γ' w I (det (eA ▸ t)) fun _ _ q => q
      | none =>
        rw [eA] at t
        have n := Option.or_eq_none_iff.1 t.symm
        rw [E_lazy_none ((w.2.2 k iw).1.trans eA), show unif (univ Big) = unifT Big by unfold unifT; rfl]
        exact EE.fresh n.2 fun z => h z _ _ _ Γ' (w.left iw z) (I.new iw eA z) (det (by rw [n.1, look_cons', if_pos rfl]; rfl))
          fun _ _ q => q.more n.2 z
  cases c with
  | pub p => exact absurd trivial hc
  | key v cc =>
    by_cases a : hid cc = true ∧ (x.1.owner v cc).isSome = true
    · obtain ⟨n, o⟩ := Option.isSome_iff_exists.1 a.2
      obtain ⟨nv, nr, -⟩ := opens_kind (owner_spec o)
      have o' : own y.1 (.key v cc) = some (n, cc) := by rw [← ow]; simp only [own, o, Option.map_some]
      have e : ((TR.locImpl cd nk cm τ.shown x (.ro (.key v cc))).run (stL st) ((Γ', u), s)).E (fun r =>
          match r.1.1 with | .big b => Φ ((.big b, (τ, r.1.2)), r.2) | _ => 0) =
          (TR.lzG Γ' (n, cc)).E fun r => Φ ((.big r.1, (τ, x)), ((r.2, u), s)) := by
        simp only [TR.locImpl, if_pos a]
        simp only [TR.gkey, o, Option.getD_some, TR.look', nr, Bool.false_eq_true, if_false, TR.M.bind, TR.M.ret,
          TR.free, TR.gam, Prog.bind, run, E_bind, stL, Prog.wrap, TR.implS, E_map, E_pure]
      have t := I.gam (n, cc)
      rw [nv, if_neg Bool.false_ne_true] at t
      have det : ∀ {D : TD K} {z}, some z = (look Γ (n, cc)).or (look D (.inl (n, cc))) → Det D y Γ (.key v cc) z := fun {D z} q g => by
        unfold tabE; rw [o']; dsimp only
        rw [if_pos a.1]
        cases eB : look Γ (n, cc) with
        | some b => rw [eB] at q; cases q; rfl
        | none => rw [eB, Option.none_or] at q; exact over_some q.symm g
      rw [e]
      cases eA : look Γ' (n, cc) with
      | some z => rw [TR.lz_some eA]; exact h z A x D Γ' w I (det (eA ▸ t)) fun _ _ q => q
      | none =>
        have m := I.miss eA
        rw [TR.lz_none eA, lawG_unif nv]
        exact EE.fresh (m.2 nv) fun z => h z A x _ _ w (I.left nv eA z) (det (by rw [m.1, look_cons', if_pos rfl]; rfl))
          fun _ _ q => q.more (m.2 nv) z
    · refine smk (by simp only [TR.locImpl, if_neg a]) fun k o => ?_
      obtain ⟨n, o', rfl⟩ := Option.map_eq_some_iff.1 o
      have nh : hid cc = false := by
        cases q : hid cc with
        | false => rfl
        | true => exact absurd ⟨q, by rw [o']; rfl⟩ a
      exact ⟨nh, (opens_kind (owner_spec o')).2.2 nh⟩
theorem read_all (τ : Sh K) {B Γ u s} {y : SB K} {β : Type} {b : (IX K → Big) → Rat} (l : List (Call K)) (hl : ∀ c ∈ l, ¬ isApart c) :
    ∀ {A D Γ'} {x : SB K} (κ : Tab K → Prog (RCmd K) (RAns K) β) (Φ : (β × (Sh K × SB K)) × (Z K × σ) → Rat), Wr A B x y → Inv D A B Γ' Γ →
    (∀ t A x D' Γ', Wr A B x y → Inv D' A B Γ' Γ → (∀ c ∈ l, ∃ z, look t c = some z ∧ Det D' y Γ c z) → (∀ c, c ∉ l → look t c = none) →
      (∀ c z, Det D y Γ c z → Det D' y Γ c z) →
      EE D' ((((κ t).via (TR.sstep cd U cap E np nk cm named) (τ, x)).run (stL st) ((Γ', u), s)).E Φ) b) →
    EE D (((((readRo l).bind κ).via (TR.sstep cd U cap E np nk cm named) (τ, x)).run (stL st) ((Γ', u), s)).E Φ) b := by
  induction l with
  | nil => exact fun κ Φ w I h => h [] _ _ _ _ w I (fun _ m => nomatch m) (fun _ _ => rfl) fun _ _ q => q
  | cons c l ih =>
    intro A D Γ' x κ Φ w I h
    simp only [readRo, Prog.bind, Prog.via, E_run_bind]
    refine read_one τ (hl c List.mem_cons_self) w I fun z A₁ x₁ D₁ Γ₁ w₁ I₁ d m => ?_
    dsimp only
    rw [Prog.map, pbind_assoc]
    refine ih (fun c h => hl c (List.mem_cons_of_mem _ h)) _ Φ w₁ I₁ fun t A₂ x₂ D₂ Γ₂ w₂ I₂ a n m' =>
      h ((c, z) :: t) A₂ x₂ D₂ Γ₂ w₂ I₂ (fun c' hc' => ?_) (fun c' hc' => ?_) fun c z q => m' c z (m c z q)
    · rw [look_cons']; split
      · next e => exact ⟨z, rfl, e ▸ m' c z d⟩
      · next e => exact a c' ((List.mem_cons.1 hc').resolve_left (Ne.symm e))
    · rw [look_cons', if_neg fun e : c = c' => hc' (e ▸ List.mem_cons_self)]
      exact n c' fun q => hc' (List.mem_cons_of_mem _ q)
end

theorem perm_congr {X Y : Type} (S : Reg X Y) {h h' : X → Y} (e : ∀ b, h (S.pt b) = h' (S.pt b)) : S.perm h = S.perm h' := by
  have : S.permM h = S.permM h' := funext fun b => funext fun c => by unfold Reg.permM; rw [e b]
  unfold Reg.perm; simp only [this]

variable {R : Reg' K} {α : Type}
theorem tree (hC : StmtCode K) (hS : StmtStore K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (g : Call K → Big) (named : Bool) (E : Env)
    (h : Bytes → Y) {σ : Type} (st : Step σ Cmd Ans) (G : α → Sh K → σ → Rat) (T : QP2 R (RCmd K) (RAns K) α) :
    letI : Tb K := ⟨g⟩
    ∀ (v : R.toReg.V) τ A B x y D Γ' Γ u s, Wr A B x y → Inv D A B Γ' Γ →
      EE D (((((unf g T).born h v).via (TR.sstep cd U cap E c.np c.nk c.cm named) (τ, x)).run (stL st) ((Γ', u), s)).E
          fun r => G r.1.1 r.1.2.1 r.2.2)
        fun g₂ => (((runE cd U cap c g g₂ named E T ((τ, y), (Γ, u))).born h v).run st s).E fun r => G r.1.1 r.1.2.1.1 r.2 := by
  letI : Tb K := ⟨g⟩
  induction T with
  | ret a => exact fun v τ A B x y D Γ' Γ u s _ _ => (EE.const fun _ => E_pure _ _).to (E_pure _ _) fun _ => rfl
  | coin d k ih => exact fun v τ A B x y D Γ' Γ u s w I => (EE.E d fun b => ih b v τ A B x y D Γ' Γ u s w I).to (E_bind _ _ _) fun _ => E_bind _ _ _
  | meas J k ih =>
    exact fun v τ A B x y D Γ' Γ u s w I => (EE.E (J.law v) fun o => ih o _ τ A B x y D Γ' Γ u s w I).to (E_bind _ _ _) fun _ => E_bind _ _ _
  | qry t k ih => exact fun v τ A B x y D Γ' Γ u s w I => ih _ τ A B x y D Γ' Γ u s w I
  | ask q k ih =>
    intro v τ A B x y D Γ' Γ u s w I
    refine (bis_sem (st := st) hS (hC cd U cap E c.np c.nk c.cm named τ q A B x y w)
      (F := fun r => ((((unf g (k r.1.1.1)).born h v).via (TR.sstep cd U cap E c.np c.nk c.cm named) (r.1.1.2, r.1.2)).run (stL st) r.2).E
        fun r => G r.1.1 r.1.2.1 r.2.2)
      (F' := fun r g₂ => (((runE cd U cap c g g₂ named E (k r.1.1.1) ((r.1.1.2, r.1.2), r.2.1)).born h v).run st r.2.2).E
        fun r => G r.1.1 r.1.2.1.1 r.2)
      (fun a A B x y D Γ' Γ u s w I => ih a.1 v a.2 A B x y D Γ' Γ u s w I) D Γ' Γ u s I).to ?_ fun g₂ => ?_
    · simp only [unf, QP.born, Prog.via, TR.sstep, Prog.map, E_run_bind, run, E_pure]
    · rw [runE, QP.born_ofProg_bind, stepE, stR, ← E_run_via]
      simp only [TS.sstep, Prog.map, pvia_bind, E_run_bind, Prog.via, run, E_pure]
  | qry' t k ih =>
    intro v τ A B x y D Γ' Γ u s w I
    rw [unf, QP.born_ofProg_bind]
    refine read_all τ _ (fun c m => of_decide_eq_true (List.mem_filter.1 m).2) _ _ w I fun tb A x D' Γ' w I a n _ => ?_
    have e : ∀ g₂, R.snd.perm (Q.over t (tabE (Q.over D' g₂) y.1 Γ)) = R.snd.perm (Q.over (t ++ tb) g) := fun g₂ => perm_congr _ fun b => by
      rw [over_append]
      unfold Q.over
      refine congrArg _ ?_
      by_cases p : isApart (R.snd.pt b)
      · rw [n _ fun m => of_decide_eq_true (List.mem_filter.1 m).2 p]
        unfold tabE; rw [Lk.own_apart _ p]
        show y.1.peek _ = g _
        unfold ISt.peek; rw [if_neg]; rfl
        revert p; cases R.snd.pt b with
        | pub _ => exact fun _ => id
        | key _ c => cases c <;> first | exact fun p => p.elim | exact fun _ => id
      · obtain ⟨z, l, d⟩ := a _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨b, R.snd.all b, rfl⟩, decide_eq_true p⟩)
        rw [l]; exact d g₂
    refine (EE.E ((R.snd.perm (Q.over (t ++ tb) g)).toFst.law v) fun o => ih _ τ A B x y D' Γ' Γ u s w I).to (E_bind _ _ _) fun g₂ => ?_
    rw [runE]; dsimp only; rw [e g₂]; exact E_bind _ _ _

theorem sem_of (hC : StmtCode K) (hS : StmtStore K) : StmtSem K := fun R cd U cap c g named α A E h σ st s G => by
  refine Ev.mono (tree hC hS cd U cap c g named E h st G (A E) R.toReg.v0 {} (fun _ => none) (fun _ => none) ({}, {}) ({}, {}) [] [] [] [] s
    ⟨rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩ ⟨fun k => by split <;> rfl, fun _ _ => rfl⟩) fun zs _ x => Eq.trans ?_ x
  unfold simRun stL
  rw [QP.born_via, QP.born_via, ← E_run_via]
  rfl

end E2E.S2.Sp
