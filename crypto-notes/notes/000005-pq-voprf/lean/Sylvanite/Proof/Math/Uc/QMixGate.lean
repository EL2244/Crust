import Sylvanite.Proof.Math.Uc.QMixNat
import Sylvanite.Spec.Uc.QMixOwn
import Sylvanite.Proof.Math.Uc.QForeignDefs
/-! The ideal world with `Mix.final` is the wide world, translated. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Foreign Model Sylvanite.Comp
variable {Q O T N Z Ω C Leak α β : Type} {R : Q → Type} {RZ : Z → Type} {RΩ : Ω → Type} {RC : C → Type}
  [DecidableEq Q] [DecidableEq T] [DecidableEq N] [DecidableEq Z] [DecidableEq Ω] [Fintype O] [Nonempty O]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)]
  [∀ c, Nonempty (RΩ c)] [∀ c, Nonempty (RC c)] {M : Reg Q} {S : Scheme Q R Leak}
  {bytes : O → Bytes} {blank : O}
attribute [local instance] xrNe

@[local simp] private theorem map_pure' {Q R β γ} (f : β → γ) (a : β) :
    f <$> (Comp.pure a : Comp Q R β) = Comp.pure (f a) := rfl

theorem _root_.Sylvanite.Quantum.Query.ext' {Q R} {M : Reg Q} {q q' : Query R M} (h : q.at' = q'.at')
    (h' : q.σ = q'.σ) : q = q' := by cases q; cases q'; congr

theorem swap_bind {A B A' B' σ κ β β' γ γ' δ : Type} {RA : A → Type} {RB : B → Type} {RA' : A' → Type}
    {RB' : B' → Type} {c : Comp A RA β} {c' : Comp A' RA' β'} {h : ∀ a, σ → Comp B RB (RA a × σ)}
    {τ : ∀ b, κ → Comp B' RB' (RB b × κ)} {h' : ∀ a, σ → Comp B' RB' (RA' a × σ)} {φ : β' × σ → (β × σ) × κ}
    {f k} (e : (c.sim h f).sim τ k = φ <$> c'.sim h' f) {K : β → Comp A RA γ} {K' : β' → Comp A' RA' γ'}
    {m : γ × σ → δ} {m' : γ' × σ → δ × κ}
    (hK : ∀ o, (m <$> (K (φ o).1.1).sim h (φ o).1.2).sim τ (φ o).2 = m' <$> (K' o.1).sim h' o.2) :
    (m <$> (c >>= K).sim h f).sim τ k = m' <$> (c' >>= K').sim h' f := by
  simp only [sim_bind, map_bind, e, bind_map_left, hK]

theorem subst_maps {A B B' σ β γ δ : Type} {RA : A → Type} {RB : B → Type} {RB' : B' → Type}
    (c : Comp A RA β) (h : ∀ a, σ → Comp B RB (RA a × σ)) (g : ∀ b, Comp B' RB' (RB b)) (s) (f : β → γ)
    (f' : γ × σ → δ) : (f' <$> (f <$> c).sim h s).subst g =
      (c.sim h s).subst g >>= fun o => .pure (f' (f o.1, o.2)) := by
  simp only [sim_map, subst_map, Functor.map_map]; rfl

theorem front_eq (D : Dummy S) (u) (V : Open R O RΩ RC M Leak) :
    Mix.simulator D (V.engine bytes blank N) u = wideSim bytes blank N (Mix.wired D u V) := by
  have e : ∀ {β} (c : Mix.Front R Leak β) s, c.sim (V.engine bytes blank N).serve s =
      (c.sim V.call s).subst (emitWide bytes blank N) := fun c s => by
    erw [subst_sim]
    congr 1; funext q s
    rcases q with (q | q) | q
    · rfl
    · rfl
    · exact (Functor.map_map ..).trans (Comp.bind_pure' _)
  unfold Mix.simulator wideSim
  congr 1; funext q s
  rcases q with ((I | q) | q) | q <;> dsimp only [wideStep, Mix.wired] <;> erw [e]
  · erw [subst_bind, bind_assoc']
    refine congrArg _ (funext fun b => ?_)
    erw [subst_map, bind_map_left, map_bind]
    exact congrArg _ (funext fun _ => Functor.map_map ..)
  · erw [subst_bind, map_bind]
    refine congrArg _ (funext fun b => ?_)
    erw [subst_map, Functor.map_map, Functor.map_map]; rfl
  · exact (subst_map ..).symm
  · exact (subst_map ..).symm

variable {M' : Reg (Ω ⊕ (Q ⊕ Point))}
  (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) M'.left C RC (Q2 T N Z) (R2 O RZ))
  (out : N → Ψ.σ → Comp (Q2 T N Z) (R2 O RZ) (Option O)) (name : N → Point)

abbrev OwnTab (O T : Type) (RZ : Z → Type) := Log (T ⊕ Z) (RT O T RZ)

variable (R) in
noncomputable abbrev regN : Reg (Q ⊕ Point) := (own O T R RZ name).reg Ψ.wide

variable (R bytes blank) in
noncomputable abbrev narrow := World.qrom R (regN R Ψ name) bytes blank

variable (R bytes blank) in
/-- The calls of the wide world, through the transformer and the table. -/
noncomputable def down (x : (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.E ⊕ (Q ⊕ Point))
    (k : Ψ.σ × OwnTab O T RZ) : (narrow R bytes blank Ψ name).M.Prog
      (SumR (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.RE (SumR R fun _ => O) x × Ψ.σ × OwnTab O T RZ) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$>
    ((toProg (ask x)).sim (twoP Ψ out) k.1).sim (own O T R RZ name).step k.2

theorem sim_down (c : (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.Prog α) (s L) :
    c.sim (down R bytes blank Ψ out name) (s, L) = (fun o => (o.1.1, o.1.2, o.2)) <$>
      ((toProg c).sim (twoP Ψ out) s).sim (own O T R RZ name).step L := by
  induction c generalizing s L with
  | pure a => rfl
  | sample p k ih => simp only [sim_sample, ih]; rfl
  | query x k ih =>
    simp only [toProg, down, sim_query, subst_query, subst_ask, sim_bind, bind_map_left, map_bind] at ih ⊢
    simp only [ih]; rfl

variable (R bytes blank) in
/-- `QSim.emit` on this register. -/
noncomputable def emitN : ∀ x : Op (XR R O) (regN R Ψ name) ⊕ YQ Q,
    (narrow R bytes blank Ψ name).M.Adv Triple (fun _ => Option O) (SumR OpR (YR R O) x)
  | .inl o => alone (ask (Q := Op (XR R O) (regN R Ψ name) ⊕ _) (R := SumR OpR (XR R O)) (.inl o))
  | .inr (.inl q) => alone (hon (ask q))
  | .inr (.inr p) => call (RG := fun _ => Option O) p

variable (R) in
noncomputable abbrev table := (own O T R RZ name).phys Ψ.wide .inl fun x => ask (R := YR R O) (.inl x)

theorem act_unit {Q R Y RY} {M : Reg Q} (J : Instr M.W) (k : Fin J.n → Prog R M Y RY β) :
    (query (Sum.inl (Op.act (J.onLeft (Equiv.prodUnique _ Unit).symm))) k : Prog R M Y RY β) =
      query (Sum.inl (Op.act J)) k := by
  have : ∀ K (h : K = J.K) s, (query (Sum.inl (Op.act ⟨J.n, K, s⟩)) k : Prog R M Y RY β) =
      query (Sum.inl (Op.act J)) k := by rintro _ rfl _; rfl
  exact this _ (funext fun i => onLeft_unit _) _

variable (hn : ∀ n i, (name n).1 ≠ .own i)
include hn

theorem unlocked (f : Fn) (n) : ¬ f.locked (name n) := by
  have := hn n
  rcases e : name n with ⟨_ | _, _⟩
  · exact absurd (congrArg Prod.fst e) (this _)
  · exact id

theorem blank_own (f : Fn) (H : ∀ x, XR R O x) (G) :
    (own O T R RZ name).Φ (blanked blank f.locked H) G =
      joinH (fun c => (own O T R RZ name).Φ H G (.inl c)) (blanked blank f.locked H) := by
  funext x
  rcases x with ((_ | n) | _) | _ <;> try rfl
  exact if_neg (unlocked name hn f n)

theorem lift_swap (c : Prog (R2 O RZ) Ψ.reg (Q2 T N Z) (R2 O RZ) β) (L) (f : Fn) :
    (((Ψ.lift (RG := YR R O) c).sim (table R Ψ name).step L).subst (emitN R bytes blank Ψ name)).sim access f =
      (·, f) <$> (Ψ.lift (RG := XR R O) c).sim (own O T R RZ name).step L := by
  induction c generalizing L with
  | pure a => rfl
  | sample p k ih => exact congrArg (sample p) (funext fun _ => ih ..)
  | query x k ih =>
    rcases x with (I | q) | (t | n) | z
    · exact (act_unit (M := regN R Ψ name) I _).trans (congrArg (query _) (funext fun _ => ih ..))
    · refine congrArg (sample _) (funext fun o => ?_)
      have e : maskQuery blank f.locked ((own O T R RZ name).query (Ψ.widen q) o.1) =
          (own O T R RZ name).query (Ψ.widen q) o.1 := Query.ext' rfl (funext fun H => by
        simp only [maskQuery, Local.query, Phys.widen, blank_own name hn]; rfl)
      exact (congrArg (fun q' => query (Sum.inl (Op.query q')) _) e).trans
        (congrArg (query _) (funext fun _ => ih ..))
    · exact congrArg (sample _) (funext fun o => ih ..)
    · have : access (W := narrow R bytes blank Ψ name) (.inl (.inr (.inr (name n)))) f =
        (·, f) <$> read (name n) := if_neg (unlocked name hn f n)
      exact (congrArg (· >>= _) this).trans (congrArg (query _) (funext fun _ => ih ..))
    · exact congrArg (sample _) (funext fun o => ih ..)

theorem call_swap (x : Op (Wide RΩ R O) M' ⊕ (C ⊕ YQ Q)) (s L) (f : Fn) :
    ((emitWide bytes blank N x).sim access f).sim (down R bytes blank Ψ out name) (s, L) =
      (fun o => ((o.1.1.1, o.2), o.1.1.2, o.1.2)) <$> ((((Ψ.beside (YQ Q) (YR R O)).step x s).sim
        (table R Ψ name).step L).subst (emitN R bytes blank Ψ name)).sim access f := by
  rcases x with (I | q) | c | (q | p) | ⟨i, t, x⟩
  · exact (act_unit (M := regN R Ψ name) (I.onLeft Ψ.e) _).symm
  · have e₁ : (maskWide blank f.locked q).first = q.first := Query.ext' rfl (funext fun H =>
      Equiv.ext fun w => by
        simp only [Query.first, Query.onB_apply, maskWide]
        split_ifs with h
        · refine q.reads _ _ _ fun c hc => ?_
          rcases c with c | c
          · rfl
          · simp [hc, onRight] at h
        · rfl)
    have e₂ : ∀ G, (own O T R RZ name).query (Ψ.rest (maskWide blank f.locked q)) G =
        maskQuery blank f.locked ((own O T R RZ name).query (Ψ.rest q) G) := fun G =>
      Query.ext' rfl (funext fun H => Equiv.ext fun w => by
        refine congrArg (fun a => Ψ.e.symm (a, (Ψ.e w).2)) ?_
        simp only [Query.second, Query.onB_apply, maskWide]
        split_ifs with h
        · exact q.reads _ _ _ fun c _ => by cases c <;> rfl
        · rfl)
    change ((·, f) <$> ask _ : Comp _ _ _).sim _ _ = _
    erw [sim_map, sim_ask, down]
    simp only [toProg, subst_ask, sim_ask, twoP, Phys.step, Phys.beside, e₁, Functor.map_map]
    erw [sim_map, sim_bind, sim_map, sim_bind, subst_map, subst_bind, sim_map, sim_bind,
      lift_swap Ψ name hn, bind_map_left, map_bind, map_bind, bind_assoc', bind_assoc']
    refine congrArg _ (funext fun o => congrArg (sample _) (funext fun o' => ?_))
    exact congrArg (fun q' => query (Sum.inl (Op.query q')) _) (e₂ _)
  · change ((·, f) <$> ask _ : Comp _ _ _).sim _ _ = _
    erw [sim_map, sim_ask, down]
    simp only [toProg, subst_ask, sim_ask, twoP, Phys.step, Phys.beside, Functor.map_map]
    erw [lift_swap Ψ name hn, Functor.map_map]
    rfl
  · rfl
  · change (access (.inl (.inr (.inr p))) f >>= _).sim _ _ = _ <$> (access (.inl (.inr (.inr p))) f >>= _)
    simp only [access]
    split_ifs <;> rfl
  · change (access (.inr (i, t, x)) f >>= _).sim _ _ = _ <$> (access (.inr (i, t, x)) f >>= _)
    simp only [access]
    split <;> rfl

theorem prog_swap (c : Prog (Wide RΩ R O) M' (C ⊕ YQ Q) (SumR RC (YR R O)) β) (s L) (f : Fn) :
    ((c.subst (emitWide bytes blank N)).sim access f).sim (down R bytes blank Ψ out name) (s, L) =
      (fun o => ((o.1.1.1, o.2), o.1.1.2, o.1.2)) <$> (((c.sim (Ψ.beside (YQ Q) (YR R O)).step s).sim
        (table R Ψ name).step L).subst (emitN R bytes blank Ψ name)).sim access f := by
  induction c generalizing s L f with
  | pure a => rfl
  | sample p k ih => exact congrArg (sample p) (funext fun _ => ih ..)
  | query x k ih =>
    erw [subst_query, sim_query, sim_bind, sim_bind, sim_bind, subst_bind, sim_bind,
      call_swap Ψ out name hn, bind_map_left, map_bind]
    exact congrArg _ (funext fun _ => ih ..)

omit Ψ out in
theorem step_swap (U : Wired R (Wide RΩ R O) M (Q ⊕ SimQ) (SumR R (SimQ.Ans Leak)) (C ⊕ YQ Q)
    (SumR RC (YR R O))) (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) U.reg.left C RC (Q2 T N Z) (R2 O RZ)) (out)
    (q) (s k L f) :
    (sim (wideSim bytes blank N U) q (s, f)).sim (down R bytes blank Ψ out name) (k, L) =
      (fun o => ((o.1, o.2.1.1.1, o.2.2), o.2.1.1.2, o.2.1.2)) <$>
      sim (((U.comp (Ψ.beside (YQ Q) (YR R O))).comp (table R Ψ name)).qsim.simulator bytes blank) q
        (((s, k), L), f) := by
  have he : ((U.comp (Ψ.beside (YQ Q) (YR R O))).comp (table R Ψ name)).qsim.emit bytes blank =
      emitN R bytes blank Ψ name := by funext x; rcases x with _ | _ | _ <;> rfl
  have call : ∀ x, Comp.sim (down R bytes blank Ψ out name) ((fun o => (o.1.1, o.1.2, o.2)) <$>
        ((U.call x s).subst (emitWide bytes blank N)).sim access f) (k, L) =
      (fun o => ((o.1, o.2.1.1.1, o.2.2), o.2.1.1.2, o.2.1.2)) <$> (fun o => (o.1.1, o.1.2, o.2)) <$>
      (((fun o => (o.1.1, o.1.2, o.2)) <$> ((fun o => (o.1.1, o.1.2, o.2)) <$>
        (U.call x s).sim (Ψ.beside (YQ Q) (YR R O)).step k).sim (table R Ψ name).step L).subst
          (emitN R bytes blank Ψ name)).sim access f := fun x => by
    refine Eq.trans (congrArg (fun c => Comp.sim _ (_ <$> Comp.sim access c f) _) (bind_pure' _).symm) ?_
    refine Eq.trans ?_ ((Functor.map_map ..).symm.trans
      (congrArg (fun c => _ <$> _ <$> Comp.sim access c f) (subst_maps ..).symm))
    exact swap_bind (prog_swap Ψ out name hn _ k L f) fun _ => rfl
  rcases q with ((I | q) | q) | q
  · have e : ∀ o : ((U.σ × Ψ.σ) × OwnTab O T RZ) × Fn, Comp.sim (down R bytes blank Ψ out name)
        ((fun o => (o.1.1, o.1.2, o.2)) <$> ((·, o.1.1.1) <$>
          emitWide bytes blank N (.inl (.act (I.onLeft U.e)))).sim access o.2) (o.1.1.2, o.1.2) =
        (fun o => ((o.1, o.2.1.1.1, o.2.2), o.2.1.1.2, o.2.1.2)) <$> (fun o => (o.1.1, o.1.2, o.2)) <$>
        ((·, o.1) <$> emitN R bytes blank Ψ name (.inl (.act (I.onLeft
          ((U.comp (Ψ.beside (YQ Q) (YR R O))).comp (table R Ψ name)).e)))).sim access o.2 := fun o => by
      have : ∀ K (h : K = ((I.onLeft U.e).onLeft Ψ.e).K) s k, (query (Sum.inl (Op.act ⟨I.n, K, s⟩)) k :
          Prog (XR R O) (regN R Ψ name) (Q ⊕ Point) (XR R O)
            ((Fin I.n × U.σ × Fn) × Ψ.σ × OwnTab O T RZ)) =
          query (Sum.inl (Op.act (M := regN R Ψ name) ((I.onLeft U.e).onLeft Ψ.e))) k := by rintro _ rfl _ _; rfl
      refine (this (I.onLeft ((U.comp (Ψ.beside (YQ Q) (YR R O))).comp (table R Ψ name)).e).K
        (funext fun i => ?_) (I.onLeft _).sum fun j => .pure ((j, o.1.1.1, o.2), o.1.1.2, o.1.2)).symm
      exact (Phys.onLeft_comp (U.comp (Ψ.beside (YQ Q) (YR R O))).toPhys (table R Ψ name) _).trans
        ((onLeft_unit _).trans (Phys.onLeft_comp U.toPhys (Ψ.beside (YQ Q) (YR R O)) _))
    show Comp.sim _ (_ <$> ((U.wake s).subst (emitWide bytes blank N) >>= _).sim access f) _ =
      _ <$> _ <$> ((((U.wake s).sim (Ψ.beside (YQ Q) (YR R O)).step k).sim (table R Ψ name).step L).subst
        _ >>= _).sim access f
    rw [he]
    exact (swap_bind (prog_swap Ψ out name hn _ k L f) fun o => (e o).trans (Functor.map_map ..)).trans
      (Functor.map_map ..).symm
  · show Comp.sim _ (_ <$> (_ <$> (U.query q s).subst (emitWide bytes blank N)).sim access f) _ =
      _ <$> _ <$> (_ <$> (((U.query q s).sim (Ψ.beside (YQ Q) (YR R O)).step k).sim
        (table R Ψ name).step L).subst _).sim access f
    rw [he]
    exact (swap_bind (prog_swap Ψ out name hn _ k L f) fun _ => rfl).trans (Functor.map_map ..).symm
  · rw [← he] at call; exact call (.inl q)
  · rw [← he] at call; exact call (.inr q)

omit Ψ out in
theorem ideal_final (D : Dummy S) (u) (V : Open R O RΩ RC M Leak)
    (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) V.reg.left C RC (Q2 T N Z) (R2 O RZ)) (out) (v lim) {free}
    (E : Env (qrom R M) free Leak α) :
    idealProg S ((Mix.final D u V Ψ name).simulator bytes blank) v lim E = (own O T R RZ name).prog
      (Prod.fst <$> (toProg (idealProg S (Mix.simulator D (V.engine bytes blank N) u) v lim E)).sim
        (twoP Ψ out) Ψ.init) := by
  rw [front_eq]
  refine (idealProg_sim S (X := wideSim bytes blank N (Mix.wired D u V))
    (X' := (Mix.final D u V Ψ name).simulator bytes blank) (τ := down R bytes blank Ψ out name) (Equiv.prodAssoc _ _ _) (fun _ _ => rfl) rfl
    (fun q y f => step_swap name hn (Mix.wired D u V) Ψ out q y.1.1 y.1.2 y.2 f) v lim E rfl).symm.trans ?_
  refine (congrArg _ (sim_down Ψ out name _ _ _)).trans ?_
  rw [Local.prog, sim_map, Functor.map_map]
  exact Functor.map_map ..

end Sylvanite.Final.Uc
