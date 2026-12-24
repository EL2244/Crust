import Sylvanite.Proof.Math.Uc.QMixGate
/-! The middle game on a composed engine is the game on the inner engine, translated. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model Mix
open Sylvanite.Comp hiding pure
variable {Q O Leak α β κ : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q}

@[local simp] private theorem map_pure' {Q R β γ} (f : β → γ) (a : β) :
    f <$> (Comp.pure a : Comp Q R β) = Comp.pure (f a) := rfl

theorem maps {Q R β γ δ} (f : β → γ) (g : γ → δ) (c : Comp Q R β) : g <$> f <$> c = (fun x => g (f x)) <$> c :=
  Functor.map_map ..

section
variable {W W' : World Q R O} (D : Dummy S) {Y : Engine M W Leak} {Y' : Engine M W' Leak}
  {τ : ∀ q : W.M.E ⊕ (Q ⊕ Point), κ → W'.M.Prog (SumR W.M.RE (SumR R fun _ => O) q × κ)}
  (e : Y'.σ ≃ Y.σ × κ) {out : Y.σ → Site → W.M.Prog (Option O)} {out' : Y'.σ → Site → W'.M.Prog (Option O)}

/-- What the translation respects. -/
structure Natural (τ : ∀ q : W.M.E ⊕ (Q ⊕ Point), κ → W'.M.Prog (SumR W.M.RE (SumR R fun _ => O) q × κ))
    (e : Y'.σ ≃ Y.σ × κ) (out : Y.σ → Site → W.M.Prog (Option O))
    (out' : Y'.σ → Site → W'.M.Prog (Option O)) : Prop where
  ask : ∀ x k, τ (.inr x) k =
    (·, k) <$> ask (Q := W'.M.E ⊕ (Q ⊕ Point)) (R := SumR W'.M.RE (SumR R fun _ => O)) (.inr x)
  bytes : W.bytes = W'.bytes
  step : ∀ q y f, (sim Y.toSimulator q ((e y).1, f)).sim τ (e y).2 =
    unpack (X := Y.toSimulator) (X' := Y'.toSimulator) e <$> sim Y'.toSimulator q (y, f)
  note : ∀ n y f, (tell Y n ((e y).1, f)).sim τ (e y).2 =
    (fun o => (((e o.1).1, o.2), (e o.1).2)) <$> tell Y' n (y, f)
  out : ∀ y p, (out (e y).1 p).sim τ (e y).2 = (·, (e y).2) <$> out' y p

def split {γ} (o : γ × Low Y') : (γ × Low Y) × κ := ((o.1, (e o.2.1).1, o.2.2), (e o.2.1).2)
def split' {γ} (o : γ × Mid D × Low Y') : (γ × Mid D × Low Y) × κ :=
  ((o.1, o.2.1, (e o.2.2.1).1, o.2.2.2), (e o.2.2.1).2)

variable {e} (h : Natural τ e out out') (v : Bool)
include h

theorem nat_fn (q y f) : (fn (S := S) Y v q ((e y).1, f)).sim τ (e y).2 = split e <$> fn (S := S) Y' v q (y, f) :=
  functionality_sim S (X := Y.toSimulator) (X' := Y'.toSimulator) e h.ask h.bytes h.step v ⊤ q y f

theorem nat_sim (q y f) : (sim Y.toSimulator q ((e y).1, f)).sim τ (e y).2 =
    split e <$> sim Y'.toSimulator q (y, f) := h.step q y f

theorem nat_oracle (P) (c : Comp Q R β) (y f) :
    (onOracle Y P c ((e y).1, f)).sim τ (e y).2 = split e <$> onOracle Y' P c (y, f) := by
  unfold onOracle
  induction c generalizing y f with
  | pure a => rfl
  | sample p k ih => exact congrArg (sample p) (funext fun _ => ih ..)
  | query q k ih =>
    rw [sim_query, sim_query, sim_bind, map_bind]
    cases P.get q with
    | some r => exact ih ..
    | none =>
      erw [nat_sim h, bind_map_left]
      exact congrArg _ (funext fun _ => ih ..)

theorem nat_outs {γ} (g : γ → Site) (y) (l : List γ) :
    (l.mapM fun p => out (e y).1 (g p)).sim τ (e y).2 = (·, (e y).2) <$> l.mapM fun p => out' y (g p) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h.out, ih]

theorem nat_step (made lim q s y f) : (step D Y v out made lim q (s, (e y).1, f)).sim τ (e y).2 =
    split' D e <$> step D Y' v out' made lim q (s, y, f) := by
  have m : ∀ {γ δ} {c : W.M.Prog (γ × Low Y)} {c' : W'.M.Prog (γ × Low Y')} {k}
      {g : γ × Low Y → δ × Mid D × Low Y} {g' : γ × Low Y' → δ × Mid D × Low Y'},
      c.sim τ k = split e <$> c' → (∀ o, (g (split e o).1, (split e o).2) = split' D e (g' o)) →
      (g <$> c).sim τ k = split' D e <$> g' <$> c' := fun e₁ e₂ => by
    rw [sim_map, e₁, Functor.map_map, Functor.map_map]; exact congrArg (· <$> _) (funext e₂)
  have live : ∀ q i d, (onLive D Y v q i d (s, (e y).1, f)).sim τ (e y).2 =
      split' D e <$> onLive D Y' v q i d (s, y, f) := fun q i d => by
    unfold onLive; dsimp only; split
    exacts [m (nat_fn h ..) fun _ => rfl, rfl]
  have pass : ∀ l l' r s y f, (passOn D Y v l l' r (s, (e y).1, f)).sim τ (e y).2 =
      split' D e <$> passOn D Y' v l l' r (s, y, f) := fun _ _ _ _ _ _ => m (nat_fn h ..) fun _ => rfl
  rcases q with ((I | q) | q) | q
  iterate 2 exact m (nat_sim h ..) fun _ => rfl
  · exact m (nat_oracle h ..) fun _ => rfl
  rcases q with ⟨_, ⟨⟩⟩ | _ | _ | _ | _ | _ | _ | ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩)
  · rfl
  iterate 5 first | exact live (.corrupt _) .. | exact live (.upkeep _) .. | exact live (.eval ..) .. | exact live (.value ..) .. | exact live (.check ..) ..
  all_goals dsimp only [Mix.step, answer]
  · rw [sim_bind, nat_oracle h, bind_map_left, map_bind]
    refine congrArg _ (funext fun ⟨⟨l, ck⟩, y, f⟩ => ?_)
    rcases ck with _ | ck
    · rfl
    dsimp only [split]
    split_ifs
    · exact pass ..
    · rfl
    · rw [sim_map, h.note, Functor.map_map, Functor.map_map]; rfl
  · split_ifs
    exacts [pass .., m (nat_oracle h ..) fun _ => rfl, rfl]
  · split
    exacts [rfl, m (nat_fn h ..) fun _ => rfl, m (nat_oracle h ..) fun _ => rfl]
  · split
    · rfl
    split_ifs
    · rfl
    rw [sim_map, Functor.map_map]
    split
    · erw [sim_map, nat_fn h]
      simp only [Functor.map_map]; rfl
    · rw [sim_bind, nat_oracle h, bind_map_left, map_bind, map_bind]
      refine congrArg _ (funext fun ⟨⟨⟨l, ls⟩, st⟩, y, f⟩ => ?_)
      rcases ls with _ | ls
      · rfl
      dsimp only [split]
      rw [sim_bind, nat_outs h, bind_map_left, map_bind, map_bind, h.bytes]
      rfl

theorem nat_keys (u y f) : (firstKeys (S := S) Y v u ((e y).1, f)).sim τ (e y).2 =
    split e <$> firstKeys (S := S) Y' v u (y, f) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [firstKeys, firstKeys, sim_bind, ih, bind_map_left, map_bind]
    refine congrArg _ (funext fun ⟨ks, y, f⟩ => ?_)
    dsimp only [split]
    rw [sim_map, nat_fn h, Functor.map_map, Functor.map_map]; rfl

theorem midJ_sim (h₀ : (e Y'.init).1 = Y.init) (u lim) (Z : Env (qrom R M) (fun _ => False) Leak α)
    (j : List (S.CK × Bytes × List Bytes) → Comp Q R β) :
    Prod.fst <$> (midJ D Y v out u lim Z j).sim τ (e Y'.init).2 = midJ D Y' v out' u lim Z j := by
  have z : ∀ made (Z : Env (qrom R M) (fun _ => False) Leak α) s y f,
      (Z.sim (step D Y v out made lim) (s, (e y).1, f)).sim τ (e y).2 =
        split' D e <$> Z.sim (step D Y' v out' made lim) (s, y, f) := fun made Z => by
    induction Z with
    | pure a => intros; rfl
    | sample p k ih => exact fun _ _ _ => congrArg (sample p) (funext fun _ => ih ..)
    | query q k ih =>
      intro s y f
      erw [sim_query, sim_query, sim_bind, nat_step D h, bind_map_left, map_bind]
      exact congrArg _ (funext fun _ => ih ..)
  rw [midJ, midJ, ← h₀, sim_bind, nat_keys h, bind_map_left, map_bind]
  refine congrArg _ (funext fun ⟨made, y, f⟩ => ?_)
  dsimp only [split]
  rw [sim_bind, h.note, bind_map_left, map_bind]
  refine congrArg _ (funext fun ⟨y, f⟩ => ?_)
  dsimp only
  rw [sim_bind, z, bind_map_left, map_bind]
  refine congrArg _ (funext fun ⟨a, s, y, f⟩ => ?_)
  dsimp only [split']
  rw [sim_map, nat_oracle h, Functor.map_map, Functor.map_map]; rfl
end

/-! ### A transformer below the engine -/

variable {Ω Ω' C C' N : Type} {RΩ : Ω → Type} {RΩ' : Ω' → Type} {RC : C → Type} {RC' : C' → Type}
  [∀ c, Nonempty (RΩ c)] [∀ c, Nonempty (RΩ' c)] [∀ c, Nonempty (RC c)] [∀ c, Nonempty (RC' c)]
  [DecidableEq Ω'] [Nonempty O] {bytes : O → Bytes} {blank : O} (used : C → Bool)
attribute [local instance] xrNe

/-- Counts the calls outside `used`. -/
abbrev wUnused {M' : Reg Ω} {RΩ : Ω → Type} {G} : Op RΩ M' ⊕ (C ⊕ G) → ℕ :=
  weight 0 (Sum.elim (fun c => if used c then 0 else 1) fun _ => 0)

structure Open.Uses (V : Open R O RΩ RC M Leak) : Prop where
  wake : ∀ s, (V.wake s).Cost (wUnused used) 0
  query : ∀ q s, (V.query q s).Cost (wUnused used) 0
  call : ∀ q s, (V.call q s).Cost (wUnused used) 0

section
variable {M' : Reg (Ω ⊕ (Q ⊕ Point))} (Ψ : Phys RΩ RΩ' M'.left C RC C' RC')

variable (N bytes blank) in
def upper : ∀ x : Op (Wide RΩ' R O) Ψ.wide ⊕ (C' ⊕ (Q ⊕ Point)),
    (wideWorld R RΩ' (ROut RC' N O) Ψ.wide bytes blank).M.Prog (SumR OpR (SumR RC' (XR R O)) x)
  | .inl o => ask (Q := (Op _ Ψ.wide ⊕ (C' ⊕ N)) ⊕ _) (R := SumR (SumR OpR (ROut RC' N O)) (XR R O)) (.inl (.inl o))
  | .inr (.inl c) => ask (Q := (Op _ Ψ.wide ⊕ (C' ⊕ N)) ⊕ _) (R := SumR (SumR OpR (ROut RC' N O)) (XR R O))
      (.inl (.inr (.inl c)))
  | .inr (.inr x) => ask (Q := (Op _ Ψ.wide ⊕ (C' ⊕ N)) ⊕ _) (R := SumR (SumR OpR (ROut RC' N O)) (XR R O)) (.inr x)

variable (N bytes blank) in
/-- The calls of the inner world, through the transformer. -/
noncomputable def through : ∀ x : (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.E ⊕ (Q ⊕ Point), Ψ.σ →
    (wideWorld R RΩ' (ROut RC' N O) Ψ.wide bytes blank).M.Prog
      (SumR (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.RE (SumR R fun _ => O) x × Ψ.σ)
  | .inl (.inl o), k => ((Ψ.beside (Q ⊕ Point) (XR R O)).step (.inl o) k).subst (upper N bytes blank Ψ)
  | .inl (.inr (.inl c)), k => if used c then (Ψ.lift (Ψ.call c k)).subst (upper N bytes blank Ψ)
      else pure (Classical.arbitrary (RC c), k)
  | .inl (.inr (.inr n)), k => (·, k) <$> ask (Q := (Op _ Ψ.wide ⊕ (C' ⊕ N)) ⊕ _)
      (R := SumR (SumR OpR (ROut RC' N O)) (XR R O)) (.inl (.inr (.inr n)))
  | .inr x, k => (·, k) <$> ask (Q := (Op _ Ψ.wide ⊕ (C' ⊕ N)) ⊕ _)
      (R := SumR (SumR OpR (ROut RC' N O)) (XR R O)) (.inr x)

theorem lift_up (c : Prog RΩ' Ψ.reg C' RC' β) (f : Fn) :
    ((Ψ.lift (RG := YR R O) c).subst (emitWide bytes blank N)).sim access f =
      (·, f) <$> (Ψ.lift (RG := XR R O) c).subst (upper N bytes blank Ψ) := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (sample p) (funext ih)
  | query x k ih => rcases x with (I | q) | c <;> exact congrArg (query _) (funext ih)

theorem call_up (x : Op (Wide RΩ R O) M' ⊕ (C ⊕ YQ Q)) (hx : wUnused used x = 0) (k) (f : Fn) :
    ((emitWide bytes blank N x).sim access f).sim (through N bytes blank used Ψ) k =
      (fun o => ((o.1.1, o.2), o.1.2)) <$>
        (((Ψ.beside (YQ Q) (YR R O)).step x k).subst (emitWide bytes blank N)).sim access f := by
  rcases x with (I | q) | c | (q | p) | ⟨i, t, x⟩
  · rfl
  · have e₁ : (maskWide blank f.locked q).first = q.first := Query.ext' rfl (funext fun H =>
      Equiv.ext fun w => by
        simp only [Query.first, Query.onB_apply, maskWide]
        split_ifs with h
        · refine q.reads _ _ _ fun c hc => ?_
          rcases c with c | c
          · rfl
          · simp [hc, onRight] at h
        · rfl)
    have e₂ : Ψ.rest (maskWide blank f.locked q) = maskWide blank f.locked (Ψ.rest q) :=
      Query.ext' rfl (funext fun H => Equiv.ext fun w => by
        refine congrArg (fun a => Ψ.e.symm (a, (Ψ.e w).2)) ?_
        simp only [Query.second, Query.onB_apply, maskWide]
        split_ifs with h
        · exact q.reads _ _ _ fun c _ => by cases c <;> rfl
        · rfl)
    change ((·, f) <$> ask _ : Comp _ _ _).sim _ _ = _
    erw [sim_map, sim_ask]
    simp only [through, Phys.step, Phys.beside, e₁]
    erw [subst_map, subst_bind, subst_map, subst_bind, sim_map, sim_bind, lift_up, bind_map_left,
      map_bind, map_bind, bind_assoc', bind_assoc', e₂]
    rfl
  · have : used c := by simpa [weight] using hx
    change ((·, f) <$> ask _ : Comp _ _ _).sim _ _ = _
    erw [sim_map, sim_ask]
    simp only [through, this, if_true, Phys.step, Phys.beside]
    erw [lift_up]
    exact (Functor.map_map (fun a : RC c × Ψ.σ => (a, f)) (fun o => ((o.1.1, o.2), o.1.2)) _).symm
  · rfl
  · change (access (.inl (.inr (.inr p))) f >>= _).sim _ _ = _ <$> (access (.inl (.inr (.inr p))) f >>= _)
    simp only [access]
    split_ifs <;> rfl
  · change (access (.inr (i, t, x)) f >>= _).sim _ _ = _ <$> (access (.inr (i, t, x)) f >>= _)
    simp only [access]
    split <;> rfl

theorem prog_up {c : Prog (Wide RΩ R O) M' (C ⊕ YQ Q) (SumR RC (YR R O)) β} (hc : c.Cost (wUnused used) 0)
    (k) (f : Fn) :
    ((c.subst (emitWide bytes blank N)).sim access f).sim (through N bytes blank used Ψ) k =
      (fun o => ((o.1.1, o.2), o.1.2)) <$>
        ((c.sim (Ψ.beside (YQ Q) (YR R O)).step k).subst (emitWide bytes blank N)).sim access f := by
  induction c generalizing k f with
  | pure a => rfl
  | sample p g ih => exact congrArg (sample p) (funext fun b => ih b (hc.of_sample b) ..)
  | query x g ih =>
    obtain ⟨h0, hg⟩ := hc.of_query
    erw [subst_query, sim_query, sim_bind, sim_bind, subst_bind, sim_bind,
      call_up used Ψ x (by omega), bind_map_left, map_bind]
    exact congrArg _ (funext fun _ => ih _ ((hg _).mono (by omega)) ..)
end

variable {used} {V : Open R O RΩ RC M Leak} (hV : V.Uses used) (Ψ : Phys RΩ RΩ' V.reg.left C RC C' RC')
include hV

theorem natural_comp (nameOf : Site → Option N) : Natural (Y := V.engine bytes blank N)
    (Y' := Open.engine bytes blank N (V.comp (Ψ.beside (YQ Q) (YR R O)))) (through N bytes blank used Ψ) (.refl _)
    (fun _ => outWide RC bytes blank nameOf) (fun _ => outWide RC' bytes blank nameOf) := by
  have call : ∀ x s k f {γ δ} (g : _ → γ) (g' : _ → δ) (φ : δ → γ × Ψ.σ), (∀ a s k f, (g ((a, s), f), k) = φ (g' ((a, s, k), f))) →
      Comp.sim (through N bytes blank used Ψ) (g <$> ((V.call x s).subst (emitWide bytes blank N)).sim access f) k =
      φ <$> g' <$> (((V.comp (Ψ.beside (YQ Q) (YR R O))).call x (s, k)).subst (emitWide bytes blank N)).sim access f :=
    fun x s k f _ _ g g' φ e => by
      rw [sim_map, prog_up used Ψ (hV.call ..)]
      erw [subst_map, sim_map]
      refine (maps ..).trans (Eq.trans ?_ ((maps ..).trans (maps ..)).symm)
      exact congrArg (fun g => Functor.map g _) (funext fun _ => e ..)
  refine ⟨fun _ _ => rfl, rfl, ?_, fun n y f => ?_, fun y p => ?_⟩
  · rintro (((I | q) | q) | q) ⟨s, k⟩ f
    · show Comp.sim _ (_ <$> ((V.wake s).subst (emitWide bytes blank N) >>= _).sim access f) _ =
        _ <$> _ <$> (((V.wake s).sim (Ψ.beside (YQ Q) (YR R O)).step k).subst _ >>= _).sim access f
      refine (swap_bind (prog_up used Ψ (hV.wake _) k f) fun o => ?_).trans (Functor.map_map ..).symm
      have : ∀ K (h : K = ((I.onLeft V.e).onLeft Ψ.e).K) s k, (query (Sum.inl (Sum.inl (Op.act ⟨I.n, K, s⟩))) k :
          (wideWorld R RΩ' (ROut RC' N O) Ψ.wide bytes blank).M.Prog ((Fin I.n × V.σ × Fn) × Ψ.σ)) =
          query (Sum.inl (Sum.inl (Op.act (M := Ψ.wide) ((I.onLeft V.e).onLeft Ψ.e)))) k := by rintro _ rfl _ _; rfl
      exact (this (I.onLeft (V.comp (Ψ.beside (YQ Q) (YR R O))).e).K
        (funext fun i => Phys.onLeft_comp V.toPhys (Ψ.beside (YQ Q) (YR R O)) _) (I.onLeft _).sum
        fun j => .pure ((j, o.1.1, o.2), o.1.2)).symm
    · show Comp.sim _ (_ <$> (_ <$> (V.query q s).subst (emitWide bytes blank N)).sim access f) _ =
        _ <$> _ <$> (_ <$> ((V.query q s).sim (Ψ.beside (YQ Q) (YR R O)).step k).subst _).sim access f
      exact (swap_bind (prog_up used Ψ (hV.query ..) k f) fun _ => rfl).trans (Functor.map_map ..).symm
    · exact call _ s k f _ _ _ fun _ _ _ _ => rfl
    · exact call _ s k f _ _ _ fun _ _ _ _ => rfl
  · exact (congrArg (Comp.sim _ · _) (sim_map ..)).trans ((call (.inr n) y.1 y.2 f _ (fun o => (o.1.2, o.2)) _
      fun _ _ _ _ => rfl).trans (congrArg _ (sim_map ..).symm))
  · dsimp only [outWide]
    cases nameOf p <;> rfl

theorem midJ_comp (D : Dummy S) (nameOf : Site → Option N) (v u lim) (Z : Env (qrom R M) (fun _ => False) Leak α)
    (j : List (S.CK × Bytes × List Bytes) → Comp Q R β) :
    midJ D (Open.engine bytes blank N (V.comp (Ψ.beside (YQ Q) (YR R O)))) v
      (fun _ => outWide RC' bytes blank nameOf) u lim Z j = Prod.fst <$>
    (midJ D (V.engine bytes blank N) v (fun _ => outWide RC bytes blank nameOf) u lim Z j).sim
      (through N bytes blank used Ψ) Ψ.init :=
  (midJ_sim D (natural_comp hV Ψ nameOf) v rfl u lim Z j).symm

end Sylvanite.Final.Uc
