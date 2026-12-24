import Base.Res
import Base.Unif

namespace Comp
open Skel Skel.Prog Skel.Dist
variable {H B A C H' B' N D A' C' A'' C'' H₂ B₂ A₂ C₂ α : Type} {δ δ' : Rat}

section tools
variable {Q X Q₂ X₂ Q' X' σ ρ τ β : Type}
theorem E_out (T : Prog Q X α) (S : Sys Q X) (g : α → Rat) :
    (T.out S).E g = S.init.E fun s => (T.run S.step s).E fun r => g r.1 := by simp [Prog.out]
theorem E_wrap (impl : τ → Q → Prog Q' X' (X × τ)) (st : Step σ Q' X') (t : τ) (s : σ) (q : Q) (G : X × (τ × σ) → Rat) :
    (wrap impl st (t, s) q).E G = ((impl t q).run st s).E fun r => G (r.1.1, (r.1.2, r.2)) := by simp [wrap]
theorem E_call (st : Step σ Q X) (q : Q) (s : σ) (G : X × σ → Rat) : ((call q).run st s).E G = (st s q).E G := by
  simp [call, run]
theorem E_ret (st : Step σ Q X) (x : α) (s : σ) (G : α × σ → Rat) : ((Prog.ret x).run st s).E G = G (x, s) := by simp [run]
theorem E_coin (st : Step σ Q X) (d : Dist β) (k : β → Prog Q X α) (s : σ) (G : α × σ → Rat) :
    ((Prog.coin d k).run st s).E G = d.E fun b => ((k b).run st s).E G := by simp [run]
theorem E_ask (st : Step σ Q X) (q : Q) (k : X → Prog Q X α) (s : σ) (G : α × σ → Rat) :
    ((Prog.ask q k).run st s).E G = (st s q).E fun r => ((k r.1).run st r.2).E G := by simp [run]
theorem E_inL {st : Step ρ (Q ⊕ Q₂) (X ⊕ X₂)} {s1 : Step σ Q X} (e : σ → ρ)
    (h : ∀ s q G, (st (e s) (.inl q)).E G = (s1 s q).E fun r => G (.inl r.1, e r.2)) (P : Prog Q X α) (s : σ)
    (G : α × ρ → Rat) : ((inL P).run st (e s)).E G = (P.run s1 s).E fun r => G (r.1, e r.2) := by
  induction P generalizing s with
  | ret x => simp [inL, run]
  | ask q k ih => simp only [inL, run, E_bind, h]; exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih => simp only [inL, run, E_bind]; exact E_congr _ fun b => ih b s
theorem E_inR {st : Step ρ (Q ⊕ Q₂) (X ⊕ X₂)} {s1 : Step σ Q₂ X₂} (e : σ → ρ)
    (h : ∀ s q G, (st (e s) (.inr q)).E G = (s1 s q).E fun r => G (.inr r.1, e r.2)) (P : Prog Q₂ X₂ α) (s : σ)
    (G : α × ρ → Rat) : ((inR P).run st (e s)).E G = (P.run s1 s).E fun r => G (r.1, e r.2) := by
  induction P generalizing s with
  | ret x => simp [inR, run]
  | ask q k ih => simp only [inR, run, E_bind, h]; exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih => simp only [inR, run, E_bind]; exact E_congr _ fun b => ih b s
theorem out_via {S : Sys Q' X'} {W : Sys Q X} (impl : τ → Q → Prog Q' X' (X × τ)) (t0 : Dist τ) (φ : τ × S.σ → W.σ)
    (init : ∀ G, W.init.E G = S.init.E fun s => t0.E fun t => G (φ (t, s)))
    (step : ∀ s q G, (W.step (φ s) q).E G = (wrap impl S.step s q).E fun r => G (r.1, φ r.2)) (T : Prog Q X α) :
    Eqv (T.out W) ((Prog.coin t0 fun t => (T.via impl t).map Prod.fst).out S) := fun g => by
  rw [E_out, E_out, init]
  refine E_congr _ fun s => ?_
  rw [E_coin]
  refine E_congr _ fun t => ?_
  rw [Prog.run_map φ step T (t, s), E_run_map]
  exact (E_run_via impl S.step T t s fun r => g r.1).symm
end tools

theorem Le.trans {R R' R'' : Res H B A C} (h : Le δ R R') (h' : Le δ' R' R'') : Le (δ + δ') R R'' :=
  fun α T => (h α T).trans (h' α T)
theorem Le.mono {R R' : Res H B A C} (h : Le δ R R') (hδ : δ ≤ δ') : Le δ' R R' := fun α T => (h α T).mono hδ
theorem Le.trans0 {R R' R'' : Res H B A C} (h : Le δ R R') (h' : Le 0 R' R'') : Le δ R R'' :=
  (h.trans h').mono (le_of_eq' (Rat.add_zero δ))
theorem Le.zero_trans {R R' R'' : Res H B A C} (h : Le 0 R R') (h' : Le δ R' R'') : Le δ R R'' :=
  (h.trans h').mono (le_of_eq' (Rat.zero_add δ))
theorem Le.of_sim {R R' : Res H B A C} (Rel : R.σ → R'.σ → Prop)
    (init : ∀ (f : R.σ → Rat) (f' : R'.σ → Rat), (∀ s s', Rel s s' → f s ≤ f' s') → (∀ s', 0 ≤ f' s') → R.init.E f ≤ R'.init.E f')
    (hon : ∀ s s' q, Rel s s' → ∀ (f : B × R.σ → Rat) (f' : B × R'.σ → Rat),
      (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (R.hon s q).E f ≤ (R'.hon s' q).E f')
    (adv : ∀ s s' q, Rel s s' → ∀ (f : C × R.σ → Rat) (f' : C × R'.σ → Rat),
      (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (R.adv s q).E f ≤ (R'.adv s' q).E f') :
    Le 0 R R' := fun α T g hg => by
  rw [E_out, E_out, Rat.add_zero]
  refine init _ _ (fun s s' h => ?_) fun s' => E_nonneg _ fun r => (hg r.1).1
  refine run_sim (st := R.sys.step) (st' := R'.sys.step) Rel (fun s s' q h f f' hf h0 => ?_) T s s' h _ _
    (fun x _ _ _ => Rat.le_refl) fun r => (hg r.1).1
  cases q with
  | inl q => simp only [E_map]; exact hon s s' q h _ _ (fun a t t' ht => hf _ t t' ht) fun r => h0 _
  | inr q => simp only [E_map]; exact adv s s' q h _ _ (fun a t t' ht => hf _ t t' ht) fun r => h0 _
theorem eqv_of_map {R R' : Res H B A C} (φ : R.σ → R'.σ) (init : ∀ G, R'.init.E G = R.init.E fun s => G (φ s))
    (hon : ∀ s q G, (R'.hon (φ s) q).E G = (R.hon s q).E fun r => G (r.1, φ r.2))
    (adv : ∀ s q G, (R'.adv (φ s) q).E G = (R.adv s q).E fun r => G (r.1, φ r.2)) (T : Prog (H ⊕ A) (B ⊕ C) α) :
    Eqv (T.out R.sys) (T.out R'.sys) :=
  (StateMap.out (S' := R.sys) (S := R'.sys) (φ := φ) ⟨init, fun s q G => by
    cases q with
    | inl q => simp only [E_map]; exact hon s q _
    | inr q => simp only [E_map]; exact adv s q _⟩ T).symm
theorem Le.of_map {R R' : Res H B A C} (φ : R.σ → R'.σ) (init : ∀ G, R'.init.E G = R.init.E fun s => G (φ s))
    (hon : ∀ s q G, (R'.hon (φ s) q).E G = (R.hon s q).E fun r => G (r.1, φ r.2))
    (adv : ∀ s q G, (R'.adv (φ s) q).E G = (R.adv s q).E fun r => G (r.1, φ r.2)) : Le 0 R R' :=
  fun _ T => Close.of_eqv (eqv_of_map φ init hon adv T)
theorem Le.of_map' {R R' : Res H B A C} (φ : R.σ → R'.σ) (init : ∀ G, R'.init.E G = R.init.E fun s => G (φ s))
    (hon : ∀ s q G, (R'.hon (φ s) q).E G = (R.hon s q).E fun r => G (r.1, φ r.2))
    (adv : ∀ s q G, (R'.adv (φ s) q).E G = (R.adv s q).E fun r => G (r.1, φ r.2)) : Le 0 R' R :=
  fun _ T => Close.of_eqv (eqv_of_map φ init hon adv T).symm

theorem sys_inl (R : Res H B A C) (s : R.σ) (q : H) (G) :
    (R.sys.step (id s) (.inl q)).E G = (R.hon s q).E fun r => G (.inl r.1, id r.2) := by simp
theorem sys_inr (R : Res H B A C) (s : R.σ) (q : A) (G) :
    (R.sys.step (id s) (.inr q)).E G = (R.adv s q).E fun r => G (.inr r.1, id r.2) := by simp
theorem run_inL (R : Res H B A C) (P : Prog H B α) (s : R.σ) (G) :
    ((inL P).run R.sys.step s).E G = (P.run R.hon s).E G := E_inL id (sys_inl R) P s G
theorem run_inR (R : Res H B A C) (P : Prog A C α) (s : R.σ) (G) :
    ((inR P).run R.sys.step s).E G = (P.run R.adv s).E G := E_inR id (sys_inr R) P s G

theorem call_inL (R : Res H B A C) (q : H) (s : R.σ) (G) :
    ((inL (call q)).run R.sys.step s).E G = (R.hon s q).E G := (run_inL R _ s G).trans (E_call _ _ _ _)
theorem call_inR (R : Res H B A C) (q : A) (s : R.σ) (G) :
    ((inR (call q)).run R.sys.step s).E G = (R.adv s q).E G := (run_inR R _ s G).trans (E_call _ _ _ _)
local macro "sides " R:term : tactic => `(tactic| first
  | done | exact (call_inL $R _ _ _).symm | exact (call_inR $R _ _ _).symm | exact (run_inL $R _ _ _).symm | exact (run_inR $R _ _ _).symm)

def Proto.absorb (π : Proto H' B' N D H B) (T : Prog (H' ⊕ (N ⊕ A)) (B' ⊕ (D ⊕ C)) α) : Prog (H ⊕ A) (B ⊕ C) α :=
  .coin (.pure π.t0) fun t0 => (T.via (fun (t : π.τ) q => match q with
    | .inl h => (inL (π.hon t h)).map fun r => (.inl r.1, r.2)
    | .inr (.inl n) => (inL (π.net t n)).map fun r => (.inr (.inl r.1), r.2)
    | .inr (.inr a) => (inR (call a)).map fun c => (.inr (.inr c), t)) t0).map Prod.fst
theorem out_proto (π : Proto H' B' N D H B) (R : Res H B A C) (T : Prog (H' ⊕ (N ⊕ A)) (B' ⊕ (D ⊕ C)) α) :
    Eqv (T.out (π.on R).sys) ((π.absorb T).out R.sys) :=
  out_via (S := R.sys) (W := (π.on R).sys) _ (.pure π.t0) id (fun G => by simp) (fun s q G => by
    obtain ⟨t, s⟩ := s
    rcases q with h | n | a <;> simp only [id, E_map, E_wrap, E_run_map] <;> sides R) T
theorem out_absorb (S : Simu A' C' A C) (I : Res H B A C) (T : Prog (H ⊕ A') (B ⊕ C') α) :
    Eqv (T.out (S.on I).sys) ((S.absorb T).out I.sys) := fun g => by
  rw [out_via (S := I.sys) (W := (S.on I).sys) (fun (t : S.τ) q => match q with
    | .inl h => (inL (call h)).map fun b => (.inl b, t)
    | .inr a => (inR (S.step t a)).map fun r => (.inr r.1, r.2)) (.pure S.t0) id (fun G => by simp) (fun s q G => by
      obtain ⟨t, s⟩ := s
      rcases q with h | a <;> simp only [id, E_map, E_wrap, E_run_map] <;> sides I) T g, E_out, E_out]
  exact E_congr _ fun s => by rw [E_coin, E_pure]; rfl
theorem Le.proto (π : Proto H' B' N D H B) {R R' : Res H B A C} (h : Le δ R R') : Le δ (π.on R) (π.on R') :=
  fun α T => (h α (π.absorb T)).congr (out_proto π R T).symm (out_proto π R' T).symm
theorem Le.simu (S : Simu A' C' A C) {R R' : Res H B A C} (h : Le δ R R') : Le δ (S.on R) (S.on R') :=
  fun α T => (h α (S.absorb T)).congr (out_absorb S R T).symm (out_absorb S R' T).symm

def absorbRes (Q : Res H₂ B₂ A₂ C₂) (T : Prog ((H ⊕ H₂) ⊕ (A ⊕ A₂)) ((B ⊕ B₂) ⊕ (C ⊕ C₂)) α) : Prog (H ⊕ A) (B ⊕ C) α :=
  .coin Q.init fun t0 => (T.via (fun (t : Q.σ) q => match q with
    | .inl (.inl h) => (inL (call h)).map fun b => (.inl (.inl b), t)
    | .inl (.inr h) => .coin (Q.hon t h) fun r => .ret (.inl (.inr r.1), r.2)
    | .inr (.inl a) => (inR (call a)).map fun c => (.inr (.inl c), t)
    | .inr (.inr a) => .coin (Q.adv t a) fun r => .ret (.inr (.inr r.1), r.2)) t0).map Prod.fst
def absorbRes' (Q : Res H₂ B₂ A₂ C₂) (T : Prog ((H₂ ⊕ H) ⊕ (A₂ ⊕ A)) ((B₂ ⊕ B) ⊕ (C₂ ⊕ C)) α) : Prog (H ⊕ A) (B ⊕ C) α :=
  .coin Q.init fun t0 => (T.via (fun (t : Q.σ) q => match q with
    | .inl (.inr h) => (inL (call h)).map fun b => (.inl (.inr b), t)
    | .inl (.inl h) => .coin (Q.hon t h) fun r => .ret (.inl (.inl r.1), r.2)
    | .inr (.inr a) => (inR (call a)).map fun c => (.inr (.inr c), t)
    | .inr (.inl a) => .coin (Q.adv t a) fun r => .ret (.inr (.inl r.1), r.2)) t0).map Prod.fst
theorem out_par (R : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) (T : Prog ((H ⊕ H₂) ⊕ (A ⊕ A₂)) ((B ⊕ B₂) ⊕ (C ⊕ C₂)) α) :
    Eqv (T.out (R.par Q).sys) ((absorbRes Q T).out R.sys) :=
  out_via (S := R.sys) (W := (R.par Q).sys) _ Q.init (fun x => (x.2, x.1)) (fun G => by simp) (fun s q G => by
    obtain ⟨t, s⟩ := s
    rcases q with (h | h) | (a | a) <;>
      simp only [E_map, E_wrap, E_run_map, E_coin, E_ret] <;> sides R) T
theorem out_par' (R : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) (T : Prog ((H₂ ⊕ H) ⊕ (A₂ ⊕ A)) ((B₂ ⊕ B) ⊕ (C₂ ⊕ C)) α) :
    Eqv (T.out (Q.par R).sys) ((absorbRes' Q T).out R.sys) :=
  out_via (S := R.sys) (W := (Q.par R).sys) _ Q.init id
    (fun G => by simp only [E_bind, E_map, id]; exact E_comm _ _ _) (fun s q G => by
    obtain ⟨t, s⟩ := s
    rcases q with (h | h) | (a | a) <;>
      simp only [id, E_map, E_wrap, E_run_map, E_coin, E_ret] <;> sides R) T
theorem Le.parL {R R' : Res H B A C} (h : Le δ R R') (Q : Res H₂ B₂ A₂ C₂) : Le δ (R.par Q) (R'.par Q) :=
  fun α T => (h α (absorbRes Q T)).congr (out_par R Q T).symm (out_par R' Q T).symm
theorem Le.parR {R R' : Res H B A C} (h : Le δ R R') (Q : Res H₂ B₂ A₂ C₂) : Le δ (Q.par R) (Q.par R') :=
  fun α T => (h α (absorbRes' Q T)).congr (out_par' R Q T).symm (out_par' R' Q T).symm

theorem E_map2 {β γ : Type} (f : α → β) (g : β → γ) (d : Dist α) (G : γ → Rat) :
    ((d.map f).map g).E G = d.E fun x => G (g (f x)) := by simp
theorem le_id (R : Res H B A C) : Le 0 R ((Simu.id A C).on R) :=
  Le.of_map (R := R) (R' := (Simu.id A C).on R) (fun s => ((), s)) (fun G => E_map _ _ _) (fun s q G => by simp)
    fun s q G => (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _))
theorem commute (π : Proto H' B' N D H B) (S : Simu A' C' A C) (I : Res H B A C) :
    Le 0 (π.on (S.on I)) ((S.right N D).on (π.on I)) := by
  have key : ∀ {β : Type} (P : Prog H B β) (b : S.τ) (c : I.σ) G,
      (P.run (S.on I).hon (b, c)).E G = (P.run I.hon c).E fun r => G (r.1, (b, r.2)) := fun P b c G =>
    Prog.run_map (st := I.hon) (st' := (S.on I).hon) (fun c => (b, c)) (fun s q G => by simp) P c G
  refine Le.of_map (R := π.on (S.on I)) (R' := (S.right N D).on (π.on I)) (fun s => (s.2.1, (s.1, s.2.2)))
    (fun G => (E_map2 _ _ _ _).trans (by simp only [E_map]; rfl)) (fun ⟨a, b, c⟩ q G => ?_)
    fun ⟨a, b, c⟩ q G => ?_
  · simp only [E_map, E_wrap, key]
  · refine (E_wrap _ _ _ _ _ _).trans ?_
    cases q with
    | inl n =>
      refine (E_run_map _ _ _ _ _).trans ?_
      simp only [E_map, E_wrap, key, inL, call, E_ask, E_ret]
    | inr q =>
      refine (E_run_map _ _ _ _ _).trans ?_
      simp only [E_map, E_wrap]
      exact E_inR (st := (π.on I).adv) (s1 := I.adv) (fun c => (a, c)) (fun s q G => by simp) _ c _
theorem comp_le (S : Simu A'' C'' A' C') (S₂ : Simu A' C' A C) (I : Res H B A C) :
    Le 0 (S.on (S₂.on I)) ((S.comp S₂).on I) := by
  refine Le.of_map (R := S.on (S₂.on I)) (R' := (S.comp S₂).on I) (fun s => ((s.1, s.2.1), s.2.2))
    (fun G => (E_map _ _ _).trans (by simp only [E_map]; rfl)) (fun ⟨a, b, c⟩ q G => by simp)
    fun ⟨a, b, c⟩ q G => ?_
  refine (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ?_)
  refine Eq.trans ?_ (E_wrap S.step (S₂.on I).adv a (b, c) q fun r => G (r.1, ((r.2.1, r.2.2.1), r.2.2.2))).symm
  exact E_run_via S₂.step I.adv (S.step a q) b c fun r => G (r.1.1, ((r.1.2, r.2.1), r.2.2))
theorem par_left (S : Simu A' C' A C) (I : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) :
    Le 0 ((S.on I).par Q) ((S.left A₂ C₂).on (I.par Q)) := by
  refine Le.of_map (R := (S.on I).par Q) (R' := (S.left A₂ C₂).on (I.par Q)) (fun s => (s.1.1, (s.1.2, s.2)))
    (fun G => (E_map _ _ _).trans (by simp only [E_bind, E_map]; rfl)) (fun ⟨⟨a, b⟩, c⟩ q G => by cases q <;> simp)
    fun ⟨⟨a, b⟩, c⟩ q G => ?_
  refine (E_wrap _ _ _ _ _ _).trans ?_
  cases q with
  | inl q =>
    refine (E_run_map _ _ _ _ _).trans ?_
    simp only [E_map, E_wrap]
    exact E_inL (st := (I.par Q).adv) (s1 := I.adv) (fun b => (b, c)) (fun s q G => by simp) _ b _
  | inr q =>
    refine (E_run_map _ _ _ _ _).trans ?_
    simp only [E_map, inR, call, E_ask, E_ret]
theorem par_right (S : Simu A' C' A C) (I : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) :
    Le 0 (Q.par (S.on I)) ((S.right A₂ C₂).on (Q.par I)) := by
  refine Le.of_map (R := Q.par (S.on I)) (R' := (S.right A₂ C₂).on (Q.par I)) (fun s => (s.2.1, (s.1, s.2.2)))
    (fun G => (E_map _ _ _).trans (by simp only [E_bind, E_map]; rfl)) (fun ⟨c, a, b⟩ q G => by cases q <;> simp)
    fun ⟨c, a, b⟩ q G => ?_
  refine (E_wrap _ _ _ _ _ _).trans ?_
  cases q with
  | inl q =>
    refine (E_run_map _ _ _ _ _).trans ?_
    simp only [E_map, inL, call, E_ask, E_ret]
  | inr q =>
    refine (E_run_map _ _ _ _ _).trans ?_
    simp only [E_map, E_wrap]
    exact E_inR (st := (Q.par I).adv) (s1 := I.adv) (fun b => (c, b)) (fun s q G => by simp) _ b _

theorem Realizes.under {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (π : Proto H' B' N D H B)
    (h : Realizes δ R S I) : Realizes δ (π.on R) (S.right N D) (π.on I) := (Le.proto π h).trans0 (commute π S I)
theorem Realizes.trans {R : Res H B A'' C''} {S : Simu A'' C'' A' C'} {I : Res H B A' C'} {S₂ : Simu A' C' A C}
    {J : Res H B A C} (h : Realizes δ R S I) (h₂ : Realizes δ' I S₂ J) : Realizes (δ + δ') R (S.comp S₂) J :=
  (Le.trans h (Le.simu S h₂)).trans0 (comp_le S S₂ J)
/-- **Serial composition.** If R realizes I, and π over I realizes J, then π over R realizes J. -/
theorem Realizes.serial {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (π : Proto H' B' N D H B)
    {S₂ : Simu (N ⊕ A) (D ⊕ C) A₂ C₂} {J : Res H' B' A₂ C₂} (h : Realizes δ R S I) (h₂ : Realizes δ' (π.on I) S₂ J) :
    Realizes (δ + δ') (π.on R) ((S.right N D).comp S₂) J := (h.under π).trans h₂
/-- **Parallel composition**, one side at a time. -/
theorem Realizes.parL {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (h : Realizes δ R S I)
    (Q : Res H₂ B₂ A₂ C₂) : Realizes δ (R.par Q) (S.left A₂ C₂) (I.par Q) := (Le.parL h Q).trans0 (par_left S I Q)
theorem Realizes.parR {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (h : Realizes δ R S I)
    (Q : Res H₂ B₂ A₂ C₂) : Realizes δ (Q.par R) (S.right A₂ C₂) (Q.par I) := (Le.parR h Q).trans0 (par_right S I Q)
theorem Realizes.refl (R : Res H B A C) : Realizes 0 R (Simu.id A C) R := le_id R
theorem Realizes.mono {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (h : Realizes δ R S I) (hδ : δ ≤ δ') :
    Realizes δ' R S I := Le.mono h hδ
theorem Le.realizes {R R' : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (h : Le δ R R') (h' : Realizes δ' R' S I) :
    Realizes (δ + δ') R S I := Le.trans h h'

end Comp

namespace Comp
open Skel Skel.Dist Skel.Prog
variable {Q X Q₂ X₂ α β σ : Type}

/-- The program asks only calls in ok, its coins have mass 1, and on answers of the shape sh it ends with a result in R. -/
def Tot (ok : Q → Prop) (sh : Q → X → Prop) : Prog Q X α → (α → Prop) → Prop
  | .ret x, R => R x
  | .ask q k, R => ok q ∧ ∀ a, sh q a → Tot ok sh (k a) R
  | .coin d k, R => d.mass = 1 ∧ ∀ b, d.Supp b → Tot ok sh (k b) R

theorem mass_pure (x : α) : (Dist.pure x).mass = 1 := E_pure _ _
section
variable {ok : Q → Prop} {sh : Q → X → Prop}
theorem Tot.bind {P : Prog Q X α} {R : α → Prop} (h : Tot ok sh P R) {f : α → Prog Q X β} {R' : β → Prop}
    (hf : ∀ x, R x → Tot ok sh (f x) R') : Tot ok sh (P.bind f) R' := by
  induction P with
  | ret x => exact hf x h
  | ask q k ih => exact ⟨h.1, fun a ha => ih a (h.2 a ha)⟩
  | coin d k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
theorem Tot.map {P : Prog Q X α} {R : α → Prop} (h : Tot ok sh P R) {f : α → β} {R' : β → Prop} (hf : ∀ x, R x → R' (f x)) :
    Tot ok sh (P.map f) R' := h.bind hf
theorem Tot.call {q : Q} (h : ok q) : Tot ok sh (call q) (sh q) := ⟨h, fun _ a => a⟩
theorem mass_bind_supp {d : Dist α} {k : α → Dist β} (h : d.mass = 1) (hk : ∀ x, d.Supp x → (k x).mass = 1) :
    (d.bind k).mass = 1 := by
  unfold mass; rw [E_bind]; exact (E_congr_supp hk).trans h
open Classical in
theorem supp_eqv {d d' : Dist α} (h : Eqv d d') {x} (m : d.Supp x) : d'.Supp x := Classical.byContradiction fun n => by
  have z : d.E (fun y => if y = x then 1 else 0) ≤ 0 := by
    rw [h, E_congr_supp (g := fun _ => 0) fun y hy => if_neg fun (e : y = x) => n (e ▸ hy), E_zero]; exact Rat.le_refl
  have := eq_zero_of_E_le_zero d (fun y => by split <;> decide) z x m
  rw [if_pos rfl] at this; cases this
theorem supp_run_bind {Y : Type} {st : Step σ Q Y} {T : Prog Q Y α} {f : α → Prog Q Y β} {s r}
    (m : ((T.bind f).run st s).Supp r) : ∃ y, (T.run st s).Supp y ∧ ((f y.1).run st y.2).Supp r :=
  supp_bind (supp_eqv (fun g => (E_run_bind _ _ _ _ g).trans (E_bind _ (fun y : α × σ => (f y.1).run st y.2) g).symm) m)
theorem supp_unif {l : List α} {x : α} (h : (unif l).Supp x) : x ∈ l := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hw
  cases e; exact hy
theorem iid_mass {γ : Type} {d : Dist γ} (hd : d.mass = 1) : ∀ m, (iid d m).mass = 1
  | 0 => mass_pure _
  | m + 1 => mass_bind_supp hd fun _ _ => (Unif.map_mass _ _).trans (iid_mass hd m)
theorem prodF_off {J Ev : Type} [DecidableEq J] {κ : J → Dist Ev} {e₀ : J → Ev} {u : List J} {e} (h : (prodF κ e₀ u).Supp e) {j}
    (hj : j ∉ u) : e j = e₀ j := by
  induction u generalizing e with
  | nil => rw [supp_pure h]
  | cons i u ih =>
    obtain ⟨x, -, h⟩ := supp_bind h
    obtain ⟨e', he', rfl⟩ := supp_map h
    rw [setAt_ne _ _ fun c => hj (by simp [c])]; exact ih he' fun c => hj (List.mem_cons_of_mem _ c)
theorem natInv_nonneg (B : Nat) : (0 : Rat) ≤ (B : Rat)⁻¹ := by
  cases B with
  | zero => simp
  | succ B => exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 (Nat.succ_pos B)))
theorem Tot.run {st : Step σ Q X} {I : σ → Prop}
    (hs : ∀ s q, I s → ok q → (st s q).mass = 1 ∧ ∀ r, (st s q).Supp r → I r.2 ∧ sh q r.1)
    {P : Prog Q X α} {R : α → Prop} (h : Tot ok sh P R) {s : σ} (i : I s) :
    (P.run st s).mass = 1 ∧ ∀ r, (P.run st s).Supp r → R r.1 ∧ I r.2 := by
  induction P generalizing s with
  | ret x => exact ⟨mass_pure _, fun r hr => by rw [supp_pure hr]; exact ⟨h, i⟩⟩
  | ask q k ih =>
    obtain ⟨m, a⟩ := hs s q i h.1
    exact ⟨mass_bind_supp m fun x hx => (ih _ (h.2 _ (a x hx).2) (a x hx).1).1, fun r hr => by
      obtain ⟨x, hx, hr⟩ := supp_bind hr; exact (ih _ (h.2 _ (a x hx).2) (a x hx).1).2 r hr⟩
  | coin d k ih =>
    exact ⟨mass_bind_supp h.1 fun x hx => (ih x (h.2 x hx) i).1, fun r hr => by
      obtain ⟨x, hx, hr⟩ := supp_bind hr; exact (ih x (h.2 x hx) i).2 r hr⟩
/-- The answer comes from the side that was called. -/
def sides (sh : Q → X → Prop) (sh₂ : Q₂ → X₂ → Prop) : Q ⊕ Q₂ → X ⊕ X₂ → Prop
  | .inl q, .inl a => sh q a
  | .inr q, .inr a => sh₂ q a
  | _, _ => False
theorem Tot.inR {ok₂ : Q₂ → Prop} {sh₂ : Q₂ → X₂ → Prop} {P : Prog Q X α} {R} (h : Tot ok sh P R) :
    Tot (Sum.elim ok₂ ok) (sides sh₂ sh) (inR P) R := by
  induction P with
  | ret x => exact h
  | ask q k ih =>
    simp only [Comp.inR]
    exact ⟨h.1, fun a ha => by cases a with | inr y => exact ih y (h.2 y ha) | inl _ => exact ha.elim⟩
  | coin d k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
end

variable {H B A C H' B' N D H₂ B₂ A₂ C₂ : Type}
/-- R answers each honest call in okH, in the shape sh, and each call of the adversary in okA while the costs c add up to at
most n. -/
structure LiveBy (R : Res H B A C) (okH : H → Prop) (sh : H → B → Prop) (okA : A → Prop) (c : A → Nat) (n : Nat)
    (I : R.σ → Nat → Prop) : Prop where
  mono : ∀ s m m', I s m → m' ≤ m → I s m'
  mass : R.init.mass = 1
  init : ∀ s, R.init.Supp s → I s n
  hon : ∀ m s q, I s m → okH q → (R.hon s q).mass = 1 ∧ ∀ r, (R.hon s q).Supp r → I r.2 m ∧ sh q r.1
  adv : ∀ m s q, I s m → okA q → c q ≤ m → (R.adv s q).mass = 1 ∧ ∀ r, (R.adv s q).Supp r → I r.2 (m - c q)
def Live (R : Res H B A C) (okH : H → Prop) (sh : H → B → Prop) (okA : A → Prop) (c : A → Nat) (n : Nat) : Prop :=
  ∃ I, LiveBy R okH sh okA c n I

variable {R : Res H B A C} {okH : H → Prop} {sh : H → B → Prop} {okA : A → Prop} {c : A → Nat} {n : Nat}

theorem Live.on (h : Live R okH sh okA c n) (π : Proto H' B' N D H B) {okH' : H' → Prop} {sh' : H' → B' → Prop}
    {okN : N → Prop} (hh : ∀ t q, okH' q → Tot okH sh (π.hon t q) fun r => sh' q r.1)
    (hn : ∀ t q, okN q → Tot okH sh (π.net t q) fun _ => True) :
    Live (π.on R) okH' sh' (Sum.elim okN okA) (Sum.elim (fun _ => 0) c) n := by
  obtain ⟨I, h⟩ := h
  refine ⟨fun s m => I s.2 m, fun s => h.mono s.2, (Unif.map_mass _ _).trans h.mass, fun s hs => ?_, fun m s q i o => ?_,
    fun m s q i o l => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := supp_map hs; exact h.init y hy
  · have := (hh s.1 q o).run (I := fun s => I s m) (h.hon m) i
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact (this.2 y hy).symm⟩
  · cases q with
    | inl q =>
      have := (hn s.1 q o).run (I := fun s => I s m) (h.hon m) i
      exact ⟨(Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans this.1), fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; obtain ⟨z, hz, rfl⟩ := supp_map hy; exact (this.2 z hz).2⟩
    | inr q =>
      have := h.adv m s.2 q i o l
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact this.2 y hy⟩

theorem Live.par (h : Live R okH sh okA c n) {Z : Res H₂ B₂ A₂ C₂} {okH₂ sh₂ okA₂ c₂} (h₂ : Live Z okH₂ sh₂ okA₂ c₂ n) :
    Live (R.par Z) (Sum.elim okH okH₂) (sides sh sh₂) (Sum.elim okA okA₂) (Sum.elim c c₂) n := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, g⟩ := h₂
  refine ⟨fun s m => I s.1 m ∧ J s.2 m, fun s m m' i l => ⟨h.mono _ _ _ i.1 l, g.mono _ _ _ i.2 l⟩,
    mass_bind_supp h.mass fun _ _ => (Unif.map_mass _ _).trans g.mass, fun s hs => ?_, fun m s q i o => ?_, fun m s q i o l => ?_⟩
  · obtain ⟨y, hy, hs⟩ := supp_bind hs; obtain ⟨z, hz, rfl⟩ := supp_map hs; exact ⟨h.init y hy, g.init z hz⟩
  · cases q with
    | inl q =>
      have := h.hon m s.1 q i.1 o
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨⟨(this.2 y hy).1, i.2⟩, (this.2 y hy).2⟩⟩
    | inr q =>
      have := g.hon m s.2 q i.2 o
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨⟨i.1, (this.2 y hy).1⟩, (this.2 y hy).2⟩⟩
  · cases q with
    | inl q =>
      have := h.adv m s.1 q i.1 o l
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨this.2 y hy, g.mono _ _ _ i.2 (Nat.sub_le _ _)⟩⟩
    | inr q =>
      have := g.adv m s.2 q i.2 o l
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨h.mono _ _ _ i.1 (Nat.sub_le _ _), this.2 y hy⟩⟩

theorem Live.plain {R : Res H B A C} (hi : R.init.mass = 1) (hh : ∀ s q, (R.hon s q).mass = 1) (ha : ∀ s q, (R.adv s q).mass = 1)
    (n : Nat) : Live R (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ => 0) n :=
  ⟨fun _ _ => True, fun _ _ _ _ _ => trivial, hi, fun _ _ => trivial, fun _ s q _ _ => ⟨hh s q, fun _ _ => ⟨trivial, trivial⟩⟩,
    fun _ s q _ _ _ => ⟨ha s q, fun _ _ => trivial⟩⟩

end Comp

namespace Comp
open Skel Skel.Prog
variable {H B A C A' C' A'' C'' N α β : Type}

theorem budget_zero {Q X : Type} (P : Prog Q X α) (n : Nat) : Budget (fun _ => 0) P n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.zero_le _, fun a => ih a _⟩
  | coin d k ih => exact fun b _ => ih b n
theorem budget_map {Q X : Type} {c : Q → Nat} {P : Prog Q X α} {n : Nat} (h : Budget c P n) (f : α → β) :
    Budget c (P.map f) n := Prog.Budget.bind (m := 0) h fun _ => trivial
theorem budget_call {Q X : Type} (c : Q → Nat) (q : Q) : Budget c (call q : Prog Q X X) (c q) := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem budget_inL {Q X Q₂ X₂ : Type} {c : Q ⊕ Q₂ → Nat} {P : Prog Q X α} {n : Nat} (h : Budget (fun q => c (.inl q)) P n) :
    Budget c (inL P : Prog (Q ⊕ Q₂) (X ⊕ X₂) α) n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih =>
    unfold inL
    refine ⟨h.1, fun a => ?_⟩
    cases a with
    | inl y => exact ih y (h.2 y)
    | inr _ => exact budget_fail _ _
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem budget_inR {Q X Q₂ X₂ : Type} {c : Q ⊕ Q₂ → Nat} {P : Prog Q₂ X₂ α} {n : Nat} (h : Budget (fun q => c (.inr q)) P n) :
    Budget c (inR P : Prog (Q ⊕ Q₂) (X ⊕ X₂) α) n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih =>
    unfold inR
    refine ⟨h.1, fun a => ?_⟩
    cases a with
    | inr y => exact ih y (h.2 y)
    | inl _ => exact budget_fail _ _
  | coin d k ih => exact fun b hb => ih b (h b hb)

/-- Each call a of the outer interface costs at most c' a at the inner one, measured by c. -/
def Simu.Cost (S : Simu A' C' A C) (c' : A' → Nat) (c : A → Nat) : Prop := ∀ t a, Budget c (S.step t a) (c' a)

theorem Simu.Cost.mono {S : Simu A' C' A C} {c' d' : A' → Nat} {c : A → Nat} (h : S.Cost c' c) (hd : ∀ a, c' a ≤ d' a) :
    S.Cost d' c := fun t a => (h t a).mono (hd a)
theorem Simu.Cost.right {S : Simu A' C' A C} {c' : N ⊕ A' → Nat} {c : N ⊕ A → Nat} (D : Type)
    (h : S.Cost (fun a => c' (.inr a)) fun a => c (.inr a)) (hn : ∀ n, c (.inl n) ≤ c' (.inl n)) : (S.right N D).Cost c' c :=
  fun t q => match q with
    | .inl n => budget_map (budget_inL ((budget_call (fun q => c (.inl q)) n).mono (hn n))) _
    | .inr a => budget_map (budget_inR (h t a)) _
theorem Simu.Cost.left {S : Simu A' C' A C} {c' : A' ⊕ N → Nat} {c : A ⊕ N → Nat} (D : Type)
    (h : S.Cost (fun a => c' (.inl a)) fun a => c (.inl a)) (hn : ∀ n, c (.inr n) ≤ c' (.inr n)) : (S.left N D).Cost c' c :=
  fun t q => match q with
    | .inl a => budget_map (budget_inL (h t a)) _
    | .inr n => budget_map (budget_inR ((budget_call (fun q => c (.inr q)) n).mono (hn n))) _
theorem Simu.Cost.comp {S : Simu A'' C'' A' C'} {S₂ : Simu A' C' A C} {c'' : A'' → Nat} {c' : A' → Nat} {c : A → Nat}
    (h : S.Cost c'' c') (h₂ : S₂.Cost c' c) : (S.comp S₂).Cost c'' c :=
  fun t q => budget_map (Prog.Budget.via h₂ (h t.1 q) t.2) _
theorem Simu.Cost.absorb {S : Simu A' C' A C} {c' : H ⊕ A' → Nat} {c : H ⊕ A → Nat}
    (h : S.Cost (fun a => c' (.inr a)) fun a => c (.inr a)) (hh : ∀ x, c (.inl x) ≤ c' (.inl x))
    {T : Prog (H ⊕ A') (B ⊕ C') α} {n : Nat} (hT : Budget c' T n) : Budget c (S.absorb T) n :=
  budget_map (Prog.Budget.via (fun t q => match q with
    | .inl x => budget_map (budget_inL ((budget_call (fun q => c (.inl q)) x).mono (hh x))) _
    | .inr a => budget_map (budget_inR (h t a)) _) hT S.t0) _

end Comp
