import Ogive.Proof.Adaptive.ThreeBoth
/-! # Three signers: the static game under the reduction follows the adaptive game -/
noncomputable section
namespace Ogive.Three.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {Γ : Setting} {u : Γ.Party}

abbrev Ground (Γ : Setting) := (Rho × Mat) × Option Pair × Three.State Γ
def ground : (c : Ora .three Γ ⊕ Move Γ) → Ground Γ → Code Γ (Three.Reply Γ c × Ground Γ)
  | .inl z, w => (·, w) <$> z.answer
  | .inr m, w => (fun r => (r.1, w.1, w.2.1, r.2)) <$> Three.answer w.1 w.2.1 m w.2.2
def opening : Code Γ ((Rho × Mat) × Ground Γ) := do let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, .start)
def closing (new : Goal .three Γ) (o : Forgery) (w : Ground Γ) : Code Γ Bool :=
  w.2.2.key.elim (pure false) fun s => wins new (.of w.1 (vector w.1.2 s)) w.2.2.log o
theorem static_eq (new : Goal .three Γ) : Three.game new = .on Ora.law opening ground (closing new) := by
  unfold Three.game; congr 1; funext c w; cases c <;> rfl
def relay (u : Γ.Party) (y : (Rho × Mat) × (Γ.Party → Option Pair)) : (c : Ora .three Γ ⊕ Act Γ) → Kept u → Below u (Reply Γ c × Kept u)
  | .inl z, k => (·, k) <$> passed u k.gone z
  | .inr c, k => reach u y.1 y.2 c k
theorem guess_eq (𝒜 : Adversary Γ) : guess u 𝒜 = fun a => sample (each Γ.N fun _ => Γ.D.piece) >>= fun x =>
    Prod.fst <$> (𝒜 a).serve (relay u (a, x)) ⟨false, none, fun _ => none, .empty⟩ := rfl
theorem serve_down (m : Move Γ) (w : Ground (Γ.beside u)) :
    (down u m).serve ground w = (fun r => (m.back u r.1, w.1, w.2.1, r.2)) <$> Three.answer w.1 w.2.1 (m.recast u) w.2.2 := by
  rw [down, serve_map, serve_call, ground, Functor.map_map]
theorem both_down {Z α γ δ : Type} {V : Z → Type} {g₁ : (z : Z) → V z} {g : Table .three (Γ.beside u)} {p : Prog Z V α} {k : α → γ} (m : Move Γ)
    {k' : m.Reply × Ground (Γ.beside u) → δ} {a y τ} {R} {R' : γ → δ → Prop} (h : Both R (fixed g₁ p) (fixed g (Three.answer a y (m.recast u) τ)))
    (i : ∀ r r', R r r' → R' (k r) (k' (m.back u r'.1, a, y, r'.2))) :
    Both R' (fixed g₁ (k <$> p)) (fixed g (k' <$> (down u m).serve ground (a, y, τ))) := by
  rw [serve_down, Functor.map_map]; exact h.map i
theorem reach_asks (a x) {m : Move Γ} (hm : Asks m) (k : Kept u) : reach u a x (.move m) k = if party m = u ∧ ¬ k.gone then
    (fun r => (m.back u r.1, { k with keeper := r.2.1 })) <$> here (alone (Γ := Γ.beside u) a k.key k.keeper (m.recast u)) else (·, k) <$> down u m := by
  cases m <;> first | exact False.elim hm | rfl

/-- What the party u holds of a pool in the making. -/
def part (u : Γ.Party) (P : Making Γ) : Making Γ := { P with tossed := P.tossed.map fun y => (y.1, mine u P.S y.2) }
theorem mine_mine (S : Seats Γ) (x : Named Γ) : mine u S (mine u S x) = mine u S x := by
  simp only [mine, Named.mk.injEq]; constructor <;> funext n c <;> split_ifs <;> rfl
theorem keep_part (pid k) (P : Option (Making Γ)) : keep u pid k (P.map (part u)) = keep u pid k P := by
  rcases P with _ | ⟨S, J, J', _ | ⟨toss, y⟩⟩
  exacts [rfl, rfl, by simp only [Option.map_some, part, keep, mine_mine]]
theorem kits_part (P : Option (Making Γ)) : (P.bind fun P => P.tossed.map fun y => mine u P.S y.2) = (P.map (part u)).bind fun P => P.tossed.map (·.2) := by
  rcases P with _ | ⟨S, J, J', _ | ⟨toss, y⟩⟩ <;> rfl
structure Mirror (A : Mat) (σ : State Γ) (k : Kept u) (τ : Three.State (Γ.beside u)) : Prop where
  gone : k.gone = σ.bad.isSome
  fresh : ¬ σ.dealt → σ.key = none
  key : σ.bad = none → k.key = σ.key.map (held A u)
  keeper : σ.bad = none → k.keeper = σ.keepers u
  kits : σ.bad = none → ∀ pid, (k.making pid).map (part u) = (σ.making pid).map (part u)
  log : ∀ e ∈ τ.log, e ∈ σ.log.map (Entry.recast u)
theorem Mirror.stays {A σ σ' τ τ'} {k : Kept u} (h : Mirror A σ k τ) (s : Stays σ σ' τ τ') (mk : Hash → Option (Making Γ))
    (e : σ.bad = none → ∀ pid, (mk pid).map (part u) = (σ'.making pid).map (part u)) : Mirror A σ' { k with making := mk } τ' := by
  obtain ⟨l, e₁, e₂⟩ := s.log
  constructor <;> simp only [s.bad, s.dealt, s.key, e₁, e₂, List.map_append, List.mem_append]
  exacts [h.gone, h.fresh, h.key, fun b => (h.keeper b).trans (s.keeper b).symm, e, fun e m => m.imp_right (h.log e)]
abbrev Joint (u : Γ.Party) := ((Rho × Mat) × (Γ.Party → Option Pair)) × Kept u × Ground (Γ.beside u)
def Rel (g : Table .three (Γ.beside u)) (w : World Γ) (w' : Joint u) : Prop :=
  ∃ x k τ, w' = ((w.1, x), k, w.1, w.2.1 u, τ) ∧ (∀ v ≠ u, x v = w.2.1 v) ∧ Link g w.2.2 τ ∧ Mirror w.1.2 w.2.2 k τ
def Lost (u : Γ.Party) (w : World Γ) : Prop := (∃ v ∈ w.2.2.bad, v ≠ u) ∨ w.2.2.dealt ∧ w.2.2.key = none
def joint (c : Ora .three Γ ⊕ Act Γ) (w : Joint u) : Code (Γ.beside u) (Reply Γ c × Joint u) :=
  (fun r => (r.1.1, w.1, r.1.2, r.2)) <$> (relay u w.1 c w.2.1).serve ground w.2.2

variable {g : Table .three (Γ.beside u)} {σ : State Γ} {τ : Three.State (Γ.beside u)} {k : Kept u} {a : Rho × Mat} {x x' : Γ.Party → Option Pair}
theorem Link.bad (h : Link g σ τ) : σ.bad = none ∨ σ.bad = some u := by
  cases e : σ.bad with
  | none => exact .inl rfl
  | some v => exact .inr (congrArg some (h.fits v e))
abbrev Next (g : Table .three (Γ.beside u)) {α : Type} (r : α × World Γ) (r' : α × Joint u) : Prop := Lost u r.2 ∨ r.1 = r'.1 ∧ Rel g r.2 r'.2
variable (hx : ∀ v ≠ u, x' v = x v)
include hx
theorem rel {σ τ k} (h : Link g σ τ) (m : Mirror a.2 σ k τ) : Rel g (a, x, σ) ((a, x'), k, a, x u, τ) := ⟨x', k, τ, rfl, hx, h, m⟩
variable (h : Link g σ τ) (m : Mirror a.2 σ k τ)
include h m
omit hx in
theorem passes {i} (c : ¬ (i = u ∧ ¬ k.gone)) (e : i = u) : σ.bad = some u := h.bad.resolve_left fun b => c ⟨e, by rw [m.gone, b]; nofun⟩
omit hx h in
theorem clean (c : ¬ k.gone) : σ.bad = none := by rwa [m.gone, Option.not_isSome_iff_eq_none] at c
theorem step_call (z) :
    Both (Next g) (fixed g (cellHost u (.inl z) (a, x, σ))) (fixed g (joint (.inl z) ((a, x'), k, a, x u, τ))) := by
  simp only [cellHost, host, joint, relay, fixed_recast, serve_map, Functor.map_map, m.gone]
  have := serve_passed u ground (fun _ _ => rfl) h.bad z (a, x u, τ) g
  refine Both.evals (noDraw_map _ (noDraw_shown _ _)) (noDraw_map _ this.1) (.inr ?_)
  rw [eval_map, eval_map, this.2]; exact ⟨rfl, rel hx h m⟩
theorem step_deal (rest) :
    Both (Next g) (fixed g (cellHost u (.inr (.deal rest)) (a, x, σ))) (fixed g (joint (.inr (.deal rest)) ((a, x'), k, a, x u, τ))) := by
  simp only [cellHost, host, joint, relay, reach, fixed_recast, serve_map, Functor.map_map]
  refine both_down (.deal _) (R := fun r r' => r = eval (pull u g) (answer a x (.deal rest) σ) ∧
    r' = eval g (Three.answer (Γ := Γ.beside u) a (x u) (.deal (if k.gone then rest else fun v => (x' v).getD 0)) τ)) (Both.pure ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  by_cases d : σ.dealt
  · simp only [answer, Three.answer, eval_pure, if_pos d, if_pos (h.dealt.trans d)]
    refine .inr ⟨rfl, rel hx h ?_⟩
    have e : (k.key <|> none) = k.key := by cases k.key <;> rfl
    exact ⟨m.gone, m.fresh, fun b => e.trans (m.key b), m.keeper, m.kits, m.log⟩
  simp only [answer, Three.answer, eval_pure, if_neg d, if_neg (show ¬ τ.dealt from h.dealt ▸ d)]
  generalize hs : (fun v => if ∀ j ∈ σ.bad, j = v then x v else some (rest v)) = s
  have hs' (v) : (if ∀ j ∈ σ.bad, j = v then x v else some (rest v)) = s v := congrFun hs v
  simp only [hs']
  by_cases all : ∀ v, (s v).isSome
  swap; · exact .inl (.inr ⟨rfl, by simp only [if_neg all]; rfl⟩)
  have su : s u = x u := (hs' u).symm.trans (if_pos h.fits)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (su ▸ all u)
  have e : update (if k.gone then rest else fun v => (x' v).getD 0) u y = fun v => (s v).getD 0 := by
    funext v
    by_cases c : v = u
    · rw [c, update_self, su, hy]; rfl
    · rw [update_of_ne c, m.gone, ← hs']
      rcases h.bad with b | b <;> simp [b, hx v c, Ne.symm c]
  have e' : update (if k.gone then rest else fun v => (x' v).getD 0) u (standIn (image a.2 y)) = held a.2 u fun v => (s v).getD 0 := by
    rw [← e, held, update_self, update_idem]
  have e'' : (x u).map (update (if k.gone then rest else fun v => (x' v).getD 0) u) = some fun v => (s v).getD 0 := by rw [hy]; exact congrArg some e
  simp only [if_pos all, Option.map_some]
  by_cases ok : Checked fun v => (s v).getD 0
  swap; · exact .inl (.inr ⟨rfl, by simp only [Option.filter_some, decide_eq_true_eq, if_neg ok]⟩)
  refine .inr ⟨?_, rel hx ⟨h.fits, rfl, ?_, h.attempts, h.making, h.keepers, h.empty⟩ ⟨m.gone, fun c => (c rfl).elim, fun b => ?_, m.keeper, m.kits, m.log⟩⟩
  · rw [hy]
    refine congrArg some (funext fun v => Eq.trans ?_ (congrArg (fun t : Γ.Party → Pair => Common.image a.2 (t v)) e'.symm))
    by_cases c : v = u
    · rw [c, held, update_self, image_standIn]
    · rw [held, update_of_ne c]
  · exact congrArg (Option.filter _) e''
  · dsimp only; rw [Option.filter_some, if_pos (decide_eq_true ok), m.key b, m.fresh d, hy]; exact congrArg some e'
theorem step_ask {mv : Move Γ} (hm : Asks mv) :
    Both (Next g) (fixed g (cellHost u (.inr (.move mv)) (a, x, σ))) (fixed g (joint (.inr (.move mv)) ((a, x'), k, a, x u, τ))) := by
  have e : cellHost u (.inr (.move mv)) (a, x, σ) = recast u (host (.inr (.move mv)) (a, x, σ)) := by cases mv <;> first | exact False.elim hm | rfl
  simp only [e, host, joint, relay, reach_asks a x' hm, fixed_recast]
  split_ifs with c
  · have b := clean m c.2
    simp only [answer_asks a x hm c.1, serve_map, serve_here ground fun _ _ => rfl, Functor.map_map, m.key b, m.keeper b]
    refine Both.evals (noDraw_map _ (noDraw_byParty _ (noDraw_alone a (hm.recast _) _ _)))
      (noDraw_map _ (noDraw_via (noDraw_alone a (hm.recast _) _ _) fun z => noDraw_map _ (noDraw_answer z))) (.inr ?_)
    rw [eval_map, eval_map, eval_party, eval_seen, show pull (Γ := Γ.beside u) u g = g from pull_self (Γ := Γ.beside u) g]
    refine ⟨rfl, rel hx ⟨h.fits, h.dealt, h.key, h.attempts, h.making, fun j hj => ?_, h.empty⟩ ⟨m.gone, m.fresh, fun _ => rfl, fun _ => ?_, m.kits, fun e he => ?_⟩⟩
    · have : j ≠ u := fun e => by rw [b] at hj; cases hj e
      simpa only [update_of_ne this] using h.keepers j fun e => (this e).elim
    · exact (update_self u _ σ.keepers).symm
    · rw [List.map_append]; exact List.mem_append_right _ (m.log e he)
  · simp only [serve_map, serve_down, Functor.map_map]
    exact (both_request h a x _ hm rfl (passes h m c)).map fun r r' e => .inr ⟨e.1, rel hx e.2.1 (m.stays e.2.2.1 _ fun b => e.2.2.2 ▸ m.kits b)⟩
theorem step_pool (S J J') :
    Both (Next g) (fixed g (cellHost u (.inr (.move (.pool S J J'))) (a, x, σ))) (fixed g (joint (.inr (.move (.pool S J J'))) ((a, x'), k, a, x u, τ))) := by
  simp only [cellHost, host, joint, relay, reach, fixed_recast, serve_map, Functor.map_map]
  refine both_down (.pool S J J') (both_pool h a x _ S J J') ?_
  rintro ⟨_ | pid, σ'⟩ ⟨_, τ'⟩ ⟨rfl, l, s, e⟩
  · exact .inr ⟨rfl, rel hx l (m.stays s _ fun b => e ▸ m.kits b)⟩
  refine .inr ⟨rfl, rel hx l (m.stays s _ fun b => ?_)⟩
  rw [show σ'.making = _ from e]; dsimp only [Option.elim]
  refine rel_update (R := fun _ (P P' : Option (Making Γ)) => P.map (part u) = P'.map (part u)) (m.kits b) pid ?_
  have := m.kits b pid
  cases e₁ : k.making pid <;> cases e₂ : σ.making pid <;> simp_all
attribute [local irreducible] Common.each in
theorem step_toss (pid named) :
    Both (Next g) (fixed g (cellHost u (.inr (.move (.toss pid named))) (a, x, σ))) (fixed g (joint (.inr (.move (.toss pid named))) ((a, x'), k, a, x u, τ))) := by
  have after (y : Named Γ) (hy : σ.bad = none → ∃ z, y = listed z) := both_down (.toss pid y)
    (k := fun r => (r.1, a, x, r.2)) (k' := fun r => (r.1, (a, x'), r.1.elim k fun toss =>
      { k with making := update k.making pid ((k.making pid).map ({ · with tossed := some (toss, y) })) }, r.2))
    (R' := Next g) (both_toss h a (x u) pid y) (by
      rintro ⟨_, σ'⟩ ⟨_, τ'⟩ ⟨rfl, l, s, ⟨rfl, e⟩ | ⟨toss, P, rfl, hP, e⟩⟩
      · exact .inr ⟨rfl, rel hx l (m.stays s _ fun b => e ▸ m.kits b)⟩
      refine .inr ⟨rfl, rel hx l (m.stays s _ fun b => ?_)⟩
      rw [show σ'.making = _ from e]
      refine rel_update (R := fun _ (P P' : Option (Making Γ)) => P.map (part u) = P'.map (part u)) (m.kits b) pid ?_
      obtain ⟨z, rfl⟩ := hy b
      have := m.kits b pid
      have sz := h.making pid
      generalize τ.making pid = Q at sz
      rw [hP] at this sz
      obtain ⟨P', e₁, e₂⟩ := Option.map_eq_some_iff.1 this
      cases sz with | some sz =>
      simp only [part, Making.mk.injEq] at e₂
      simp only [e₁, Option.map_some, part, e₂.1, e₂.2.1, e₂.2.2.1, mine_cells g pid sz.2.1.1])
  simp only [cellHost, joint, relay, reach]
  generalize (σ.making pid).filter _ = o at after ⊢
  rcases h.bad with b | b
  · rw [if_neg (show ¬ k.gone by rw [m.gone, b]; nofun)]
    cases o <;> simp only [b, Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_none, Option.elim_none, Option.elim_some, serve_seq, serve_map,
      serve_sample, _root_.map_bind, map_pure, bind_map_left, Functor.map_map] at after ⊢
    · exact Both.skip _ fun z => after _ fun _ => ⟨z, rfl⟩
    · exact Both.draw _ fun z => after _ fun _ => ⟨z, rfl⟩
  · rw [if_pos (show k.gone by rw [m.gone, b]; rfl)]
    cases o <;> simp only [b, Option.isSome_some, if_true, Option.getD_some, Option.elim_none, Option.elim_some, serve_seq, serve_map,
      serve_pure, _root_.map_bind, map_pure, LawfulMonad.pure_bind, Functor.map_map] at after ⊢ <;> exact after named nofun
theorem step_keep (i pid) :
    Both (Next g) (fixed g (cellHost u (.inr (.move (.keep i pid))) (a, x, σ))) (fixed g (joint (.inr (.move (.keep i pid))) ((a, x'), k, a, x u, τ))) := by
  simp only [cellHost, host, joint, relay, reach, fixed_recast]
  split_ifs with c
  · obtain ⟨rfl, c⟩ := c
    have b := clean m c
    simp only [answer, b, Option.not_mem_none, if_false]
    refine Both.pure (.inr ⟨rfl, rel hx ⟨b ▸ h.fits, h.dealt, h.key, h.attempts, h.making, fun j hj => ?_, fun _ => h.empty b⟩
      ⟨b ▸ m.gone, m.fresh, fun _ => m.key b, fun _ => ?_, fun _ => m.kits b, m.log⟩⟩)
    · have : j ≠ i := fun e => nomatch hj e
      simpa only [update_of_ne this] using h.keepers j fun e => (this e).elim
    · dsimp only; rw [update_self, m.keeper b, ← keep_part, m.kits b, keep_part]
  · simp only [serve_map, Functor.map_map]
    exact both_down (.keep i pid) (both_keep h a x _ pid (passes h m c)) fun r r' e => .inr ⟨rfl, rel hx e.1 (m.stays e.2.1 _ fun b => e.2.2 ▸ m.kits b)⟩
theorem step_corrupt (i) :
    Both (Next g) (fixed g (cellHost u (.inr (.corrupt i)) (a, x, σ))) (fixed g (joint (.inr (.corrupt i)) ((a, x'), k, a, x u, τ))) := by
  simp only [cellHost, host, joint, relay, reach, fixed_recast, answer]
  refine Both.pure ?_
  rcases h.bad with b | b
  · simp only [b, Option.isSome_none, Bool.false_eq_true, if_false]
    by_cases c : i = u
    swap; · exact .inl (.inl ⟨i, rfl, c⟩)
    subst c
    rw [dif_pos ⟨rfl, by rw [m.gone, b]; nofun⟩]
    refine .inr ⟨?_, rel hx ⟨fun _ e => (Option.some.inj e).symm, h.dealt, h.key, h.attempts, h.making, fun j _ => ?_, nofun⟩
      ⟨rfl, m.fresh, nofun, nofun, nofun, m.log⟩⟩
    · simp only [m.key b, m.keeper b, Option.some.injEq, Secret.mk.injEq, true_and]
      funext pid; rw [kitsOf, kitsOf, kits_part, kits_part, m.kits b]
    · by_cases e : j = i
      · subst e; simp only [update_self, h.empty b]; exact sim_empty
      · simpa only [update_of_ne e] using h.keepers j fun e' => (e e').elim
  · rw [if_pos (by rw [b]; rfl), dif_neg fun c => c.2 (by rw [m.gone, b]; rfl)]
    exact .inr ⟨rfl, rel hx h m⟩
theorem step (c) : Both (Next g) (fixed g (cellHost u c (a, x, σ))) (fixed g (joint c ((a, x'), k, a, x u, τ))) := by
  rcases c with z | rest | mv | i
  · exact step_call hx h m z
  · exact step_deal hx h m rest
  · by_cases hm : Asks mv
    · exact step_ask hx h m hm
    cases mv with
    | deal => exact Both.pure (.inr ⟨rfl, rel hx h m⟩)
    | pool S J J' => exact step_pool hx h m S J J'
    | toss pid named => exact step_toss hx h m pid named
    | keep i pid => exact step_keep hx h m i pid
    | _ => exact (hm trivial).elim
  · exact step_corrupt hx h m i
end Ogive.Three.Adaptive
