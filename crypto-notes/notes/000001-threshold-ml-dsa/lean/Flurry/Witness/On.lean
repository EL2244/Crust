import Flurry.Witness.Ctl
/-! # What holds on every path whose draws can occur, and the parties' steps with their values -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function
variable {G : Setting} {Z σ α β : Type} {V : Z → Type}

/-- Each result meets P, when g answers the calls and each draw takes a value that can occur. -/
def On (g : (z : Z) → V z) (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw q k => ∀ b ∈ q.support, On g P (k b)
  | .ask z k => On g P (k (g z))
section
variable {g : (z : Z) → V z}
theorem on_bind' {P : β → Prop} (p : Prog Z V α) (f : α → Prog Z V β) :
    On g P (p.bind f) ↔ On g (fun a => On g P (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact ih _
theorem on_bind {P : β → Prop} (p : Prog Z V α) (f : α → Prog Z V β) :
    On g P (p >>= f) ↔ On g (fun a => On g P (f a)) p := on_bind' p f
theorem on_map {P : β → Prop} (p : Prog Z V α) (f : α → β) : On g P (f <$> p) ↔ On g (fun a => P (f a)) p := on_bind' p _
theorem On.mono {P P' : α → Prop} {p : Prog Z V α} (h : On g P p) (i : ∀ a, P a → P' a) : On g P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact ih _ h
theorem At.on {P : α → Prop} {p : Prog Z V α} (h : At g P p) : On g P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ih _ h
variable {ν : (z : Z) → PMF (V z)}
theorem on_all {P : α → Prop} {p : Prog Z V α} : ∀ {T : Tab V}, (∀ g, Agrees T g → On g P p) →
    ∀ a ∈ (lazy ν p T).support, P a := by
  induction p with
  | ret a =>
    intro T h b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
    obtain ⟨g, hg⟩ := exists_agrees ν T; exact h g hg
  | draw q k ih =>
    intro T h a ha; obtain ⟨b, hq, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact ih b (fun g hg => h g hg b hq) a hb
  | ask z k ih =>
    intro T h a ha
    rcases e : T z with _ | v
    · rw [lazy_ask_none k e] at ha
      obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      refine ih v (fun g hg => ?_) a hv
      have := h g ((ext_update e v).agrees hg)
      rwa [On, hg z v (update_self ..)] at this
    · rw [lazy_ask_some k e] at ha
      exact ih v (fun g hg => by have := h g hg; rwa [On, hg z v e] at this) a ha
theorem on_some {P : α → Prop} {p : Prog Z V α} (hg : ∀ z, g z ∈ (ν z).support) : ∀ {T : Tab V}, Agrees T g → On g P p →
    ∃ a ∈ (lazy ν p T).support, P a := by
  induction p with
  | ret a => exact fun _ h => ⟨a, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
  | draw q k ih =>
    intro T hT h
    obtain ⟨b, hb⟩ := q.support_nonempty
    obtain ⟨a, ha, hp⟩ := ih b hT (h b hb)
    exact ⟨a, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩, hp⟩
  | ask z k ih =>
    intro T hT h
    rcases e : T z with _ | v
    · obtain ⟨a, ha, hp⟩ := ih (g z) (T := update T z (some (g z))) (fun y v hy => by
        by_cases c : y = z
        · subst c; rw [update_self] at hy; exact Option.some.inj hy
        · rw [update_of_ne c] at hy; exact hT y v hy) h
      exact ⟨a, by rw [lazy_ask_none k e]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hg z, ha⟩, hp⟩
    · obtain rfl := hT z v e
      obtain ⟨a, ha, hp⟩ := ih _ hT h
      exact ⟨a, by rwa [lazy_ask_some k e], hp⟩
/-- The act gives a value on each such path, and Post holds of it and the state. -/
def Did (g : (z : Z) → V z) (p : Act σ V α) (s : σ) (Post : α → σ → Prop) : Prop :=
  On g (fun r => ∃ a, r.1 = some a ∧ Post a r.2) (p.run s)
variable {s : σ}
theorem Does.did {P : α → σ → Prop} {p : Act σ V α} (h : Does g p s P) : Did g p s P := At.on h
theorem did_bind {P : β → σ → Prop} {p : Act σ V α} {f : α → Act σ V β} (h : Did g p s fun a t => Did g (f a) t P) :
    Did g (p >>= f) s P := by
  rw [Did, act_run_bind, on_bind]
  exact On.mono h (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact h)
theorem did_sample {P : α → σ → Prop} {q : PMF α} (h : ∀ a ∈ q.support, P a s) : Did g (up (sample q)) s P :=
  fun a ha => ⟨a, rfl, h a ha⟩
end
theorem sure_on {p : Prog (Bytes ⊕ GIn G) (Low G) Prop} (h : ∀ g, On g (fun a => a) p) : Pr (aside GIn.law p) = 1 := by
  rw [Pr, law_low, ENNReal.toReal_eq_one_iff, PMF.apply_eq_one_iff]
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun a ha => ?_⟩
  exact eq_true (on_all (fun g _ => h g) a ha)
theorem pos_on {p : Prog (Bytes ⊕ GIn G) (Low G) Prop} {g} (h : On g (fun a => a) p) : 0 < Pr (aside GIn.law p) := by
  obtain ⟨a, ha, hp⟩ := on_some (ν := lowLaw) (fun z => law_full z _) (T := fun _ => none) (fun _ _ => nofun) h
  rw [Pr, law_low]
  exact ENNReal.toReal_pos (eq_true hp ▸ ha) (PMF.apply_ne_top _ _)

/-! ## Steps with their values -/
variable {g : (z : Bytes ⊕ GIn G) → Low G z} {m : Mem G} {s : Secrets G} {rho : Rho} {A : Mat}
/-- The parties' own code. -/
abbrev own' (A : Mat) : Code G (Secrets G) (Low G) := code A (real A).enter (real A).take
theorem did_step {c : Code G (Secrets G) (Low G)} {x : Call G} {P : x.Value → Mem G × Secrets G → Prop}
    (h : Did g (inner c rho A m x) s fun a t => P a.1 (a.2, t)) : Did g (step c rho A x) (m, s) P := by
  rw [Did, step_run, on_map]
  exact On.mono h (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact ⟨a.1, rfl, h⟩)
theorem closes {st v} {P : Dig × Cover → Secrets G → Prop} (h : ∀ sd, P ((hv g (.commit st sd)).1, v + (hv g (.commit st sd)).2)
    { s with seed := update s.seed m.next sd }) : Does g (close m st v) s P := by
  simp only [close, does_bind, does_up, at_sample, at_call, does_modify, does_pure]
  exact h
theorem did_offer {grp i P K} (hi : i ∉ G.C) (hK : s.pair m = K) (h : ∀ x ∈ G.piece.support, ∀ sd, let o := hv g (.commit (.piece grp i) sd)
    P ((o.1, ofPlain (image A x) + o.2), padded G.T i (modq x.1) fun j => hv g (.pair (K i j) (.deal grp i j o.1)))
      (m.afterOffer grp i (o.1, ofPlain (image A x) + o.2), { s with seed := update s.seed m.next sd })) :
    Did g (step (own' A) rho A (.offer grp i)) (m, s) P := by
  subst hK
  refine did_step (did_bind (Does.did ((does_test _).2 ⟨hi, did_bind (did_bind (did_sample fun x hx => Does.did ?_))⟩)))
  simp only [does_bind, does_pure]
  exact closes fun sd => does_each (fun j => hv g (.pair (s.pair m i j) (.deal grp i j _))) (fun j => does_paired ⟨rfl, rfl⟩)
    ⟨_, rfl, h x hx sd⟩
theorem did_commit {κ k P} (hk : m.keys κ = some k) (h : ∀ x ∈ k.row.nonce.support, ∀ sd, let o := hv g (.commit (k.token k.i) sd)
    P (o.1, full (enc k.row.b (image A x)) + o.2) (m.afterCommit κ (o.1, full (enc k.row.b (image A x)) + o.2),
      { s with y := update s.y m.next (modq x.1), seed := update s.seed m.next sd })) :
    Did g (step (own' A) rho A (.commit κ)) (m, s) P := by
  refine did_step (did_bind (Does.did ((does_need _).2 ⟨k, hk, did_bind (did_bind (did_sample fun x hx => Does.did ?_))⟩)))
  simp only [does_bind, does_modify]
  exact closes fun sd => ⟨_, rfl, h x hx sd⟩
/-- The share that Finish or Enter forms, from the keys that party i holds. -/
def shareAt (g : (z : Bytes ⊕ GIn G) → Low G z) (key : Party G → PairKey) (i : Party G) (grp : Bytes) (D : Finset (Party G))
    (ds : Party G → Dig) (w : Party G → ZMod 512) (sum : Share) : Share :=
  sum + ∑ j ∈ D, rot (w j) (if j ∈ D then hv g (.pair (key j) (.deal grp j i (ds j))) else 0)
theorem shares {κ k r w sum} {P : Tag → Secrets G → Prop} (h : P (tagAt g (s.pair m k.i) k.i k.grp k.D k.ds r w sum)
    { s with F := update s.F κ (shareAt g (s.pair m k.i) k.i k.grp k.D k.ds w sum) }) : Does g (share m κ k r w sum) s P := by
  rw [share, does_bind]
  refine does_each (fun j => if j ∈ k.D then hv g (.pair (s.pair m k.i j) (.deal k.grp j k.i (k.ds j))) else 0) (fun j => ?_) ?_
  · by_cases hj : j ∈ k.D <;> simp only [hj, if_true, if_false, does_pure, and_self]
    exact does_paired ⟨rfl, rfl⟩
  · simp only [does_bind, does_modify]; exact does_paired h
theorem finishes {κ sp sum k P K} (hk : m.keys κ = some k) (hd : k.done = none) (hK : s.pair m = K)
    (ok : ∀ j ∈ k.D, (hv g (.commit (.piece k.grp j) (sp j))).1 = k.ds j)
    (h : ∀ pk v F, pk = pkAt g rho A k.toOpening k.kid k.sum sp →
      v = tagAt g (K k.i) k.i k.grp k.D k.ds (k.vouch pk) (byPlace k.D (hv g (.turn k.kid))) sum →
      F = shareAt g (K k.i) k.i k.grp k.D k.ds (byPlace k.D (hv g (.turn k.kid))) sum →
      P v (m.afterFinish κ k pk v, { s with F := update s.F κ F })) : Does g (step (own' A) rho A (.finish κ sp sum)) (m, s) P := by
  subst hK
  refine does_step ?_
  simp only [inner, does_bind, does_need]
  refine ⟨k, hk, ?_⟩
  rw [hd, Option.elim_none, does_bind]
  refine does_pads ok ?_
  simp only [does_bind, Code.turns, does_map, does_pure]
  exact does_H (shares (h _ _ _ rfl rfl rfl))
theorem enters {κ k r w sum v K} {P : Dig → Secrets G → Prop} (hK : s.pair m = K) (ok : v = tagAt g (K k.i) k.i k.grp k.D k.ds r w sum)
    (h : ∀ nu, P nu { s with F := update s.F κ (shareAt g (K k.i) k.i k.grp k.D k.ds w sum) }) :
    Does g ((real A).enter m κ k r w sum v) s P := by
  subst hK
  simp only [real, does_bind, does_test, does_up, at_sample]
  exact shares ⟨ok.symm, h⟩
theorem answers {τ sd a ct k P K} (ha : m.tokens τ = some a) (hb : a.bound = some ct) (hk : m.keys a.key = some k) (hK : s.pair m = K)
    (ok : ∀ j ∈ ct.S, (hv g (.commit (k.token j) (sd j))).1 = ct.L j)
    (h : ∀ w c' β, w = byPlace ct.S (hv g (.spin ct.kid ct.mu ct.salt ct.S ct.L)) →
      c' = take 48 (fv g (point A k.row ct w (padsAt g ct.S k.token sd))) → β = hv g (.bind k.row.b ct c') →
      P (shown (G := G) (sampleInBall (fv g c')) (rot (w k.i) (s.y τ) + scale (G.clip (sampleInBall (fv g c')))
        (weight ct.S k.i • s.F a.key) + signed ct.S k.i fun j => if j ∈ ct.S.erase k.i then
          hv g (.pair (K k.i j) (.mask k.kid β (min k.i j) (max k.i j))) else 0), β)
        (m.afterAnswer τ a.key k ct (sampleInBall (fv g c')), s)) :
    Does g (step (own' A) rho A (.answer τ sd)) (m, s) P := by
  subst hK
  refine does_step ?_
  simp only [inner, does_bind, does_need]
  refine ⟨a, ha, ct, hb, k, hk, does_pads ok ?_⟩
  simp only [Code.spins, does_map]
  refine does_H (does_fips (does_fips (does_H ?_)))
  have h := h _ _ _ rfl rfl rfl
  revert h
  generalize hv g (.bind ..) = β
  intro h
  simp only [code, real, does_bind, does_get, does_pure]
  refine does_each (fun j => if j ∈ ct.S.erase k.i then
    hv g (.pair (s.pair m k.i j) (.mask k.kid β (min k.i j) (max k.i j))) else 0) (fun j => ?_) h
  by_cases hj : j ∈ ct.S.erase k.i <;> simp only [hj, if_true, if_false, does_pure, and_self]
  exact does_paired ⟨rfl, rfl⟩
theorem do_fips {y P} (h : P (fv g y) (m, s)) : Does g (step (own' A) rho A (.h y)) (m, s) P := ⟨_, rfl, h⟩

/-- A way to run a coordinator's calls against the parties' steps, for the calls that `ok` admits. -/
structure Judge {M : Type → Type 1} [Monad M] (ask : (x : Call G) → M x.Value) (g : (z : Bytes ⊕ GIn G) → Low G z) (rho : Rho)
    (A : Mat) (ok : Call G → Prop) where
  W : {α : Type} → M α → Mem G × Secrets G → (α → Mem G × Secrets G → Prop) → Prop
  bind : ∀ {α β : Type} {p : M α} {f : α → M β} {s P}, W p s (fun a t => W (f a) t P) → W (p >>= f) s P
  pure : ∀ {α : Type} {a : α} {s P}, P a s → W (pure a) s P
  ask : ∀ {x s P}, ok x → Did g (step (own' A) rho A x) s P → W (ask x) s P
theorem Judge.did {M : Type → Type 1} [Monad M] {ask : (x : Call G) → M x.Value} {ok} (J : Judge ask g rho A ok) {x s}
    {f : x.Value → M β} {P} (hx : ok x) (h : Did g (step (own' A) rho A x) s fun a t => J.W (f a) t P) : J.W (ask x >>= f) s P :=
  J.bind (J.ask hx h)
theorem Judge.does {M : Type → Type 1} [Monad M] {ask : (x : Call G) → M x.Value} {ok} (J : Judge ask g rho A ok) {x s}
    {f : x.Value → M β} {P} (hx : ok x) (h : Does g (step (own' A) rho A x) s fun a t => J.W (f a) t P) : J.W (ask x >>= f) s P :=
  J.did hx h.did
end Flurry.Wit
