import MoulinMajority.Strong.Proof.Split
import MoulinMajority.Strong.Ideal.Statement
import MoulinMajority.Witness.IdealSigner.All
/-! # What the strong game at the ideal signer counts -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Moulin.Proof.OneKey (fixed_play lazy_le_cover avg_le_maps)
open Moulin.Proof.Chain (few table table_mem table_h full pk0 serve_map')
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite)
open Shared.Gauss.Live (mem_bind mem_lazy)
open Common.Hop (leaves_map leaves_bind)
open MoulinMajority.Strong.Ideal
attribute [local irreducible] pickOffset least Moulin.Proof.moved first weigh
variable (C : Caps)

/-! ## A forgery wins -/
def Spent (t : Attempts) : Prop := ∀ (a : ℕ × Fin 4) τ mu w p, t.get a.1 a.2 = some τ →
  (τ.stage = .opened mu w p ∨ ∃ c v, τ.stage = .gated mu w p c v) → mu ∈ t.mus
theorem Spent.put {t : Attempts} {no i τ τ' mus} (h : Spent t) (g : t.get no i = some τ) (sub : t.mus ⊆ mus)
    (new : ∀ mu w p, (τ'.stage = .opened mu w p ∨ ∃ c v, τ'.stage = .gated mu w p c v) → mu ∈ mus) :
    Spent { t.put no i τ' with mus := mus } := fun a x mu w p e s => by
  rw [get_put g] at e
  split_ifs at e
  · cases e; exact new mu w p s
  · exact sub (h a x mu w p e s)
theorem use_spent (r s pk u t) (h : Spent t) : Leaves (fun v => ∀ y ∈ v, Spent y.2) (IdealSigner.use C Chain.H r s pk u t) := by
  cases u with
  | block no a =>
    simp only [IdealSigner.use]
    refine leaves_ite (fun _ _ _ => ?_) fun _ => nofun
    rintro _ ⟨⟩ b x mu w p e st
    simp only [Attempts.get, List.lookup_append] at e
    rcases hl : t.blocks.lookup b.1 with _ | y <;> rw [hl] at e
    · rw [Option.none_or, List.lookup_cons] at e
      split at e
      · cases e; rcases st with ⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩
      · cases e
    · exact h b x mu w p (by rw [Attempts.get, hl]; exact e) st
  | commit no i m W =>
    simp only [IdealSigner.use]; split
    · refine leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => ?_) fun _ => nofun
      rintro _ ⟨⟩
      exact h.put ‹_› (List.subset_cons_self ..) (by rintro _ _ _ (⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩); exact List.mem_cons_self)
    · exact nofun
  | test no i c =>
    simp only [IdealSigner.use]; split
    · rintro _ ⟨⟩
      exact h.put (mus := t.mus) ‹_› (List.Subset.refl _) (by rintro _ _ _ (⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩); exact h (no, i) _ _ _ _ ‹_› (.inl rfl))
    · exact nofun
  | release no i =>
    simp only [IdealSigner.use]; split
    · split_ifs <;> rintro _ ⟨⟩ <;> exact h.put (mus := t.mus) ‹_› (List.Subset.refl _) (by rintro _ _ _ (⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩))
    · exact nofun
theorem leaves_both {Q α : Type} {R : Q → Type} {E E' : α → Prop} {p : Prog Q R α} (h : Leaves E p) (h' : Leaves E' p) :
    Leaves (fun a => E a ∧ E' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem step_spent (x k) (h : Spent k.tries) :
    Leaves (fun v => ∀ y ∈ v, Spent y.2.tries ∧ k.tries.mus ⊆ y.2.tries.mus) (IdealSigner.step C x k) := by
  by_cases h0 : x ≠ .publish ∧ ∀ u, x ≠ .use u
  · exact Shared.Gauss.Core.leaves_mono (step_seen C h0.1 h0.2 k) fun v e y hy => by rw [(e y hy).1]; exact ⟨h, List.Subset.refl _⟩
  by_cases h1 : x = .publish
  · subst h1; simp only [IdealSigner.step]; split
    exacts [fun _ _ => by rintro _ ⟨⟩; exact ⟨h, List.Subset.refl _⟩, nofun]
  obtain ⟨u, rfl⟩ : ∃ u, x = .use u := by simpa [h1] using h0
  simp only [IdealSigner.step]; split
  · exact leaves_bind (leaves_both (use_spent C _ _ _ u _ h) (use_keeps C ..)) fun
      | none, _ => nofun | some y, e => by rintro _ ⟨⟩; exact ⟨e.1 y rfl, e.2 y rfl⟩
  · exact nofun
def Backed (σ : Listed) : Prop := (∀ k ∈ σ.1, Spent k.tries) ∧ ∀ e ∈ σ.2, ∃ k ∈ σ.1[e.1]?, e.2 ∈ k.tries.mus
theorem answer_backed (x) (σ : Listed) (h : Backed σ) :
    Leaves (fun r => Backed (r.2, shown σ.1 x r.1 ++ σ.2)) (IdealSigner.answer C (IdealSigner.step C) x σ.1) := by
  cases x with
  | ora z => exact leaves_map _ fun _ => h
  | key cls =>
    simp only [IdealSigner.answer]
    refine leaves_ite (fun _ s => ⟨fun k hk => ?_, fun e he => ?_⟩) fun _ => h
    · exact (List.mem_append.1 hk).elim (h.1 k) fun e => List.mem_singleton.1 e ▸ nofun
    · obtain ⟨k, hk, m⟩ := h.2 e he
      exact ⟨k, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1).trans hk, m⟩
  | under κ x =>
    simp only [IdealSigner.answer]; split
    swap; · show Backed (_, _); rw [shown_none]; exact h
    rename_i k hk
    refine leaves_bind (step_spent C x k (h.1 k (List.mem_of_getElem? hk))) fun
      | none, _ => by show Backed (_, _); rw [shown_none]; exact h
      | some y, e => ⟨fun k' hk' => (List.mem_or_eq_of_mem_set hk').elim (h.1 k') fun c => c ▸ (e y rfl).1, fun a ha => ?_⟩
    have old (a : ℕ × Bytes) (ha : ∃ k ∈ σ.1[a.1]?, a.2 ∈ k.tries.mus) : ∃ k ∈ (σ.1.set κ y.2)[a.1]?, a.2 ∈ k.tries.mus := by
      obtain ⟨k', hk', m⟩ := ha
      by_cases c : κ = a.1
      · subst c; cases hk.symm.trans hk'
        exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, (e y rfl).2 m⟩
      · exact ⟨k', (List.getElem?_set_ne c).trans hk', m⟩
    refine old a ((List.mem_append.1 ha).elim (fun ha => ?_) (h.2 a))
    obtain ⟨v, k'⟩ := y
    rcases x with _ | _ | _ | _ | (_ | _ | _ | ⟨no, i⟩) <;> try cases ha
    rcases v with _ | z <;> try cases ha
    simp only [shown, hk, Option.bind_some] at ha
    split at ha
    · rename_i mu w p c v s
      cases List.mem_singleton.1 ha
      obtain ⟨τ, g, s⟩ := Option.map_eq_some_iff.1 s
      exact ⟨k, hk, h.1 k (List.mem_of_getElem? hk) (no, i) τ mu w p g (.inr ⟨c, v, s⟩)⟩
    · cases ha
theorem decide_le {E : Prop} {i : Decidable E} {x : ℝ≥0∞} (h : E → 1 ≤ x) : PMF.pure (@decide E i) true ≤ x :=
  pure_le fun e => h (of_decide_eq_true e)
theorem ideal_stronger : Ideal.Stronger := fun C B hB => by
  have e : B = fun i => (fun o : Box.Output => if o.guesses = [] ∧ ∀ f ∈ o.forgery, KeyOnly.weight f.2.2.h ≤ 55 then o else ⟨none, []⟩) <$> B i :=
    funext fun i => by
      have := hB i
      generalize B i = p at this
      induction p with
      | ret a => exact congrArg _ (if_pos this).symm
      | draw q k ih => exact congrArg _ (funext fun b => ih b (this b))
      | ask x k ih => exact congrArg _ (funext fun r => ih r (this r))
  nth_rw 1 [e]
  rw [IdealSigner.idealGame, idealGame, Shared.Gauss.Tidy.on_map', Shared.Gauss.Tidy.on_map', chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover _ fun g => ?_)
  generalize cover (fun _ => none) g = g
  simp only [fixed_play, fixed_pure, avg_pure]
  refine val_le_rel (fun l (σ : Listed) => l = σ.1 ∧ Backed σ) ?_ ?_ _ _ _ ⟨rfl, nofun, nofun⟩
  · rintro ⟨f, gs⟩ l ⟨l', rel⟩ ⟨(rfl : l = l'), h⟩
    split_ifs with c
    swap; · exact pure_le nofun
    obtain ⟨⟨⟩, c⟩ := c
    rw [OneKey.fixed_verdict, if_neg (by simp [OneKey.Guessed])]
    rcases f with _ | ⟨κ, m, σ⟩
    · exact pure_le nofun
    simp only [OneKey.forged, Ideal.single, Option.elim_some]
    rcases hk : l[κ]? with _ | ⟨cls, s, runs, sh, _ | ⟨pk, T⟩, t⟩
    · exact pure_le nofun
    · exact pure_le nofun
    have r : ∀ y, fixed g (call (Box.Ora.h y) : Box.X Out) = .pure (g (.h y)) := fun _ => rfl
    simp only [Option.bind_some, Option.elim_some, fixed_outnumber r, Box.forges, verify, fixed_bind, fixed_recompute r, fixed_mu r, r, PMF.pure_bind, fixed_pure]
    refine decide_le fun e => ?_
    obtain ⟨ok, fresh⟩ := e
    suffices s : (∀ x ∈ [σ], okAt (fun y => g (.h y)) pk m x) ∧ [σ].Nodup ∧
        ((rel.count (κ, muOf (fun y => g (.h y)) pk m) : ℕ) : ℕ∞) < ([σ].length : ℕ) by
      rw [decide_eq_true s, PMF.pure_apply_self]
    refine ⟨List.forall_mem_singleton.2 ⟨ok, c (κ, m, σ) rfl⟩, List.nodup_singleton _, ?_⟩
    rw [List.count_eq_zero.2 fun m => fresh ?_]
    · simp
    · obtain ⟨k, e, m⟩ := h.2 _ m
      cases hk.symm.trans e; exact m
  · rintro x _ σ F F' ⟨rfl, h⟩ le
    rw [fixed_map, ← PMF.map_id (fixed g _), PMF.map_comp]
    exact avg_le_maps id _ le fun r hr => ⟨rfl, rfl, support_fixed g (answer_backed C x σ h) r hr⟩

/-! ## One release excuses one signature, and no more -/
variable {α β : Type} {g : (z : Ora) → z.Ans} {m : Bytes}
def Brings (g : (z : Ora) → z.Ans) (P : Listed → Prop) (p : O α) (σ : Listed) : Prop :=
  ∀ r ∈ (fixed g (p.run.serve (listing few few) σ)).support, r.1.isSome → P r.2
theorem Brings.bind {P Q} {p : O α} {f : α → O β} {σ} (h : Brings g Q p σ) (h' : ∀ a σ', Q σ' → Brings g P (f a) σ') :
    Brings g P (p >>= f) σ := fun r hr e => by
  have hr : r ∈ (fixed g ((p.run.bind fun | some a => (f a).run | none => pure none).serve (listing few few) σ)).support := hr
  rw [Law.serve_bind] at hr
  obtain ⟨⟨_ | a, l'⟩, u, v⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind g ..).symm.trans rfl ▸ hr)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 v; cases e
  · exact h' a l' (h _ u rfl) r v e
theorem serve_listing (p : Prog Call Call.Reply α) (σ : Listed) :
    (fixed g (p.serve (listing few few) σ)).map (fun r => (r.1, r.2.1)) = fixed g (p.serve (IdealSigner.answer few (IdealSigner.step few)) σ.1) := by
  induction p generalizing σ with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b σ))
  | ask x k ih =>
    refine Eq.trans ?_ (fixed_bind ..).symm
    refine (congrArg _ (fixed_bind ..)).trans ((PMF.map_bind ..).trans ?_)
    rw [listing, fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 _)
theorem Brings.of {P} {p : O α} {σ : Listed} (h : Reduction.Gives few g P p σ.1) : Brings g (P ·.1) p σ := fun r hr =>
  h (r.1, r.2.1) (serve_listing p.run σ ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
theorem Brings.still {P} (p : Box.X (Option α)) {σ : Listed} (h : P σ) : Brings g P (.mk (p.via Reduction.up)) σ := fun r hr _ => by
  have e : (p.via Reduction.up).serve (listing few few) σ = (·, σ) <$> p := by
    clear hr
    induction p with
    | ret a => rfl
    | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z f ih => exact congrArg (Prog.ask z) (funext ih)
  rw [show (OptionT.mk (p.via Reduction.up) : O α).run = p.via Reduction.up from rfl, e, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨_, -, rfl⟩ := hr; exact h
theorem Brings.lifted {P} (p : Box.X α) {σ : Listed} (h : P σ) : Brings g P (.lift (p.via Reduction.up)) σ := by
  have := Brings.still (g := g) (some <$> p) h
  rwa [Hop.via_map] at this
/-- The attempt holds the μ of the message under the live key. -/
def Holds (g : (z : Ora) → z.Ans) (m : Bytes) (l : List KeyState) : Prop := ∃ k, l[0]? = some k ∧ ∃ x ∈ k.live, ∃ τ ∈ k.tries.get 0 0, ∃ w p,
  τ.stage = .opened (muOf (fun y => g (.h y)) x.1 m) w p ∨ ∃ c v, τ.stage = .gated (muOf (fun y => g (.h y)) x.1 m) w p c v
theorem gives_holds {l W} : Reduction.Gives few g (Holds g m) (.mk (call (Call.under 0 (.use (.commit 0 0 m W))))) l :=
  gives_step fun k e y u => by
    refine ⟨y.2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, ?_⟩
    simp only [IdealSigner.step] at u
    split at u
    swap; · cases (PMF.mem_support_pure_iff ..).1 u
    rename_i pk T hl
    rw [fixed_map, PMF.mem_support_map_iff] at u
    obtain ⟨_ | v, u, ⟨⟩⟩ := u
    simp only [IdealSigner.use] at u
    split at u
    swap; · cases (PMF.mem_support_pure_iff ..).1 u
    split_ifs at u
    swap; · cases (PMF.mem_support_pure_iff ..).1 u
    rw [fixed_bind, fixed_mu (H := fun y => g (.h y)) fun _ => rfl, PMF.pure_bind, fixed_bind] at u
    obtain ⟨p, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u
    cases (PMF.mem_support_pure_iff ..).1 u
    exact ⟨_, hl, _, (get_put ‹_› (0, 0) _).trans (if_pos rfl), _, _, .inl rfl⟩
theorem gives_tested {l c} (h : Holds g m l) : Reduction.Gives few g (Holds g m) (.mk (call (Call.under 0 (.use (.test 0 0 c))))) l :=
  gives_step fun k e y u => by
    obtain ⟨k', e', x, hl, τ, hτ, w, p, s⟩ := h
    cases e.symm.trans e'
    refine ⟨y.2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, ?_⟩
    obtain ⟨_, _, _, _, _, _, st⟩ := τ
    simp only [IdealSigner.step, Option.mem_def.1 hl, IdealSigner.use, Option.mem_def.1 hτ] at u
    rcases s with ⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ <;> cases (PMF.mem_support_pure_iff ..).1 u
    exact ⟨x, rfl, _, (get_put (mus := k.tries.mus) hτ (0, 0)).trans (if_pos rfl), _, _, .inr ⟨_, _, rfl⟩⟩
def Counted (g : (z : Ora) → z.Ans) (m : Bytes) (σ : Listed) : Prop :=
  ∃ k, σ.1[0]? = some k ∧ ∃ x ∈ k.live, (0, muOf (fun y => g (.h y)) x.1 m) ∈ σ.2
theorem brings_counted {σ : Listed} (h : Holds g m σ.1) :
    Brings g (Counted g m) (.mk (Option.join <$> (OptionT.mk (call (Call.under 0 (.use (.release 0 0)))) : O _).run)) σ := fun r hr e => by
  obtain ⟨k, hk, x, hl, τ, hτ, w, p, s⟩ := h
  obtain ⟨_, _, _, _, _, _, st⟩ := τ
  have hr : r ∈ (fixed g ((fun y => (y.1.join, y.2)) <$> listing few few (.under 0 (.use (.release 0 0))) σ)).support := hr
  simp only [listing, IdealSigner.answer, hk, IdealSigner.step, Option.mem_def.1 hl, IdealSigner.use, Option.mem_def.1 hτ, map_pure] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  rcases s with ⟨⟨⟩⟩ | ⟨c, v, ⟨⟩⟩
  · cases e
  rcases p with _ | p
  · cases e
  dsimp only at e ⊢
  split_ifs at e ⊢
  · exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, x, rfl, by simp [shown, hk, Option.mem_def.1 hτ]⟩
  all_goals cases e
theorem honest_counted (cls a σ) : Brings g (Counted g m) (honest cls a m) σ := by
  unfold honest
  iterate 9 refine Brings.bind (Q := fun _ => True) (fun _ _ _ => trivial) fun _ _ _ => ?_
  refine Brings.bind (.of gives_holds) fun _ _ h => Brings.bind (.lifted (P := (Holds g m ·.1)) (call (Ora.a _)) h) fun _ _ h => ?_
  rw [digest_up]
  refine Brings.bind (.lifted (P := (Holds g m ·.1)) _ h) fun _ _ h => ?_
  rw [steer_up]
  refine Brings.bind (.still (P := (Holds g m ·.1)) _ h) fun _ _ h =>
    Brings.bind (Q := (Holds g m ·.1)) (Brings.bind (.of (gives_tested h)) fun _ _ h r hr _ => ?_) fun _ _ h => Brings.bind (brings_counted h) fun _ _ h r hr _ => ?_
  all_goals cases (PMF.mem_support_pure_iff ..).1 hr; exact h
theorem replay (cls a) : (idealGame few).chance (holding cls a m fun σ => [σ]) = 0 := by
  rw [idealGame, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_le_cover (p' := pure false) (T' := fun _ => none) _ fun g => ?_).trans (pure_le nofun)) zero_le)
  generalize cover (fun _ => none) g = g
  refine le_trans (le_of_eq ?_) zero_le
  change fixed g ((holding cls a m (fun σ => [σ]) ()).serve (listing few few) ([], []) >>= fun r => won r.1 r.2) true = 0
  rw [holding, serve_map', bind_map_left, fixed_bind, Hop.bind_true]
  refine le_antisymm (le_trans (avg_le_avg (F' := fun _ => 0) fun x hr => ?_) (Shared.Gauss.Core.avg_const _ 0).le) zero_le
  obtain ⟨o, l, rel⟩ := x
  have r : ∀ y, fixed g (call (Box.Ora.h y) : Box.X Out) = .pure (g (.h y)) := fun _ => rfl
  rcases o with _ | ⟨m', σ⟩
  · show fixed g (won (0, [], []) (l, rel)) true ≤ 0
    unfold won
    cases h : (l, rel).1[((0, [], []) : ℕ × Many).1]?.bind (·.live)
    · exact pure_le (a := false) nofun
    · rw [Option.elim_some, fixed_outnumber r]; exact pure_le fun e => by simp at e
  obtain rfl : m' = m := support_fixed g (Reduction.leaves_serve (honest_message cls a) _ _) _ hr _ rfl
  obtain ⟨k, e, x, hx, t⟩ := honest_counted cls a _ _ hr rfl
  simp only [won, Option.elim, show l[0]? = _ from e, Option.bind_some, Option.mem_def.1 hx, fixed_outnumber r]
  refine pure_le fun e => ?_
  have := (of_decide_eq_true e).2.2
  have := List.count_pos_iff.2 t
  simp only [List.length_singleton, Nat.cast_one, Order.lt_one_iff, Nat.cast_eq_zero] at *
  omega
theorem serve_follows (p : Prog Call Call.Reply α) : ∀ σ s, Follows few σ s →
    ∀ r ∈ (fixed g (p.serve (listing few few) σ)).support, ∃ s, Follows few r.2 s := by
  induction p with
  | ret a => intro σ s h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨s, h⟩
  | draw q k ih => intro σ s h r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b σ s h r hb
  | ask x k ih =>
    intro σ s h r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind g ..).symm.trans rfl ▸ hr)
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map g ..) ▸ hy)
    exact ih _ _ _ (follows few g rfl x h z hz) r hr
theorem one_more (cls) : 0 < (idealGame few).chance (holding cls Chain.offset m fun σ => [{ σ with z := 0 }, { σ with z := 1 }]) := by
  obtain ⟨_, _, h, rfl, k, rfl, e⟩ := honest_can cls m
  rw [Can, ← serve_listing _ ([], []), PMF.mem_support_map_iff] at h
  obtain ⟨⟨_, _, rel⟩, h, ⟨⟩⟩ := h
  obtain ⟨s, -, ⟨⟨⟩, -⟩ | ⟨_, ⟨⟩, -, -, -, a⟩⟩ := serve_follows _ _ (start, []) ⟨rfl, .inl ⟨rfl, rfl⟩⟩ _ h
  obtain ⟨S, D, sub, cs, cd, -⟩ := a.count
  have len : rel.length ≤ 1 := cd.trans ((Finset.card_le_card sub).trans (cs.trans a.cap))
  rw [idealGame, chance_on]
  refine ENNReal.toReal_pos (mem_lazy _ table table_mem _ _ ?_) (PMF.apply_ne_top _ _)
  refine mem_bind (Shared.Gauss.Live.mem_pure _ _) (mem_bind (a := ((0, m, [⟨take 48 full, 0, fun _ => false⟩, ⟨take 48 full, 1, fun _ => false⟩]), [k], rel)) (by rw [holding, serve_map']; exact Shared.Gauss.Live.mem_map _ h) ?_)
  simp only [Option.elim, List.getElem?_cons_zero, Option.bind_some, e]
  have r (y) : fixed table (call (Box.Ora.h y) : Box.X Out) = .pure full := congrArg PMF.pure (table_h y)
  rw [fixed_outnumber (H := fun _ => full) r, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  have small (z : Vec 5 Fq) (hz : z = 0 ∨ z = 1) : size (centred z) < 524288 - 196 := by
    refine lt_of_le_of_lt (b := 1) (Finset.sup_le fun p _ => ?_) (by norm_num)
    rcases hz with rfl | rfl
    · show ((0 : Fq).valMinAbs).natAbs ≤ 1; decide +kernel
    · show ((1 : Fq).valMinAbs).natAbs ≤ 1; decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    have ok (z) (hz : z = 0 ∨ z = 1) : okAt (fun _ => full) pk0 m ⟨take 48 full, z, fun _ => false⟩ := by
      unfold okAt; generalize take 48 full = c
      exact ⟨⟨small z hz, rfl⟩, by simp [KeyOnly.weight]⟩
    exact ⟨ok _ (.inl rfl), ok _ (.inr rfl)⟩
  · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
    exact zero_ne_one (α := Fq) (congrFun (congrArg Sig.z (List.mem_singleton.1 h)) 0)
  · exact_mod_cast (List.count_le_length.trans len).trans_lt (by simp)
theorem ideal_counts : Counts := fun cls m => by
  refine ⟨Chain.offset, ?_, replay .., one_more cls, shut ..⟩
  obtain ⟨_, _, h, rfl, k, rfl, e⟩ := honest_can cls m
  rw [loose, chance_on]
  refine ENNReal.toReal_pos (mem_lazy _ table table_mem _ _ ?_) (PMF.apply_ne_top _ _)
  refine mem_bind (Shared.Gauss.Live.mem_pure _ _) (mem_bind (a := (_, [k])) ?_ (Chain.verdict_true (k := { k with tries := ⟨[], []⟩ }) (m := m) e rfl
    (Chain.small_shift (pick0 cls.row).k)))
  rw [handed, serve_map']; exact Shared.Gauss.Live.mem_map _ h
end MoulinMajority.Strong
