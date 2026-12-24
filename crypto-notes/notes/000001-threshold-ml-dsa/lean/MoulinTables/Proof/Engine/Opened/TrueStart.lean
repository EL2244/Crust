import MoulinTables.Proof.Engine.Opened.TrueSteps

/-! # A start keeps the relation -/
noncomputable section
namespace MoulinTables.Opened.Sides
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog Flat
open Setup.Setting (Serves Gate Look Draw naming)
open MoulinTables.Run.Local (onto leaves_map leaves_seq leaves_via)
open Func (swap Uses Agree Kept Known Begun)
open Sim (flat Within)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting}

/-- A program that makes no call is a distribution. -/
theorem silent {Q α : Type} {R : Q → Type} {p : Prog Q R α} (h : p.Calls (fun _ => true) 0) : ∃ μ : PMF α,
    (∀ L : α → Prop, Leaves L p → ∀ a ∈ μ.support, L a) ∧ ∀ (Q' σ : Type) (R' : Q' → Type) (k : (x : Q) → Prog Q' R' (R x))
      (h' : (x : Q') → σ → PMF (R' x × σ)) (s : σ), lawWith h' (p.via k) s = μ.map (·, s) := by
  induction p with
  | ret a => exact ⟨.pure a, fun L l b hb => ((PMF.mem_support_pure_iff _ _).1 hb).symm ▸ l, fun _ _ _ _ _ _ => by rw [PMF.pure_map]; rfl⟩
  | draw l k ih =>
    choose μ a b using fun x => ih x (h x)
    refine ⟨l.bind μ, fun L e y hy => ?_, fun _ _ _ _ _ s => ?_⟩
    · obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      exact a x L (e x) y hx
    · rw [PMF.map_bind]; exact congrArg l.bind (funext fun x => b x ..)
  | ask x k ih => exact absurd h.1 (by simp)

variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams) (τ : Y.Book) (γ : All Y P)
  (f : (c : Cell S P) → S.short.Ans c.label)
theorem inward_start (i x priv) (s : G.Desk × G.Sim) : inward X I M τ (.start i x priv) s =
    call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl (.inl (.start i x priv))) >>= fun a : Option (G.Dg × ℕ) => a.elim (pure (none, s)) fun b =>
      (fun o => (some (b.1, o.1), { s.1 with runs := put s.1.runs i (s.1.count i) ((X.parse x).map fun y => (y.prog, 0, 0)) }, o.2)) <$>
        (Setting.simulator X M (.started i b.2 x b.1) s.2).via fun z => outward τ (.inr z) := by
  rw [inward_eq]
  simp only [intake, desk, serve_map, serve_call, front, via_map, via_bind, via_call, map_bind, Functor.map_map]
  refine congrArg _ (funext fun a => ?_)
  obtain _ | ⟨rid, n⟩ := a
  · rfl
  · simp only [Option.elim, via_map, Functor.map_map, acts, via_via, via_call]; rfl
theorem start_idle (i x priv) (w : G.Func) (h : X.parse x = none ∨ w.salt i = none) : funcAt X M γ (.inl (.start i x priv)) w = .pure (none, w) := by
  simp only [funcAt, MoulinCores.Run.Enters.both, user]
  split
  · rfl
  · rcases h with h | h
    · simp_all
    · rw [if_neg fun c => by simpa [h] using c.2.1]; rfl
theorem start_salt (i x priv) (w : G.Func) : Leaves (fun r => ∀ j, w.salt j = none → r.2.salt j = none) (user X (.start i x priv) w) := by
  have u (j) (e : w.salt j = none) : update w.salt i none j = none := by
    by_cases c : j = i
    · subst c; simp
    · rwa [update_of_ne c]
  simp only [user]
  split
  · exact fun _ => id
  · split_ifs
    · refine leaves_seq _ fun rid => ?_
      show ∀ j, _ → (Prod.snd (ite _ _ _ : _ × G.Func)).salt j = none
      split_ifs <;> exact u
    · exact fun _ => id
theorem hostR_values (p rid) (w : G.Func) (κ : P.Dg × (G.Sets → S.Key)) : ∃ a : G.Sets → Seeded G, (∀ U, U ≠ G.plus → a U = read τ f κ p rid U) ∧
    hostR X M τ γ f (.inl (.values p rid)) (w, some κ) =
      .pure (a, { w with known := w.known.map fun k => update k p (update (k p) rid fun U => (a U).1) }, some κ) :=
  ⟨fun U => if U = G.plus then Classical.arbitrary (G.Sets → Seeded G) U else read τ f κ p rid U, fun _ c => if_neg c, by
    simp only [hostR, beside, under, office, lawWith_map, core, lawWith_call, trueCode, fixed_pure, PMF.pure_map]; rfl⟩

theorem agrees_start (i x priv runs) : Agrees T X I M opens Z F g τ γ f (.inr (.run (.start i x priv) runs)) := fun l r h => by
  have e₁ (s) : Specified.simulator X I {G.plus} (Classical.arbitrary _) M τ g (.run (.start i x priv)) s =
      (fun o => (o.1, o.2, s.2)) <$> inward X I M τ (.start i x priv) s.1 := rfl
  rw [lowL, lowR, under, under, lower, Quiet.clerk_start, lowL_act, e₁, inward_start, lawWith_map, lawWith_map, lawWith_call_seq, begins]
  have idle (e : X.parse x = none ∨ l.2.2.salt i = none) : hostL X M γ (.inl (.inl (.start i x priv))) l.2.2 = .pure (none, l.2.2) :=
    start_idle X M γ i x priv _ e
  by_cases c : r.1.2.1.1.count i = 0
  · have : l.2.2.salt i = none := by
      rcases h with h | ⟨_, _, _, _, h⟩ <;> rw [h.eq]
      exacts [h.salt i, h.salt i c]
    rw [if_pos c, idle (.inr this), PMF.pure_bind]
    show Coupled _ 1 0 ((((PMF.pure _).map _).map _).map _) (((PMF.pure _).map _).map _)
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
  obtain h | ⟨n, v, hid, k, h⟩ := h
  · exact absurd (h.count i) c
  rw [if_neg c, lawWith_seq, raw_at, PMF.pure_bind, Quiet.inner_start, LawfulMonad.bind_assoc, ask, lawWith_call_seq]
  obtain ⟨⟨u, ⟨d, s⟩, m⟩, w, κ⟩ := r
  obtain rfl := h.eq
  obtain rfl : κ = _ := h.keys
  rw [hostR_func]
  cases hy : X.parse x with
  | none =>
    rw [idle (.inl hy), start_idle X M γ i x priv w (.inl hy)]
    simp only [PMF.pure_map, PMF.pure_bind, Option.elim, pure_bind]
    show Coupled _ 1 0 ((((PMF.pure _).map _).map _).map _) (((PMF.pure _).map _).map _)
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, .inr ⟨n, v, hid, k, h⟩⟩
  | some y =>
    have e : hostL X M γ (.inl (.inl (.start i x priv))) (swap (some fun p => (table g τ (naming T (merge F f) n v hid) p).src) w) =
        (funcAt X M γ (.inl (.start i x priv)) w).map fun r => (r.1, swap (some fun p => (table g τ (naming T (merge F f) n v hid) p).src) r.2) :=
      (congrArg (fixed fun z => γ (.inl z)) (Func.user_swap X h.agree (.start i x priv))).trans (fixed_map ..)
    dsimp only
    rw [e]
    simp only [PMF.bind_map, PMF.map_bind]
    have same : Coupled (fun a b => a = b ∧ Begun w X x b ∧ ∀ j, w.salt j = none → b.2.salt j = none) 1 0
        (funcAt X M γ (.inl (.start i x priv)) w) (funcAt X M γ (.inl (.start i x priv)) w) := by
      have := coupled_both (J := fun a b => a = b ∧ Begun w X x b ∧ ∀ j, w.salt j = none → b.2.salt j = none) (funcAt X M γ (.inl (.start i x priv)) w)
        (f := id) (f' := id) fun a ha => ⟨rfl, fixed_leaves (leaves_and (Func.start_kept w X i x priv) (start_salt X i x priv w)) _ a ha⟩
      rwa [PMF.map_id] at this
    refine Flat.seq same ?_
    rintro _ ⟨_ | ⟨rid, j⟩, w'⟩ ⟨rfl, ⟨b₁, b₂, b₃⟩, b₄⟩
    · simp only [comp, Option.elim, pure_bind]
      show Coupled _ 1 0 ((((PMF.pure _).map _).map _).map _) (((PMF.pure _).map _).map _)
      simp only [PMF.pure_map]
      exact Coupled.pure ⟨rfl, .inr ⟨n, v, hid, k, rfl, h.named, rfl, h.sim, h.alike, h.runs,
        h.agree.kept ⟨b₁, b₂, fun p r e => (b₃ p r e).resolve_right (by simp)⟩, fun j e => b₄ j (h.salt j e)⟩⟩
    · obtain ⟨μ, μ₁, μ₂⟩ := silent (MoulinCores.Run.Enters.started_calls (o := fun _ => true) (i := i) (n := j) X M s x rid)
      obtain ⟨a, a₁, a₂⟩ := hostR_values X M τ γ f y.prog rid w' (n, seeds T v.1 hid)
      have join (p) : ((onto (some (table g τ (naming T (merge F f) n v hid))) s).table p).join = (s.table p).join := by
        simpa only [Sim.table, onto, show s.known = some k from h.sim, Option.getD] using (h.alike p).join
      have new := flat_patch T F g τ f h.alike y.prog rid a a₁
      have runs : Within (fun z => flat (table g τ (naming T (merge F f) n v hid) z.1) z.2 = flat (patch y.prog rid a k z.1) z.2) s := fun i' n' z hz => by
        by_cases q : z = (y.prog, rid)
        · subst q; exact new
        · exact (h.runs i' n' z hz).trans (flat_patch_ne _ _ _ q).symm
      have left := μ₁ _ (Sim.started_leaves (i := i) (n := j) X M runs x rid fun y' e => by cases hy.symm.trans e; exact new)
      simp only [comp, Option.elim, Sim.started_onto X M x rid join, via_map, lawWith_map, μ₂, Quiet.started, acts, via_via, bind_map_left,
        lawWith_seq, PMF.bind_map, PMF.map_bind, PMF.map_comp, ask, lawWith_call, a₂, PMF.pure_map, hy]
      refine coupled_both μ fun o ho => ⟨rfl, .inr ⟨n, v, hid, patch y.prog rid a k, rfl, h.named, rfl, ?_, alike_patch h.alike _ _ _, (left o ho).2, ?_,
        fun j e => b₄ j (h.salt j e)⟩⟩
      · show Option.map _ o.2.known = _
        rw [(left o ho).1, show s.known = some k from h.sim]; rfl
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (show w.known.isSome from h.agree.1.symm)
        have ht' : w'.known = some t := b₂.trans ht
        refine ⟨by simp [ht'], fun p r e => ?_⟩
        by_cases q : (p, r) = (y.prog, rid)
        · cases q
          refine Func.streams_eq (t := update t y.prog (update (t y.prog) rid fun U => (a U).1)) (by simp only [ht']; rfl) fun U hU => ?_
          simp only [update_self, a₁ U hU]
          exact congrArg (·.1) (given_seed T F g τ f n v hid rid U hU y.prog)
        · have old := h.agree.2 p r ((b₃ p r e).resolve_right (by
            rintro ⟨_, y', e₁, e₂, rfl⟩
            cases hy.symm.trans e₂; cases e₁; exact q rfl))
          have : update t y.prog (update (t y.prog) rid fun U => (a U).1) p r = t p r := by
            by_cases c : p = y.prog
            · subst c; rw [update_self, update_of_ne fun c => q (by rw [c])]
            · rw [update_of_ne c]
          simpa only [Func.streams, Func.swap, ht, ht', show w'.hid = w.hid from b₁, Option.map, Option.getD, this] using old

end MoulinTables.Opened.Sides
