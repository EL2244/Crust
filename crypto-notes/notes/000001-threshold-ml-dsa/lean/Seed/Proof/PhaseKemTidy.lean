import Seed.Proof.PhaseKemWorld
/-! # What each state of each world keeps -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
def ctxName : Ctx w.τ → Option (Name F f)
  | .name n => some n | .run r => some r.1 | .counted c => some c.1.1 | .go g => some g.1.1.1 | .sid => none
variable (W : World w Sd Cn) (σ : Scene F w.τ)
/-- What a member's state and its posts say of each other. -/
structure TidyAt (p : F) (m : Member F w.τ) : Prop where
  small : m.last ≠ none → m.batch.val ≤ f ∧ #m.out ≤ f
  among : ∀ J ∈ m.joins, ∀ i, (J i).isSome → i ∈ w.base.committee
  joined : m.last ≠ none → (p, .name (nameOf (pl w) m), .join (W.key (nameOf (pl w) m) p)) ∈ σ.log
  dealt : m.last = some .deal → p ∈ active (pl w) m ∧ ∃ d, (p, .run (runOf (pl w) m), .deal d) ∈ σ.log
  place : ∀ c b, (p, c, b) ∈ σ.log → ∀ n ∈ ctxName c, n.1 < m.batch ∨
    (n = nameOf (pl w) m ∧ b.step.ord ≤ m.ord ∧ (b.step = .reveal → m.last = some .reveal))
structure Sane : Prop where
  exposed : σ.exposed ⊆ w.base.committee ∧ σ.exposed ⊆ σ.corrupt
  mem : ∀ p, TidyAt W σ p (σ.mem p)
  author : ∀ p c b, (p, c, b) ∈ σ.log → p ∈ w.base.committee ∧ ∀ t u, b ≠ .malformed t u
  reveal : ∀ p c s, (p, c, .reveal s) ∈ σ.log → ∃ n, c = .name n ∧ s = W.x.1 n p
  join : ∀ p c ek, (p, c, .join ek) ∈ σ.log → ∃ n, c = .name n ∧ ek = W.key n p ∧ n.1.val ≤ f
  named : ∀ p c b, (p, c, b) ∈ σ.log → ∀ n ∈ ctxName c, (p, .name n, .join (W.key n p)) ∈ σ.log
  deal : ∀ p c d, (p, c, .deal d) ∈ σ.log → ∃ r, c = .run r ∧ ∀ j ek, r.2 j = some ek →
    j ∈ w.base.committee ∧ (j ∈ σ.exposed ∨ (j, .name r.1, .join ek) ∈ σ.log)
  once : ∀ p c b c' b', (p, c, b) ∈ σ.log → (p, c', b') ∈ σ.log → b.step = b'.step → ∀ n ∈ ctxName c,
    ∀ n' ∈ ctxName c', n.1 = n'.1 → c = c'
structure Later (σ σ' : Scene F w.τ) : Prop where
  exposed : σ.exposed ⊆ σ'.exposed
  log : σ.log ⊆ σ'.log

variable {W σ} {σ' : Scene F w.τ} {u : KCall w.toCore} {j : F} {x : Inbox F w.τ} {xs ys : List (KCall w.toCore)}
theorem fil_sig {s i a} (h : hear σ j x s i = some a) : a.1.step = s ∧
    (i ∈ σ.exposed ∨ (i, context (pl w) (σ.mem j) s, a.1) ∈ σ.log) ∧ ∃ c, x.1 s i = some (c, a) := by
  obtain ⟨⟨c, b⟩, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h3, e⟩ := Option.filter_eq_some_iff.1 h0
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h3
  have h2 := of_decide_eq_true h2
  obtain rfl : c = _ := of_decide_eq_true e
  exact ⟨h2.1, h2.2.2, _, h1⟩
theorem seeds_sig (ht : Sane W σ) {i s} (h : seeds σ j x i = some s) :
    i ∈ w.base.committee ∧ (i ∈ σ.exposed ∨ (i, .name (rn σ j x).1, .reveal s) ∈ σ.log) := by
  unfold seeds seedsIn at h
  split_ifs at h with c
  refine ⟨(mem_sdiff.1 c).1, ?_⟩
  split at h
  · cases h; exact (fil_sig ‹_›).2.1
  · rename_i a no e
    obtain ⟨e1, e2, -⟩ := fil_sig e
    refine .inl (e2.resolve_right fun e2 => ?_)
    obtain ⟨b, a⟩ := a
    cases b <;> first | exact no _ _ rfl | exact (ht.author _ _ _ e2).2 _ _ rfl | cases e1
  · cases h
theorem joins_sig {i ek} (h : joinsIn (pl w) (σ.mem j) (hear σ j x) i = some ek) :
    i ∈ w.base.committee ∧ (i ∈ σ.exposed ∨ (i, .name (rn σ j x).1, .join ek) ∈ σ.log) :=
  let ⟨a, _, b⟩ := joinsIn_mem h; ⟨(mem_sdiff.1 a).1, (fil_sig b).2.1⟩
theorem out_some {o} (h : W.out σ j x = some o) : Allowed σ j ∧
    round (W.plan (.act (.round j x))) W.tab (envOf w W.x.1 j) (σ.mem j) (fil σ x) = some o :=
  Option.ite_none_right_eq_some.1 h
theorem later_step : Later σ (W.serve σ u).2 := by
  rcases step_cases (W := W) (σ := σ) (u := u) rfl with ⟨-, h2, -, -, h5⟩ | ⟨j, x, m, o, -, -, -, h4, -, h6⟩
  · exact ⟨h5.elim (·.symm.subset) fun ⟨_, _, _, e⟩ => e ▸ subset_insert _ _, h2 ▸ List.Subset.refl _⟩
  · exact ⟨h6.symm.subset, h4 ▸ List.subset_append_right _ _⟩
theorem later_after (h : ys <:+ xs) : Later (W.after ys) (W.after xs) := by
  induction xs with
  | nil => rw [List.suffix_nil.1 h]; exact ⟨Subset.rfl, List.Subset.refl _⟩
  | cons u xs ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact ⟨Subset.rfl, List.Subset.refl _⟩
    · exact ⟨(ih h).exposed.trans later_step.exposed, List.Subset.trans (ih h).log later_step.log⟩
theorem World.Read.later {n i} (h : Later σ σ') (a : W.Read σ n i) : W.Read σ' n i :=
  a.imp (h.exposed ·) (h.log ·)

theorem name_ctx (m : Member F w.τ) (s : Step) :
    ctxName (context (pl w) m s) = if s = .show then none else some (nameOf (pl w) m) := by
  cases s <;> first | exact (if_pos rfl).symm | exact (if_neg nofun).symm
theorem TidyAt.keep {p m} (h : TidyAt W σ p m) (hl : Later σ σ') (b : ∀ c b, (p, c, b) ∈ σ'.log → (p, c, b) ∈ σ.log) :
    TidyAt W σ' p m := ⟨h.small, h.among, fun a => hl.log (h.joined a), fun a => (h.dealt a).imp_right
        (.imp fun _ => (hl.log ·)),
  fun c d e => h.place c d (b c d e)⟩
theorem TidyAt.noted {p m} (h : TidyAt W σ p m) : TidyAt W σ p (noted (pl w) m x) := by
  obtain ⟨a, b, e⟩ := noted_eq (pl w) m x
  rw [e]
  exact ⟨h.small, h.among, h.joined, h.dealt, h.place⟩
attribute [local irreducible] catchUp in
theorem tidy_step (h : Sane W σ) : Sane W (W.serve σ u).2 := by
  have hl := later_step (W := W) (σ := σ) (u := u)
  have deal : ∀ {σ'}, Later σ σ' → ∀ p c d, (p, c, Body.deal d) ∈ σ.log → ∃ r, c = .run r ∧ ∀ j ek, r.2 j = some ek →
      j ∈ w.base.committee ∧ (j ∈ σ'.exposed ∨ (j, .name r.1, .join ek) ∈ σ'.log) := fun hl p c d a =>
    let ⟨r, e, b⟩ := h.deal p c d a; ⟨r, e, fun j ek c => (b j ek c).imp_right (.imp (hl.exposed ·) (hl.log ·))⟩
  have same : ∀ σ', Later σ σ' → σ'.log = σ.log → σ'.exposed ⊆ w.base.committee ∧ σ'.exposed ⊆ σ'.corrupt →
      (∀ p, TidyAt W σ p (σ'.mem p)) → Sane W σ' := fun σ' hl h2 ex m =>
    ⟨ex, fun p => (m p).keep hl fun _ _ a => h2 ▸ a, h2 ▸ h.author, h2 ▸ h.reveal, h2 ▸ h.join, h2 ▸ h.named,
      fun p c d a => deal hl p c d (h2 ▸ a), h2 ▸ h.once⟩
  rcases step_cases (W := W) (σ := σ) (u := u) rfl with ⟨h1, h2, h3, -, h5⟩ | ⟨j, x, m, o, rfl, ho, h3, h4, h5, h6⟩
  · refine same _ hl h2 ?_ (h1 ▸ h.mem)
    rcases h5 with e | ⟨j, a, b, e⟩ <;> rw [e]
    · exact ⟨h.exposed.1, h.exposed.2.trans h3⟩
    · exact ⟨insert_subset a h.exposed.1, insert_subset b (h.exposed.2.trans h3)⟩
  generalize (W.serve σ (.act (.round j x))).2 = σ' at *
  obtain ⟨al, hr⟩ := out_some ho
  have me : σ'.mem j = m := by rw [h3, Function.update_self]
  have other : ∀ i ≠ j, σ'.mem i = σ.mem i := fun i a => by rw [h3, Function.update_of_ne a]
  have hj := h.mem j
  have ex : σ'.exposed ⊆ w.base.committee ∧ σ'.exposed ⊆ σ'.corrupt := by rw [h5, h6]; exact h.exposed
  have quiet : o = none → TidyAt W σ j m → Sane W σ' := fun e a => same σ' hl (by rw [h4, e]; rfl) ex fun p => by
    by_cases c : p = j
    · rw [c, me]; exact a
    · rw [other p c]; exact h.mem p
  rcases round_cases hr with ⟨hv, rfl, rfl, -⟩ | ⟨rfl, ⟨hv, -, rfl⟩ | ⟨t, -, -, rfl | ⟨s, -, -, rfl⟩⟩⟩ |
    ⟨n, s, b, ps, sl, hm, rfl, rfl⟩
  · have hb : (σ.mem j).batch < (σ.mem j).batch + 1 :=
      Fin.lt_add_one_iff.2 (Fin.lt_def.2 (by rw [Fin.val_last]; exact Nat.lt_succ_of_le (hj.small (by rw [hv]; nofun)).1))
    exact quiet rfl ⟨fun a => absurd rfl a, nofun, fun a => absurd rfl a, nofun, fun c b a t ht =>
      .inl ((hj.place c b a t ht).elim (·.trans hb) fun a => a.1 ▸ hb)⟩
  · refine quiet rfl ?_
    obtain ⟨J, a, b, e, hJ⟩ := catchUp_eq (pl w) (σ.mem j) (fil σ x)
    rw [catchUp_on (q := pl w), e]
    refine ⟨hj.small, ?_, hj.joined, fun c => (by cases hv.symm.trans c), hj.place⟩
    rcases hJ with rfl | ⟨J', rfl, hJ⟩
    · exact hj.among
    · exact fun _ c i d => by cases c; exact (mem_sdiff.1 (hJ i d)).1
  · exact quiet rfl hj.noted
  · have k := hj.noted (x := fil σ x)
    exact quiet rfl ⟨k.small, k.among, k.joined, k.dealt, k.place⟩
  obtain ⟨na, nb, hn⟩ := noted_eq (pl w) (σ.mem j) (fil σ x)
  change Move _ _ _ (noted (pl w) (σ.mem j) (fil σ x)) (hear σ j x) _ _ _ _ _ at hm
  rw [hn] at hm
  have mem : ∀ {t}, t ∈ σ'.log ↔ t = (j, context (pl w) n s, b) ∨ t ∈ σ.log := by
    intro t; rw [h4]; exact List.mem_cons
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hm.shape
  replace b4 : (σ.mem j).ord < s.ord := b4
  have nm : nameOf (pl w) n = nameOf (pl w) (σ.mem j) := by unfold nameOf; rw [b1, b2]
  have new : ∀ t ∈ ctxName (context (pl w) n s), t = nameOf (pl w) (σ.mem j) := fun t ht => by
    rw [name_ctx] at ht
    split_ifs at ht
    · cases ht
    · exact (Option.some.inj ht).symm.trans nm
  have jn : ((σ.mem j).batch.val ≤ f ∧ #(σ.mem j).out ≤ f) ∧
      (j, .name (nameOf (pl w) (σ.mem j)), .join (W.key (nameOf (pl w) (σ.mem j)) j)) ∈ σ'.log := by
    by_cases c : (σ.mem j).last = none
    · cases b7 c
      cases hm
      exact ⟨⟨‹_›, ‹_›⟩, mem.2 (.inl rfl)⟩
    · exact ⟨hj.small c, hl.log (hj.joined c)⟩
  have fresh : ∀ c' b', (j, c', b') ∈ σ.log → b'.step = s → ∀ t ∈ ctxName c', t.1 ≠ (σ.mem j).batch :=
    fun c' b' a e t ht e' => (hj.place c' b' a t ht).elim (·.ne e') fun p => by have := p.2.1; rw [e] at this; omega
  refine ⟨ex, fun p => ?_, fun p c d a => ?_, fun p c d a => ?_, fun p c d a => ?_, fun p c d a t ht => ?_,
    fun p c d a => ?_, fun p c d c' d' a a' e t ht t' ht' e' => ?_⟩
  · by_cases e : p = j
    swap
    · exact other p e ▸ (h.mem p).keep hl fun c d a => (mem.1 a).resolve_left fun b => e (congrArg (·.1) b)
    subst e
    rw [me]
    refine ⟨fun _ => ⟨b1 ▸ jn.1.1, b2 ▸ jn.1.2⟩, ?_, fun _ => nm ▸ jn.2, fun a => ?_, fun c d a t ht => ?_⟩
    · by_cases c : s = .deal
      · subst c
        cases hm
        subst_vars
        exact fun _ c i d => by cases c; exact (joins_sig (Option.isSome_iff_exists.1 d).choose_spec).1
      · exact (b5 c).symm ▸ hj.among
    · cases a
      cases hm
      subst_vars
      exact ⟨(joinsIn_mem ‹_›).1, _, mem.2 (.inl rfl)⟩
    · rcases mem.1 a with e | a
      · cases e
        exact .inr ⟨(new t ht).trans nm.symm, b3 ▸ le_rfl, fun e => congrArg some (b3.symm.trans e)⟩
      · refine (hj.place c d a t ht).imp (b1 ▸ id) fun ⟨p1, p2, p3⟩ => ⟨p1.trans nm.symm, p2.trans b4.le, fun e => ?_⟩
        rw [Member.ord, p3 e] at b4
        cases s <;> exact absurd b4 (by decide)
  · exact (mem.1 a).elim (fun e => by cases e; exact ⟨(mem_sdiff.1 al.1).1, b8⟩) (h.author p c d)
  · refine (mem.1 a).elim (fun e => ?_) (h.reveal p c d)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    cases hm <;> cases e <;> exact ⟨_, rfl, rfl⟩
  · refine (mem.1 a).elim (fun e => ?_) (h.join p c d)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    cases hm <;> cases e
    exact ⟨_, rfl, rfl, ‹_›⟩
  · exact (mem.1 a).elim (fun e => by cases e; exact new t ht ▸ jn.2) fun a => hl.log (h.named p c d a t ht)
  · refine (mem.1 a).elim (fun e => ?_) (deal hl p c d)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    cases hm <;> cases e
    subst_vars
    exact ⟨_, rfl, fun l ek c => (joins_sig c).imp_right (.imp (hl.exposed ·) (hl.log ·))⟩
  · rcases mem.1 a with p1 | a <;> rcases mem.1 a' with p2 | a'
    · cases p1; cases p2; rfl
    · cases p1; exact absurd (e'.symm.trans (congrArg (·.1) (new t ht))) (fresh _ _ a' (e.symm.trans b3) t' ht')
    · cases p2; exact absurd (e'.trans (congrArg (·.1) (new t' ht'))) (fresh _ _ a (e.trans b3) t ht)
    · exact h.once p c d c' d' a a' e t ht t' ht' e'
theorem tidy_after : Sane W (W.after xs) := by
  induction xs with
  | nil =>
    have no : ∀ {t}, t ∉ (W.after []).log := fun a => List.not_mem_nil a
    exact ⟨⟨empty_subset _, empty_subset _⟩, fun p => ⟨fun a => absurd rfl a, nofun, fun a => absurd rfl a, nofun,
      fun _ _ a => (no a).elim⟩, fun _ _ _ a => (no a).elim, fun _ _ _ a => (no a).elim, fun _ _ _ a => (no a).elim,
      fun _ _ _ a => (no a).elim, fun _ _ _ a => (no a).elim, fun _ _ _ _ _ a => (no a).elim⟩
  | cons u xs ih => exact tidy_step ih

/-! ## What rounds leave in the log -/
theorem Sane.one_name (h : Sane W σ) {p c b c' b' n n'} (a : (p, c, b) ∈ σ.log) (a' : (p, c', b') ∈ σ.log)
    (e : ctxName c = some n) (e' : ctxName c' = some n') (t : n.1 = n'.1) : n = n' :=
  Ctx.name.inj (h.once p _ _ _ _ (h.named p c b a n e) (h.named p c' b' a' n' e') rfl n rfl n' rfl t)
theorem Sane.read (h : Sane W σ) {n i s} (a : i ∈ σ.exposed ∨ (i, .name n, .reveal s) ∈ σ.log) : W.Read σ n i :=
  a.imp_right fun a => by obtain ⟨n', e, rfl⟩ := h.reveal _ _ _ a; cases e; exact a
theorem logs {m c b a} (h : W.out σ j x = some (m, some (c, b, a))) :
    (j, c, b) ∈ (W.serve σ (.act (.round j x))).2.log := by
  rcases step_cases (W := W) (σ := σ) (u := .act (.round j x)) rfl with ⟨-, -, -, h4, -⟩ | ⟨_, _, _, _, e, ho, -, h4, -⟩
  · exact absurd h (h4 _ _ _ rfl)
  · cases e
    cases h.symm.trans ho
    exact h4 ▸ List.mem_cons_self
theorem logs_reveal (h : Showing σ j x) : W.Read (W.serve σ (.act (.round j x))).2 (rn σ j x).1 j := by
  have := round_reveals (q := W.plan (.act (.round j x))) (H := W.tab) (e := envOf w W.x.1 j) h.2
  obtain ⟨a, b, e⟩ := noted_eq (pl w) (σ.mem j) (fil σ x)
  change _ = reveal _ _ (noted (pl w) (σ.mem j) (fil σ x)) at this
  rw [e] at this
  exact .inr (logs ((if_pos h.1).trans this))
theorem logs_join (h : Sane W σ) (a : Allowed σ j)
    (c : ((σ.mem j).last = none ∧ (σ.mem j).batch.val ≤ f ∧ #(σ.mem j).out ≤ f ∧ j ∈ active (pl w) (σ.mem j)) ∨
      (σ.mem j).last ≠ none) :
    (j, .name (rn σ j x).1, .join (W.key (rn σ j x).1 j)) ∈ (W.serve σ (.act (.round j x))).2.log := by
  rcases c with c | c
  · have e : round (W.plan (.act (.round j x))) W.tab (envOf w W.x.1 j) (σ.mem j) (fil σ x) =
        post (pl w) (σ.mem j) .join (.join (W.key (rn σ j x).1 j)) := by
      unfold round
      rw [c.1]
      exact if_pos c.2
    exact logs ((if_pos a).trans e)
  · exact later_step.log ((h.mem j).joined c)
theorem logs_deal (h : Sane W σ) (a : Allowed σ j) (c : W.Making σ j x) :
    ∃ d, (j, .run (rn σ j x), .deal d) ∈ (W.serve σ (.act (.round j x))).2.log := by
  rcases c with c | c
  · obtain ⟨n, e1, e⟩ := round_deals (x := fil σ x) c
    obtain ⟨p, b, e2⟩ := noted_eq (pl w) (σ.mem j) (fil σ x)
    change n = { noted (pl w) (σ.mem j) (fil σ x) with joins := some (joinsIn (pl w) (σ.mem j) (hear σ j x)) } at e1
    rw [e1, e2] at e
    rw [rn_join c.1]
    exact ⟨_, logs ((if_pos a).trans e)⟩
  · rw [rn_deal c]
    exact ((h.mem j).dealt c).2.imp fun _ => (later_step.log ·)
/-- A new post that shows a seed comes from a round that shows it. -/
theorem new_reveal {p c s} (a : (p, c, .reveal s) ∈ (W.serve σ u).2.log) : (p, c, .reveal s) ∈ σ.log ∨
    ∃ x, u = .act (.round p x) ∧ Showing σ p x ∧ c = .name (rn σ p x).1 := by
  rcases step_cases (W := W) (σ := σ) (u := u) rfl with ⟨-, h2, -⟩ | ⟨j, x, m, o, rfl, ho, -, h4, -⟩
  · exact .inl (h2 ▸ a)
  rw [h4] at a
  refine (List.mem_append.1 a).symm.imp_right fun a => ?_
  rcases o with _ | ⟨c', b, t⟩
  · cases a
  cases List.mem_singleton.1 a
  have r := reveals_of (out_some ho).2 rfl
  have e := (out_some ho).2.symm.trans (round_reveals r)
  obtain ⟨p, b, e2⟩ := noted_eq (pl w) (σ.mem p) (fil σ x)
  change _ = reveal _ _ (noted (pl w) (σ.mem _) (fil σ x)) at e
  rw [e2] at e
  cases e
  exact ⟨x, rfl, ⟨(out_some ho).1, r⟩, rfl⟩
end Seed.Phase.Real
