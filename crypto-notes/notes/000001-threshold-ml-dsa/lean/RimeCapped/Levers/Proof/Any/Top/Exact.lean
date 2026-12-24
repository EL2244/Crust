import RimeCapped.Levers.Statement.Any.Core
import RimeCapped.Proof.Top.Charge
import RimeCapped.Proof.End.Swap
/-! # The core for any signer set under two families of laws

Each holder draws at most Qa nonces, refines each of them at most once and draws one rank for each. A corrupt party has no slot, so it draws none. -/
noncomputable section
namespace RimeCapped.Levers.Any.Outer
open Classical Finset Function Common Levers.Row RimeCapped.Outer
open scoped ENNReal
variable {G : Sharing} {τ β γ : Type}

/-- No corrupt party has a slot, and each attempt has a number under the bound and a nonce that the sampler can give. -/
def Sane (S : Set Pair) (s : Core.State G) : Prop :=
  (∀ i ∈ G.C.1, (s.books i).slots = ∅) ∧ ∀ m u, s.log.attempts m = some u → m.2 < G.ρ.Qa ∧ u.val ∈ S
/-- The stages before Refine, and those before Reveal. -/
def Raw (st : Core.Stage) : Prop := st = .drawn
def Unshown (st : Core.Stage) : Prop := st ∈ [Core.Stage.drawn, .dropped, .kept]
/-- The attempts that the holders may still draw, and those at a stage that meets P. -/
def spare (s : Core.State G) : ℕ := ∑ i ∈ G.C.1ᶜ, (G.ρ.Qa - (s.books i).att)
def waiting (P : Core.Stage → Prop) (s : Core.State G) : Finset (Name G) :=
  {m ∈ univ ×ˢ range G.ρ.Qa | ∃ u, s.log.attempts m = some u ∧ P u.stage}
/-- The charge that is left, at the moment n for a nonce, f for a refinement and p for a rank. -/
def left (n f p : ℝ≥0∞) (s : Core.State G) : ℝ≥0∞ := n ^ spare s * f ^ (spare s + #(waiting Raw s)) * p ^ (spare s + #(waiting Unshown s))
/-- No count of attempts moves, and no corrupt party gains a slot. -/
def Keeps (b b' : Party G → Books G.ρ) : Prop := ∀ i, (b' i).att = (b i).att ∧ (i ∈ G.C.1 → (b' i).slots ⊆ (b i).slots)
variable {S : Set Pair} {n f p : ℝ≥0∞} {s s' : Core.State G} {m : Name G} {u : Core.Attempt G Pair}
  {st : Core.Stage} {kp : Option (Core.Kept G)} {P : Core.Stage → Prop}

theorem Keeps.refl (b : Party G → Books G.ρ) : Keeps b b := fun _ => ⟨rfl, fun _ => Subset.rfl⟩
theorem Keeps.update (b : Party G → Books G.ρ) (i : Party G) {x : Books G.ρ} (h : x.att = (b i).att) (h' : i ∈ G.C.1 → x.slots ⊆ (b i).slots) :
    Keeps b (update b i x) := fun l => by
  by_cases e : l = i
  · subst e; rw [update_self]; exact ⟨h, h'⟩
  · rw [update_of_ne e]; exact ⟨rfl, fun _ => Subset.rfl⟩
theorem Keeps.slots (hs : Sane S s) (e : Keeps s.books s'.books) : ∀ i ∈ G.C.1, (s'.books i).slots = ∅ :=
  fun i hi => subset_empty.1 (hs.1 i hi ▸ (e i).2 hi)
theorem Keeps.spare (e : Keeps s.books s'.books) : spare s' = spare s := sum_congr rfl fun i _ => by rw [(e i).1]

theorem still (hs : Sane S s) (e : Keeps s.books s'.books) (e' : s'.log.attempts = s.log.attempts) :
    Sane S s' ∧ left n f p s' ≤ left n f p s := by
  refine ⟨⟨e.slots hs, e' ▸ hs.2⟩, le_of_eq ?_⟩
  unfold left waiting; rw [e.spare, e']
theorem card_keep (hs : Sane S s) (hu : s.log.attempts m = some u) (hg : P st → P u.stage)
    (e' : s'.log.attempts = update s.log.attempts m (some { u with stage := st, kept := kp })) : #(waiting P s') ≤ #(waiting P s) :=
  card_le_card fun i hi => by
    simp only [waiting, e', mem_filter] at hi ⊢
    by_cases h : i = m
    · subst h; rw [update_self] at hi; obtain ⟨a, v, b, c⟩ := hi; cases b; exact ⟨a, u, hu, hg c⟩
    · rwa [update_of_ne h] at hi
theorem card_leave (hg : ¬ P st) (e' : s'.log.attempts = update s.log.attempts m (some { u with stage := st, kept := kp })) :
    #(waiting P s') ≤ #((waiting P s).erase m) := card_le_card fun i hi => by
  simp only [waiting, e', mem_filter, mem_erase] at hi ⊢
  by_cases h : i = m
  · subst h; rw [update_self] at hi; obtain ⟨-, v, b, c⟩ := hi; cases b; exact (hg c).elim
  · rw [update_of_ne h] at hi; exact ⟨h, hi⟩
/-- The charge after a change of stage, from bounds on both counts. -/
theorem staged (hf : 1 ≤ f) (hp : 1 ≤ p) (hs : Sane S s) (hu : s.log.attempts m = some u) (e : Keeps s.books s'.books)
    (e' : s'.log.attempts = update s.log.attempts m (some { u with stage := st, kept := kp })) {a b : ℕ}
    (ha : #(waiting Raw s') ≤ a) (hb : #(waiting Unshown s') ≤ b) :
    Sane S s' ∧ left n f p s' ≤ n ^ spare s * f ^ (spare s + a) * p ^ (spare s + b) := by
  refine ⟨⟨e.slots hs, fun i x hx => ?_⟩, ?_⟩
  · rw [e'] at hx
    by_cases h : i = m
    · subst h; rw [update_self] at hx; cases hx; exact hs.2 i u hu
    · rw [update_of_ne h] at hx; exact hs.2 i x hx
  · unfold left; rw [e.spare]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_right₀ hf (by omega)) _) (pow_le_pow_right₀ hp (by omega))
theorem staged_le (hf : 1 ≤ f) (hp : 1 ≤ p) (hs : Sane S s) (hu : s.log.attempts m = some u) (h1 : Raw st → Raw u.stage)
    (h2 : Unshown st → Unshown u.stage) (e : Keeps s.books s'.books)
    (e' : s'.log.attempts = update s.log.attempts m (some { u with stage := st, kept := kp })) : Sane S s' ∧ left n f p s' ≤ left n f p s :=
  staged hf hp hs hu e e' (card_keep hs hu h1 e') (card_keep hs hu h2 e')
theorem card_eq (hs : Sane S s) (hu : s.log.attempts m = some u) (hd : P u.stage) : #(waiting P s) = #((waiting P s).erase m) + 1 :=
  (card_erase_add_one (mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (hs.2 m u hu).1⟩, u, hu, hd⟩)).symm
theorem refined_eq (hs : Sane S s) (hu : s.log.attempts m = some u) (hd : Raw u.stage) : left n f p s =
    f * (n ^ spare s * f ^ (spare s + #((waiting Raw s).erase m)) * p ^ (spare s + #(waiting Unshown s))) := by
  unfold left; rw [card_eq hs hu hd]; ring
theorem shown_eq (hs : Sane S s) (hu : s.log.attempts m = some u) (hd : Unshown u.stage) : left n f p s =
    p * (n ^ spare s * f ^ (spare s + #(waiting Raw s)) * p ^ (spare s + #((waiting Unshown s).erase m))) := by
  unfold left; rw [card_eq (P := Unshown) hs hu hd]; ring

theorem drawn_attempts (r : Core.Record G β γ) (m ℓ join k keys y w m' x) (h : (r.drawn m ℓ join k keys y w).attempts m' = some x) :
    (m' = m ∧ x.val = y) ∨ ∃ u, r.attempts m' = some u ∧ x.val = u.val ∧ x.stage = u.stage := by
  have : ∃ u, update r.attempts m (some ⟨ℓ, none, .drawn, none, y⟩) m' = some u ∧ x.val = u.val ∧ x.stage = u.stage := by
    cases join with
    | none => exact ⟨x, h, rfl, rfl⟩
    | some j =>
      obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 h
      refine ⟨u, hu, ?_⟩
      subst e; split_ifs <;> exact ⟨rfl, rfl⟩
  obtain ⟨u, hu, e⟩ := this
  by_cases e' : m' = m
  · subst e'; rw [update_self] at hu; cases hu; exact .inl ⟨rfl, e.1⟩
  · rw [update_of_ne e'] at hu; exact .inr ⟨u, hu, e⟩
theorem holder_of_draw (hs : Sane S s) {i ℓ} (h : (s.books i).MayDraw ℓ) : i ∈ G.C.1ᶜ :=
  mem_compl.2 fun hi => by simpa [hs.1 i hi] using h.2
theorem spare_drawn (hs : Sane S s) {i ℓ} (h : (s.books i).MayDraw ℓ) (e : s'.books = update s.books i ((s.books i).drawn 1)) :
    spare s = spare s' + 1 := by
  have hi := holder_of_draw hs h
  have := h.1
  unfold spare
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, sum_congr rfl (f := fun l => G.ρ.Qa - (s'.books l).att)
    (g := fun l => G.ρ.Qa - (s.books l).att) fun l hl => by rw [e, update_of_ne (ne_of_mem_erase hl)], e, update_self]
  show _ = G.ρ.Qa - ((s.books i).att + 1) + _ + 1
  omega
theorem drawn_le (hf : 1 ≤ f) (hp : 1 ≤ p) (hs : Sane S s) {i ℓ join k keys y w} (h : (s.books i).MayDraw ℓ) (hy : y ∈ S)
    (e : s'.books = update s.books i ((s.books i).drawn 1)) (e' : s'.log = s.log.drawn (i, (s.books i).att) ℓ join k keys y w) :
    Sane S s' ∧ left n f p s' ≤ n ^ (spare s - 1) * f ^ (spare s + #(waiting Raw s)) * p ^ (spare s + #(waiting Unshown s)) := by
  refine ⟨⟨fun l hl => ?_, fun m x hx => ?_⟩, ?_⟩
  · rw [e, update_of_ne fun e : l = i => mem_compl.1 (holder_of_draw hs h) (e ▸ hl)]; exact hs.1 l hl
  · rcases drawn_attempts _ _ _ _ _ _ _ _ _ _ (e' ▸ hx) with ⟨rfl, e⟩ | ⟨u, hu, e, -⟩
    · exact ⟨h.1, e ▸ hy⟩
    · exact e ▸ hs.2 m u hu
  · have grow (P : Core.Stage → Prop) : #(waiting P s') ≤ #(waiting P s) + 1 := (card_le_card (t := insert (i, (s.books i).att) (waiting P s)) fun m hm => by
      obtain ⟨h1, x, hx, hd⟩ := mem_filter.1 hm
      rcases drawn_attempts _ _ _ _ _ _ _ _ _ _ (e' ▸ hx) with ⟨rfl, -⟩ | ⟨u, hu, -, e⟩
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_filter.2 ⟨h1, u, hu, e ▸ hd⟩)).trans (card_insert_le ..)
    have := grow Raw; have := grow Unshown
    unfold left; rw [spare_drawn hs h e, Nat.add_sub_cancel]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_right₀ hf (by omega)) _) (pow_le_pow_right₀ hp (by omega))
theorem member_attempt {r : Core.Record G β γ} {m g x} (h : r.member m g = some x) : r.attempts m = some x.1 := by
  simp only [Core.Record.member, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨u, ⟨hu, -⟩, t, -, a, -, k, -, rfl⟩ := h
  exact hu

variable {g : (y : Bytes) → τ → PMF (Out × τ)} {a : ℝ} {Λ Λ' : Laws G.ρ} {A : Mat} (key : Key G)
theorem answer_priced (ha : 1 < a) (hf : 1 ≤ f) (hp : 1 ≤ p) (hn : renyi a (Λ.nonce A) (Λ'.nonce A) ≤ n)
    (hr : ∀ y ∈ (Λ.nonce A).support, ∀ I, renyi a (Λ.finer A y I) (Λ'.finer A y I) ≤ f) (hk : renyi a Λ.rank Λ'.rank ≤ p) (hc : Λ'.accept = Λ.accept)
    (c : Core.Call G) (s : Core.State G) (hs : Sane (Λ.nonce A).support s) :
    Priced g a (Sane (Λ.nonce A).support) (left n f p) (left n f p s) (Core.answer Λ A key c s) (Core.answer Λ' A key c s) := by
  have same : Sane (Λ.nonce A).support s ∧ left n f p s ≤ left n f p s := ⟨hs, le_rfl⟩
  cases c with
  | hash y => exact .same ha fun _ => same
  | deal rest =>
    refine .same ha ?_
    show Sane _ (Prod.snd (ite ..)) ∧ left n f p (Prod.snd (ite ..)) ≤ _
    split_ifs
    exacts [same, still hs (.refl _) rfl]
  | books => exact .same ha same
  | slot i =>
    refine .same ha ?_
    show Sane _ (ite ..) ∧ left n f p (ite ..) ≤ _
    split_ifs with h
    exacts [still hs (.update _ _ rfl fun hi => absurd hi h.1) rfl, same]
  | close i ℓ => exact .same ha (still hs (.update _ _ rfl fun _ => sdiff_subset) rfl)
  | draw i ℓ join =>
    simp only [Core.answer]
    split_ifs with h
    · have e : left n f p s = n * (n ^ (spare s - 1) * f ^ (spare s + #(waiting Raw s)) * p ^ (spare s + #(waiting Unshown s))) := by
        have := spare_drawn (s' := { s with books := _ }) hs h.2.1 rfl
        unfold left; rw [← mul_assoc, ← mul_assoc, ← pow_succ']; congr 3; omega
      rw [e]
      exact .swap ha hn fun y hy keys => drawn_le hf hp hs h.2.1 hy rfl rfl
    · exact .same ha same
  | refine m how =>
    simp only [Core.answer]
    generalize hu : Option.filter _ (s.log.attempts m) = o
    rcases o with _ | u
    · exact .same ha same
    obtain ⟨hu, hd⟩ := Option.filter_eq_some_iff.1 hu
    simp only [Option.elim_some]
    replace hd : u.stage = .drawn := of_decide_eq_true hd
    have early : Unshown u.stage := by rw [hd]; exact .head _
    rcases s.log.choose u how with _ | _ | ⟨e, I⟩
    · exact .same ha same
    · exact .same ha (staged_le hf hp hs hu (st := .dropped) (fun _ => hd) (fun _ => early) (.refl _) rfl)
    · rw [refined_eq hs hu hd]
      refine .swap ha (hr _ (hs.2 m u hu).2 I) fun r _ => ?_
      exact staged (s' := { s with log := s.log.put m { u with
        stage := if (r.map (Core.Kept.mk e I)).isSome then .kept else .dropped, kept := r.map (Core.Kept.mk e I) } }) hf hp hs hu
        (st := if (r.map (Core.Kept.mk e I)).isSome then .kept else .dropped) (.refl _) rfl
        (card_leave (by cases r <;> simp [Raw]) rfl) (card_keep hs hu (fun _ => early) rfl)
  | reveal m aim =>
    simp only [Core.answer]
    generalize hu : Option.filter _ (s.log.attempts m) = o
    rcases o with _ | u
    · exact .same ha same
    obtain ⟨hu, hd⟩ := Option.filter_eq_some_iff.1 hu
    have out {st : Core.Stage} {kp} {s' : Core.State G} (hg : ¬ Unshown st) (e : Keeps s.books s'.books)
        (e' : s'.log.attempts = update s.log.attempts m (some { u with stage := st, kept := kp })) := staged (n := n) hf hp hs hu e e'
      (card_keep hs hu (fun h => (hg (by rw [show st = .drawn from h]; exact .head _)).elim) e') (card_leave hg e')
    simp only [Option.elim_some]
    have early : u.stage ∈ [Core.Stage.drawn, .dropped, .kept] := of_decide_eq_true hd
    rw [shown_eq hs hu early]
    refine .swap ha hk fun ν _ => ?_
    rcases u.kept with _ | v
    · exact out (st := .done) (by simp [Unshown]) (.refl _) rfl
    simp only [Option.elim_some]
    rcases s.log.aims m u aim with _ | ⟨m', t, x, e⟩
    · exact out (st := .shown) (by simp [Unshown]) (.refl _) rfl
    · simp only [Option.elim_some, bind_assoc, pure_bind]
      exact leaves_any _ fun cs => out (st := .shown) (by simp [Unshown]) (.refl _) rfl
  | flag m =>
    simp only [Core.answer, hc]
    refine .same ha ?_
    rcases hu : s.log.member m .shown with _ | ⟨u, t, ⟨I, input⟩, v⟩
    · exact same
    · exact fun b => staged_le hf hp hs (member_attempt hu) (st := if b then .flagged else .done) (by cases b <;> simp [Raw])
        (by cases b <;> simp [Unshown]) (.refl _) rfl
  | respond m =>
    refine .same ha ?_
    simp only [Core.answer]
    generalize hu : Option.filter _ (s.log.member m .flagged) = o
    rcases o with _ | ⟨u, t, ⟨I, input⟩, v⟩
    · exact same
    · exact staged_le hf hp hs (member_attempt (Option.filter_eq_some_iff.1 hu).1) (st := .answered) (by simp [Raw]) (by simp [Unshown])
        (.update _ _ rfl fun _ => erase_subset ..) rfl

theorem run_renyi (ha : 1 < a) (h1 : 1 ≤ n) (hf : 1 ≤ f) (hp : 1 ≤ p) {b : Rho × Mat} (hn : renyi a (Λ.nonce b.2) (Λ'.nonce b.2) ≤ n)
    (hr : ∀ y ∈ (Λ.nonce b.2).support, ∀ I, renyi a (Λ.finer b.2 y I) (Λ'.finer b.2 y I) ≤ f) (hk : renyi a Λ.rank Λ'.rank ≤ p)
    (hc : Λ'.accept = Λ.accept) (w : Win) (B : Core.Player G) (T : τ) :
    renyi a (lawWith g (Core.run Λ w b key B) T) (lawWith g (Core.run Λ' w b key B) T) ≤ (n * f * p) ^ (#G.C.1ᶜ * G.ρ.Qa) := by
  have := (Priced.serve ha (answer_priced (g := g) key ha hf hp hn hr hk hc) B ⟨none, fun _ => .empty, .empty⟩
    ⟨fun _ _ => rfl, fun _ _ h => nomatch h⟩).renyi_le ha (fun s => one_le_mul (one_le_mul (one_le_pow₀ h1) (one_le_pow₀ hf)) (one_le_pow₀ hp))
    (fun r => r.2.key.elim (pure False) fun t => forged call (.of b t) r.1 (RimeCapped.Core.New w r.2.log.aimed r.2.log.flagged)) T
  refine this.trans (le_of_eq ?_)
  simp [left, spare, waiting, Books.empty, Core.Record.empty, mul_pow]
end RimeCapped.Levers.Any.Outer
