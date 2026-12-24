import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreInner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.Keys.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.Core (sendP begun second eval_begin eval_send via_each)
variable {g : Fix G} {i : Party G} {K : Lens G} {b : Books W} {σ : Under G}

/-! ## Code over the service and over the books, side by side -/
theorem lefts_then {q : Acts G α} {s a s'} (f : α → Acts G β) (h : lefts W g i q s = (a, s')) : lefts W g i (q >>= f) s = lefts W g i (f a) s' := by
  rw [lefts, runs_bind, show runs W g true true true i q s = _ from h]
/-- The service knows the fallen parties, and party i stands. -/
def Calm (i : Party G) (s : Mid G) : Prop := (∀ j, j ∈ s.vault.fallen ↔ j ∈ G.corrupt) ∧ i ∉ G.corrupt ∧ Veiled s.toChest
/-- The lens fits, and no run keys have collided. -/
def Fine (W : Gear G) (g : Fix G) (K : Lens G) (s : Mid G) : Prop := Fits W g s K ∧ s.Clean
theorem veiled_enter {c : Chest G} {j o} (v : Veiled c) : Veiled (c.enter W i j o) := by
  cases o with
  | none => exact v
  | some h =>
    rw [Chest.enter]; split
    · exact v
    · exact fun z m => (List.mem_append.1 m).elim (v z) fun m u => by
        cases List.mem_singleton.1 m
        exact opened_iff.2 (by simpa [or_iff_not_imp_left] using u)
theorem calm_does (x : Wish G) {s : Mid G} (h : Calm i s) : Calm i (does W g true true true i x s).2 ∧ s.rks ⊆ (does W g true true true i x s).2.rks := by
  have r : Calm i s ∧ s.rks ⊆ s.rks := ⟨h, List.Subset.refl _⟩
  cases x with
  | cts => exact r
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _ <;> exact r
  | flow j o rid =>
    have v := veiled_enter (W := W) (i := i) (j := j) (o := o) h.2.2
    obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j o; obtain ⟨c, d, e'⟩ := (s.toChest.enter W i j o).judge_eq i j o rid
    rw [does_flow]; dsimp only [Mid.entered]; rw [e', e]; rw [e] at v
    split_ifs <;> exact ⟨⟨h.1, h.2.1, v⟩, r.2⟩
  | wide => rw [does_wide]; split <;> exact r
  | old κ x =>
    cases x with
    | close => rw [does_close]; split; exacts [r, by unfold Mid.closed; split <;> exact r]
    | check => rw [does_check]; exact r
    | due => rw [does_due]; exact r
    | expects => rw [does_expects]; exact r
    | pub => rw [does_pub]; exact r
    | tag => rw [does_tag]; exact r
    | seeds => rw [does_seeds]; split <;> exact r
    | runKey => rw [does_runKey]; unfold Mid.listed; split_ifs; exacts [r, ⟨h, List.subset_cons_self ..⟩, ⟨h, List.subset_cons_self ..⟩]
    | ora | hash | nonce => exact r
theorem calm_runs (p : Acts G α) {s : Mid G} (h : Calm i s) : Calm i (lefts W g i p s).2 ∧ (Fine W g K (lefts W g i p s).2 → Fine W g K s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, id⟩
  | draw q k ih => exact ih _ h
  | ask x k ih =>
    have c := calm_does (W := W) (g := g) x h
    rw [lefts, runs_ask]
    exact (ih _ c.1).imp_right fun u f => ⟨(u f).1.back (grows_does h.1 h.2.1 x) h.2.2, fun a m b m' => (u f).2 a (c.2 m) b (c.2 m')⟩
/-- The chest and the log of run keys have grown. -/
def Onward (s s' : Mid G) : Prop := Grows s.toChest s'.toChest ∧ s.rks ⊆ s'.rks
theorem Onward.refl (s : Mid G) : Onward s s := ⟨.refl _, List.Subset.refl _⟩
theorem Onward.trans {a b c : Mid G} (h : Onward a b) (h' : Onward b c) : Onward a c := ⟨h.1.trans h'.1, List.Subset.trans h.2 h'.2⟩
/-- From each state with I, if the end is fine, the code p gives v over the service and p' gives v' over the books. Both leave the same notes, in a state with I and D. -/
def Goes (g : Fix G) (K : Lens G) (b : Books W) (σ : Under G) (i : Party G) (I : Mid G → Prop) (p p' : Acts G α) (v v' : α) (D : Mid G → Prop) : Prop :=
  ∀ s, Calm i s → I s → Fine W g K (lefts W g i p s).2 →
    ∃ s', lefts W g i p s = (v, s') ∧ mocks g b i p' s.toChest σ = .pure ((v', s'.toChest), σ) ∧ I s' ∧ Onward s s' ∧ D s'
section Goes
variable {I : Mid G → Prop}
theorem Goes.same {p p' : Acts G α} {v v'} (h : ∀ s, I s → lefts W g i p s = (v, s)) (h' : ∀ c, mocks g b i p' c σ = .pure ((v', c), σ)) :
    Goes g K b σ i I p p' v v' fun _ => True := fun s _ u _ => ⟨s, h s u, h' _, u, .refl s, trivial⟩
theorem Goes.bind {p p' : Acts G α} {f f' : α → Acts G β} {a a' c c' D D'} (h : Goes g K b σ i I p p' a a' D) (h' : Goes g K b σ i I (f a) (f' a') c c' D')
    (up : ∀ s s', D s → Onward s s' → D s') : Goes g K b σ i I (p >>= f) (p' >>= f') c c' fun s => D s ∧ D' s := fun s k u fn => by
  have k₁ := (calm_runs (W := W) (g := g) (K := K) p k).1
  rw [lefts, runs_bind] at fn
  obtain ⟨s₁, e₁, e₁', u₁, r₁, d₁⟩ := h s k u ((calm_runs _ k₁).2 fn)
  rw [show runs W g true true true i p s = _ from e₁] at fn; rw [e₁] at k₁
  obtain ⟨s₂, e₂, e₂', u₂, r₂, d₂⟩ := h' s₁ k₁ u₁ fn
  exact ⟨s₂, (lefts_then _ e₁).trans e₂, (mocks_then _ e₁').trans e₂', u₂, r₁.trans r₂, up _ _ d₁ r₂, d₂⟩
theorem Goes.imp {p p' : Acts G α} {v v' D D'} (h : Goes g K b σ i I p p' v v' D) (u : ∀ s, D s → D' s) : Goes g K b σ i I p p' v v' D' := fun s k c f =>
  let ⟨s', a, a', b, c, d⟩ := h s k c f; ⟨s', a, a', b, c, u _ d⟩
theorem Goes.every {n : ℕ} {f : Fin n → Acts G α} {v v' : Fin n → α} {D : Fin n → Mid G → Prop} (h : ∀ j, Goes g K b σ i I (f j) (f j) (v j) (v' j) (D j))
    (up : ∀ j s s', D j s → Onward s s' → D j s') : Goes g K b σ i I (each n f) (each n f) v v' fun s => ∀ j, D j s := by
  induction n with
  | zero =>
    exact (Goes.same (fun s _ => Prod.ext (Subsingleton.elim ..) rfl) fun _ =>
      (mocks_pure ..).trans (congrArg (fun x => PMF.pure ((x, _), σ)) (Subsingleton.elim ..))).imp fun _ _ j => j.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail v']
    exact ((h 0).bind (f := fun a => each n (fun j => f j.succ) >>= fun r => pure (Fin.cons a r : Fin (n + 1) → α))
      (f' := fun a => each n (fun j => f j.succ) >>= fun r => pure (Fin.cons a r : Fin (n + 1) → α))
      ((ih (fun j => h j.succ) fun j => up j.succ).bind (Goes.same (fun _ _ => rfl) fun _ => mocks_pure ..) fun s s' d r j => up j.succ s s' (d j) r) (up 0)).imp
      fun s d j => by cases j using Fin.cases; exacts [d.1, d.2.1 _]
theorem Goes.mapM {f f' : α → Acts G β} {v v' : α → β} (h : ∀ a, Goes g K b σ i I (f a) (f' a) (v a) (v' a) fun _ => True) (l : List α) :
    Goes g K b σ i I (l.mapM f) (l.mapM f') (l.map v) (l.map v') fun _ => True := by
  induction l with
  | nil => exact Goes.same (fun _ _ => rfl) fun _ => mocks_pure ..
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact ((h a).bind (ih.bind (f := fun r => pure (v a :: r)) (f' := fun r => pure (v' a :: r)) (Goes.same (fun _ _ => rfl) fun _ => mocks_pure ..)
      fun _ _ _ _ => trivial) fun _ _ _ _ => trivial).imp fun _ _ => trivial
end Goes

/-! ## Names of keys in the chest -/
theorem pair_cases {j i' j' : Party G} (h : pairOf i j = pairOf i' j') : i = i' ∧ j = j' ∨ i = j' ∧ j = i' := by
  rcases le_total i j with u | u <;> rcases le_total i' j' with v | v <;> simp only [pairOf, u, v, min_eq_left, min_eq_right, max_eq_left, max_eq_right, Prod.mk.injEq] at h
  exacts [.inl h, .inr h, .inr h.symm, .inl h.symm]
theorem pair_inj {j k : Party G} (h : pairOf i j = pairOf i k) : j = k := (pair_cases h).elim (·.2) fun u => u.2.trans u.1
abbrev rk (g : Fix G) (K : Lens G) (i : Party G) (κ : Ring G) (rid : Dig) (j : Party G) : Dig := Sealed.Core.runKey (seenBy g K i κ) noKeys i j rid
theorem rk_eq {κ : Ring G} {rid j} : rk g K i κ rid j = K.tag i j (κ j) (.run rid (pairOf i j)) := by
  exact seen_key ..
variable {c c' : Chest G} {j : Party G} {o : Option (Handle G)} {rid : Dig}
/-- The value under a name, as the service reads it. -/
def val (W : Gear G) (g : Fix G) (c : Chest G) (i j : Party G) (o : Option (Handle G)) (u : Keyed G) : u.Ans :=
  eval g (c.under W look peek true (c.ask look peek true fun x => look (.base x)) i j o u)
theorem val_same {p} (f : c'.found W i j o = c.found W i j o) (v : c'.vault = c.vault) (e : c'.opened = c.opened) (n : c'.names.lookup (rid, p) = c.names.lookup (rid, p)) :
    val W g c' i j o (.run rid p) = val W g c i j o (.run rid p) := by
  have ho (o) : c'.own look peek true o (.run rid p) = c.own look peek true o (.run rid p) := by simp only [Chest.own, n]
  have ha (y) : c'.ask look peek true (fun x => look (.base x)) (.keyed y (.run rid p)) = c.ask look peek true (fun x => look (.base x)) (.keyed y (.run rid p)) := by
    simp only [Chest.ask, Vault.ask, v, e, ho]
  simp only [val, Chest.under_eq, f, ho, ha]
theorem rights_run (o rid p) : rights g (extra (.run o rid p)) σ = .pure (extraAt g (.run o rid p), σ) := PMF.pure_map ..
theorem rights_off (o rid a c) : rights g (extra (.off o rid a c)) σ = .pure (extraAt g (.off o rid a c), σ) := PMF.pure_map ..
theorem rights_more (x : More G) : rights g (extra (.base x)) σ = .pure (extraAt g (.base x), σ) := PMF.pure_map ..
/-- Under the identifier of a key run the books read the same run keys. -/
theorem rights_free {p} (n : b.chest.names.lookup (rid, p) = none) : rights g (b.under i j o (.run rid p)) σ = .pure (val W g b.chest i j o (.run rid p), σ) := by
  have ho (o) : b.chest.own shelved extra true o (.run rid p) = extra (.run o rid p) := if_neg (by simp [n])
  have ho' (o) : b.chest.own look peek true o (.run rid p) = peek (.run o rid p) := if_neg (by simp [n])
  have ha (y) : rights g (b.ask (.keyed y (.run rid p))) σ = .pure (eval g (b.chest.ask look peek true (fun x => look (.base x)) (.keyed y (.run rid p))), σ) := by
    simp only [Books.ask, Chest.ask, Vault.ask, ho, ho']
    split_ifs
    · exact rights_run ..
    · cases b.chest.opened.find? _
      exacts [rights_base .., rights_run ..]
  rw [Books.under, val, Chest.under_eq, Chest.under_eq]
  rcases b.chest.found W i j o with _ | z
  · rw [Option.elim, Option.elim, ho, ho']; exact rights_run ..
  · rw [Option.elim, Option.elim]; split_ifs
    · rw [ho, ho']; exact rights_run ..
    · rw [eval_bind, eval_value]
      exact (rights_then _ (rights_value ..)).trans (ha _)
/-- The record that the first use of a name makes. -/
def record (W : Gear G) (c : Chest G) (i j : Party G) (h : Handle G) : Named G :=
  ⟨i, j, h, i ∉ c.vault.fallen ∧ j ∉ c.vault.fallen,
    ((c.kept.lookup (i, j, h.from i j)).getD (.inr (List.ofFn (0 : Short)))).elim (c.ring.under true · (W.input i j h)) (c.ring.point true · (W.input i j h)),
    (c.ring.made.findIdx? fun x => x.host = i ∧ x.ct = List.ofFn (h.from j i)).elim
      (c.ring.point true (List.ofFn (decaps W (c.ring.seeds i) (h.from j i))) (W.input j i h)) (c.ring.under true · (W.input j i h))⟩
theorem enter_new {h} (n : ¬ ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, j, h)) : c.enter W i j (some h) = { c with
    named := c.named ++ [record W c i j h]
    ring.tried := c.ring.tried ++ if (c.ring.made.findIdx? fun x => x.host = i ∧ x.ct = List.ofFn (h.from j i)).isSome then [] else [(i, List.ofFn (h.from j i))] } :=
  if_neg n
theorem found_eq (h) : c.found W i j (some h) = (c.named.find? fun z => (z.i, z.j, z.h) = (i, j, h)).or (some (record W c i j h)) := by
  by_cases k : ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, j, h)
  · obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (k.imp fun z u => ⟨u.1, decide_eq_true u.2⟩))
    rw [Chest.found, Chest.enter_known W _ k, Option.bind_some, e]; rfl
  · rw [Chest.found, enter_new k, Option.bind_some, List.find?_append, List.find?_cons_of_pos (by exact decide_eq_true rfl)]
/-- The use of a name toward another party leaves the record. -/
theorem found_other {k : Party G} (ne : k ≠ j) (o') : (c.enter W i k o').found W i j o = c.found W i j o := by
  cases o with
  | none => rfl
  | some h =>
    rw [found_eq, found_eq]
    cases o' with
    | none => rfl
    | some h' =>
      by_cases u : ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, k, h')
      · rw [Chest.enter_known W _ u]
      · rw [enter_new u, List.find?_append, List.find?_cons_of_neg (by exact fun v => ne (Prod.mk.inj (Prod.mk.inj (of_decide_eq_true v)).2).1), List.find?_nil, Option.or_none]; rfl
/-- The names in use have one record each, and their ciphertexts were made or tried. -/
def Orderly (c : Chest G) : Prop := (c.named.map fun z => (z.i, z.j, z.h)).Nodup ∧ ∀ z ∈ c.named,
  (∃ x ∈ c.ring.made, x.host = z.i ∧ x.ct = List.ofFn (z.h.from z.j z.i)) ∨ (z.i, List.ofFn (z.h.from z.j z.i)) ∈ c.ring.tried
theorem Orderly.enter (h : Orderly c) : Orderly (c.enter W i j o) := by
  cases o with
  | none => exact h
  | some x =>
    by_cases u : ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, j, x)
    · rw [Chest.enter_known W _ u]; exact h
    rw [enter_new u]
    refine ⟨?_, fun z m => (List.mem_append.1 m).elim (fun m => (h.2 z m).imp_right (List.mem_append_left _)) fun m => ?_⟩
    · rw [List.map_append]
      exact List.nodup_append.2 ⟨h.1, List.nodup_singleton _, fun a m y v e => by
        obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m; exact u ⟨z, mz, e.trans (List.mem_singleton.1 v)⟩⟩
    cases List.mem_singleton.1 m
    by_cases v : (c.ring.made.findIdx? fun y => y.host = i ∧ y.ct = List.ofFn (x.from j i)).isSome
    · obtain ⟨y, my, e⟩ := List.findIdx?_isSome.symm ▸ v |> List.any_eq_true.1
      exact .inl ⟨y, my, of_decide_eq_true e⟩
    · exact .inr (List.mem_append_right _ (by rw [if_neg v]; exact .head _))

/-! ## The deal -/
theorem second_deal (t : Task G) (i : Party G) : ∃ b k, second t i = .send { body := b } k := by
  unfold Sealed.Core.second Plan.party
  split_ifs <;> exact ⟨_, _, rfl⟩
/-- The answer and the memory after the reply to round 1, on the streams σ. -/
def opened (σ : Streams G) (t : Task G) (i : Party G) : Out G × Memory G :=
  ((sendP (fun _ _ => 0) (begun σ t i) (second t i)).1, { batch := some (sendP (fun _ _ => 0) (begun σ t i) (second t i)).2 })
theorem dealt_eval {o σ τ ok} (t : Task G) : Hop.eval (answers o σ τ ok) (dealt i t) = opened σ t i := by
  obtain ⟨b, k, e⟩ := second_deal t i
  rw [dealt_form, opened, e]; rfl
/-- Round 2 carries no tag. -/
theorem send_plain {Q : Type} {R : Q → Type} (r : (x : Need G) → Prog Q R x.Ans) (σ : Streams G) (t : Task G) :
    (send t false (begun σ t i) (second t i)).via r = pure (sendP (fun _ _ => 0) (begun σ t i) (second t i)) := by
  obtain ⟨b, k, e⟩ := second_deal t i
  rw [e]; rfl
end MoulinMajority.Adaptive.Sealed.Keys.Core.First
