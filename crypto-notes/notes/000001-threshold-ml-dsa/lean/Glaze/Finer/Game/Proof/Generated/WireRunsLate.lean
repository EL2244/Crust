import Glaze.Finer.Game.Proof.Generated.WireRunsFirst
-- A copy of `Glaze.Game.Proof.Generated.WireRunsLate` for cells of 11 bits and more signers.
/-! # Honest key generation on signatures and a KEM: steps 5 to 8 and the last delivery -/
noncomputable section
namespace Glaze.Game.Generated.WireRuns
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical Runs
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop} {K : Keys π} {bad : Party Γ.ρ → Prop} {i l : Party Γ.ρ} {es : Entries Γ.ρ}
  {sigs : Party Γ.ρ → Option π.sig.Sig} {R₀ Qa Qs Qr : ℕ} {z : Outer π test} {r : Said₆ π} {e₁ e₂ e₃ e₄ e₅ e₆ e₇ v : Entries Γ.ρ}
  {sec : Party Γ.ρ → Secrets Γ.ρ} {W : Party Γ.ρ → Wire π} {x : PieceSet Γ.ρ → B32} {κ : Party Γ.ρ → Party Γ.ρ → Shared32} {T T' : Whole Γ}
  {c : Seat π} {u : Near π} {m : Runs.Made Γ.ρ} {s : Secrets Γ.ρ × Loaded Γ} {salt : Dig} {y : Drawn Γ.ρ}

/-- The table holds the mask of the pair. -/
def Masked (κ : Party Γ.ρ → Party Γ.ρ → Shared32) (v : Entries Γ.ρ) (i l : Party Γ.ρ) (p : Part) (T : Whole Γ) : Prop :=
  ∃ y, Paired κ v i l y T ∧ T (.inr (.mask y v (min i l) (max i l))) = some p
theorem Masked.mono {p} (h : Masked κ v i l p T) (e : Runs.Keeps T T') : Masked κ v i l p T' :=
  let ⟨y, a, b⟩ := h; ⟨y, e _ _ a, e _ _ b⟩
/-- Both ends of a pair read one mask. -/
theorem Masked.unique {p p'} (h : Masked κ v i l p T) (h' : Masked κ v l i p' T) : p = p' := by
  obtain ⟨y, a, b⟩ := h
  obtain ⟨y', a', b'⟩ := h'
  obtain rfl : y = y' := Option.some.inj (Eq.trans (Eq.symm a.symm) a')
  rw [min_comm, max_comm] at b'
  exact Option.some.inj (b.symm.trans b')
theorem sat_mask (ne : l ≠ i) (h : Linked κ i u.1) : Sat (low (seat K bad i es sigs)) (ask₅ (.mask v l)) u fun p u' =>
    u'.1 = u.1 ∧ Runs.Keeps u.2.2 u'.2.2 ∧ Masked κ v i l p u'.2.2 :=
  sat_under.2 ((sat_key ne h).bind fun y _ a => sat_map.2 ((adds_six (n := fun _ => True)).mono fun _ _ b =>
    ⟨rfl, fun _ _ c => b.1.table _ _ (a.1 _ _ c), y, b.1.table _ _ a.2, b.2⟩))
theorem does_expand {t : Trail Γ.ρ} {P} {a : Rho × Mat} (h : five u.2.2 (.salt (t.step 1) fun l => (t.step 4 l).bytes) = some (salt, a.1))
    (h' : five u.2.2 (.matrix a.1) = some a.2) (b : P ((salt, a), s) u) : Does test c (expand t) s u P :=
  does_bind (does_op (sat_map.2 ((gives_ora h).sat (does_bind (does_op (sat_map.2 ((gives_ora h').sat (sat_pure.2 b))))))))
theorem gives_group {v b} (h : Runs.Holds v b x m (five u.2.2)) (G : Finset (Party Γ.ρ)) :
    Gives (low c) (if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else do
      (∑ U with Disjoint U.1 G, (m.d.heldBy i).piece U + ·) <$> ora₅ (.noise (← ora₅ (.noiseKey G (among (Runs.held x i) G))) m.salt G)) u
      ((Runs.own m.d i).estimate G) := by
  have g := h.group G
  unfold Runs.Group at g
  by_cases a : i ∈ G
  · by_cases b : Γ.ρ.noise G = none
    · rw [if_pos b] at g
      rw [if_pos (.inr b)]; exact sat_pure.2 ⟨by simp [Runs.own, g], rfl⟩
    rw [if_neg b] at g
    obtain ⟨key, ζ, g₁, g₂, g₃⟩ := g
    rw [if_neg (by simp [a, b]), among_held a]
    refine sat_bind.2 ((gives_ora g₁).sat (sat_map.2 ((gives_ora g₂).sat ⟨?_, rfl⟩)))
    simp only [Runs.own, if_pos a, g₃, Deal.heldBy]
    rw [sum_congr rfl fun U o => if_neg fun c => disjoint_left.1 (mem_filter.1 o).2 c a]
  · rw [if_pos (.inl a)]; exact sat_pure.2 ⟨by simp [Runs.own, a], rfl⟩
/-- The secrets after step 5, for the view `t`, the noise `ψ` and the commitment `d`. -/
def Committed (κ : Party Γ.ρ → Party Γ.ρ → Shared32) (m : Runs.Made Γ.ρ) (i : Party Γ.ρ) (t : Trail Γ.ρ) (ψ : Pair) (d : Dig) (s : Secrets Γ.ρ)
    (T : Whole Γ) : Prop :=
  s.key = Runs.own m.d i ∧ (s.pair = fun l => m.K (min i l) (max i l)) ∧ five T (.commit i t s.part s.fresh) = some d ∧
  ∃ r : Party Γ.ρ → Part, (∀ l ≠ i, Masked κ (t.step 1) i l (r l) T) ∧ s.part = trim Γ.ρ
    ((modPair (∑ U with Deals i U, m.d.piece U + ψ), image m.a.2 (∑ U with Deals i U, m.d.piece U)) + signed univ i r)
theorem Committed.mono {t ψ d s} (h : Committed κ m i t ψ d s T) (e : Runs.Keeps T T') : Committed κ m i t ψ d s T' :=
  let ⟨a, b, c, r, d, f⟩ := h; ⟨a, b, five_keeps e _ _ c, r, fun l n => (d l n).mono e, f⟩
theorem via_commit {t v b} (h : Runs.Holds v b x m (five u.2.2)) (seeds : s.1.seeds = Runs.held x i) (link : Linked κ i u.1) :
    Via (low (seat K bad i es sigs)) (operate₅ test i 0 (.commit t m.salt m.a.2) s) u (ownNoise Γ.ρ) fun ψ r u' =>
      Committed κ m i t ψ r.1 r.2.1 u'.2.2 := by
  rw [operate₅, seeds]
  refine (gives_across (v := (m.d.heldBy i).piece) fun U => ?_).via ?_
  · unfold Runs.held Deal.heldBy; dsimp only; split
    exacts [sat_pure.2 ⟨rfl, rfl⟩, gives_ora (h.piece U)]
  have groups := gives_across (gives_group (c := seat K bad i es sigs) (i := i) h)
  refine groups.via ((gives_each (v := fun l => m.K (min i l) (max i l)) fun l => gives_ora ?_).via ?_)
  · rw [among_held (mem_insert_self ..), show ({i, l} : Finset _) = {min i l, max i l} by rcases le_total i l with c | c <;> simp [c, pair_comm]]
    exact h.pair ..
  refine via_draw fun ψ => sat_bind.2 ((sat_each (fun u => Linked κ i u.1) (fun l y u => l ≠ i → Masked κ (t.step 1) i l y u.2.2)
    (fun l w link => ?_) link).mono fun r w' c => sat_bind.2 (sat_sample fun fresh => sat_map.2 (sat_holds.mono fun d w'' e =>
        ⟨rfl, rfl, e.1, r, fun l n => (c.2 l n).mono e.2.1, ?_⟩)))
  · split
    · next n => exact (sat_mask (ne_of_mem_erase n) link).mono fun _ _ a => ⟨a.1 ▸ link, fun _ => a.2.2, fun _ _ _ c n => (c n).mono a.2.1⟩
    · next n => exact sat_pure.2 ⟨link, fun c => (n (by simp [c])).elim, fun _ _ _ => id⟩
  · simp only [Deal.heldBy]
    rw [sum_congr rfl fun U o => if_neg (deals_not_mem (mem_filter.1 o).2)]
theorem fifth_step (sure : K.Sure) (lt : Γ.ρ.T < Γ.ρ.N) (h : Opened K e₁ e₂ e₃ e₄ sec W κ x r z)
    (holds : Runs.Holds e₁ (fun l => (e₄ l).bytes) x m (five z.2)) :
    Via (net (model₆ π test R₀ Qa Qs Qr)) (next r) z (each Γ.ρ.N fun _ => ownNoise Γ.ρ)
      fun ψ r y => ∃ e₅ sec W, At K [e₁, e₂, e₃, e₄] e₅ sec W r y ∧ Runs.Bound e₁ e₂ e₃ e₄ e₅ sec m.salt (Runs.widen m.drawn ψ) (five y.2) := by
  refine (h.stage.next_via (by simp) (fun i ψ b => Committed κ m i [e₁, e₂, e₃, e₄] ψ b.digest) (fun _ _ _ _ _ _ k c => c.mono k)
    fun i bad ld w g => ?_).mono fun ψ r y ⟨es, sec', W', a, g, _, p⟩ => ?_
  · change Via _ (Prog.serve _ (each _ _ >>= _) _) _ _ _
    rw [serve_seq]
    refine Sat.bind_via (does_oras (c := seat K bad i e₄ fun l => (r l).2)
      (P := fun a u => a = (fun l => (e₁ l).digest, sec i, ld) ∧ Runs.Keeps w.2 u.2.2 ∧ Linked κ i u.1) (z := fun l => .coin l (e₄ l).bytes)
      (fun _ => rfl) (fun d T k c => ⟨?_, k, h.linked i⟩) fun _ => HEq.rfl) ?_
    · exact congrArg (·, sec i, ld) (funext fun l => Option.some.inj ((c l).symm.trans (five_keeps k _ _ (five_keeps g _ _ (h.coins l)))))
    rintro _ w' ⟨rfl, k, link⟩
    have hold := holds.mono fun _ _ e => five_keeps k _ _ (five_keeps g _ _ e)
    dsimp only
    rw [if_pos (by exact fun l => rfl), serve_seq]
    refine Sat.bind_via (does_expand (c := seat K bad i e₄ fun l => (r l).2) (P := fun a w'' => a = ((m.salt, m.a), sec i, ld) ∧ w' = w'')
      hold.salt hold.matrix ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    dsimp only
    rw [serve_seq, op₅, serve_call]
    exact (via_commit hold (h.seeds i) link).bind fun _ _ _ c => does_post sure fun _ => c
  choose key pair commit ρ mask part using p
  refine ⟨es, sec', W', a, five_keeps g.table _ _ holds.salt, five_keeps g.table _ _ holds.matrix, fun i => (key i).trans ?_, pair, commit, ?_⟩
  · refine congrArg (Deal.mk _) (funext fun G => ?_)
    split
    exacts [(update_of_ne (ne_empty_of_mem ‹_›) ..).symm, rfl]
  have zero : ∑ i, signed univ i (ρ i) = 0 := sum_signed univ ρ fun i l => by
    by_cases e : i = l
    exacts [by rw [e], (mask i l (Ne.symm e)).unique (mask l i e)]
  simp only [part, sum_trim]
  rw [sum_add_distrib, zero, add_zero, ← prod_mk_sum, modPair_sum, ← image_sum, sum_add_distrib, sum_dealt lt]
  simp only [Runs.widen, update_self, trim]
  split
  · simp [modPair, modq_zero, Prod.ext_iff]
  · rfl
theorem sixth_step (sure : K.Sure) (h : At K [e₁, e₂, e₃, e₄] e₅ sec W r z) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (next r) z fun r y => ∃ e₆ W, At K [e₁, e₂, e₃, e₄, e₅] e₆ sec W r y ∧ Runs.Keeps z.2 y.2 := by
  refine (h.next (by simp) (fun i _ s _ => s = sec i) (fun _ _ _ _ _ _ => id) fun i bad ld w g =>
    does_post sure fun _ => rfl).mono fun r y ⟨es, sec', W', a, g, _, p⟩ => ?_
  obtain rfl : sec' = _ := funext p
  exact ⟨es, W', a, g.table⟩
theorem seventh_step (sure : K.Sure) (h : At K [e₁, e₂, e₃, e₄, e₅] e₆ sec W r z) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (next r) z fun r y => ∃ e₇ W, At K [e₁, e₂, e₃, e₄, e₅, e₆] e₇ sec W r y ∧ Runs.Keeps z.2 y.2 ∧
      ∀ i, (e₇ i).part = (sec i).part ∧ (e₇ i).bytes = (sec i).fresh := by
  refine (h.next (by simp) (fun i b s _ => s = sec i ∧ b.part = s.part ∧ b.bytes = s.fresh) (fun _ _ _ _ _ _ => id) fun i bad ld w g =>
    does_bind (does_op (sat_pure.2 (does_post sure fun _ => ⟨rfl, rfl, rfl⟩)))).mono fun r y ⟨es, sec', W', a, g, _, p⟩ => ?_
  obtain rfl : sec' = _ := funext fun i => (p i).1
  exact ⟨es, W', a, g.table, fun i => (p i).2⟩
/-- How step 8 ends at party `i`: it signs the identifier if its rests pass, and else it signs nothing. -/
def Ends (K : Keys π) (i : Party Γ.ρ) (X : Ident Γ.ρ) (clear : Prop) (sec : Secrets Γ.ρ) (r : Option (Run Γ.ρ) × Secrets Γ.ρ) (o : Option π.sig.Sig) : Prop :=
  (clear → r.1.bind (·.ident) = some X ∧ r.2 = sec ∧ Valid K i (.inr X) o) ∧ (¬ clear → o = none)
theorem eighth_step (sure : K.Sure) (un : Unweighted Γ.Δ) (h : At K [e₁, e₂, e₃, e₄, e₅, e₆] e₇ sec W r z)
    (b : Runs.Bound e₁ e₂ e₃ e₄ e₅ sec salt y (five z.2)) (shown : ∀ i, (e₇ i).part = (sec i).part ∧ (e₇ i).bytes = (sec i).fresh) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (next r) z fun r' z' => Calm K z' ∧
      ∀ i, Ends K i (identOf e₁ salt y.1 e₇) (Clear Γ.Δ test y.2.1 i) (sec i) ((z'.1.state i).2.1.1 0) (r' i).2 := by
  refine (h.round (L := .pure ()) (by simp) (fun i _ _ r u => Ends K i (identOf e₁ salt y.1 e₇) (Clear Γ.Δ test y.2.1 i) (sec i) r u.1.sig)
    (fun _ _ _ _ _ _ _ _ => id) fun i bad ld w g => Sat.via ?_).sat.mono fun _ _ ⟨_, c⟩ => ⟨c.1.1, fun i => (c.2 i).1.1 ▸ (c.2 i).2⟩
  refine does_bind (c := seat K bad i e₇ fun l => (r l).2) (does_oras
    (z := fun l => .commit l [e₁, e₂, e₃, e₄] (e₇ l).part (e₇ l).bytes) (fun _ => rfl) (fun d T k c => ?_) fun _ => HEq.rfl)
  have old {a v} (e : five z.2 a = some v) : five T a = some v := five_keeps k _ _ (five_keeps g _ _ e)
  dsimp only
  rw [if_pos (by exact fun _ l => Option.some.inj ((c l).symm.trans (by rw [(shown l).1, (shown l).2]; exact old (b.commit l))))]
  refine does_bind (does_expand (old b.salt) (old b.matrix) (does_bind (does_op (sat_pure.2 ?_))))
  dsimp only
  rw [b.key, clear_own un]
  split
  · next clear =>
    exact does_bind (does_op (sat_map.2 (sat_sign sure fun o v => sat_pure.2 ⟨fun _ m => by cases m; rfl, fun _ => ⟨rfl, rfl, v⟩, fun c => (c clear).elim⟩)))
  · next fail => exact sat_pure.2 ⟨nofun, fun c => (fail c).elim, fun _ => rfl⟩

/-! ## The last delivery -/
theorem only_last {n} {s : (scheme₅ Γ test).State} : Only (Fine n) ((scheme₅ Γ test).step i 0 (.inr .last) () s) :=
  only_step (only_elim only_pure fun _ => only_bind (only_each fun _ => only_call trivial) fun _ =>
    only_ite (only_bind (only_call trivial) fun _ => only_pure) only_pure)
/-- If one signature is missing, no party loads a key. -/
theorem last_fails (h : Calm K z) (no : sigs l = none) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (everyone₆ (.inr (.last sigs))) z fun _ y => y.1.shared.live = ∅ := by
  refine (round (Adds fun _ => True) .refl (fun _ _ _ => .trans) (fun _ _ _ _ => True) h.honest (fun _ => lets_last) (fun _ _ _ _ _ _ _ => lets_last)
    (fun _ _ _ _ _ _ => id) fun i bad w _ g => ?_).mono fun _ _ c => (h.next c.1).live
  rw [wired_last, h.secret]
  refine (sat_describe (n := fun _ => True)).bind ?_
  rintro _ w' ⟨rfl, g'⟩
  rw [g.keys, h.keys]
  refine (sat_inner (n := fun _ => True) (P := fun r _ => r.1.1.1 = .quiet) only_last (sat_turn (P := fun y _ _ _ => y = .quiet) ?_)).bind
    fun a _ c => by rw [c.1]; exact sat_pure.2 ⟨g'.trans c.2.1, trivial⟩
  change Does test (seat K bad i _ _) (Option.elim _ _ _) _ _ _
  cases Option.bind _ _
  · exact sat_pure.2 rfl
  refine does_bind (does_checks ?_)
  dsimp only
  rw [if_neg fun c => by have := c l; rw [no] at this; exact this]
  exact sat_pure.2 rfl
/-- The goal of the claim. -/
def Done (g : Config (scheme₆ π test)) : Prop := ∃ x d K, x.k.2 = image x.k.1.2 d.secret ∧ x ∈ g.shared.live ∧
  ∀ i, (g.state i).2.1.2 x = some ((dealt x.k d K i, fun _ => none), 0, fun _ => none)
/-- The state that a party with the secrets `s` loads under `X`. -/
def loading (X : Ident Γ.ρ) (s : Secrets Γ.ρ) : (scheme₃ Γ).State :=
  (((X.k, {}, { key := shift s.key (centredPair X.u), pair := s.pair }), fun _ => none), 0, fun _ => none)
/-- If all parties signed the identifier, all load the key. -/
theorem last_passes {X : Ident Γ.ρ} (h : Calm K z)
    (ends : ∀ i, ((z.1.state i).2.1.1 0).1.bind (·.ident) = some X ∧ ((z.1.state i).2.1.1 0).2 = sec i ∧ Valid K i (.inr X) (sigs i)) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (everyone₆ (.inr (.last sigs))) z fun _ y =>
      ∀ i, X ∈ y.1.shared.live ∧ (y.1.state i).2.1.2 X = some (loading X (sec i)) := by
  refine (round (fun w w' => w'.1.keys = w.1.keys ∧ w.1.live ⊆ w'.1.live) (fun _ => ⟨rfl, le_rfl⟩) (fun _ _ _ a b => ⟨b.1.trans a.1, a.2.trans b.2⟩)
    (fun i _ s w => X ∈ w.1.live ∧ s.1.2 X = some (loading X (sec i))) h.honest (fun _ => lets_last) (fun _ _ _ _ _ _ _ => lets_last)
    (fun _ _ _ _ _ g p => ⟨g.2 p.1, p.2⟩) fun i bad w good g => ?_).mono fun _ _ c => c.2
  rw [wired_last, h.secret]
  refine (sat_describe (n := fun _ => True)).bind ?_
  rintro _ w' ⟨rfl, g'⟩
  rw [g.1, h.keys]
  refine (sat_inner (n := fun _ => True) (P := fun r _ => r.1.1.1 = .loaded X ∧ r.1.2.2 X = some (loading X (sec i))) only_last
    (sat_turn (P := fun y _ ld _ => y = .loaded X ∧ ld X = some (loading X (sec i))) ?_)).bind fun a _ c => ?_
  · change Does test (seat K bad i _ _) (Option.elim _ _ _) _ _ _
    rw [(ends i).1, (ends i).2.1]
    refine does_bind (does_checks ?_)
    dsimp only
    rw [if_pos fun l => (ends l).2.2]
    refine does_bind (does_op (sat_pure.2 (sat_pure.2 ⟨rfl, ?_⟩)))
    change update _ X _ X = _
    rw [update_self, loading]
  · have g'' := g'.trans c.2.1
    rw [c.1.1]
    refine sat_bind.2 (sat_ask₆ (sat_pure.2 (sat_pure.2 ?_)))
    dsimp only
    rw [if_pos ⟨i, rfl, good⟩]
    exact ⟨⟨g''.keys.trans (g.1.trans h.keys), g''.live ▸ Set.subset_insert ..⟩, Set.mem_insert .., c.1.2⟩
/-- Steps 5 to 8 and the last delivery. -/
def later (r : Said₆ π) : Net₆ π test Unit :=
  next r >>= fun r => next r >>= fun r => next r >>= fun r => next r >>= fun r => everyone₆ (.inr (.last fun i => (r i).2)) >>= fun _ => pure ()
theorem relay_eq (a) : relay₆ (π := π) (test := test) a = relayed₆ 3 >>= later := by
  simp only [relay₆, relayed₆, bind_assoc]; rfl
theorem via_later (sure : K.Sure) (lt : Γ.ρ.T < Γ.ρ.N) (un : Unweighted Γ.Δ) (h : Opened K e₁ e₂ e₃ e₄ sec W κ x r z)
    (holds : Runs.Holds e₁ (fun l => (e₄ l).bytes) x m (five z.2)) :
    Via (net (model₆ π test R₀ Qa Qs Qr)) (later r) z (each Γ.ρ.N fun _ => ownNoise Γ.ρ)
      fun ψ _ y => Done y.1 ↔ ∀ i, Clear Γ.Δ test (Runs.widen m.drawn ψ).2.1 i := by
  refine (fifth_step sure lt h holds).bind fun ψ _ _ ⟨e₅, sec, _, a, b⟩ => (sixth_step sure a).bind fun _ _ ⟨e₆, _, a, k⟩ =>
    (seventh_step sure a).bind fun _ _ ⟨e₇, _, a, k', c⟩ => ?_
  replace b := (b.mono (five_keeps k)).mono (five_keeps k')
  generalize Runs.widen m.drawn ψ = y at b ⊢
  refine (eighth_step sure un a b c).bind fun r z ⟨calm, ends⟩ => sat_bind.2 ?_
  by_cases clear : ∀ i, Clear Γ.Δ test y.2.1 i
  · refine (last_passes calm fun i => (ends i).1 (clear i)).mono fun _ _ p => sat_pure.2 (iff_of_true ?_ clear)
    have sum : ∑ l, trim Γ.ρ (e₇ l).part = _ := (sum_congr rfl fun l _ => by rw [(c l).1]).trans b.sum
    refine ⟨_, shift y.2.1 (centredPair (identOf e₁ m.salt y.1 e₇).u - y.2.1.estimate ∅), y.2.2, ?_, (p ⟨0, by omega⟩).1, fun i => ?_⟩
    · simp only [identOf, sum, Deal.secret, shift, update_self, add_sub_cancel, image_sub]
    · rw [(p i).2, loading, b.key, b.pair, shift_own, dealt]
  · obtain ⟨l, no⟩ := not_forall.1 clear
    exact (last_fails calm ((ends l).2 no)).mono fun _ _ e => sat_pure.2 (iff_of_false (fun ⟨_, _, _, _, c, _⟩ => by simp [e] at c) clear)

end Glaze.Game.Generated.WireRuns
