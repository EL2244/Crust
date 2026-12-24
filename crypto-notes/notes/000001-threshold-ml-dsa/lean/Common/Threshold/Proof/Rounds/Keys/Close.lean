import Common.Threshold.Proof.Rounds.Keys.Move
/-! # The toy of keys: how a session ends -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash G → F}
variable {s : ℕ} {l : List (Rec Φ)} {t : Task (types F G N)} {e : Entries F G N} {moved : Holding (types F G N) → Prop}
  {k k' : Book F G N} {u : Post Φ} {c : State Φ} {z : Spot Φ} {j : Fin N} {v : Verdict (types F G N)} {mobile : Prop}
  {rule : Log (scheme Φ .none) → Fin N → ℕ → Command (types F G N) ⊕ In G N → Prop}

theorem Inv.within (h : Inv s k u l c) : Within s l k.entry (Moved l) (u, [], c) := ⟨h.net, h.set, h.core, nofun, nofun⟩
/-- The run of the next session has not begun. -/
theorem Inv.blank (h : Inv s k u l c) (n : ¬ c.log.Corrupt j) : (c.state j).view (here s l) = none := by
  refine (h.net.blank n ?_).1
  cases q : (c.state j).job (here s l) with
  | none => rfl
  | some y =>
    obtain ⟨f, hf, -, e⟩ : ∃ f ∈ l.flatMap (·.frames), f.card = j ∧ f.input = (here s l, .inl y) :=
      (h.set.1.started j _ y here_link ((h.net.sound j n).job _ _ q)).elim id fun ⟨_, p⟩ => h.set.2 _ _ p
    have := h.runs f hf
    rw [e] at this; simp at this
theorem Inv.first (h : Inv s k u l c) : ∀ f ∈ seen l (u, [], c), f.input.1 = here s l → f.input.2.isRight := fun f hf q => by
  have := h.runs f hf
  rw [q] at this; simp at this
theorem Inv.close (h : Inv s k u l c) (w : Within s l k'.entry moved z) (gr : Grow c z.2.2) (count : k'.count = k.count + 1)
    (hm : ∀ x, moved x → Moved (closing t l v z) x) (entry : ∀ h x C D, k'.entry h = some (x, C, D) → C 0 = h.key ∧ D ⊆ h.com.parties)
    (lst : ∀ h, (k'.entry h).map (fun e => (e.1, e.2.2)) = Keys.listed s (history (closing t l v z)) h)
    (fine : Fine ⟨t, z.2.1, v⟩ z.2.2.log (Auth (seen l z))) : Inv s k' z.1 (closing t l v z) z.2.2 := by
  refine ⟨w.net, w.set, by rw [count, h.count]; rfl, fun f hf => ?_, w.core.mono hm (fun _ => id) fun _ _ => id, entry, lst,
    fun r hr => ?_⟩
  · rcases List.mem_append.1 (show f ∈ seen l z from hf) with hf | hf
    · rw [w.runs f hf]; simp
    · exact (h.runs f hf).trans (Nat.lt_succ_self _)
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact fine
    · exact (h.fine r hr).suffix gr.log fun _ a => a.sub fun _ => List.mem_append_right _
theorem moved_cons {x} (r : Rec Φ) : Moved l x → Moved (r :: l) x := fun ⟨q, a, b⟩ => ⟨q, List.mem_cons_of_mem _ a, b⟩
theorem Inv.same (h : Inv s k u l c) (w : Within s l k.entry (Moved l) z) (gr : Grow c z.2.2) (key : v.key = none) :
    Inv s { k with count := k.count + 1 } z.1 (closing t l v z) z.2.2 :=
  h.close w gr rfl (fun _ => moved_cons _) h.entry (fun x => (h.listed x).trans (by simp [Keys.listed, key])) fun _ _ q => by
    rw [key] at q; cases q
theorem Within.put (w : Within s l e moved z) {h x C D} (p : ∀ j ∈ D, Fair l z j → Holder s z.2.2 j h x C ∧ z.1 j = none) :
    Within s l (update e h (some (x, C, D))) moved z := by
  refine ⟨w.net, w.set, ⟨fun h' x' C' D' j q m a n => ?_, w.core.erased, fun j run h' a v lk au n q o => ?_⟩, w.runs, w.mail⟩
  · by_cases hh : h' = h
    · subst hh; rw [update_self] at q; cases q; exact (p j m ⟨n, a⟩).1
    · exact w.core.holder h' x' C' D' j (by rwa [update_of_ne hh] at q) m a n
  · refine (w.core.stale j run h' a v lk au n q o).imp_right fun r C' D' q' m => ?_
    by_cases hh : h' = h
    · subst hh; rw [update_self] at q'; cases q'; rw [(p j m ⟨n, au⟩).2] at q; cases q
    · exact r C' D' (by rwa [update_of_ne hh] at q') m
theorem Within.drop (w : Within s l e moved z) (h) : Within s l (update e h none) (fun x => moved x ∨ x = h) z := by
  have sub : ∀ h' x, update e h none h' = some x → e h' = some x := fun h' x q => by
    by_cases hh : h' = h
    · subst hh; rw [update_self] at q; cases q
    · rwa [update_of_ne hh] at q
  exact ⟨w.net, w.set, ⟨fun h' x C D j q => w.core.holder h' x C D j (sub _ _ q), fun j r h' a b n => .inl (w.core.erased j r h' a b n),
    fun j run h' a v lk au n q o => (w.core.stale j run h' a v lk au n q o).imp .inl fun r C D q' => r C D (sub _ _ q')⟩, w.runs, w.mail⟩

variable (g s l t mobile rule) in
/-- What holds at the end of a session. -/
def Ends (x : Verdict (types F G N) × Book F G N) (z : Spot Φ) : Prop :=
  Inv s x.2 z.1 (closing t l x.1 z) z.2.2 ∧ (t.Safe (model Φ .none mobile rule) z.2.2.log → AllFair l z →
    (∀ f ∈ x.1.found, (Lead Φ).Stands s z.2.2.log ⟨t, z.2.1, x.1⟩ l 2 f ∧
      ((∃ h P m, t = .sign h P m) → (Lead Φ).Stands s z.2.2.log ⟨t, z.2.1, x.1⟩ l 1 f)) ∧
    ((Lead Φ).Due () t → t.Has {} → x.1.found = [] →
      Sure g ((Lead Φ).done s (model Φ .none mobile rule) z.2.2.log ⟨t, z.2.1, x.1⟩ l)))
theorem allFair_of (a : Authentic z.2.2.log (closing t l v z)) : AllFair l z := fun _ n => ⟨n, auth_of a n⟩
theorem Blamed.stands {S Ex n f} (b : Blamed z S Ex n f) (sub : S ⊆ t.parties)
    (ex : ∀ j ∈ S, Ex j → ¬ (Lead Φ).Able s z.2.2.log ⟨t, z.2.1, v⟩ l j) : (Lead Φ).Stands s z.2.2.log ⟨t, z.2.1, v⟩ l n f := by
  obtain ⟨a, b, j, hj, p⟩ := b
  exact ⟨a.trans sub, b, j, hj, p.imp (fun q cl => (clean_iff _ _).1 cl q) fun q => ⟨q.1, fun rd =>
    q.2.elim (fun m => rd.2 (.inl m)) fun e => ex j (a hj) e rd.1⟩⟩
theorem Blamed.mono {S Ex n n' f} (b : Blamed z S Ex n f) (h : n ≤ n') : Blamed z S Ex n' f := ⟨b.1, b.2.1.trans h, b.2.2⟩
/-- A move by another coordinator excuses the party. -/
theorem gone_unable {r : Rec Φ} {x} (o : x ∈ r.task.old) (m : j ∈ x.2) (q : Gone s c j x.1) : ¬ (Lead Φ).Able s c.log r l j := by
  obtain ⟨run, new, a, p, st, -, ⟨mem, pos⟩, n⟩ := q
  refine fun h => h.2.2 ⟨?_, x, o, m, new, a, ⟨j, run, mem, p, st⟩, pos, n⟩
  obtain ⟨o', n', st⟩ := st
  exact ⟨j, run, _, o', n', p, st⟩
theorem safe_pos {w} (h : t.Safe (model Φ .none mobile rule) w) {x} (o : x ∈ t.old) : 0 < x.1.com.T :=
  (Nat.zero_le _).trans_lt (h.2.2 x o).1.1
theorem sure_pure {P : Prop} (h : P) : Sure g (pure P : Prog (Hash G) (fun _ => F) Prop) := fun b hb => by
  obtain rfl : b = P := by simpa using hb
  exact h
theorem plan_shape {y D} {h : Holding (types F G N)} {k} (p : plan y = some (D, h.com, k)) (q : ∀ X ∈ k, h.key = X) :
    ∃ a, y = .keygen h.com a ∨ ∃ c', y = .reshare ⟨h.key, c'⟩ h.com a := by
  cases y <;> simp only [plan, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at p
  · exact ⟨_, .inl (by rw [p.2.1])⟩
  · rename_i h' _ a
    exact ⟨a, .inr ⟨h'.com, by rw [← p.2.1, q h'.key (p.2.2 ▸ rfl)]⟩⟩
/-- The rule for sessions that use the book's entry. -/
theorem leads_using (i : Inv s k u l c) {M : Model (scheme Φ .none)} {h P} (o : t.old = some (h, P)) (na : ∀ h P x, t ≠ .adopt h P x) {p}
    (use : ∀ old C, h.com.T ≤ #P → (∀ j ∈ P, ∃ D, k.entry h = some (old, C, D) ∧ j ∈ D) →
      Leads g (Lead Φ) s M t l (p old C) (u, [], c) (Ends g s l t mobile rule)) :
    Leads g (Lead Φ) s M t l (using' { k with count := k.count + 1 } h P p) (u, [], c) (Ends g s l t mobile rule) := by
  unfold using'
  dsimp only
  split_ifs with q
  · refine use _ _ q.2 fun j hj => ?_
    cases e : k.entry h with
    | none => have := q.1 hj; simp [e] at this
    | some x => exact ⟨x.2.2, rfl, by simpa [e] using q.1 hj⟩
  · refine ⟨i.same i.within .refl rfl, fun _ af => ⟨fun f hf => ?_, fun _ hs nil => (q ⟨?_, by simpa using hs.1 _ o⟩).elim⟩⟩
    · have b : Blamed (u, [], c) P (· ∉ ((k.entry h).getD (0, 0, ∅)).2.2) 1 f :=
        blamed_silent one_pos sdiff_subset (fun j hj _ _ => (mem_sdiff.1 hj).2) f hf
      have sub : P ⊆ t.parties := by simp [Task.parties, o]
      have ex : ∀ j ∈ P, j ∉ ((k.entry h).getD (0, 0, ∅)).2.2 → ¬ (Lead Φ).Able s c.log
          ⟨t, [], { found := silent (P \ ((k.entry h).getD (0, 0, ∅)).2.2) }⟩ l j := fun j hj n a => by
        have := a.2.1 _ o hj
        obtain ⟨x, hx, m⟩ := listed_of_holds (s := s) i.fine (fun j n => (af j n).2) (h := h) (j := j) (by
          unfold Record.Had at this
          split at this
          · exact absurd ‹_› (na _ _ _)
          · exact this)
        rw [← i.listed, Option.mem_def, Option.map_eq_some_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact n (by rw [hy]; exact m)
      exact ⟨(b.mono one_le_two).stands sub ex, fun _ => b.stands sub ex⟩
    · exact sdiff_eq_empty_iff_subset.1 (silent_nil.1 nil)
end Common.Threshold.Rounds.Keys
