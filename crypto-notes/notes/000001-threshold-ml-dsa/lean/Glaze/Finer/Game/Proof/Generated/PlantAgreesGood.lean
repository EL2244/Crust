import Glaze.Finer.Game.Proof.Generated.PlantAgreesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesGood` for cells of 11 bits and more signers.
/-! # Calls in order: single changes keep the invariant -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {w : Log (scheme₅ Γ test)} {st : Party Γ.ρ → ℕ → Option (Run Γ.ρ)} {m m' : Mach Γ R}
  {i : Party Γ.ρ} {run : ℕ} {v : Entries Γ.ρ}

/-! ## Tables, logs and runs -/
section
variable {α β : Type} [DecidableEq α] {f : α → Option β} {a a' : α} {b b' : β}
theorem upd_some (free : f a = none) (h : f a' = some b') : update f a (some b) a' = some b' := by
  rw [update_of_ne (by rintro rfl; simp [free] at h), h]
theorem upd_ne_none (h : f a' ≠ none) : update f a (some b) a' ≠ none := by
  by_cases e : a' = a
  · subst e; simp
  · rwa [update_of_ne e]
theorem of_upd {o : Option β} (h : update f a o a' ≠ none) : a' = a ∨ f a' ≠ none := by
  by_cases e : a' = a
  · exact .inl e
  · exact .inr (by rwa [update_of_ne e] at h)
theorem of_upd_some (h : update f a (some b) a' = some b') : a' = a ∧ b' = b ∨ f a' = some b' := by
  by_cases e : a' = a
  · subst e; exact .inl ⟨rfl, by simpa [eq_comm] using h⟩
  · exact .inr (by rwa [update_of_ne e] at h)
end
theorem mem_move {r' : Option (Run Γ.ρ)} {l run' r} (h : r ∈ update st i (update (st i) run r') l run') :
    l = i ∧ run' = run ∧ r ∈ r' ∨ r ∈ st l run' := by
  by_cases e : l = i
  · subst e
    rw [update_self] at h
    by_cases e' : run' = run
    · subst e'; rw [update_self] at h; exact .inl ⟨rfl, rfl, h⟩
    · rw [update_of_ne e'] at h; exact .inr h
  · rw [update_of_ne e] at h; exact .inr h
theorem Found.mono {y} (h : Found m v y) (t : ∀ z a, m.table z = some a → m'.table z = some a) (c : m'.coins v = m.coins v) : Found m' v y := by
  unfold Found; rw [c]; exact ⟨t _ _ h.1, t _ _ h.2⟩
theorem Found.unique {y y'} (h : Found m v y) (h' : Found m v y') : y = y' := by
  obtain ⟨a, b, c⟩ := y; obtain ⟨a', b', c'⟩ := y'
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h.1.symm.trans h'.1
  obtain rfl : c = c' := by simpa using h.2.symm.trans h'.2
  rfl
theorem settled_congr {x} (h : m.Settled C x) (s : ∀ l, m'.shown (x.first, l) = m.shown (x.first, l)) (e : m'.echo x.first = m.echo x.first)
    (d : m'.seed x.first = m.seed x.first) : m'.Settled C x := by
  refine ⟨fun l hl => s l ▸ h.1 l hl, h.2.trans ?_⟩
  simp only [Mach.ident, s, e, d]
theorem mem_signing {x y l} : y ∈ (signing m i x).board.signed l ↔ y ∈ m.board.signed l ∨ l = i ∧ y = x := by
  by_cases e : l = i
  · subst e; simp [signing, or_comm]
  · simp [signing, e]
theorem opening_add (e) : opening w ⊆ opening (w.add e) := ((List.sublist_cons_self _ _).filterMap _).subset
theorem mem_numbered : v ∈ numbered w ↔ (∃ i, (i, v) ∈ opening w) ∧ ∀ i, ¬ w.Corrupt i → (i, v) ∈ opening w := by
  simp only [numbered, mem_filter, List.mem_toFinset, List.mem_map, Prod.exists, exists_eq_right]
  refine Iff.of_eq (congrArg (fun l : List (Party Γ.ρ × Entries Γ.ρ) => (∃ i, (i, v) ∈ l) ∧ ∀ i, ¬ w.Corrupt i → (i, v) ∈ l)
    (List.filterMap_congr fun e _ => ?_))
  rcases e with ⟨i, run, x, _ | (⟨t, b⟩ | x) | _ | _, ns⟩ | i <;> rfl
theorem corrupt_add {l x y ns} : (w.add (.step i run x y ns)).Corrupt l ↔ w.Corrupt l := by simp [Log.Corrupt, Log.add]
theorem started_add {l run' t} (e) (h : w.Started l run' t) : (w.add e).Started l run' t :=
  let ⟨o, n, h⟩ := h; ⟨o, n, List.mem_cons_of_mem _ h⟩

theorem good_start : Good C (⟨(), C.toList.map .corrupt⟩ : Log (scheme₅ Γ test)) (fun _ _ => none) ({} : Mach Γ R) where
  corrupt i := by simp [Log.Corrupt]
  tosses _ := Nat.zero_le _
  started _ _ h := (h rfl).elim
  owner _ _ _ h := nomatch h
  first _ _ _ h := nomatch h
  owned _ _ _ h := nomatch h
  endorsed _ _ _ h := nomatch h
  dealt _ _ _ h := nomatch h
  ident _ _ _ h := nomatch h
  said _ _ _ _ h := h.elim
  once _ _ _ _ _ _ h := h.elim
  said₂ _ _ _ _ h := h.elim
  said₃ _ _ _ _ h := h.elim
  said₄ _ _ _ _ h := h.elim
  said₆ _ _ _ _ h := h.elim
  ids _ _ _ h := h.elim
  got _ _ h := (h rfl).elim
  opened _ _ h := (h rfl).elim
  made _ _ _ _ h := nomatch h
  shown _ _ h := (h rfl).elim
  keys _ _ h := (h rfl).elim
  number _ h := (h rfl).elim
  count := ⟨∅, le_rfl, fun _ h => by simp at h⟩
  full _ i hi h := (h i hi rfl).elim
  echo _ _ h := nomatch h
  logs x := by simp [under, List.filterMap_map]
  approved _ _ _ _ := fun ⟨_, _, h⟩ => nomatch h
theorem ok_start : Ok C ({} : Mach Γ R) := by
  refine ⟨id, fun z _ _ h => ?_, fun _ _ _ h => (h rfl).elim, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  cases z <;> exact nomatch h
theorem numbered_add (w : Log (scheme₅ Γ test)) (i run x y ns) : numbered w ⊆ numbered (w.add (.step i run x y ns)) := fun v hv => by
  rw [mem_numbered] at hv ⊢
  exact ⟨hv.1.imp fun _ h => opening_add _ h, fun l hl => opening_add _ (hv.2 l fun c => hl (corrupt_add.2 c))⟩
namespace Good
theorem frame (h : Good C w st m) (f : Frame m m') : Good C w st m' := by
  obtain ⟨t, T, ⟨sg, ml, mk, cs⟩, s, k, hb, hk, rfl⟩ := f
  obtain rfl : sg = m.board.signed := hb
  have sd {v} (a : Seeded m v) : Seeded { m with table := T, board := ⟨m.board.signed, ml, mk, cs⟩, secrets := s, keys := k } v :=
    ⟨a.1, a.2.mono t rfl⟩
  exact { h with
    said₂ := fun l hl u b a e => let ⟨s, p, q⟩ := h.said₂ l hl u b a e; ⟨s, p, fun U hU => let ⟨x, c, d⟩ := q U hU; ⟨x, c, t _ _ d⟩⟩
    ids := fun l hl x a => let ⟨p, q, r⟩ := h.ids l hl x a; ⟨p, sd q, r⟩
    made := fun v l u d a => let ⟨p, q, r⟩ := h.made v l u d a; ⟨p, sd q, r⟩
    keys := fun l x a => h.keys l x fun e => a ((hk l x).2 e) }
theorem logged (h : Good C w st m) (i run x y ns) (L : Ident Γ.ρ → List (Event (scheme₃ Γ)))
    (logs : ∀ x', (under x' (w.add (.step i run x y ns))).events = (L x').filter isMessage)
    (approved : ∀ x' l run' t o n, .step l run' (.inl t) o n ∈ L x' → .step l run' (.inl t) o n ∈ m.logs x' ∨
      ∃ q, t = .sign (plainRequest q) ∧ (w.add (.step i run x y ns)).Started l run' (.sign q)) :
    Good C (w.add (.step i run x y ns)) st { m with logs := L } :=
  { h with
    corrupt := fun l => corrupt_add.trans (h.corrupt l)
    tosses := fun l => (h.tosses l).trans (List.sublist_cons_self _ _).countP_le
    started := fun l run' a => (h.started l run' a).imp fun _ => started_add _
    opened := fun v l a => let ⟨p, q, r⟩ := h.opened v l a; ⟨p, q, opening_add _ r⟩
    logs := logs
    approved := fun x' l run' t ⟨o, n, a⟩ => (approved x' l run' t o n a).elim
      (fun a => (h.approved x' l run' t ⟨o, n, a⟩).imp fun _ b => ⟨b.1, started_add _ b.2⟩) id }
theorem note (h : Good C w st m) (i run x y ns) (q : ∀ x', (under x' (w.add (.step i run x y ns))).events = (under x' w).events) :
    Good C (w.add (.step i run x y ns)) st m :=
  h.logged i run x y ns m.logs (fun x' => (q x').trans (h.logs x')) fun _ _ _ _ _ _ => .inl
theorem move (h : Good C w st m) (r' : Option (Run Γ.ρ))
    (grow : ∀ v, m.owner (v, i) = some run → ∀ r₁ ∈ r', r₁.trail ≠ [] ∧ ∃ r ∈ st i run, r.trail.length ≤ r₁.trail.length)
    (new : ∀ r ∈ r', (r.trail = [] → m.sent (i, run) = some r.own.digest) ∧ (r.trail ≠ [] → m.owner (r.trail.step 1, i) = some run) ∧
      Endorsed m.board.signed r.trail ∧ (r.dealt → r.trail.length = 1) ∧ ∀ x ∈ r.ident, x.first = r.trail.step 1 ∧ r.trail.length = 7) :
    Good C w (update st i (update (st i) run r')) m := by
  have reach {v l k} : Reached m.owner st v l k → Reached m.owner (update st i (update (st i) run r')) v l k := fun ⟨run', o, a⟩ =>
    ⟨run', o, fun r hr => by
      obtain ⟨rfl, rfl, h'⟩ | h' := mem_move hr
      · obtain ⟨-, r₀, h₀, le⟩ := grow v o r h'; exact (a r₀ h₀).trans le
      · exact a r h'⟩
  exact { h with
    owner := fun v l run' o => ⟨(h.owner v l run' o).1, fun r hr => by
      obtain ⟨rfl, rfl, h'⟩ | h' := mem_move hr
      exacts [(grow v o r h').1, (h.owner v l run' o).2 r h']⟩
    first := fun l run' r hr => by obtain ⟨rfl, rfl, h'⟩ | h' := mem_move hr; exacts [(new r h').1, h.first l run' r h']
    owned := fun l run' r hr => by obtain ⟨rfl, rfl, h'⟩ | h' := mem_move hr; exacts [(new r h').2.1, h.owned l run' r h']
    endorsed := fun l run' r hr => by obtain ⟨rfl, rfl, h'⟩ | h' := mem_move hr; exacts [(new r h').2.2.1, h.endorsed l run' r h']
    dealt := fun l run' r hr => by obtain ⟨rfl, rfl, h'⟩ | h' := mem_move hr; exacts [(new r h').2.2.2.1, h.dealt l run' r h']
    ident := fun l run' r hr => by obtain ⟨rfl, rfl, h'⟩ | h' := mem_move hr; exacts [(new r h').2.2.2.2, h.ident l run' r h']
    said := fun l hl t b a e => reach (h.said l hl t b a e)
    got := fun v l a => reach (h.got v l a)
    opened := fun v l a => let ⟨p, q, r⟩ := h.opened v l a; ⟨p, reach q, r⟩
    made := fun v l t d a => let ⟨p, q⟩ := h.made v l t d a; ⟨reach p, q⟩
    shown := fun v l a => let ⟨p, q⟩ := h.shown v l a; ⟨reach p, q⟩
    keys := fun l x a => reach (h.keys l x a) }
theorem toss (h : Good C w st m) (free : m.sent (i, run) = none)
    (count : m.tosses i < w.events.countP (isStart i)) (start : ∃ t, w.Started i run t) (d) :
    Good C w st (m.after (.act i run .toss) d) := by
  show Good C w st { m with tosses := update m.tosses i (m.tosses i + 1), sent := update m.sent (i, run) (some d) }
  exact { h with
    tosses := fun l => by
      by_cases e : l = i
      · subst e; exact (update_self l (m.tosses l + 1) m.tosses).le.trans count
      · exact (update_of_ne e _ _).le.trans (h.tosses l)
    started := fun l run' a => by
      obtain e | a := of_upd a
      · cases e; exact start
      · exact h.started l run' a
    owner := fun v l run' o => ⟨upd_some free (h.owner v l run' o).1, (h.owner v l run' o).2⟩
    first := fun l run' r hr e => upd_some free (h.first l run' r hr e) }
theorem deal (h : Good C w st m) {r} (hr : st i run = some r) (nil : r.trail = []) (free : m.owner (v, i) = none)
    (sent : m.sent (i, run) = some (v i).digest) (signed : ∀ l, .inl ([], v l) ∈ m.board.signed l) (a) :
    Good C w (update st i (update (st i) run (some { r with trail := [v], dealt := true }))) (m.after (.act i run (.deal v)) a) := by
  show Good C w _ { m with owner := update m.owner (v, i) (some run) }
  have reach {v' l k} : Reached m.owner st v' l k → Reached (update m.owner (v, i) (some run))
      (update st i (update (st i) run (some { r with trail := [v], dealt := true }))) v' l k := fun ⟨run', o, a⟩ =>
    ⟨run', upd_some free o, fun r₁ h₁ => by
      obtain ⟨rfl, rfl, -⟩ | h₁ := mem_move h₁
      exacts [((h.owner v' l run' o).2 r hr nil).elim, a r₁ h₁]⟩
  exact { h with
    owner := fun v' l run' o => by
      obtain ⟨e, rfl⟩ | o := of_upd_some o
      · cases e
        refine ⟨sent, fun r₁ h₁ => ?_⟩
        rw [update_self, update_self] at h₁; cases h₁; exact List.cons_ne_nil _ _
      · refine ⟨(h.owner v' l run' o).1, fun r₁ h₁ => ?_⟩
        obtain ⟨rfl, rfl, h₂⟩ | h₁ := mem_move h₁
        · cases h₂; exact List.cons_ne_nil _ _
        · exact (h.owner v' l run' o).2 r₁ h₁
    first := fun l run' r₁ h₁ => by
      obtain ⟨rfl, rfl, h₂⟩ | h₁ := mem_move h₁
      · cases h₂; exact fun e => nomatch e
      · exact h.first l run' r₁ h₁
    owned := fun l run' r₁ h₁ e => by
      obtain ⟨rfl, rfl, h₂⟩ | h₁ := mem_move h₁
      · cases h₂; exact update_self ..
      · exact upd_some free (h.owned l run' r₁ h₁ e)
    endorsed := fun l run' r₁ h₁ => by
      obtain ⟨rfl, rfl, h₂⟩ | h₁ := mem_move h₁
      · cases h₂
        intro s hs l'
        obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
        exact signed l'
      · exact h.endorsed l run' r₁ h₁
    dealt := fun l run' r₁ h₁ => by
      obtain ⟨rfl, rfl, h₂⟩ | h₁ := mem_move h₁
      · cases h₂; exact fun _ => rfl
      · exact h.dealt l run' r₁ h₁
    ident := fun l run' r₁ h₁ => by
      obtain ⟨rfl, rfl, h₂⟩ | h₁ := mem_move h₁
      · cases h₂
        intro x hx
        have := (h.ident l run' r hr x hx).2
        simp [nil] at this
      · exact h.ident l run' r₁ h₁
    said := fun l hl t b a e => reach (h.said l hl t b a e)
    got := fun v l a => reach (h.got v l a)
    opened := fun v l a => let ⟨p, q, r⟩ := h.opened v l a; ⟨p, reach q, r⟩
    made := fun v l t d a => let ⟨p, q⟩ := h.made v l t d a; ⟨reach p, q⟩
    shown := fun v l a => let ⟨p, q⟩ := h.shown v l a; ⟨reach p, q⟩
    keys := fun l x a => reach (h.keys l x a) }
theorem seeds (h : Good C w st m) (free : m.got (v, i) = none) (reach : Reached m.owner st v i 2) (s) :
    Good C w st { m with got := update m.got (v, i) (some s) } :=
  { h with
    said₂ := fun l hl t b a e => (h.said₂ l hl t b a e).imp fun _ p => ⟨upd_some free p.1, p.2⟩
    got := fun v' l a => by
      obtain e | a := of_upd a
      · cases e; exact reach
      · exact h.got v' l a }
theorem coin (h : Good C w st m) (hi : i ∉ C) (free : m.opened v i = none) (reach : Reached m.owner st v i 3) (log : (i, v) ∈ opening w)
    (room : (∀ l ∉ C, l ≠ i → m.opened v l ≠ none) → m.count < R) (c) :
    Good C w st (numberAt C v { m with opened := update m.opened v (update (m.opened v) i (some c)) }) := by
  generalize ho : update m.opened v (update (m.opened v) i (some c)) = O
  have old {v' l c'} (a : m.opened v' l = some c') : O v' l = some c' := by
    subst ho
    by_cases e : v' = v
    · subst e; rw [update_self]; exact upd_some free a
    · rwa [update_of_ne e]
  have new {v' l} (a : O v' l ≠ none) : v' = v ∧ l = i ∨ m.opened v' l ≠ none := by
    subst ho
    by_cases e : v' = v
    · subst e; rw [update_self] at a; exact (of_upd a).imp_left fun e => ⟨rfl, e⟩
    · rw [update_of_ne e] at a; exact .inr a
  have num : m.number v = none := by
    by_contra a
    obtain ⟨s, e⟩ := h.number v a i hi
    simp [free] at e
  have opened v' l (a : O v' l ≠ none) : l ∉ C ∧ Reached m.owner st v' l 3 ∧ (l, v') ∈ opening w := by
    obtain ⟨rfl, rfl⟩ | a := new a
    exacts [⟨hi, reach, log⟩, h.opened v' l a]
  have full v' (e : v' ≠ v) l (hl : l ∉ C) (a : ∀ l ∉ C, O v' l ≠ none) : m.number v' ≠ none :=
    h.full v' l hl fun l' hl' => (new (a l' hl')).resolve_left fun b => e b.1
  unfold numberAt
  split
  · rename_i hc
    generalize hk : (fun l => (O v l).elim ((anyOf fun c => m.table (.coin l c) = some (v l).digest).getD 0) (·.1)) = K
    have ne {v'} (a : m.number v' ≠ none) : v' ≠ v := by rintro rfl; exact a num
    have sd {v'} (a : Seeded m v') : Seeded
        { m with opened := O, count := m.count + 1, number := update m.number v (some ⟨m.count, hc.2.2⟩), coins := update m.coins v K } v' :=
      ⟨upd_ne_none a.1, a.2.mono (fun _ _ => id) (update_of_ne (ne a.1) _ _)⟩
    exact { h with
      said₃ := fun l hl t b a e => (h.said₃ l hl t b a e).imp fun _ => old
      ids := fun l hl x a => let ⟨p, q, r⟩ := h.ids l hl x a; ⟨p, sd q, r⟩
      opened := opened
      made := fun v' l t d a => let ⟨p, q, r⟩ := h.made v' l t d a
        ⟨p, sd q, fun l' => (r l').trans (congrFun (update_of_ne (ne q.1) K m.coins).symm l')⟩
      number := fun v' a l hl => by
        show ∃ s, O v' l = some (update m.coins v K v' l, s)
        obtain rfl | a := of_upd a
        · obtain ⟨⟨x, s⟩, e⟩ := Option.ne_none_iff_exists'.1 (hc.1 l hl)
          have e : O v' l = some (x, s) := e
          exact ⟨s, by rw [update_self, ← hk]; simp [e]⟩
        · rw [update_of_ne (ne a)]; exact (h.number v' a l hl).imp fun _ => old
      count := by
        obtain ⟨s, le, a⟩ := h.count
        refine ⟨insert v s, ?_, fun v' hv => ?_⟩
        · rw [card_insert_of_notMem fun b => a v b num]; exact Nat.succ_le_succ le
        · obtain rfl | hv := mem_insert.1 hv
          · show update m.number _ _ _ ≠ none
            simp
          · exact upd_ne_none (a v' hv)
      full := fun v' l hl a => by
        show update m.number _ _ _ ≠ none
        by_cases e : v' = v
        · subst e; simp
        · exact upd_ne_none (full v' e l hl a) }
  · rename_i hc
    exact { h with
      said₃ := fun l hl t b a e => (h.said₃ l hl t b a e).imp fun _ => old
      opened := opened
      number := fun v' a l hl => (h.number v' a l hl).imp fun _ => old
      full := fun v' l hl a => by
        by_cases e : v' = v
        · subst e
          exact (hc ⟨a, num, room fun l' hl' ne => (new (a l' hl')).resolve_left fun b => ne b.2⟩).elim
        · exact full v' e l hl a }
theorem seed (h : Good C w st m) {y} (found : Found m v y) : Good C w st { m with seed := update m.seed v y } := by
  have same {v'} (a : Seeded m v') : update m.seed v y v' = m.seed v' := by
    by_cases e : v' = v
    · subst e; rw [update_self]; exact found.unique a.2
    · exact update_of_ne e _ _
  have sd {v'} (a : Seeded m v') : Seeded { m with seed := update m.seed v y } v' :=
    ⟨a.1, show Found m v' (update m.seed v y v') from (same a).symm ▸ a.2⟩
  exact { h with
    ids := fun l hl x a => let ⟨p, q, r⟩ := h.ids l hl x a; ⟨settled_congr p (fun _ => rfl) rfl (same q), sd q, r⟩
    made := fun v l u d a => let ⟨p, q, r⟩ := h.made v l u d a; ⟨p, sd q, r⟩ }
theorem commit (h : Good C w st m) (free : m.made (v, i) = none) (reach : Reached m.owner st v i 4) (seeded : Seeded m v) {t : Trail Γ.ρ}
    (bytes : ∀ l, (t.step 4 l).bytes = m.coins v l) (d) : Good C w st { m with made := update m.made (v, i) (some (t, d)) } :=
  { h with
    said₄ := fun l hl t b a e => upd_some free (h.said₄ l hl t b a e)
    made := fun v' l t' d' a => by
      obtain ⟨e, e'⟩ | a := of_upd_some a
      · cases e; cases e'; exact ⟨reach, seeded, bytes⟩
      · exact h.made v' l t' d' a }
theorem echoes (h : Good C w st m) (hi : i ∉ C) {t : Trail Γ.ρ} (len : t.length = 6) (free : m.shown (t.step 1, i) = none)
    (reach : Reached m.owner st (t.step 1) i 6) (signed : Endorsed m.board.signed t) (y a) :
    Good C w st { m with
      echo := update m.echo (t.step 1) ((m.echo (t.step 1)).or (some (t.take 5, y))), shown := update m.shown (t.step 1, i) (some a) } :=
  { h with
    said₆ := fun l hl t b a e => upd_some free (h.said₆ l hl t b a e)
    ids := fun l hl x a => by
      obtain ⟨p, q, r⟩ := h.ids l hl x a
      have ne : x.first ≠ t.step 1 := fun e => p.1 i hi (e ▸ free)
      exact ⟨settled_congr p (fun _ => update_of_ne (fun e => ne (Prod.mk.inj e).1) _ _) (update_of_ne ne _ _) rfl, q, r⟩
    shown := fun v l a => by
      have at₁ : update m.echo (t.step 1) ((m.echo (t.step 1)).or (some (t.take 5, y))) (t.step 1) ≠ none := by simp
      obtain e | a := of_upd a
      · cases e; exact ⟨reach, at₁⟩
      · refine ⟨(h.shown v l a).1, ?_⟩
        by_cases e : v = t.step 1
        · subst e; exact at₁
        · exact fun b => (h.shown v l a).2 ((update_of_ne e _ _).symm.trans b)
    echo := fun v e a => by
      by_cases c : v = t.step 1
      · subst c
        have a : (m.echo (t.step 1)).or (some (t.take 5, y)) = some e := (update_self (t.step 1) _ m.echo).symm.trans a
        rcases o : m.echo (t.step 1) with _ | e'
        · rw [o] at a; cases a
          refine ⟨by simp [len], ?_, fun l _ => ⟨_, signed 5 (by omega) l⟩⟩
          rcases t with _ | ⟨x, t⟩ <;> rfl
        · rw [o] at a; cases a; exact h.echo _ _ o
      · exact h.echo v e ((update_of_ne c _ _).symm.trans a) }
theorem opens (h : Good C w st m) (hi : i ∉ C) {t : Trail Γ.ρ} (len : t.length = 6) (free : m.shown (t.step 1, i) = none)
    (reach : Reached m.owner st (t.step 1) i 6) (signed : Endorsed m.board.signed t) (a) :
    Good C w st ((m.before C (.act i run (.open t))).after (.act i run (.open t)) a) :=
  h.echoes hi len free reach signed _ _
theorem tests (h : Good C w st m) (x a) : Good C w st (m.after (.act i run (.test x)) a) := by
  show Good C w st (if a then { m with passed := insert (i, x) m.passed } else m)
  split
  · exact { h with ids := fun l hl x a => let ⟨p, q, r⟩ := h.ids l hl x a; ⟨p, q, Set.mem_insert_of_mem _ r⟩ }
  · exact h
theorem load (h : Good C w st m) {x : Ident Γ.ρ} (reach : Reached m.owner st x.first i 8) (z) :
    Good C w st { m with keys := update m.keys i (update (m.keys i) x (some z)), loaded := insert (i, x) m.loaded } :=
  { h with
    keys := fun l x' a => by
      have a : update m.keys i (update (m.keys i) x (some z)) l x' ≠ none := a
      by_cases e : l = i
      · subst e
        rw [update_self] at a
        obtain rfl | a := of_upd a
        exacts [reach, h.keys l x' a]
      · rw [update_of_ne e] at a; exact h.keys l x' a }
theorem message (h : Good C w st m) (x y) (o : Option (scheme₃ Γ).Out) (ns) :
    Good C (w.add (.step i run (.inr (.session x y)) (o.elim .quiet .inner) ns)) st (m.after (.act i run (.session x (.inr y))) o) := by
  rcases o with _ | o
  · exact h.note _ _ _ _ _ fun _ => rfl
  · refine h.logged _ _ _ _ _ (update m.logs x (.step i run (.inr y) o [] :: m.logs x)) (fun x' => ?_) fun x' l run' t o' n a => .inl ?_
    · have := h.logs x'
      by_cases e : x' = x
      · subst e; simpa [under, Log.add, List.filter_cons, isMessage] using this
      · simpa [under, Log.add, e, Ne.symm e] using this
    · by_cases e : x' = x
      · subst e; simpa using a
      · rwa [update_of_ne e] at a
theorem approve (h : Good C w st m) (q) (o : Option (scheme₃ Γ).Out) (ns) :
    Good C (w.add (.step i run (.inl (.sign q)) (o.elim .quiet .inner) ns)) st
      (m.after (.act i run (.session q.aux.1 (.inl (.sign (plainRequest q))))) o) := by
  rcases o with _ | o
  · exact h.note _ _ _ _ _ fun _ => rfl
  · refine h.logged _ _ _ _ _ (update m.logs q.aux.1 (.step i run (.inl (.sign (plainRequest q))) o [] :: m.logs q.aux.1))
      (fun x' => Eq.trans (b := (under x' w).events) rfl ((h.logs x').trans ?_)) fun x' l run' t o' n a => ?_
    · by_cases e : x' = q.aux.1
      · subst e; rw [update_self]; rfl
      · rw [update_of_ne e]
    · by_cases e : x' = q.aux.1
      · subst e
        rw [update_self] at a
        obtain e | a := List.mem_cons.1 a
        · cases e; exact .inr ⟨q, rfl, _, _, List.mem_cons_self⟩
        · exact .inl a
      · rw [update_of_ne e] at a; exact .inl a
theorem endorsed_signing {t x} (a : Endorsed m.board.signed t) : Endorsed (signing m i x).board.signed t :=
  fun s hs l => mem_signing.2 (.inl (a s hs l))
theorem forge (h : Good C w st m) (hi : i ∈ C) (x) : Good C w st (signing m i x) := by
  have old {l y} (hl : l ∉ C) (a : y ∈ (signing m i x).board.signed l) : y ∈ m.board.signed l :=
    (mem_signing.1 a).resolve_right fun e => hl (e.1 ▸ hi)
  exact { h with
    endorsed := fun l run r hr => endorsed_signing (h.endorsed l run r hr)
    said := fun l hl t b a => h.said l hl t b (old hl a)
    once := fun l hl t b t' b' a a' => h.once l hl t b t' b' (old hl a) (old hl a')
    said₂ := fun l hl t b a => h.said₂ l hl t b (old hl a)
    said₃ := fun l hl t b a => h.said₃ l hl t b (old hl a)
    said₄ := fun l hl t b a => h.said₄ l hl t b (old hl a)
    said₆ := fun l hl t b a => h.said₆ l hl t b (old hl a)
    ids := fun l hl x a => h.ids l hl x (old hl a)
    echo := fun v e a => let ⟨p, q, r⟩ := h.echo v e a; ⟨p, q, fun l hl => (r l hl).imp fun _ b => mem_signing.2 (.inl b)⟩ }
theorem sign (h : Good C w st m) {t : Trail Γ.ρ} {b : Body Γ.ρ} (reach : t ≠ [] → Reached m.owner st (t.step 1) i t.length)
    (once : t.length = 5 → ∀ t' b', .inl (t', b') ∈ m.board.signed i → t'.length = 5 → Trail.step t' 1 = t.step 1 → t' = t)
    (two : t.length = 2 → ∃ s, m.got (t.step 1, i) = some s ∧
      ∀ U : PieceSet Γ.ρ, i ∉ U.1 → ∃ x, s U = some x ∧ m.table (.digest (t.step 1) U x) = some (b.digests U))
    (three : t.length = 3 → ∃ s, m.opened (t.step 1) i = some (b.bytes, s)) (four : t.length = 4 → m.made (t.step 1, i) = some (t, b.digest))
    (six : t.length = 6 → m.shown (t.step 1, i) = some b.part) : Good C w st (signing m i (.inl (t, b))) := by
  have split {l t' b'} (a : .inl (t', b') ∈ (signing m i (.inl (t, b))).board.signed l) :
      .inl (t', b') ∈ m.board.signed l ∨ l = i ∧ t' = t ∧ b' = b := (mem_signing.1 a).imp_right fun e => ⟨e.1, by simpa using e.2⟩
  exact { h with
    endorsed := fun l run r hr => endorsed_signing (h.endorsed l run r hr)
    said := fun l hl t' b' a => by obtain a | ⟨rfl, rfl, rfl⟩ := split a; exacts [h.said l hl t' b' a, reach]
    once := fun l hl t₁ b₁ t₂ b₂ a₁ a₂ l₁ l₂ e => by
      obtain c₁ | ⟨rfl, rfl, rfl⟩ := split a₁
      · obtain c₂ | ⟨rfl, rfl, rfl⟩ := split a₂
        exacts [h.once l hl t₁ b₁ t₂ b₂ c₁ c₂ l₁ l₂ e, once l₂ t₁ b₁ c₁ l₁ e]
      · obtain c₂ | ⟨-, rfl, -⟩ := split a₂
        exacts [(once l₁ t₂ b₂ c₂ l₂ e.symm).symm, rfl]
    said₂ := fun l hl t' b' a => by obtain a | ⟨rfl, rfl, rfl⟩ := split a; exacts [h.said₂ l hl t' b' a, two]
    said₃ := fun l hl t' b' a => by obtain a | ⟨rfl, rfl, rfl⟩ := split a; exacts [h.said₃ l hl t' b' a, three]
    said₄ := fun l hl t' b' a => by obtain a | ⟨rfl, rfl, rfl⟩ := split a; exacts [h.said₄ l hl t' b' a, four]
    said₆ := fun l hl t' b' a => by obtain a | ⟨rfl, rfl, rfl⟩ := split a; exacts [h.said₆ l hl t' b' a, six]
    ids := fun l hl x a => h.ids l hl x ((mem_signing.1 a).resolve_right fun e => nomatch e.2)
    echo := fun v e a => let ⟨p, q, r⟩ := h.echo v e a; ⟨p, q, fun l hl => (r l hl).imp fun _ b => mem_signing.2 (.inl b)⟩ }
theorem certify (h : Good C w st m) {x} (settled : m.Settled C x) (seeded : Seeded m x.first) (passed : (i, x) ∈ m.passed) :
    Good C w st (signing m i (.inr x)) := by
  have old {l y} (a : .inl y ∈ (signing m i (.inr x)).board.signed l) : .inl y ∈ m.board.signed l :=
    (mem_signing.1 a).resolve_right fun e => nomatch e.2
  exact { h with
    endorsed := fun l run r hr => endorsed_signing (h.endorsed l run r hr)
    said := fun l hl t b a => h.said l hl t b (old a)
    once := fun l hl t b t' b' a a' => h.once l hl t b t' b' (old a) (old a')
    said₂ := fun l hl t b a => h.said₂ l hl t b (old a)
    said₃ := fun l hl t b a => h.said₃ l hl t b (old a)
    said₄ := fun l hl t b a => h.said₄ l hl t b (old a)
    said₆ := fun l hl t b a => h.said₆ l hl t b (old a)
    ids := fun l hl x' a => by
      obtain a | ⟨rfl, e⟩ := mem_signing.1 a
      · exact h.ids l hl x' a
      · cases e; exact ⟨settled, seeded, passed⟩
    echo := fun v e a => let ⟨p, q, r⟩ := h.echo v e a; ⟨p, q, fun l hl => (r l hl).imp fun _ b => mem_signing.2 (.inl b)⟩ }
/-- A view beyond the first `R` voids the win. -/
theorem void (h : Good C w st m) (hi : i ∉ C) {t : Trail Γ.ρ} (len : t.length = 3) (free : m.opened (t.step 1) i = none)
    (others : ∀ l ∉ C, l ≠ i → m.opened (t.step 1) l ≠ none) (full : ¬ m.count < R) (x b ns) :
    R < #(numbered (w.add (.step i run x (.signed (.inl (t, b))) ns))) := by
  obtain ⟨s, le, a⟩ := h.count
  have new : t.step 1 ∉ s := fun c => by
    obtain ⟨_, e⟩ := h.number _ (a _ c) i hi
    simp [free] at e
  have mem {v} (o : ∀ l ∉ C, (l, v) ∈ opening (w.add (.step i run x (.signed (.inl (t, b))) ns))) :
      v ∈ numbered (w.add (.step i run x (.signed (.inl (t, b))) ns)) :=
    mem_numbered.2 ⟨⟨i, o i hi⟩, fun l hl => o l fun c => hl (corrupt_add.2 ((h.corrupt l).2 c))⟩
  refine lt_of_lt_of_le (b := #(insert (t.step 1) s)) (by rw [card_insert_of_notMem new]; omega) (card_le_card fun v hv => mem fun l hl => ?_)
  obtain rfl | hv := mem_insert.1 hv
  · by_cases e : l = i
    · subst e; simp [opening, Log.add, len]
    · exact opening_add _ (h.opened _ l (others l hl e)).2.2
  · obtain ⟨_, e⟩ := h.number v (a v hv) l hl
    exact opening_add _ (h.opened v l (by simp [e])).2.2
theorem allows (h : Good C w st m) {Qa Qs Qr x y} (a : (model₃ Γ Qa Qs Qr).allows (under x w) i run (.inr y)) :
    (model₃ Γ Qa Qs Qr).allows (m.log x) i run (.inr y) := by
  have e {β : Type} (f : Event (scheme₂ Γ) → Option β) (h₁ : ∀ i run t o n, f (.step i run (.inl t) o n) = none) (h₂ : ∀ i, f (.corrupt i) = none) :
      (plainLog (under x w)).events.filterMap f = (plainLog (m.log x)).events.filterMap f := by
    simp only [plainLog, h.logs x, Mach.log]
    induction m.logs x with
    | nil => rfl
    | cons e l ih => rcases e with ⟨i, run, t | y, o, n⟩ | i <;> simp [isMessage, List.filter_cons, List.filterMap_cons, h₁, h₂, ih]
  obtain ⟨y, os⟩ := y
  cases y <;> first | trivial | (simp only [model₃, model₂, Sum.map_inr] at a ⊢; rwa [← e _ (fun _ _ _ _ _ => rfl) fun _ => rfl])
theorem won (h : Good C w st m) (ok : ¬ m.stop) (hi : i ∉ C) {f} (win : Wins f (w, st) m) : m.Won C f.1 f.2.1 :=
  ⟨ok, (h.ids i hi _ (win.1 i)).1, fun l hl => (h.ids l hl _ (win.1 l)).2.2, fun l run r s e => by
    obtain ⟨q, c, s'⟩ := h.approved _ l run _ s
    cases c; exact win.2.2 l run q s' e⟩
end Good

end Glaze.Game.Generated.Plant.Order
