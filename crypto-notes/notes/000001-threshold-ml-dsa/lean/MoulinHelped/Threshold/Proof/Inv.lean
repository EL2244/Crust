import MoulinHelped.Threshold.Proof.Lineage.Core
import MoulinHelped.Threshold.Statement
open Common.Threshold MoulinHelped.Lineage
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch MoulinHelped.ByteMove.Tie
open MoulinHelped.Approvals (Does Moved early late pubs Flew honest)
open MoulinHelped.Lineage (Made Next)
open MoulinHelped.Linking.Keep (Numbers rid_cons)
variable {G : Setup} {w w' : Log (scheme G)} {st : Party G → Machine G} {z z' : GameState G}

def Grown (w w' : Log (scheme G)) : Prop := w.events ⊆ w'.events ∧ ∀ i, w'.Corrupt i ↔ w.Corrupt i
theorem Grown.started (g : Grown w w') {i n c} (h : w.Started i n c) : w'.Started i n c := let ⟨a, b, m⟩ := h; ⟨a, b, g.1 m⟩
theorem Grown.noted (g : Grown w w') {i n c} (h : w.Noted i n c) : w'.Noted i n c := let ⟨a, b, l, m, u⟩ := h; ⟨a, b, l, g.1 m, u⟩
theorem honest_iff {h c} : (model G).Honest w h c ↔ ¬ w.Corrupt c :=
  ⟨fun u v => u.2 ⟨c, rfl, v, fun x => x.1⟩, fun u => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => u (e ▸ v)⟩⟩
theorem enough_of {h P} {S : Finset (Party G)} (sub : S ⊆ h.com.parties) (big : h.com.T ≤ #S) (all : ∀ c ∈ S, ¬ w.Corrupt c → P c) :
    (model G).Enough w h P := big.trans (card_le_card fun c m => mem_filter.2 ⟨sub m, by
      by_cases u : w.Corrupt c
      exacts [.inr fun v => honest_iff.1 v u, .inl (all c m u)]⟩)
theorem Grown.line (g : Grown w w') {h h'} (u : (model G).Line w true h h') : (model G).Line w' true h h' := by
  induction u with
  | first => exact .first
  | next _ a m p ih =>
    obtain ⟨aux, a⟩ := a
    obtain ⟨i, e, n, x, s, t⟩ := p
    refine .next ih ⟨aux, le_trans a (card_le_card fun c v => mem_filter.2 ⟨(mem_filter.1 v).1, (mem_filter.1 v).2.imp
      (fun ⟨j, e, n, s⟩ => ⟨j, e, n, g.started s⟩) fun v u => v (honest_iff.2 fun k => honest_iff.1 u ((g.2 c).2 k))⟩)⟩ m
      ⟨i, e, n, x, g.started s, g.noted t⟩
theorem Grown.born (g : Grown w w') {h} (u : w.Born h) : w'.Born h :=
  u.imp id fun ⟨c, m, i, e, n, x, s, t⟩ => ⟨c, m, i, e, n, x, g.started s, g.noted t⟩
theorem grown_add (w : Log (scheme G)) (i n x y l) : Grown w (w.add (.step i n x y l)) :=
  ⟨List.subset_cons_self _ _, fun _ => ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩⟩

def formed (z : GameState G) : List (Party G × Transcript G) := z.2.tags.map (fun τ => (τ.1, τ.2.1)) ++ z.2.fast.marks.map (·.1)
def Asked (w : Log (scheme G)) (a : Party G × Transcript G) : Prop := ∀ S key K r past, a.2 = ⟨.batch S key K, r :: past⟩ → r.request.1 ≠ [] →
  a.1 ∈ a.2.task.signers → ∃ sid ∈ a.2.sid, ∃ n, w.Started a.1 n (.sign ⟨holding G key, a.2.task.signers, r.request.2, .attempts sid r.request.1 r.fast⟩)
def Opens (w : Log (scheme G)) (z : GameState G) (i : Party G) (n c : ℕ) (d : Transcript G) (ts : List ℕ) (msg : Bytes) : Prop :=
  (∃ d', (late z)[c]? = some (i, d') ∧ d'.task = d.task ∧ d'.sid = d.sid) ∧ ∃ S key K sid, d.task = .batch S key K ∧ d.sid = some sid ∧
    w.Started i n (.sign ⟨holding G key, d.task.signers, msg, .attempts sid ts true⟩)
theorem fresh_formed {a} (h : Approvals.Fresh z z' a) : ∀ b ∈ formed z', b ∈ formed z ∨ b = a := fun b m => by
  rcases List.mem_append.1 m with m | m <;> obtain ⟨x, u, rfl⟩ := List.mem_map.1 m
  exacts [(h.1 x u).imp_left fun v => List.mem_append_left _ (List.mem_map_of_mem v),
    (h.2 x u).imp_left fun v => List.mem_append_right _ (List.mem_map_of_mem v)]
structure Inv (w : Log (scheme G)) (st : Party G → Machine G) (z : GameState G) : Prop where
  core : Lineage.Inv z
  bad : ∀ i, w.Corrupt i ↔ i ∈ G.corrupt
  once : ∀ i n c c', w.Started i n c → w.Started i n c' → c = c'
  begun : ∀ a ∈ early z, ∃ n, w.Started a.1 n (commandOf a.2.task)
  first : ∀ i n c d, (st i).lookup n = some (.early c d) → (early z)[c]? = some (i, d) ∧ w.Started i n (commandOf d.task)
  apart : ∀ i n n' c d d', (st i).lookup n = some (.early c d) → (st i).lookup n' = some (.early c d') → n = n'
  second : ∀ i n c d b, (n, .late c d b) ∈ st i → (∃ d', (late z)[c]? = some (i, d') ∧ d'.task = d.task ∧ d'.sid = d.sid) ∧
    (d.task.attempts = 0 → w.Started i n (commandOf d.task))
  noted : ∀ i n k, w.Noted i n (.key k) → ∃ key, Wrote w i n key ∧ k = (holding G key).key
  wrote : ∀ i n key, Wrote w i n key → (i, key) ∈ pubs z ∧
    ∃ t, w.Started i n (commandOf t) ∧ ∀ ρ, t = .keygen ρ → Made z key ∧ key.committee = ρ
  line : ∀ x ∈ pubs z, ∃ key, Made z key ∧ key.keyNo = x.2.keyNo ∧ (model G).Line w true (holding G key) (holding G x.2) ∧ w.Born (holding G key)
  signed : ∀ a ∈ formed z, Asked w a
  opening : ∀ i n c d ts msg, (n, .opening c d ts msg) ∈ st i → Opens w z i n c d ts msg
theorem inv_first : Inv (G := G) ⟨(), G.corrupt.toList.map .corrupt⟩ (fun _ => []) .init :=
  have no {i n x y l} : Event.step i n x y l ∉ G.corrupt.toList.map (Event.corrupt (S := scheme G)) := fun m => by simp at m
  ⟨inv_init, fun i => by simp [Log.Corrupt], fun _ _ _ _ ⟨_, _, m⟩ => (no m).elim, nofun, nofun, nofun, nofun,
    fun _ _ _ ⟨_, _, _, m, _⟩ => (no m).elim, fun _ _ _ ⟨_, _, _, m⟩ => (no m).elim, nofun, nofun, nofun⟩
theorem sent_iff {y : Response G} : sent y = true ↔ Flew y := by cases y <;> simp [sent, Flew]
theorem lookup_mem {m : Machine G} {n x} (h : m.lookup n = some x) : (n, x) ∈ m := by
  obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 h; rw [e]; simp
theorem lookup_cons' {m : Machine G} {n n' x y} (h : List.lookup n' ((n, x) :: m) = some y) : n' = n ∧ y = x ∨ n' ≠ n ∧ m.lookup n' = some y := by
  by_cases c : n' = n
  · subst c; simp at h; exact .inl ⟨rfl, h.symm⟩
  · rw [List.lookup_cons, show (n' == n) = false by simpa using c] at h; exact .inr ⟨c, h⟩
theorem late_rid (i : Lineage.Inv z) {c : ℕ} {j} {d : Transcript G} (h : (late z)[c]? = some (j, d)) : ∃ I, d.sid = some I := by
  obtain ⟨a, m, e⟩ := List.mem_map.1 (List.mem_of_getElem? h)
  obtain ⟨-, -, -, I, u, -⟩ := i.sane.late a m
  cases e; exact ⟨I, u⟩
theorem get_append {A : Type} {l : List A} {c : ℕ} {a b} (h : l[c]? = some a) : (l ++ [b])[c]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem after_head {d : Transcript G} (p : ByteMove.Tie.Plain d) {r past} (e : d.afterCommit.past = r :: past) : r.request.1 = [] := by
  have m : r ∈ d.afterCommit.past := e ▸ List.mem_cons_self
  unfold Transcript.afterCommit at m; split_ifs at m
  · exact p r m
  simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
  rcases m with m | rfl | m
  · exact p r (List.mem_reverse.1 (List.mem_of_mem_take m))
  · unfold Transcript.reply
    rcases u : d.past.reverse[7 - 1]? with _ | x
    · rw [List.getD_eq_getElem?_getD, u]; rfl
    · rw [List.getD_eq_getElem?_getD, u]; exact p x (List.mem_reverse.1 (List.mem_of_getElem? u))
  · exact p r (List.mem_reverse.1 (List.mem_of_mem_drop m))

section Step
variable {i : Party G} {n : ℕ} {x} {y : Response G} {key : Option KeyInfo} {l : List (Note (types G))} {m' : Machine G}
theorem Inv.next (J : Inv w st z) (fresh : x.isLeft → ∀ t, ¬ w.Started i n t) (core : Lineage.Inv z') (ls : Lasts z z') (sub : pubs z ⊆ pubs z')
    (notes : ∀ k, .key k ∈ l → ∃ a ∈ key, k = (holding G a).key) : let w' := w.add (.step i n x (y, key) l)
    (∀ a ∈ early z', a ∈ early z ∨ ∃ n, w'.Started a.1 n (commandOf a.2.task)) →
    (∀ j n' c d, (st j).lookup n' = some (.early c d) → j ≠ i ∨ m'.lookup n' = some (.early c d) → (early z')[c]? = some (j, d)) →
    (∀ n' c d, m'.lookup n' = some (.early c d) → (st i).lookup n' = some (.early c d) ∨ n' = n ∧ (early z')[c]? = some (i, d) ∧
      w'.Started i n (commandOf d.task) ∧ ∀ n' d', (st i).lookup n' = some (.early c d') → n' = n) →
    (∀ (c : ℕ) j d, (late z)[c]? = some (j, d) → ∃ d', (late z')[c]? = some (j, d') ∧ d'.task = d.task ∧ d'.sid = d.sid) →
    (∀ n' c d b, (n', .late c d b) ∈ m' → (n', .late c d b) ∈ st i ∨
      (∃ d', (late z')[c]? = some (i, d') ∧ d'.task = d.task ∧ d'.sid = d.sid) ∧ (d.task.attempts = 0 → w'.Started i n' (commandOf d.task))) →
    (∀ a ∈ key, (i, a) ∈ pubs z' ∧ ∃ t, w'.Started i n (commandOf t) ∧ ∀ ρ, t = .keygen ρ → Made z' a ∧ a.committee = ρ) →
    (∀ x ∈ pubs z', x ∈ pubs z ∨ ∃ key, Made z' key ∧ key.keyNo = x.2.keyNo ∧ (model G).Line w' true (holding G key) (holding G x.2) ∧
      w'.Born (holding G key)) →
    (∀ a ∈ formed z', a ∈ formed z ∨ Asked w' a) →
    (∀ n' c d ts msg, (n', .opening c d ts msg) ∈ m' → (n', .opening c d ts msg) ∈ st i ∨ Opens w' z' i n' c d ts msg) →
    Inv w' (update st i m') z' := by
  intro w' begun keep first stay second wrote line signed opening
  have g : Grown w w' := grown_add ..
  have old {j n' c} (h : w'.Started j n' c) : j = i ∧ n' = n ∧ x = .inl c ∨ w.Started j n' c := by
    obtain ⟨a, b, m⟩ := h
    rcases List.mem_cons.1 m with e | m
    · cases e; exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨a, b, m⟩
  refine ⟨core, fun j => (g.2 j).trans (J.bad j), fun j n' c c' u v => ?_, fun a m => (begun a m).elim (fun m => ?_) id,
    fun j n' c d u => ?_, fun j n₁ n₂ c d d' u v => ?_, fun j n' c d b u => ?_, fun j n' k ⟨x', y', l', m, u⟩ => ?_,
    fun j n' a ⟨x', y', l', m⟩ => ?_, fun x m => (line x m).elim (fun m => ?_) id, fun τ m => (signed τ m).elim (fun m S key K r past e u k => ?_) id,
    fun j n' c d ts msg u => ?_⟩
  · rcases old u with ⟨rfl, rfl, rfl⟩ | u' <;> rcases old v with ⟨e₁, e₂, e⟩ | v'
    exacts [Sum.inl.inj e, (fresh rfl _ v').elim, (fresh (by rw [e]; rfl) _ (e₁ ▸ e₂ ▸ u')).elim, J.once _ _ _ _ u' v']
  · exact let ⟨n, s⟩ := J.begun a m; ⟨n, g.started s⟩
  · by_cases e : j = i
    · subst e; rw [update_self] at u
      rcases first n' c d u with v | ⟨rfl, v⟩
      exacts [⟨keep _ _ _ _ v (.inr u), g.started (J.first _ _ _ _ v).2⟩, ⟨v.1, v.2.1⟩]
    · rw [update_of_ne e] at u; exact ⟨keep _ _ _ _ u (.inl e), g.started (J.first _ _ _ _ u).2⟩
  · by_cases e : j = i
    · subst e; rw [update_self] at u v
      rcases first _ _ _ u with u | ⟨rfl, u⟩ <;> rcases first _ _ _ v with v | ⟨e, v⟩
      exacts [J.apart _ _ _ _ _ _ u v, (v.2.2 _ _ u).trans e.symm, (u.2.2 _ _ v).symm, e.symm]
    · rw [update_of_ne e] at u v; exact J.apart _ _ _ _ _ _ u v
  · have was (h : (n', Run.late c d b) ∈ st j) : (∃ d', (late z')[c]? = some (j, d') ∧ d'.task = d.task ∧ d'.sid = d.sid) ∧
        (d.task.attempts = 0 → w'.Started j n' (commandOf d.task)) :=
      let ⟨⟨d₁, a, b, c⟩, s⟩ := J.second _ _ _ _ _ h; let ⟨d₂, a', b', c'⟩ := stay _ _ _ a
      ⟨⟨d₂, a', b'.trans b, c'.trans c⟩, fun t => g.started (s t)⟩
    by_cases e : j = i
    · subst e; rw [update_self] at u; exact (second _ _ _ _ u).elim was id
    · rw [update_of_ne e] at u; exact was u
  · rcases List.mem_cons.1 m with e | m
    · cases e
      obtain ⟨a, rfl, v⟩ := notes k u
      exact ⟨a, ⟨_, _, _, List.mem_cons_self⟩, v⟩
    · obtain ⟨a, ⟨x₁, y₁, l₁, v⟩, e⟩ := J.noted j n' k ⟨x', y', l', m, u⟩
      exact ⟨a, ⟨x₁, y₁, l₁, g.1 v⟩, e⟩
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact wrote a rfl
    · obtain ⟨u, t, s, v⟩ := J.wrote j n' a ⟨x', y', l', m⟩
      exact ⟨sub u, t, g.started s, fun ρ e => ⟨(v ρ e).1.mono ls, (v ρ e).2⟩⟩
  · exact let ⟨k, a, b, c, d⟩ := J.line x m; ⟨k, a.mono ls, b, g.line c, g.born d⟩
  · exact let ⟨sid, a, n, s⟩ := J.signed τ m S key K r past e u k; ⟨sid, a, n, g.started s⟩
  · have was (h : (n', Run.opening c d ts msg) ∈ st j) : Opens w' z' j n' c d ts msg :=
      let ⟨⟨d₁, a, b, c⟩, S, key, K, sid, u, v, s⟩ := J.opening _ _ _ _ _ _ h; let ⟨d₂, a', b', c'⟩ := stay _ _ _ a
      ⟨⟨d₂, a', b'.trans b, c'.trans c⟩, S, key, K, sid, u, v, g.started s⟩
    by_cases e : j = i
    · subst e; rw [update_self] at u; exact (opening _ _ _ _ _ u).elim was id
    · rw [update_of_ne e] at u; exact was u
end Step
end MoulinHelped.Threshold
