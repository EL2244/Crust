import MoulinHelped.Adaptive.Counted.Proof.LawLine
/-! # New runs and new messages in rounds of four, and the run behind a message -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored.Lines
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {F : Finset (Party G)} {w : World G} {R : ℕ → Option (OnlineRun G)} {W : Waits G} {M : List (Party G × Transcript G)}
  {S : Spoke G} {e : ℕ → List (Broadcast G)} {a a' b : OnlineRun G} {c c' : ℕ}

/-- A new run at the free place c, which has begun on the replies x. -/
theorem Line.add (h : Line F w R W M S e) (free : R c = none) {x} (came : Came w a) (up : a.party ∉ F) (wait : a.wait = none) (res : a.result = none)
    (stem : x <:+ a.transcript.past) (pair : ∀ c' b, R c' = some b → Kin b a → x ≠ [] ∧
      (e c' = [] → b.wait = none ∧ ∃ r, x = r :: b.transcript.past ∧ ∀ p ∈ b.result.join, ∃ τ ∈ r.request.1, p.image τ = none) ∧
      (e c' ≠ [] → e c' ≠ x ∧ (e c').length = x.length)) :
    Line F w (update R c (some a)) W M S (update e c x) ∧ Busy F (update R c (some a)) W (update e c x) c a := by
  have ne {c' b} (q : R c' = some b) : c' ≠ c := fun z => nomatch (z ▸ q).symm.trans free
  have old {c' b} (q : update R c (some a) c' = some b) : c' = c ∧ b = a ∨ update e c x c' = e c' ∧ R c' = some b := by
    by_cases n : c' = c
    · subst n; rw [update_self] at q; exact .inl ⟨rfl, (Option.some.inj q).symm⟩
    · rw [update_of_ne n] at q; exact .inr ⟨update_of_ne n .., q⟩
  refine ⟨⟨fun c' b q => ?_, fun c' b q => ?_, fun c' b q => ?_, fun c₁ c₂ b₁ b₂ q₁ q₂ n k => ?_, fun z m => ?_, h.marks, fun d i c' f q => ?_⟩,
    update_self .., fun y m => let ⟨_, q, _⟩ := h.waits y m; ne q, up, fun z c' b n q k => ?_⟩
  · rcases old q with ⟨rfl, rfl⟩ | ⟨-, p⟩
    exacts [came, h.came _ _ p]
  · rcases old q with ⟨rfl, rfl⟩ | ⟨o, p⟩
    · rw [update_self, res, wait]; exact ⟨stem, fun _ => ⟨rfl, nofun⟩⟩
    · rw [o]; exact h.stem _ _ p
  · rcases old q with ⟨rfl, rfl⟩ | ⟨-, p⟩
    exacts [⟨fun m => absurd m up, fun _ => wait⟩, h.idle _ _ p]
  · rcases old q₁ with ⟨rfl, rfl⟩ | ⟨o₁, p₁⟩ <;> rcases old q₂ with ⟨rfl, rfl⟩ | ⟨o₂, p₂⟩
    · exact absurd rfl n
    · have := pair _ _ p₂ k.symm
      rw [update_self, o₂]
      exact ⟨fun z => absurd z this.1, fun _ z => ⟨(this.2.2 z).1.symm, (this.2.2 z).2.symm⟩⟩
    · have := pair _ _ p₁ k
      rw [update_self, o₁]
      exact ⟨this.2.1, fun z _ => this.2.2 z⟩
    · rw [o₁, o₂]; exact h.pair _ _ _ _ p₁ p₂ n k
  · obtain ⟨b, p, v⟩ := h.waits z m
    rw [update_of_ne (ne p), update_of_ne (ne p)]; exact ⟨b, p, v⟩
  · obtain ⟨b, m, p, v⟩ := h.spoke d i c' f q
    rw [update_of_ne (ne p), update_of_ne (ne p)]; exact ⟨b, m, p, v⟩
  · rw [update_self] at z
    exact (pair c' b ((update_of_ne n ..).symm.trans q) k.symm).1 z
/-- A session opens on the attempts that r names, from the ready batch of run c. -/
theorem Line.open (h : Line F w R W M S e) (x : R c = some a) {pool} (hp : a.result = some (some pool)) (free : R c' = none) {r : Broadcast G}
    (ne : r.request.1 ≠ []) (left : ∀ τ ∈ r.request.1, pool.image τ ≠ none) :
    let R' := update (update R c (some { a with result := some (some { pool with image := fun τ => if τ ∈ r.request.1 then none else pool.image τ }) })) c'
      (some ⟨a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, a.own, [], none, none⟩)
    let e' := update e c' (r :: a.transcript.past)
    Line F w R' W M S e' ∧ Busy F R' W e' c' ⟨a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, a.own, [], none, none⟩ := by
  have full : a.result.join ≠ none := by rw [hp]; nofun
  have up : a.party ∉ F := fun m => full ((h.idle c a x).1 m)
  have root : e c = [] := by_contra fun n => full ((h.stem c a x).2 n).1
  let a₁ : OnlineRun G := { a with result := some (some { pool with image := fun τ => if τ ∈ r.request.1 then none else pool.image τ }) }
  have h₁ : Line F w (update R c (some a₁)) W M S e := by
    refine h.calm (fun i b => if i = c then a₁ else b) (fun i => ?_) (fun i b y => ?_) fun y m => ⟨m, fun b z => ?_⟩
    · by_cases n : i = c
      · rw [n, update_self, x]; exact congrArg some (if_pos rfl).symm
      · simp only [update_of_ne n, if_neg n, Option.map_id']
    · split_ifs with n
      · cases (n ▸ y).symm.trans x
        refine ⟨rfl, rfl, rfl, rfl, .inl rfl, fun p m => ⟨pool, by rw [hp]; rfl, fun τ z => ?_⟩, .inl⟩
        cases m; exact ite_eq_left_iff.2 fun _ => z
      · exact ⟨rfl, rfl, rfl, rfl, .inl rfl, fun p m => ⟨p, m, fun _ => id⟩, .inl⟩
    · obtain ⟨b', z', u, -⟩ := h.waits y m
      cases z.symm.trans z'; exact u.1
  have came := h.came c a x
  have later : Later a ⟨a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, a.own, a.log, none, none⟩ :=
    ⟨rfl, rfl, rfl, List.suffix_cons .., List.suffix_rfl⟩
  refine h₁.add ((update_of_ne (fun z => nomatch (z ▸ x).symm.trans free) ..).trans free) (came.later later :) up rfl rfl List.suffix_rfl
    fun i b y k => ⟨nofun, ?_⟩
  by_cases n : i = c
  · subst n
    rw [update_self] at y
    cases y
    refine ⟨fun _ => ⟨(h.idle _ a x).2 (.inr full), r, rfl, fun p m => ?_⟩, fun z => absurd root z⟩
    obtain ⟨τ, m'⟩ := List.exists_mem_of_ne_nil _ ne
    cases m; exact ⟨τ, m', if_pos m'⟩
  · rw [update_of_ne n] at y
    obtain ⟨-, r', u, v⟩ := (h.pair c i a b x y (Ne.symm n) ⟨k.1.symm, (last_of_suffix later.past came.ne_nil).symm.trans k.2.symm⟩).1 root
    rw [u]
    refine ⟨nofun, fun _ => ⟨fun z => ?_, rfl⟩⟩
    obtain ⟨τ, m, o⟩ := v pool (by rw [hp]; rfl)
    exact left τ ((List.cons.inj z).1 ▸ m) o

/-- Run c may go on with the steps p of a phase of four rounds. -/
def Poised (F : Finset (Party G)) (R : ℕ → Option (OnlineRun G)) (W : Waits G) (M : List (Party G × Transcript G)) (e : ℕ → List (Broadcast G))
    (c : ℕ) (a : OnlineRun G) (p : PostCommit G Unit) : Prop :=
  Busy F R W e c a ∧ Short F (e c) a ∧ a.transcript.past.length = (e c).length + a.log.length ∧
    (a.log.length ≤ 3 → ∀ k < a.log.length, (a.party, back a.transcript (k + 1)) ∈ M) ∧ Left p (4 - a.log.length)
/-- A waiting round takes the reply r. -/
theorem Line.replied (h : Line F w R W M S e) {k} (m : (c, k) ∈ W) (x : R c = some a) (r : Broadcast G) :
    let a' := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    Line F w (update R c (some a')) (W.filter (·.1 ≠ c)) M S e ∧ Poised F (update R c (some a')) (W.filter (·.1 ≠ c)) M e c a' (k r 0) := by
  obtain ⟨b, y, u, len, old, rest⟩ := h.waits _ m
  cases x.symm.trans y
  have st := (h.stem c a x).2 u.2.2.2
  have := (h.fewer (List.filter_sublist (p := (·.1 ≠ c))).subset).put (a' := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
    ⟨x, fun y q => of_decide_eq_true (List.mem_filter.1 q).2, u.1, fun z => absurd z u.2.2.2⟩
    ⟨rfl, rfl, rfl, List.suffix_cons .., List.suffix_rfl⟩ (fun _ => st) fun _ => u.2.2.1
  exact ⟨this.1, this.2, u, len, old, rest r⟩
/-- The run sends a message under a pad, or its test stops the message. -/
theorem Line.spoken (h : Line F w R W M S e) {f k M' S'} (po : Poised F R W M e c a (.send f k)) (v : Message G)
    (q : (∃ x, ¬ f.holds x) ∧ M' = M ∧ S' = S ∨
      M' = (a.party, a.transcript) :: M ∧ S' = update S a.transcript (update (S a.transcript) a.party (some (c, f)))) :
    Line F w (update R c (some { a with log := (f, v) :: a.log })) ((c, k) :: W) M' S' e := by
  obtain ⟨busy, u, len, old, pos, test, rest⟩ := po
  have h₁ := (h.put (a' := { a with log := (f, v) :: a.log }) busy ⟨rfl, rfl, rfl, List.suffix_rfl, List.suffix_cons ..⟩
    (h.stem c a busy.1).2 fun _ => u.2.2.1).1
  have sub : M ⊆ M' := by rcases q with ⟨-, rfl, -⟩ | ⟨rfl, -⟩; exacts [fun _ => id, List.subset_cons_self ..]
  have all (m : (a.party, a.transcript) ∈ M') (j) (l : j ≤ a.log.length) : (a.party, back a.transcript j) ∈ M' := by
    cases j; exacts [m, sub (old (by omega) _ l)]
  refine { h₁ with waits := List.forall_mem_cons.2 ⟨⟨_, update_self .., u, congrArg (· + 1) len, fun l j lt => ?_, rest⟩, fun y m => ?_⟩
                   marks := fun i d m => ?_, spoke := fun d i c' f' x => ?_ }
  · rcases q with ⟨⟨x, n⟩, -⟩ | ⟨rfl, -⟩
    exacts [absurd (test (by simp only [List.length_cons] at l; omega) x) n, all List.mem_cons_self j (Nat.le_of_lt_succ lt)]
  · obtain ⟨b, y₁, y₂, y₃, y₄, y₅⟩ := h₁.waits y m
    exact ⟨b, y₁, y₂, y₃, fun l j lt => sub (y₄ l j lt), y₅⟩
  · rcases q with ⟨-, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.marks i d m
    by_cases n : d = a.transcript
    · subst n
      by_cases o : i = a.party
      · rw [o, update_self, update_self]; rfl
      · rw [update_self, update_of_ne o]; exact h.marks _ _ ((List.mem_cons.1 m).resolve_left fun z => o (congrArg Prod.fst z))
    · rw [update_of_ne n]; exact h.marks _ _ ((List.mem_cons.1 m).resolve_left fun z => n (congrArg Prod.snd z))
  have same (x : S d i = some (c', f')) := (h₁.spoke d i c' f' x).imp fun _ => Exists.imp fun _ => And.imp_right <| And.imp_right <| And.imp_right <|
    And.imp_right <| And.imp_right <| And.imp_right <| And.imp_right <| And.imp_right <| And.imp_right fun y j l => sub (y j l)
  rcases q with ⟨-, -, rfl⟩ | ⟨q, rfl⟩
  · exact same x
  by_cases n : d = a.transcript
  · subst n
    by_cases o : i = a.party
    · subst o
      rw [update_self, update_self] at x
      cases x
      exact ⟨_, a.log.length, update_self .., rfl, rfl, u.2.2.2, (h.stem c a busy.1).1, List.suffix_rfl, len, by omega, by simp,
        all (q ▸ List.mem_cons_self)⟩
    · rw [update_self, update_of_ne o] at x; exact same x
  · rw [update_of_ne n] at x; exact same x

/-- Only the run that spoke on d has a transcript that goes on from d, and the party's earlier messages give the place of the step. -/
theorem Line.found (h : Line F w R W M S e) {d i f} (x : S d i = some (c, f)) : ∃ a m, R c = some a ∧ (i, d) ∈ M ∧
    (a.party = i ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past) ∧ a.log.reverse[m]?.map (·.1) = some f ∧
    (∀ c' b, R c' = some b → b.party = i → d.past <:+ b.transcript.past → c' = c) ∧ #{k ∈ Icc 1 3 | (i, back d k) ∈ M} = m := by
  obtain ⟨a, m, ha, p, t, ne, s₁, s₂, len, le, lg, old⟩ := h.spoke d i c f x
  have one {c' b} {l : List (Broadcast G)} (hb : R c' = some b) (q : b.party = i) (u : l <:+ b.transcript.past) (v : l <:+ d.past) (n : l ≠ []) : Kin b a :=
    ⟨q.trans p.symm, (last_of_suffix u n).trans (last_of_suffix (v.trans s₂) n).symm⟩
  have same {l l' L : List (Broadcast G)} (u : l <:+ L) (v : l' <:+ L) (n : l.length = l'.length) : l = l' :=
    (List.suffix_of_suffix_length_le u v n.le).eq_of_length n
  refine ⟨a, m, ha, old 0 m.zero_le, ⟨p, t, s₂⟩, lg, fun c' b hb q u => by_contra fun n => ?_, ?_⟩
  · have := h.pair c' c b a hb ha n (one hb q u List.suffix_rfl fun z => ne (List.suffix_nil.1 (z ▸ s₁)))
    by_cases z : e c' = []
    · obtain ⟨-, r, y, -⟩ := this.1 z
      have := (s₁.trans u).length_le
      simp [y] at this
    · exact (this.2 z ne).1 (same (h.stem c' b hb).1 (s₁.trans u) (this.2 z ne).2)
  have iff (k : ℕ) (_ : k ∈ Icc 1 3) : (i, back d k) ∈ M ↔ k ≤ m := by
    refine ⟨fun y => ?_, old k⟩
    obtain ⟨⟨c', f'⟩, y⟩ := Option.isSome_iff_exists.1 (h.marks _ _ y)
    obtain ⟨b, -, hb, q, -, ne', u₁, u₂, -⟩ := h.spoke _ _ c' f' y
    have low := u₁.length_le
    have pos := List.length_pos_iff.2 ne'
    have : (e c').length = (e c).length := by
      by_cases n : c' = c
      · rw [n]
      · exact ((h.pair c' c b a hb ha n (one hb q (u₁.trans u₂) (u₁.trans (List.drop_suffix ..)) ne')).2 ne' ne).2
    simp only [List.length_drop] at low
    omega
  rw [filter_congr iff]
  interval_cases m <;> decide
end MoulinHelped.Adaptive.Stored.Lines
