import MoulinCores.Proof.Engine.LateLeftKeptRuns

/-! # The moves keep what ties the memory of the signers to the records -/
noncomputable section
namespace MoulinCores.Run.LateLeft
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Unread
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {N : Counts}
namespace Kept

/-! ## Books -/
/-- Requests stay, a status moves only from joined to failed, and nothing new is held or in a phase. -/
structure Moves (K K' : Book p) : Prop where
  requests : K'.requests = K.requests
  status : ∀ j n, K'.status j n = K.status j n ∨ (K.status j n = .joined ∧ K'.status j n = .failed)
  held : ∀ j y, K'.held j y ≠ none → K.held j y ≠ none
  phase : ∀ j a, K'.phase j a ≠ none → K.phase j a ≠ none
variable {K K' K'' : Book p}
theorem Moves.refl : Moves K K := ⟨rfl, fun _ _ => .inl rfl, fun _ _ => id, fun _ _ => id⟩
theorem Moves.of (hr : K'.requests = K.requests) (hs : K'.status = K.status) (hh : ∀ j y, K'.held j y ≠ none → K.held j y ≠ none)
    (hp : ∀ j a, K'.phase j a ≠ none → K.phase j a ≠ none) : Moves K K' := ⟨hr, fun _ _ => .inl (by rw [hs]), hh, hp⟩
theorem mark_held (j : p.Party) {P : Item p → Prop} (h) (hP : ∀ y, P y → K.held j y ≠ none) (l y) (e : (K.mark j P h).held l y ≠ none) :
    K.held l y ≠ none := by
  by_cases a : l = j
  · subst a
    by_cases b : P y
    · exact hP y b
    · simpa [Book.mark, b] using e
  · simpa [Book.mark, update_of_ne a] using e
theorem setPhase_phase (j : p.Party) (a : Name) (t) (hP : t ≠ none → K.phase j a ≠ none) (l a') (e : (K.setPhase j a t).phase l a' ≠ none) :
    K.phase l a' ≠ none := by
  by_cases b : l = j
  · subst b
    by_cases c : a' = a
    · subst c; exact hP (by simpa [Book.setPhase] using e)
    · simpa [Book.setPhase, update_of_ne c] using e
  · simpa [Book.setPhase, update_of_ne b] using e
theorem moves_close (j a) : Moves K (K.close j a) :=
  .of rfl rfl (mark_held j _ fun _ e => by simp [e]) (setPhase_phase (K := K.mark j _ _) j a none fun e => absurd rfl e)
theorem moves_phase {j a t} (t') (h : K.phase j a = some t) : Moves K (K.setPhase j a t') :=
  .of rfl rfl (fun _ _ => id) (setPhase_phase j a t' fun _ => by simp [h])
theorem moves_fail {j n} (h : K.status j n = .joined) : Moves K ((K.mark j (K.held j · = some (.locked n)) .dropped).setStatus j n .failed) := by
  refine ⟨rfl, fun l m => ?_, mark_held j _ fun _ e => by simp [e], fun _ _ => id⟩
  by_cases a : l = j
  · subst a
    by_cases b : m = n
    · subst b; exact .inr ⟨h, by simp [Book.setStatus]⟩
    · exact .inl (by simp [Book.setStatus, Book.mark, update_of_ne b])
  · exact .inl (by simp [Book.setStatus, Book.mark, update_of_ne a])
theorem moves_ite {c : Prop} {_ : Decidable c} (a : Moves K K') (b : Moves K K'') : Moves K (if c then K' else K'') := by split_ifs <;> assumption
theorem leaves_ite {Q α : Type} {R : Q → Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {x y : Prog Q R α} (a : Leaves P x) (b : Leaves P y) :
    Leaves P (if c then x else y) := by split_ifs <;> assumption
theorem leaves_pure {Q α : Type} {R : Q → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem late_moves {x : MoulinCores.Call p} (hx : Late x) : Leaves (fun r => Moves K r.2) (Book.step C N x K) := by
  rcases x with _ | _ | ⟨n, x⟩ | ⟨j, y⟩ | j
  · exact hx.elim
  · exact hx.elim
  · simp only [Book.step]
    split
    swap; · exact .refl
    rename_i k r _ _
    cases x <;> try exact hx.elim
    case top i j msg =>
      simp only [Book.act]
      split_ifs with a b
      · obtain ⟨t, e, -⟩ := Option.map_eq_some_iff.1 a
        exact leaves_map (leaves_map (leaves_all _ fun _ => let m := moves_phase _ e; ⟨m.1, m.2, m.3, m.4⟩))
      · obtain ⟨t, e, -⟩ := Option.map_eq_some_iff.1 a
        exact leaves_map (leaves_map (leaves_all _ fun _ => let m := moves_phase _ e; ⟨m.1, m.2, m.3, m.4⟩))
      · exact .refl
    case hear i j w =>
      simp only [Book.act]
      split
      · rename_i v e
        refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun c _ => ?_
        show Moves K _
        split_ifs
        exacts [moves_phase _ e, moves_close _ _]
      · exact .refl
    case «open» i j kit =>
      simp only [Book.act]
      split
      · rename_i s v e
        have m (c : (∀ b, p.stage b = s → K.held j (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → K.Free j r.crew (.kit kit)))
            (t o) : Moves K { (K.mark j (fun y => (∃ b, p.stage b = s ∧ y = .block (r.blockAt n i b)) ∨ s = p.last ∧ y = .kit kit) .spent).setPhase
              j (n, i) t with opens := o } :=
          .of rfl rfl (mark_held j _ (by
            rintro _ (⟨b, a, rfl⟩ | ⟨a, rfl⟩)
            · simp [c.1 b a]
            · simp [(c.2 a).1])) (setPhase_phase (K := K.mark j _ _) j _ t fun _ => by simp [Book.mark, e])
        by_cases c : (∀ b, p.stage b = s → K.held j (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → K.Free j r.crew (.kit kit))
        · rw [if_pos c]
          exact leaves_map (leaves_bind (leaves_true _) fun _ _ => leaves_ite
            (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => m c _ _) (m c _ _))
        · rw [if_neg c]; exact .refl
      · exact .refl
    case tell i j ψ D =>
      simp only [Book.act]
      split
      · rename_i s v e
        refine leaves_pure ?_
        dsimp only
        exact moves_ite (moves_phase _ e) (moves_close _ _)
      · exact .refl
    case release i j =>
      simp only [Book.act]
      split
      · rename_i v e
        split
        · rename_i c
          have a : Moves K ((K.mark j (· = .nonce (r.nonce i)) .spent).close j (n, i)) :=
            let m := moves_close (K := K.mark j (· = .nonce (r.nonce i)) .spent) j (n, i)
            .of rfl rfl (fun l y z => mark_held j _ (by rintro _ rfl; simp [c]) l y (m.3 l y z)) m.4
          refine leaves_map ?_
          split
          · refine leaves_bind (leaves_true _) fun t _ => ?_
            show Moves K (ite _ _ _)
            split <;> exact ⟨a.1, a.2, a.3, a.4⟩
          · exact ⟨a.1, a.2, a.3, a.4⟩
        · exact .refl
      · exact .refl
    case close i j => exact moves_close _ _
  · show Moves K _
    split
    · rename_i a e
      have m := moves_close (K := K) j a
      refine .of rfl rfl (fun l z h => ?_) m.4
      by_cases b : l = j ∧ z = y
      · simp [b.1, b.2, e]
      · refine m.3 l z ?_
        by_cases c : l = j
        · subst c; simpa [Book.mark, show z ≠ y from fun d => b ⟨rfl, d⟩] using h
        · simpa [Book.mark, update_of_ne c] using h
    · rename_i h _ e
      exact .of rfl rfl (mark_held j _ (by rintro _ rfl; simp [e])) fun _ _ => id
    · exact .refl
  · refine ⟨rfl, fun l m => ?_, fun l y e => ?_, fun l a e => ?_⟩ <;> by_cases c : l = j
    · subst c
      by_cases d : K.status l m = .joined
      · exact .inr ⟨d, by simp [d]⟩
      · exact .inl (by simp [d])
    · exact .inl (by simp [update_of_ne c])
    · subst c; simp at e
    · simpa [update_of_ne c] using e
    · subst c; simp at e
    · simpa [update_of_ne c] using e
theorem Moves.passed (h : Moves K K') {j n} : K'.status j n = .passed ↔ K.status j n = .passed := by
  rcases h.status j n with a | ⟨a, b⟩ <;> simp [*]
theorem Moves.idle (h : Moves K K') {j n} : K'.status j n = .idle ↔ K.status j n = .idle := by
  rcases h.status j n with a | ⟨a, b⟩ <;> simp [*]
theorem note_book {R : Rings p} (W : Desk R) (named marks) (K : Book p) (x r) : (W.note named marks K x r).1.book = K := by
  unfold Desk.note; split <;> rfl

/-! ## The memory -/
variable {s s' : F.Home C C'} {f f' : (F.setting C C').Func}
theorem number_of (h : s.orders.Nodup) {n o} (e : s.orders[n]? = some o) : s.number o = n := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact h.idxOf_getElem n a
theorem at_number {o} (e : o ∈ s.orders) : s.orders[s.number o]? = some o := List.getElem?_idxOf e
theorem request_at (h : Tied X s f) {o} (e : o ∈ s.orders) : ∃ r, s.desk.book.requests[s.number o]? = some r :=
  ⟨_, List.getElem?_eq_getElem (h.requests.1 ▸ List.idxOf_lt_length_iff.2 e)⟩
/-- The noise of a waiting signer reads its request and its results of batches that it has passed. -/
theorem noise_same (h : Tied X s f) {o j} (w : Pending f o j) (hn : s'.number o = s.number o)
    (hr : ∀ (n : ℕ) r, s.desk.book.requests[n]? = some r → s'.desk.book.requests[n]? = some r)
    (hp : ∀ n, s.desk.book.status j n = .passed → s'.results j n = s.results j n) : noiseOf s' j o = noiseOf s j o := by
  obtain ⟨rid, B₀, e, x, v⟩ := w
  obtain ⟨a, b⟩ := h.listed rid B₀ o j e x v.2.1 v.2.2.1
  obtain ⟨r, c⟩ := request_at h a
  have d := h.requests.2 _ o r (at_number a) c
  simp only [noiseOf, hn, c, hr _ r c, Option.getD_some]
  refine congrArg _ (funext fun i => ?_)
  split_ifs with z
  · have := hp _ (h.carried j _ r i c b (d.1.trans z.1) (d.2 ▸ z.2))
    exact congrArg (Draws.law p) (funext fun _ => by simp only [Home.share, Home.point, this])
  · rfl
/-- The result of a move. -/
def Good (X : F.Rules C C') (s : F.Home C C') (f : (F.setting C C').Func) (s' : F.Home C C') (f' : (F.setting C C').Func) : Prop :=
  Tied X s' f' ∧ ∀ o j, Pending f o j → noiseOf s' j o = noiseOf s j o
theorem good_refl (h : Tied X s f) : Good X s f s f := ⟨h, fun _ _ _ => rfl⟩
theorem tied_step (h : Tied X s f) (t : Step X f f') : Tied X s f' where
  runs := t.runs
  nodup := h.nodup
  requests := h.requests
  listed rid B₁ o j e x a b := by
    obtain ⟨B₀, e₀, x₀, p₀, -⟩ := t.back rid B₁ e
    exact h.listed rid B₀ o j e₀ (x₀ ▸ x) a fun z => b ((p₀ j).2 z)
  unique rid rid' B₁ B₂ o j e e' x x' a b b' := by
    obtain ⟨B₀, e₀, x₀, p₀, -⟩ := t.back rid B₁ e
    obtain ⟨B₃, e₃, x₃, p₃, -⟩ := t.back rid' B₂ e'
    exact h.unique rid rid' B₀ B₃ o j e₀ e₃ (x₀ ▸ x) (x₃ ▸ x') a (fun z => b ((p₀ j).2 z)) fun z => b' ((p₃ j).2 z)
  quiet := h.quiet
  held := h.held
  phase := h.phase
  carried := h.carried
  passed j n o a b c := h.passed j n o a b (t.pending c)
  salts := t.count ▸ h.salts
  free := t.count ▸ t.salt ▸ h.free
  run j m n e := by
    obtain ⟨o, a, b, c, d⟩ := h.run j m n e
    refine ⟨o, a, b, fun rid B₁ z e₁ => ?_, fun out z w => ?_⟩
    · obtain ⟨B₀, e₀, x₀, -⟩ := t.back rid B₁ e₁
      exact x₀.trans (c rid B₀ (t.stays j m rid z) e₀)
    · rcases t.passed j m out z with y | ⟨rid, B₁, y, e₁, no⟩
      · exact d out y (t.pending w)
      · obtain ⟨rid', B₂, e₂, x₂, v⟩ := w
        obtain ⟨B₀, e₀, x₀, p₀, -⟩ := t.back rid B₁ e₁
        obtain ⟨B₃, e₃, x₃, p₃, -⟩ := t.back rid' B₂ e₂
        obtain rfl := h.unique rid rid' B₀ B₃ o j e₀ e₃ (c rid B₀ y e₀) (x₃ ▸ x₂) v.2.1 (h.runs.started j m rid B₀ y e₀)
          fun z => v.2.2.1 ((p₃ j).2 z)
        obtain rfl := Option.some.inj (e₁.symm.trans e₂)
        exact no o x₂ v
  beyond := h.beyond
/-- The book moves, and the rest of the memory stays. -/
theorem good_moves (h : Tied X s f) (m : Moves s.desk.book s'.desk.book) (ho : s'.orders = s.orders) (hs : s'.salts = s.salts)
    (hr : s'.runs = s.runs) (hn : s'.noise = s.noise) (hp : s'.results = s.results) : Good X s f s' f := by
  have num (o) : s'.number o = s.number o := by unfold Front.number; rw [ho]
  refine ⟨⟨h.runs, ho ▸ h.nodup, by rw [m.requests, ho]; exact h.requests, fun rid B₀ o j e x a b => ?_, h.unique,
    fun a j e z => h.quiet a j (hn ▸ e) (m.idle.1 z), fun j y e => m.passed.2 (h.held j y (m.held j y e)),
    fun j a e => m.passed.2 (h.phase j a (m.phase j a e)),
    fun j n r a e z b c => m.passed.2 (h.carried j n r a (m.requests ▸ e) (fun y => z (m.idle.2 y)) b c),
    fun j n o a b => h.passed j n o (m.passed.1 a) (ho ▸ b), hs ▸ h.salts, hr ▸ h.free, fun j k n e => ?_,
    fun j n e => m.idle.2 (h.beyond j n (ho ▸ e))⟩,
    fun o j w => noise_same h w (num o) (fun _ _ e => m.requests ▸ e) fun _ _ => by rw [hp]⟩
  · obtain ⟨c, d⟩ := h.listed rid B₀ o j e x a b
    exact ⟨ho ▸ c, fun z => d (m.idle.1 (num o ▸ z))⟩
  · obtain ⟨o, a, b, c⟩ := h.run j k n (hr ▸ e)
    exact ⟨o, ho ▸ a, fun z => b (m.idle.1 z), c⟩
theorem good_draw (h : Tied X s f) (j) : Leaves (fun r => Good X s f
    (if r.1.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s) r.2) (user X.profile (.draw j) f) := by
  have inv := leaves_mono (draw_kept h.runs.inv j) fun _ a => a.1
  refine leaves_mono (leaves_and inv (P' := fun r => Inv X r.2 → Good X s f
    (if r.1.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s) r.2) ?_) fun _ a => a.2 a.1
  simp only [user]
  split_ifs
  · refine leaves_map (leaves_all _ fun a hi => ?_)
    have r := h.runs
    refine ⟨⟨⟨hi, r.2, r.3, r.4, r.5, r.6, r.7⟩, h.nodup, h.requests, h.listed, h.unique, h.quiet, h.held, h.phase, h.carried, h.passed,
      show update s.salts j (s.salts j + 1) = update f.count j (f.count j + 1) by rw [h.salts], fun l m e => ?_, h.run, h.beyond⟩, fun _ _ _ => rfl⟩
    by_cases b : l = j
    · subst b
      simp only [update_self] at e
      exact h.free l m (.inl (by omega))
    · simp only [update_of_ne b] at e; exact h.free l m e
  · exact fun _ => good_refl h
theorem good_refused (h : Tied X s f) {i o} (t : Starts X f i o (none, f')) : Good X s f s f' := by
  obtain ⟨a, b, c, d, e⟩ := t
  dsimp only at a b c d e
  have pend (o j) : Pending f' o j ↔ Pending f o j := by unfold Pending; rw [d]
  refine ⟨⟨a, h.nodup, h.requests, d ▸ h.listed, d ▸ h.unique, h.quiet, h.held, h.phase, h.carried,
    fun j n o x y z => h.passed j n o x y ((pend o j).1 z), b ▸ h.salts,
    fun j m z => h.free j m (b ▸ z.imp id fun y => ⟨y.1, c j y.2⟩), fun j m n z => ?_, h.beyond⟩, fun _ _ _ => rfl⟩
  obtain ⟨o, x, y, u, v⟩ := h.run j m n z
  exact ⟨o, x, y, d ▸ e ▸ u, fun out w z => v out (e ▸ w) ((pend o j).1 z)⟩
section Began
variable {i o rid B₁} (t : Began f f' i o rid B₁)
include t
/-- A record after the start is an old one, or the record of this start. -/
theorem Began.back {rid' B₂ o' j} (e : f'.records rid' = some B₂) (x : B₂.x = .inl o') (b : B₂.priv j ≠ none) :
    (j = i ∧ rid' = rid ∧ o' = o) ∨ ∃ B₀, f.records rid' = some B₀ ∧ B₀.x = .inl o' ∧ B₀.priv j ≠ none ∧ B₂.given j = B₀.given j := by
  by_cases a : rid' = rid
  · subst a
    rw [t.records, update_self] at e
    obtain rfl := Option.some.inj e
    obtain rfl := Sum.inl.inj (x.symm.trans t.x)
    exact (Classical.em (j = i)).imp (⟨·, rfl, rfl⟩) (t.old j · b)
  · rw [t.records, update_of_ne a] at e; exact .inr ⟨B₂, e, x, b, rfl⟩
theorem Began.pending {o' j} (w : Pending f' o' j) : (j = i ∧ o' = o ∧ j ∈ p.signers o.crew) ∨ Pending f o' j := by
  obtain ⟨rid', B₂, e, x, v⟩ := w
  rcases t.back e x v.2.2.1 with ⟨a, -, rfl⟩ | ⟨B₀, e₀, x₀, b, c⟩
  · exact .inl ⟨a, rfl, v.2.1⟩
  · exact .inr ⟨rid', B₀, e₀, x₀, v.1, v.2.1, b, c ▸ v.2.2.2⟩
/-- An older run keeps its state and the input of its record. -/
theorem Began.older (h : Tied X s f) (r : Runs X f') {j m n} (z : s.runs j m = some n) : f'.stand j m = f.stand j m ∧
    ∀ o', (∀ rid B₀, On (f.stand j m) rid → f.records rid = some B₀ → B₀.x = .inl o') →
      ∀ rid B₀, On (f'.stand j m) rid → f'.records rid = some B₀ → B₀.x = .inl o' := by
  have a : f'.stand j m = f.stand j m := by
    rw [t.stand, put_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    cases z.symm.trans (h.free j _ (.inr ⟨rfl, t.salt⟩))
  refine ⟨a, fun o' u rid' B₂ y e => ?_⟩
  obtain ⟨-, o₂, x₂, -⟩ := r.inv.records rid' B₂ e
  rcases t.back e x₂ (r.started j m rid' B₂ y e) with ⟨rfl, rfl, -⟩ | ⟨B₀, e₀, x₀, -⟩
  · have := r.one j m (f.count j) rid' y (.inl (by rw [t.stand, put_apply, if_pos ⟨rfl, rfl⟩]))
    cases z.symm.trans (h.free j _ (.inr ⟨this, t.salt⟩))
  · exact x₂.trans (x₀.symm.trans (u rid' B₀ (a ▸ y) e₀))
end Began
theorem good_helper (h : Tied X s f) {i o b} (hi : i ∉ p.signers o.crew) (t : Starts X f i o (some b, f')) : Good X s f s f' := by
  obtain ⟨r, hc, hs, -, B₁, t⟩ := t
  dsimp only at r hc hs t
  have pend {o' j} (w : Pending f' o' j) : Pending f o' j := (t.pending w).resolve_left fun a => hi (a.1 ▸ a.2.2)
  have back {rid' B₂ o' j} (e : f'.records rid' = some B₂) (x : B₂.x = .inl o') (a : j ∈ p.signers o'.crew) (c : B₂.priv j ≠ none) :=
    (t.back e x c).resolve_left fun d => hi (d.1 ▸ d.2.2 ▸ a)
  refine ⟨⟨r, h.nodup, h.requests, fun rid B₂ o' j e x a c => ?_, fun rid rid' B₂ B₃ o' j e e' x x' a c c' => ?_, h.quiet, h.held, h.phase,
    h.carried, fun j n o' x y z => h.passed j n o' x y (pend z), hc ▸ h.salts,
    fun j m z => h.free j m (hc ▸ z.imp id fun y => ⟨y.1, hs j y.2⟩), fun j m n z => ?_, h.beyond⟩, fun _ _ _ => rfl⟩
  · obtain ⟨B₀, e₀, x₀, c₀, -⟩ := back e x a c; exact h.listed rid B₀ o' j e₀ x₀ a c₀
  · obtain ⟨B₀, e₀, x₀, c₀, -⟩ := back e x a c
    obtain ⟨B₄, e₄, x₄, c₄, -⟩ := back e' x' a c'
    exact h.unique rid rid' B₀ B₄ o' j e₀ e₄ x₀ x₄ a c₀ c₄
  · obtain ⟨o', x, y, u, v⟩ := h.run j m n z
    obtain ⟨a, c⟩ := t.older h r z
    exact ⟨o', x, y, c o' u, fun out w z => v out (a ▸ w) (pend z)⟩

/-- The memory with a request listed. -/
theorem tied_list (h : Tied X s f) (o : F.Order) : Good X s f { s with toFront := s.list o } f ∧ o ∈ (s.list o).orders ∧
    (s.list o).number o = s.number o := by
  unfold Front.list
  split_ifs with c
  · exact ⟨good_refl h, c, rfl⟩
  all_goals
    have len : s.number o = s.orders.length := List.idxOf_eq_length_iff.2 c
    have num {o'} (e : o' ∈ s.orders) : (s.orders ++ [o]).idxOf o' = s.orders.idxOf o' := List.idxOf_append_of_mem e
    have up (n : ℕ) (r : MoulinCores.Request p) (e : s.desk.book.requests[n]? = some r) : (s.desk.book.requests ++ [s.request o])[n]? = some r := by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
    have last {n} (z : s.orders.length ≤ n) (j) : s.desk.book.status j n = .idle := h.beyond j n z
    refine ⟨⟨⟨h.runs, List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, fun a ha b hb e => c (by rw [← List.mem_singleton.1 hb, ← e]; exact ha)⟩,
      ⟨by simp [Front.book, h.requests.1], fun n o' r e e' => ?_⟩, fun rid B₀ o' j e x a b => ?_, h.unique, h.quiet, h.held, h.phase,
      fun j n r a e z b d => ?_, fun j n o' a b => ?_, h.salts, h.free, fun j m n e => ?_,
      fun j n z => h.beyond j n (by simp at z; omega)⟩, fun o' j w => ?_⟩, by simp, ?_⟩
    · by_cases z : n < s.orders.length
      · exact h.requests.2 n o' r (by rwa [List.getElem?_append_left z] at e)
          (by rwa [show (Front.book _ _).desk.book.requests = s.desk.book.requests ++ [s.request o] from rfl,
            List.getElem?_append_left (h.requests.1 ▸ z)] at e')
      · have e₁ : (s.orders ++ [o])[n]? = some o' := e
        have e₂ : (s.desk.book.requests ++ [s.request o])[n]? = some r := e'
        rw [List.getElem?_append_right (by omega)] at e₁
        rw [List.getElem?_append_right (by rw [h.requests.1]; omega)] at e₂
        obtain rfl : o = o' := List.mem_singleton.1 (List.mem_of_getElem? e₁) |>.symm
        obtain rfl : s.request o = r := List.mem_singleton.1 (List.mem_of_getElem? e₂) |>.symm
        exact ⟨rfl, rfl⟩
    · obtain ⟨u, v⟩ := h.listed rid B₀ o' j e x a b
      exact ⟨List.mem_append_left _ u, fun z => v (by rw [Front.number, ← num u]; exact z)⟩
    · have lt : n < s.orders.length := not_le.1 fun y => z (last y j)
      have e₂ : (s.desk.book.requests ++ [s.request o])[n]? = some r := e
      rw [List.getElem?_append_left (h.requests.1 ▸ lt)] at e₂
      exact h.carried j n r a e₂ z b d
    · have lt : n < s.orders.length := not_le.1 fun y => by cases (last y j).symm.trans a
      exact h.passed j n o' a (by rwa [show (s.orders ++ [o])[n]? = s.orders[n]? from List.getElem?_append_left lt] at b)
    · obtain ⟨o', u, v⟩ := h.run j m n e
      exact ⟨o', by rw [show (s.orders ++ [o])[n]? = s.orders[n]? from List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]; exact u, v⟩
    · obtain ⟨rid, B₀, e, x, v⟩ := id w
      exact noise_same h w (num (h.listed rid B₀ o' j e x v.2.1 v.2.2.1).1) up fun _ _ => rfl
    · show (s.orders ++ [o]).idxOf o = _
      rw [len, List.idxOf_append_of_notMem c]; simp
theorem join_spec {s s' : F.Front} {j o} (e : s.join N C j o = some s') : ∃ r, (s.list o).desk.book.requests[s.number o]? = some r ∧
    (s.list o).desk.book.status j (s.number o) = .idle ∧ (∀ y, r.Carries y → (s.list o).desk.book.held j y = some .free) ∧
    s' = { (s.list o).book (((s.list o).desk.book.mark j r.Carries (.locked (s.number o))).setStatus j (s.number o) .joined) with
      runs := update s.runs j (update (s.runs j) (s.salts j) (some (s.number o))) } := by
  simp only [Front.join, Front.local', Book.step] at e
  cases hk : (s.list o).desk.book.key with
  | none => simp only [hk] at e; simp [pure, Call.refuse] at e
  | some k =>
    cases hr : (s.list o).desk.book.requests[s.number o]? with
    | none => simp only [hk, hr] at e; simp [pure, Call.refuse] at e
    | some r =>
      simp only [hk, hr, Book.act] at e
      by_cases c : j ∈ p.signers r.crew \ C ∧ (s.list o).desk.book.status j (s.number o) = .idle ∧
          (∀ i i' y, r.Names (s.number o) i y → r.Names (s.number o) i' y → i = i') ∧ ∀ y, r.Carries y → (s.list o).desk.book.Free j r.crew y
      · rw [if_pos c] at e
        refine ⟨r, rfl, c.2.1, fun y z => (c.2.2.2 y z).1, ?_⟩
        exact (Option.some.inj (Option.ite_none_right_eq_some.1 e).2).symm
      · rw [if_neg c] at e; simp [pure] at e
theorem list_rest (s : F.Front) (o) : (s.list o).runs = s.runs ∧ (s.list o).salts = s.salts := by unfold Front.list; split_ifs <;> exact ⟨rfl, rfl⟩
theorem status_set (K : Book p) (j n t l m) : (K.setStatus j n t).status l m = if l = j ∧ m = n then t else K.status l m := by
  by_cases e : l = j <;> simp [Book.setStatus, e, update_apply]
theorem good_signer (h : Tied X s f) {j o b} {s' : F.Front} (e : s.join N C j o = some s') (t : Starts X f j o (some b, f')) :
    Good X s f { s with toFront := s' } f' := by
  obtain ⟨r, hr, idle, free, rfl⟩ := join_spec e
  obtain ⟨⟨h₁, law⟩, mem, num⟩ := tied_list h o
  obtain ⟨hruns, hsalts⟩ := list_rest s.toFront o
  rw [← num, ← hruns, ← hsalts]
  rw [← num] at hr idle
  clear num hruns hsalts e
  generalize s.list o = s₁ at *
  obtain ⟨R, hc, hs, gone, B₁, t⟩ := t
  dsimp only at R hc hs gone t h₁ law
  set n := s₁.number o
  set K₁ := (s₁.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined
  have st (l m) : K₁.status l m = if l = j ∧ m = n then .joined else s₁.desk.book.status l m := status_set ..
  have up {l m} (z : s₁.desk.book.status l m ≠ .idle) : K₁.status l m = s₁.desk.book.status l m := by
    rw [st, if_neg]; rintro ⟨rfl, rfl⟩; exact z idle
  have pas {l m} (z : s₁.desk.book.status l m = .passed) : K₁.status l m = .passed := (up (by simp [z])).trans z
  have busy {l m} (z : s₁.desk.book.status l m ≠ .idle) : K₁.status l m ≠ .idle := by rwa [up z]
  have down {l m} (z : K₁.status l m = .passed) : s₁.desk.book.status l m = .passed := by
    rw [st] at z; split_ifs at z; exact z
  have now : K₁.status j n ≠ .idle := by simp [st]
  have new {rid B₀} (e₀ : f.records rid = some B₀) (x : B₀.x = .inl o) (a : j ∈ p.signers o.crew) (c : B₀.priv j ≠ none) : False :=
    (h₁.listed rid B₀ o j e₀ x a c).2 idle
  have pend {l m o'} (z : s₁.desk.book.status l m ≠ .idle) (y : s₁.orders[m]? = some o') (w : Pending f' o' l) : Pending f o' l :=
    (t.pending w).resolve_left (by rintro ⟨rfl, rfl, -⟩; exact z (number_of h₁.nodup y ▸ idle))
  refine ⟨⟨R, h₁.nodup, h₁.requests, fun rid B₂ o' l e x a c => ?_, fun rid rid' B₂ B₃ o' l e e' x x' a c c' => ?_,
    fun a l z => busy (h₁.quiet a l z), fun l y z => pas (h₁.held l y (mark_held j _ (fun y c => by simp [free y c]) l y z)),
    fun l a z => pas (h₁.phase l a z), fun l m r' a e z c d => pas ?_, fun l m o' z y w => ?_, hc ▸ h₁.salts, fun l m z => ?_, fun l m n' z => ?_,
    fun l m z => ?_⟩, fun o' l w => ?_⟩
  · rcases t.back e x c with ⟨rfl, -, rfl⟩ | ⟨B₀, e₀, x₀, c₀, -⟩
    · exact ⟨mem, now⟩
    · exact (h₁.listed rid B₀ o' l e₀ x₀ a c₀).imp id busy
  · rcases t.back e x c with ⟨rfl, u, rfl⟩ | ⟨B₀, e₀, x₀, c₀, -⟩ <;> rcases t.back e' x' c' with ⟨v, u', v'⟩ | ⟨B₄, e₄, x₄, c₄, -⟩
    · exact u.trans u'.symm
    · exact (new e₄ x₄ a c₄).elim
    · subst v v'; exact (new e₀ x₀ a c₀).elim
    · exact h₁.unique rid rid' B₀ B₄ o' l e₀ e₄ x₀ x₄ a c₀ c₄
  · by_cases y : l = j ∧ m = n
    · obtain ⟨rfl, rfl⟩ := y
      obtain rfl : r = r' := Option.some.inj (hr.symm.trans e)
      exact h₁.held l (.nonce (r.nonce a)) (by simp [free _ ⟨c, a, d, .inl rfl⟩])
    · exact h₁.carried l m r' a e (fun w => z ((st l m).trans ((if_neg y).trans w))) c d
  · exact h₁.passed l m o' (down z) y (pend (by simp [down z]) y w)
  · show update s₁.runs j (update (s₁.runs j) (s₁.salts j) (some n)) l m = none
    by_cases y : l = j
    · subst y
      have lt : f.count l < m := z.elim (hc ▸ ·) fun y => absurd gone y.2
      rw [update_self, update_of_ne (by rw [show s₁.salts = f.count from h₁.salts]; omega)]
      exact h₁.free l m (.inl lt)
    · rw [update_of_ne y]; exact h₁.free l m (hc ▸ z.imp id fun y => ⟨y.1, hs l y.2⟩)
  · have z' : put (G := F.setting C C') s₁.runs j (s₁.salts j) (some n) l m = some n' := z
    rw [put_apply] at z'
    split_ifs at z' with y
    · obtain ⟨rfl, rfl⟩ := y
      obtain rfl := Option.some.inj z'
      have a : f'.stand l (s₁.salts l) = .joined b.1 := by rw [t.stand, show s₁.salts = f.count from h₁.salts, put_apply, if_pos ⟨rfl, rfl⟩]
      refine ⟨o, at_number (s := { s with toFront := s₁ }) mem, now, fun rid B₂ u e => ?_, fun out u => by cases a.symm.trans u⟩
      rw [a] at u
      rcases u with u | ⟨_, u⟩ <;> cases u
      rw [t.records, update_self] at e
      exact Option.some.inj e ▸ t.x
    · obtain ⟨o', x, y, u, v⟩ := h₁.run l m n' z'
      obtain ⟨a, c⟩ := t.older h₁ R z'
      exact ⟨o', x, busy y, c o' u, fun out w z => v out (a ▸ w) (pend y x z)⟩
  · show K₁.status l m = .idle
    have := List.idxOf_lt_length_iff.2 mem
    rw [st, if_neg fun y => by have : m = s₁.orders.idxOf o := y.2; have : s₁.orders.length ≤ m := z; omega]
    exact h₁.beyond l m z
  · exact (noise_same h₁ w rfl (fun _ _ => id) fun _ _ => rfl).trans (law o' l w)
theorem good_collect (h : Tied X s f) {j m n r out} (e : s.runs j m = some n) (hd : f.stand j m = .passed out)
    (hs : s.desk.book.status j n = .joined) :
    Good X s f { s with toFront := s.pass j n r out.digest, results := update s.results j (update (s.results j) n (some out)) } f := by
  have st (l k) : (s.pass j n r out.digest).desk.book.status l k = if l = j ∧ k = n then .passed else s.desk.book.status l k :=
    status_set s.desk.book ..
  have pas {l k} (z : s.desk.book.status l k = .passed) : (s.pass j n r out.digest).desk.book.status l k = .passed := by
    rw [st]; split_ifs; exacts [rfl, z]
  have busy {l k} (z : s.desk.book.status l k ≠ .idle) : (s.pass j n r out.digest).desk.book.status l k ≠ .idle := by
    rw [st]; split_ifs; exacts [nofun, z]
  have here : (s.pass j n r out.digest).desk.book.status j n = .passed := by rw [st, if_pos ⟨rfl, rfl⟩]
  have new {y : Item p} (z : r.New n y) : y.batch = n := by
    obtain ⟨i, -, z⟩ := z
    split at z
    · obtain ⟨b, -, rfl⟩ := z; rfl
    · subst z; rfl
    · subst z; rfl
  refine ⟨⟨h.runs, h.nodup, h.requests, fun rid B₀ o l e x a b => (h.listed rid B₀ o l e x a b).imp id busy, h.unique,
    fun a l z => busy (h.quiet a l z), fun l y z => ?_, fun l a z => ?_, fun l k r' a e z c d => pas (h.carried l k r' a e ?_ c d),
    fun l k o z y => ?_, h.salts, h.free, fun l k n' z => ?_, fun l k z => ?_⟩, fun o l w => noise_same h w rfl (fun _ _ => id) fun k z => ?_⟩
  · by_cases a : l = j
    · subst a
      have z' : (s.desk.book.pass n r l).held l y ≠ none := z
      by_cases b : r.New n y
      · exact new b ▸ here
      · refine pas (h.held l y fun c => z' ?_)
        simp only [Book.pass, update_self]
        rw [dif_neg fun ⟨i, u, v⟩ => (u.2.2 y v).elim b fun w => by simp [c] at w, if_neg (by simp [b, c])]; exact c
    · exact pas (h.held l y (by simpa [Front.pass, Front.book, Book.pass, update_of_ne a] using z))
  · by_cases b : l = j
    · subst b
      by_cases c : a.1 = n
      · exact c ▸ here
      · exact pas (h.phase l a (by simpa [Front.pass, Front.book, Book.pass, c] using z))
    · exact pas (h.phase l a (by simpa [Front.pass, Front.book, Book.pass, update_of_ne b] using z))
  · intro y
    rw [show Book.status _ l k = _ from st l k] at z
    split_ifs at z with b
    · obtain ⟨rfl, rfl⟩ := b; cases y.symm.trans hs
    · exact z y
  · rw [show Book.status _ l k = _ from st l k] at z
    split_ifs at z with b
    · obtain ⟨rfl, rfl⟩ := b
      obtain ⟨o', u, -, -, v⟩ := h.run l m k e
      exact Option.some.inj (u.symm.trans y) ▸ v out hd
    · exact h.passed l k o z y
  · obtain ⟨o, u, v, w⟩ := h.run l k n' z
    exact ⟨o, u, busy v, w⟩
  · rw [show Book.status _ l k = _ from st l k, if_neg]
    · exact h.beyond l k z
    · rintro ⟨rfl, rfl⟩; cases (h.beyond l k z).symm.trans hs
  · show update s.results j (update (s.results j) n (some out)) l k = _
    by_cases a : l = j
    · subst a; rw [update_self, update_of_ne (by rintro rfl; cases z.symm.trans hs)]
    · rw [update_of_ne a]
theorem local_fail (s : F.Front) (n j) : Moves s.desk.book (s.local' N C (.act n (.fail j))).2 := by
  simp only [Front.local', Book.step]
  cases s.desk.book.key with
  | none => exact .refl
  | some k =>
    cases s.desk.book.requests[n]? with
    | none => exact .refl
    | some r =>
      simp only [Book.act]
      by_cases c : s.desk.book.status j n = .joined
      · rw [if_pos c]; exact moves_fail c
      · rw [if_neg c]; exact .refl
theorem good_late (h : Tied X s f) (key x marks) : Leaves (fun r => Good X s f r.2 f) (lateCode N key x marks s) := by
  unfold lateCode
  split_ifs with c
  · refine leaves_bind (leaves_via (late_moves c.1) _) fun r m => ?_
    have g : Good X s f { s with desk := (s.desk.note (fun _ => default) marks r.2 x r.1).1 } f :=
      good_moves h (by rw [show Desk.book _ = _ from note_book ..]; exact m) rfl rfl rfl rfl rfl
    dsimp only
    split
    · exact leaves_bind (leaves_true _) fun _ _ => g
    · exact g
  · exact good_refl h
theorem good_left (g : Given X) (h : Tied X s f) (key) (x) (hx : ∀ j o, x ≠ .start j (.inl o)) :
    Leaves (fun r => Good X s f r.2.1 r.2.2) (Over.left N X key x (s, f)) := by
  have step {f'} (t : Step X f f') : Good X s f s f' := ⟨tied_step h t, fun _ _ _ => rfl⟩
  cases x with
  | hash z =>
    rw [left_hash]; split_ifs
    exacts [leaves_map (leaves_all _ fun _ => good_refl h), good_refl h]
  | key named short =>
    rw [left_key]
    show Good X s f (Prod.fst (Prod.snd (ite _ _ _))) (Prod.snd (Prod.snd (ite _ _ _)))
    by_cases a : s.desk.book.keyed
    · rw [if_pos a]; exact good_refl h
    · rw [if_neg a]
      have := good_moves (s' := { s with toFront := { s.book { s.desk.book with
        key := if KeyTest key.2.1 then some key.pub else none, keyed := True } with named } }) h ⟨rfl, fun _ _ => .inl rfl, fun _ _ => id, fun _ _ => id⟩
        rfl rfl rfl rfl rfl
      refine ⟨tied_step this.1 ?_, this.2⟩
      dsimp only
      generalize stored key f short _ = t
      generalize Option.isSome _ = c
      cases c
      swap
      exacts [same h.runs (h.runs.inv.store _).1 rfl rfl rfl rfl, refl h.runs]
  | draw j =>
    rw [left_draw]; split_ifs
    exacts [good_refl h, leaves_map (leaves_via (good_draw h j) _)]
  | start j x =>
    rcases x with o | x
    · exact absurd rfl (hx j o)
    · rw [left_other]; exact good_refl h
  | collect j m =>
    rw [left_collect]
    show Good X s f (Prod.fst (Prod.snd _)) (Prod.snd (Prod.snd _))
    split
    · rename_i n r out e hd
      split_ifs with a
      · obtain ⟨n', u, v⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨r', -, w⟩ := Option.map_eq_some_iff.1 v
        cases w
        exact good_collect h u hd a
      · exact good_refl h
    · exact good_refl h
  | fail j m =>
    rw [left_fail]
    show Good X s f (Option.elim _ _ _) f
    cases s.runs j m with
    | none => exact good_refl h
    | some n => exact good_moves h (local_fail ..) rfl rfl rfl rfl rfl
  | late x marks => rw [left_late]; exact leaves_map (leaves_via (good_late h key x marks) _)
  | engine z =>
    rw [left_engine]
    have a : Step X f (ready f z) := by
      cases z
      case enter => exact same h.runs (h.runs.inv.entry _).1 rfl rfl rfl rfl
      all_goals exact refl h.runs
    have b : (ready f z).stand = f.stand := by cases z <;> rfl
    exact leaves_map (leaves_via (leaves_mono (adv_step g a.runs z) fun r t => step (a.trans b t)) _)
end Kept
open Kept

theorem tied_first (t) : Tied X {} (first t) :=
  ⟨⟨inv_first t, fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e),
      fun _ _ _ _ _ e => (by cases e), fun _ _ _ _ e => by rcases e with e | ⟨_, e⟩ <;> cases e⟩, .nil,
    ⟨rfl, fun _ _ _ e => (by cases e)⟩, fun _ _ _ _ e => (by cases e), fun _ _ _ _ _ _ e => (by cases e), fun _ _ e => absurd rfl e,
    fun _ _ e => absurd rfl e, fun _ _ e => absurd rfl e, fun _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e), rfl,
    fun _ _ _ => rfl, fun _ _ _ e => (by cases e), fun _ _ _ => rfl⟩

theorem keeps : Keeps := by
  rintro p F C C' X N key x ⟨s, f⟩ g h
  show Common.Leaves (fun r : _ × Left F C C' => Kept.Good X s f r.2.1 r.2.2) _
  dsimp only at h
  have other (x) (hx : ∀ j o, x ≠ .start j (.inl o)) := good_left (N := N) g h key x hx
  cases x with
  | start j x =>
    rcases x with o | x
    swap; · exact other _ nofun
    simp only [midLeft]
    split_ifs with a
    · cases e : s.join N C j o with
      | none => exact good_refl h
      | some s' =>
        refine leaves_map (leaves_via (leaves_mono (start_step h.runs j o 0) ?_) _)
        rintro ⟨_ | b, f'⟩ t
        exacts [good_refused h t, good_signer h e t]
    · refine leaves_map (leaves_via (leaves_mono (start_step h.runs j o 0) ?_) _)
      rintro ⟨_ | b, f'⟩ t
      exacts [good_refused h t, good_helper h a t]
  | engine z =>
    cases z
    case enter j m e offset =>
      simp only [midLeft]
      split_ifs with a
      · obtain ⟨hs, hB, hx, -, hj, -⟩ := a.choose_spec
        generalize a.choose = y at hs hB hx hj
        obtain ⟨rid, B₀, o⟩ := y
        dsimp only at hs hB hx hj ⊢
        refine leaves_bind (leaves_true _) fun y _ => ?_
        have pr := h.runs.started j m rid B₀ (.inr ⟨_, hs⟩) hB
        have t := note (f' := { f.note rid { B₀ with priv := update B₀.priv j (some fun a => image key.1.2 (y a)) } with
            entry := put f.entry j m (some fun _ => ()) }) h.runs hB rfl rfl rfl (fun l => by
          by_cases c : l = j
          · subst c; simp [pr]
          · simp [update_of_ne c]) rfl rfl rfl (put_self _ j m) (fun _ _ => id) (.inl ⟨rfl, rfl⟩)
        refine leaves_map (leaves_via (leaves_mono (adversary_step g t.runs _) fun r t' => ?_) _)
        have k := tied_step h (t.trans rfl t')
        refine ⟨⟨k.runs, k.nodup, k.requests, k.listed, k.unique, fun a l z => ?_, k.held, k.phase, k.carried, k.passed, k.salts, k.free, k.run,
          k.beyond⟩, fun _ _ _ => rfl⟩
        by_cases c : a.1 = s.number o ∧ l = j
        · rw [c.1, c.2]; exact (h.listed rid B₀ o j hB hx hj pr).2
        · refine h.quiet a l fun d => z ?_
          show withNoise s (s.number o) j y a l = 0
          unfold withNoise
          split_ifs with b
          · rw [update_of_ne fun u => c ⟨b.1, u⟩]; exact d
          · exact d
      · exact other _ nofun
    all_goals exact other _ nofun
  | _ => exact other _ nofun

end MoulinCores.Run.LateLeft
