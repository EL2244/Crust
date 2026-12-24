import MoulinCores.Proof.Engine.First.Core
import MoulinCores.Proof.Engine.SimLateBook

/-! # What the steps after the message read was passed: an invariant of the public memory -/
noncomputable section
namespace MoulinCores.Run.Client
open Common Common.KeyOnly Finset Function Classical Frame Core AfterMessage
variable {p : Profile} {F : Frame p} (C : Finset p.Party)

/-- The signer waits for the last reply or for Release, or it has closed the attempt. -/
def Ended (B : Book p) (j : p.Party) (a : Name) : Prop := ∀ t v, B.phase j a = some (t, v) → t = .after p.last ∨ t = .releasing
structure Owned (s : F.Front) : Prop where
  fresh : s.desk.book.requests.length = s.orders.length ∧ ∀ j n, s.orders.length ≤ n → s.desk.book.status j n = .idle
  held : ∀ j y, s.desk.book.held j y ≠ none → s.desk.book.status j y.batch = .passed ∧
    ∃ r, s.desk.book.requests[y.batch]? = some r ∧ r.New y.batch y
  joined : ∀ j (n : ℕ) (r : MoulinCores.Request p), s.desk.book.requests[n]? = some r → s.desk.book.status j n ≠ .idle →
    j ∈ p.signers r.crew \ C ∧ ∀ a < r.size, r.program = .attempts → Owns s j (r.nonce a) .nonces
  phase : ∀ j a t v, s.desk.book.phase j a = some (t, v) → Owns s j a .attempts ∧ (t = .after p.last ∨ t = .releasing → Owns s j v.kit .kits)
  releases : ∀ a j v, s.desk.book.releases a j = some v → Owns s j a .attempts ∧ Owns s j v.kit .kits
  last : ∀ a j, s.desk.book.opens a p.last j ≠ none → s.desk.book.status j a.1 = .passed ∧ Ended s.desk.book j a

variable {C} {s s' : F.Front} {N : Counts}
theorem owned_start : Owned C ({} : F.Front) := ⟨⟨rfl, fun _ _ _ => rfl⟩, fun _ _ h => absurd rfl h, fun _ _ _ h => by simp at h, nofun, nofun,
  fun _ _ h => absurd rfl h⟩
theorem new_kit {r : MoulinCores.Request p} {n : ℕ} {κ : Name} (h : r.New n (.kit κ)) : r.program = .kits ∧ κ.2 < r.size := by
  obtain ⟨i, hi, h⟩ := h
  rcases e : r.program with _ | _ | _ <;> rw [e] at h
  · obtain ⟨_, _, h⟩ := h; cases h
  · cases h
  · cases h; exact ⟨rfl, hi⟩
theorem new_nonce {r : MoulinCores.Request p} {n : ℕ} {κ : Name} (h : r.New n (.nonce κ)) : r.program = .nonces ∧ κ.2 < r.size := by
  obtain ⟨i, hi, h⟩ := h
  rcases e : r.program with _ | _ | _ <;> rw [e] at h
  · obtain ⟨_, _, h⟩ := h; cases h
  · cases h; exact ⟨rfl, hi⟩
  · cases h
theorem new_batch {r : MoulinCores.Request p} {n : ℕ} {y} (h : r.New n y) : y.batch = n := by
  obtain ⟨i, -, h⟩ := h
  rcases e : r.program with _ | _ | _ <;> rw [e] at h
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
theorem Owned.kit (h : Owned C s) {j κ} (e : s.desk.book.held j (.kit κ) ≠ none) : Owns s j κ .kits :=
  let ⟨a, r, b, c⟩ := h.held j _ e; ⟨a, r, b, new_kit c⟩
theorem Owned.nonce (h : Owned C s) {j κ} (e : s.desk.book.held j (.nonce κ) ≠ none) : Owns s j κ .nonces :=
  let ⟨a, r, b, c⟩ := h.held j _ e; ⟨a, r, b, new_nonce c⟩
/-- What a signer owns stays owned. -/
theorem owns_mono {j a g} (h : Owns s j a g) (e : ∀ (n : ℕ) r, s.desk.book.requests[n]? = some r → s'.desk.book.requests[n]? = some r)
    (e' : ∀ n, s.desk.book.status j n = .passed → s'.desk.book.status j n = .passed) : Owns s' j a g :=
  let ⟨x, r, y, z⟩ := h; ⟨e' _ x, r, e _ _ y, z⟩
/-- The signer and the nonce of an attempt that is owned. -/
theorem Owned.attempt (h : Owned C s) {j a r} (o : Owns s j a .attempts) (e : s.desk.book.requests[a.1]? = some r) :
    j ∈ p.signers r.crew \ C ∧ Owns s j (r.nonce a.2) .nonces := by
  obtain ⟨x, r', y, z⟩ := o
  cases e.symm.trans y
  have := h.joined j a.1 r e (by simp [x])
  exact ⟨this.1, this.2 _ z.2 z.1⟩
/-- A step that keeps requests and passes. -/
theorem Owned.step (h : Owned C s) (e₀ : s'.orders = s.orders) (e : s'.desk.book.requests = s.desk.book.requests)
    (idle : ∀ j n, s'.desk.book.status j n = .idle ↔ s.desk.book.status j n = .idle)
    (passed : ∀ j n, s.desk.book.status j n = .passed → s'.desk.book.status j n = .passed)
    (held : ∀ j y, s'.desk.book.held j y ≠ none → s.desk.book.held j y ≠ none ∨ s'.desk.book.status j y.batch = .passed ∧
      ∃ r, s.desk.book.requests[y.batch]? = some r ∧ r.New y.batch y)
    (phase : ∀ j a t v, s'.desk.book.phase j a = some (t, v) → Owns s' j a .attempts ∧ (t = .after p.last ∨ t = .releasing → Owns s' j v.kit .kits))
    (releases : ∀ a j v, s'.desk.book.releases a j = some v → s.desk.book.releases a j = some v ∨ s.desk.book.phase j a = some (.releasing, v))
    (last : ∀ a j, s'.desk.book.opens a p.last j ≠ none → s'.desk.book.status j a.1 = .passed ∧ Ended s'.desk.book j a) : Owned C s' := by
  have mono {j a g} (o : Owns s j a g) : Owns s' j a g := owns_mono o (fun _ _ z => e ▸ z) (passed j)
  refine ⟨⟨by rw [e, e₀]; exact h.fresh.1, fun j n z => (idle j n).2 (h.fresh.2 j n (e₀ ▸ z))⟩, fun j y z => ?_, fun j n r x y => ?_, phase, fun a j v z => ?_, last⟩
  · rw [e]; exact (held j y z).elim (fun z => ⟨passed _ _ (h.held j y z).1, (h.held j y z).2⟩) id
  · have := h.joined j n r (e ▸ x) fun z => y ((idle j n).2 z)
    exact ⟨this.1, fun a b c => mono (this.2 a b c)⟩
  · rcases releases a j v z with z | z
    exacts [⟨mono (h.releases a j v z).1, mono (h.releases a j v z).2⟩, ⟨mono (h.phase _ _ _ _ z).1, mono ((h.phase _ _ _ _ z).2 (.inr rfl))⟩]
/-- A change of other parts of the memory. -/
theorem Owned.same (h : Owned C s) (e₀ : s'.orders = s.orders) (e₁ : s'.desk.book.requests = s.desk.book.requests)
    (e₂ : s'.desk.book.status = s.desk.book.status) (e₃ : s'.desk.book.held = s.desk.book.held) (e₄ : s'.desk.book.phase = s.desk.book.phase)
    (e₅ : s'.desk.book.releases = s.desk.book.releases) (e₆ : s'.desk.book.opens = s.desk.book.opens := by rfl) : Owned C s' :=
  have mono {j a g} (o : Owns s j a g) : Owns s' j a g := owns_mono o (fun _ _ z => e₁ ▸ z) fun _ z => e₂ ▸ z
  h.step e₀ e₁ (fun _ _ => by rw [e₂]) (fun _ _ z => e₂ ▸ z) (fun _ _ z => .inl (e₃ ▸ z))
    (fun j a t v z => ⟨mono (h.phase j a t v (e₄ ▸ z)).1, fun y => mono ((h.phase j a t v (e₄ ▸ z)).2 y)⟩) (fun _ _ _ z => .inl (e₅ ▸ z))
    fun a j z => ⟨e₂ ▸ (h.last a j (e₆ ▸ z)).1, fun t v y => (h.last a j (e₆ ▸ z)).2 t v (e₄ ▸ y)⟩

theorem releases_effect (B : Book p) (c : Chal) (x : MoulinCores.Call p) {a j v} (e : (effect C B c x).2.releases a j = some v) :
    B.releases a j = some v ∨ B.phase j a = some (.releasing, v) := by
  cases x with
  | act n x =>
    simp only [effect] at e
    split at e
    · next r _ _ =>
      cases x with
      | release i l =>
        simp only [acted] at e
        split at e
        · next u hu =>
          split_ifs at e <;> first | exact .inl e | skip
          all_goals
            by_cases z : a = (n, i)
            · subst z
              by_cases w : j = l
              · subst w; simp only [update_self] at e; cases e; exact .inr hu
              · simp only [update_self, update_of_ne w] at e; exact .inl e
            · simp only [update_of_ne z] at e; exact .inl e
        · exact .inl e
      | top i l msg => simp only [acted] at e; split_ifs at e <;> exact .inl e
      | hear i l w => simp only [acted] at e; split at e <;> [split_ifs at e; skip] <;> exact .inl e
      | «open» i l kit => simp only [acted] at e; split at e <;> [split_ifs at e; skip] <;> exact .inl e
      | tell i l ψ D => simp only [acted] at e; split at e <;> [split_ifs at e; skip] <;> exact .inl e
      | _ => exact .inl e
    · exact .inl e
  | drop l y => simp only [effect] at e; split at e <;> exact .inl e
  | _ => exact .inl e
variable [Draws] in
/-- After the last stage a signer takes the last reply and releases, and takes no other step. -/
theorem ended_effect (B : Book p) (c : Chal) (x : MoulinCores.Call p) (h : ∀ a j, B.opens a p.last j ≠ none → Ended B j a) {a j}
    (e : (effect C B c x).2.opens a p.last j ≠ none) :
    (B.opens a p.last j ≠ none ∨ ∃ v, B.phase j a = some (.before p.last, v)) ∧ Ended (effect C B c x).2 j a := by
  have set {B' : Book p} {l m u} (e₁ : B'.opens = B.opens) (e₂ : B'.phase = (B.setPhase l m u).phase)
      (hu : Ended B l m → ∀ t v, u = some (t, v) → t = .after p.last ∨ t = .releasing) (e : B'.opens a p.last j ≠ none) :
      (B.opens a p.last j ≠ none ∨ ∃ v, B.phase j a = some (.before p.last, v)) ∧ Ended B' j a := by
    rw [e₁] at e
    refine ⟨.inl e, fun t v z => ?_⟩
    rw [e₂, phase_set] at z
    split_ifs at z with w
    · obtain ⟨rfl, rfl⟩ := w; exact hu (h _ _ e) t v z
    · exact h _ _ e t v z
  have same (e : B.opens a p.last j ≠ none) : (B.opens a p.last j ≠ none ∨ ∃ v, B.phase j a = some (.before p.last, v)) ∧ Ended B j a :=
    ⟨.inl e, h _ _ e⟩
  generalize hB : (effect C B c x).2 = B' at e ⊢
  rcases x with _ | _ | ⟨n, x⟩ | ⟨l, y⟩ | l
  · subst hB; exact same e
  · subst hB; exact same e
  · simp only [effect] at hB
    split at hB
    swap
    · subst hB; exact same e
    cases x <;> simp only [acted] at hB <;> try (subst hB; exact same e)
    case top i l msg =>
      split_ifs at hB with w <;> subst hB <;> first | exact same e | skip
      all_goals
        obtain ⟨⟨_, v₀⟩, e₀, rfl : _ = Phase.ready⟩ := Option.map_eq_some_iff.1 w
        exact set rfl rfl (fun z => by simpa using z _ _ e₀) e
    case hear i l w =>
      split at hB
      · next v₀ e₀ => dsimp only at hB; split_ifs at hB <;> subst hB <;> exact set rfl rfl (fun z => by simpa using z _ _ e₀) e
      · subst hB; exact same e
    case «open» i l κ =>
      split at hB
      swap
      · subst hB; exact same e
      rename_i r _ _ _ s v₀ e₀
      by_cases w : (∀ b, p.stage b = s → B.held l (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → B.Free l r.crew (.kit κ))
      swap
      · rw [if_neg w] at hB; subst hB; exact same e
      rw [if_pos w] at hB
      subst hB
      by_cases z : a = (n, i) ∧ j = l ∧ s = p.last
      · obtain ⟨rfl, rfl, rfl⟩ := z
        refine ⟨.inr ⟨_, e₀⟩, fun t v y => .inl ?_⟩
        cases ((phase_set ..).trans (if_pos ⟨rfl, rfl⟩)).symm.trans y
        rfl
      · have o : B.opens a p.last j ≠ none := fun y => e <| by
          show update B.opens (n, i) (update (B.opens (n, i)) s (update (B.opens (n, i) s) l _)) a p.last j = none
          by_cases x₁ : a = (n, i)
          · subst x₁
            by_cases x₂ : p.last = s
            · subst x₂; rw [update_self, update_self, update_of_ne fun x₃ => z ⟨rfl, x₃, rfl⟩]; exact y
            · rw [update_self, update_of_ne x₂]; exact y
          · rw [update_of_ne x₁]; exact y
        refine ⟨.inl o, fun t v y => h _ _ o t v ?_⟩
        refine ((phase_set ..).trans (if_neg ?_)).symm.trans y
        rintro ⟨rfl, rfl⟩
        simpa using h _ _ o _ _ e₀
    case tell i l ψ D =>
      split at hB
      · next s v₀ e₀ =>
        dsimp only at hB
        split_ifs at hB with w₁ w₂ <;> subst hB
        · exact set rfl rfl (fun _ _ _ z => by cases z; exact .inr rfl) e
        · exact set rfl rfl (fun z => by simpa [w₂] using z _ _ e₀) e
        · exact set rfl rfl (fun _ => nofun) e
      · subst hB; exact same e
    case release i l =>
      split at hB
      · split_ifs at hB <;> subst hB <;> first | exact same e | exact set rfl rfl (fun _ => nofun) e
      · subst hB; exact same e
    case close i l => subst hB; exact set rfl rfl (fun _ => nofun) e
  · simp only [effect] at hB
    split at hB <;> subst hB <;> first | exact same e | exact set rfl rfl (fun _ => nofun) e
  · subst hB
    refine ⟨.inl e, fun t v z => ?_⟩
    by_cases w : j = l
    · subst w; simp [effect] at z
    · exact h _ _ e t v (by simpa [effect, w] using z)
variable [Draws] in
/-- A step after the message. -/
theorem Owned.effect (h : Owned C s) (c : Chal) (x : MoulinCores.Call p) (e₀ : s'.orders = s.orders)
    (e : s'.desk.book = (effect C s.desk.book c x).2) : Owned C s' := by
  have k := keeps_effect C s.desk.book c x
  rw [← e] at k
  have mono {j a g} (o : Owns s j a g) : Owns s' j a g := owns_mono o (fun _ _ z => k.requests ▸ z) fun n => (k.passed j n).2
  refine h.step e₀ k.requests k.idle (fun j n => (k.passed j n).2) (fun j y z => .inl (k.held j y z)) (fun j a t v z => ?_)
    (fun a j v z => releases_effect _ c x (e ▸ z)) fun a j z => ?_
  · obtain ⟨t₀, v₀, z₀, z₁⟩ := k.phase j a t v z
    exact ⟨mono (h.phase _ _ _ _ z₀).1, fun y => mono ((z₁ y).elim (fun w => w.2 ▸ (h.phase _ _ _ _ z₀).2 w.1) h.kit)⟩
  · obtain ⟨u, w⟩ := ended_effect s.desk.book c x (fun a j z => (h.last a j z).2) (e ▸ z)
    exact ⟨(k.passed ..).2 (u.elim (fun u => (h.last a j u).1) fun ⟨_, u⟩ => (h.phase _ _ _ _ u).1.1), e ▸ w⟩

theorem status_set (B : Book p) (j n t l m) : (B.setStatus j n t).status l m = if l = j ∧ m = n then t else B.status l m := by
  by_cases e : l = j <;> simp [Book.setStatus, e, update_apply]
/-- A pass after a join. -/
theorem Owned.pass (h : Owned C s) {j n r} (g : F.Dg) (hr : s.desk.book.requests[n]? = some r) (hs : s.desk.book.status j n = .joined) :
    Owned C (s.pass j n r g) := by
  have st (l m) : (s.pass j n r g).desk.book.status l m = if l = j ∧ m = n then .passed else s.desk.book.status l m := status_set ..
  have passed (l m) (z : s.desk.book.status l m = .passed) : (s.pass j n r g).desk.book.status l m = .passed := by rw [st]; split_ifs <;> [rfl; exact z]
  have mono {l a g'} (o : Owns s l a g') : Owns (s.pass j n r g) l a g' := owns_mono o (fun _ _ z => z) (passed l)
  have new (y) (z : r.New n y) : (s.pass j n r g).desk.book.status j y.batch = .passed ∧ ∃ r, s.desk.book.requests[y.batch]? = some r ∧ r.New y.batch y := by
    rw [new_batch z]; exact ⟨(st j n).trans (if_pos ⟨rfl, rfl⟩), r, hr, z⟩
  refine h.step rfl rfl (fun l m => ?_) passed (fun l y z => ?_) (fun l a t v z => ?_) (fun _ _ _ z => .inl z) fun a l z => ⟨passed _ _ (h.last a l z).1, fun t v y => ?_⟩
  rotate_right
  · refine (h.last a l z).2 t v ?_
    by_cases w : l = j
    · subst w
      simp only [Front.pass, Front.book, Book.pass, update_self] at y
      split_ifs at y with b
      · have := (h.last a l z).1
        rw [b.1, hs] at this
        cases this
      · exact y
    · simpa only [Front.pass, Front.book, Book.pass, update_of_ne w] using y
  · rw [st]; split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z; simp [hs]
    · rfl
  · by_cases w : l = j
    · subst w
      simp only [Front.pass, Front.book, Book.pass, update_self] at z
      split_ifs at z with a b
      · obtain ⟨i, ⟨-, -, c⟩, d⟩ := a
        exact (c y d).elim (fun z => .inr (new y z)) fun z => .inl (by simp [z])
      · exact b.elim (fun z => .inr (new y z)) fun z => .inl (by simp [z])
      · exact .inl z
    · exact .inl (by simpa only [Front.pass, Front.book, Book.pass, update_of_ne w] using z)
  · by_cases w : l = j
    · subst w
      simp only [Front.pass, Front.book, Book.pass, update_self] at z
      split_ifs at z with b
      · cases z
        exact ⟨⟨(st _ _).trans (if_pos ⟨rfl, b.1⟩), r, b.1 ▸ hr, b.2.1, b.2.2.1⟩, by simp⟩
      · exact ⟨mono (h.phase _ _ _ _ z).1, fun y => mono ((h.phase _ _ _ _ z).2 y)⟩
    · simp only [Front.pass, Front.book, Book.pass, update_of_ne w] at z
      exact ⟨mono (h.phase _ _ _ _ z).1, fun y => mono ((h.phase _ _ _ _ z).2 y)⟩
/-- The book after a failure. -/
theorem local_fail (s : F.Front) (n j) : (s.local' N C (.act n (.fail j))).2 = s.desk.book ∨ s.desk.book.status j n = .joined ∧
    (s.local' N C (.act n (.fail j))).2 = (s.desk.book.mark j (s.desk.book.held j · = some (.locked n)) .dropped).setStatus j n .failed := by
  simp only [Front.local', Book.step]
  rcases s.desk.book.key with _ | k
  · exact .inl rfl
  rcases s.desk.book.requests[n]? with _ | r
  · exact .inl rfl
  simp only [Book.act]
  by_cases e : s.desk.book.status j n = .joined
  · rw [if_pos e]; exact .inr ⟨e, rfl⟩
  · rw [if_neg e]; exact .inl rfl
variable [Draws] in
theorem Owned.fail (h : Owned C s) (n j) : Owned C (s.book (s.local' N C (.act n (.fail j))).2) := by
  rcases local_fail (N := N) (C := C) s n j with e | ⟨hs, e⟩ <;> rw [e]
  · exact h.same rfl rfl rfl rfl rfl rfl
  have st (l m) := status_set (s.desk.book.mark j (s.desk.book.held j · = some (.locked n)) .dropped) j n .failed l m
  have passed (l m) (z : s.desk.book.status l m = .passed) := (st l m).trans ((if_neg fun w => by rw [w.1, w.2, hs] at z; cases z).trans z)
  refine h.step rfl rfl (fun l m => ?_) passed (fun l y z => .inl (held_mark _ j _ _ (fun y e => by simp [e]) l y z))
    (fun l a t v z => ⟨owns_mono (h.phase _ _ _ _ z).1 (fun _ _ z => z) (passed l),
      fun y => owns_mono ((h.phase _ _ _ _ z).2 y) (fun _ _ z => z) (passed l)⟩) (fun _ _ _ z => .inl z)
    fun a l z => ⟨passed _ _ (h.last a l z).1, (h.last a l z).2⟩
  refine Iff.trans (iff_of_eq (congrArg (· = Status.idle) (st l m))) ?_
  split_ifs with z
  · obtain ⟨rfl, rfl⟩ := z; simp [hs]
  · rfl
theorem Owned.list (h : Owned C s) (o : F.Order) : Owned C (s.list o) := by
  unfold Front.list
  by_cases e : o ∈ s.orders
  · rwa [if_pos e]
  rw [if_neg e]
  have ext (n : ℕ) (r) (z : s.desk.book.requests[n]? = some r) : (s.desk.book.requests ++ [s.request o])[n]? = some r := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 z).1]; exact z
  refine ⟨⟨by simp [Front.book, h.fresh.1], fun j n z => h.fresh.2 j n (by simp at z; omega)⟩,
    fun j y z => ⟨(h.held j y z).1, let ⟨r, a, b⟩ := (h.held j y z).2; ⟨r, ext _ _ a, b⟩⟩, fun j n r x y => ?_,
    fun j a t v z => ⟨owns_mono (h.phase j a t v z).1 ext fun _ z => z, fun y => owns_mono ((h.phase j a t v z).2 y) ext fun _ z => z⟩,
    fun a j v z => ⟨owns_mono (h.releases a j v z).1 ext fun _ z => z, owns_mono (h.releases a j v z).2 ext fun _ z => z⟩, h.last⟩
  have lt : n < s.desk.book.requests.length := h.fresh.1 ▸ not_le.1 fun z => y (h.fresh.2 j n z)
  have := h.joined j n r ((List.getElem?_append_left lt).symm.trans x) y
  exact ⟨this.1, fun a b c => owns_mono (this.2 a b c) ext fun _ z => z⟩
/-- The book after a join. -/
theorem local_join (s : F.Front) (n j) (e : (s.local' N C (.act n (.join j))).1.isSome) : ∃ r, s.desk.book.requests[n]? = some r ∧
    j ∈ p.signers r.crew \ C ∧ s.desk.book.status j n = .idle ∧ (∀ y, r.Carries y → s.desk.book.Free j r.crew y) ∧
    (s.local' N C (.act n (.join j))).2 = (s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined := by
  simp only [Front.local', Book.step] at e ⊢
  rcases hk : s.desk.book.key with _ | k
  · rw [hk] at e; cases e
  rcases hr : s.desk.book.requests[n]? with _ | r
  · rw [hk, hr] at e; cases e
  rw [hk, hr] at e
  simp only [Book.act] at e ⊢
  split_ifs at e ⊢ with z
  · exact ⟨r, rfl, z.1, z.2.1, z.2.2.2, rfl⟩
  · cases e
variable [Draws] in
theorem Owned.join (h : Owned C s) {j o} (e : s.join N C j o = some s') : Owned C s' := by
  simp only [Front.join] at e
  split_ifs at e with z
  cases e
  replace h := h.list o
  generalize s.list o = t at h z ⊢
  obtain ⟨r, hr, hj, hs, hf, e⟩ := local_join t _ j z.1
  generalize s.number o = n at *
  have st (l m) := status_set (t.desk.book.mark j r.Carries (.locked n)) j n .joined l m
  have passed (l m) (z : t.desk.book.status l m = .passed) := (st l m).trans ((if_neg fun w => by rw [w.1, w.2, hs] at z; cases z).trans z)
  rw [e]
  refine ⟨⟨h.fresh.1, fun l m y => (st l m).trans ((if_neg fun w => ?_).trans (h.fresh.2 l m y))⟩, fun l y x => ?_, fun l m q x y => ?_,
    fun l a u v x => ⟨owns_mono (h.phase _ _ _ _ x).1 (fun _ _ z => z) (passed l),
      fun y => owns_mono ((h.phase _ _ _ _ x).2 y) (fun _ _ z => z) (passed l)⟩,
    fun a l v x => ⟨owns_mono (h.releases _ _ _ x).1 (fun _ _ z => z) (passed l), owns_mono (h.releases _ _ _ x).2 (fun _ _ z => z) (passed l)⟩,
    fun a l z => ⟨passed _ _ (h.last a l z).1, (h.last a l z).2⟩⟩
  · have := (List.getElem?_eq_some_iff.1 hr).1
    have := h.fresh.1; have := w.2; change t.orders.length ≤ m at y; omega
  · have := h.held l y (held_mark _ j _ _ (fun y c => by simp [(hf y c).1]) l y x)
    exact ⟨passed _ _ this.1, this.2⟩
  · by_cases w : l = j ∧ m = n
    · obtain ⟨rfl, rfl⟩ := w
      cases hr.symm.trans x
      exact ⟨hj, fun a b c => owns_mono (h.nonce (by simp [(hf _ ⟨c, a, b, .inl rfl⟩).1])) (fun _ _ z => z) (passed l)⟩
    · have := h.joined l m q x fun z => y ((st l m).trans ((if_neg w).trans z))
      exact ⟨this.1, fun a b c => owns_mono (this.2 a b c) (fun _ _ z => z) (passed l)⟩

end MoulinCores.Run.Client
