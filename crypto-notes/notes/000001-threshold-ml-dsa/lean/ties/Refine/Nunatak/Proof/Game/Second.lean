import Refine.Nunatak.Proof.Game.Since
import Refine.Nunatak.Proof.Game.Read
/-! # E₂'s call cosign in lockstep: against alone and against the model's parties -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {c : Corruption} {K : Keys} {p : Party} {mac : Mac} {k : ℕ}

theorem peer_one (n : NRec) : (peer n 1).At n.roles 1 := (peer_at 1 1).2 rfl
theorem peer_two (n : NRec) : ¬ (peer n 1).At n.roles 2 := fun x => by have := (peer_at 1 2).1 x; cases this
theorem honest_two (hc : Honest c p) {n : NRec} (h : n.roles 2 = p) : ¬ c.At n.roles 2 := fun ⟨a, b⟩ =>
  hc ⟨a, by rw [← h, ← b]; exact (n.roles.apply_symm_apply c.party).symm⟩
theorem mem_of_find {M : Names} {st : MState} {id : Name} {r : ARec} {n : NRec} (f : st.find (M.attempt id) = some (r, n))
    (len : M.attempts.length = st.attempts.length) : id ∈ M.attempts := by
  have := (List.getElem?_eq_some_iff.1 (find_iff.1 f).1).1
  exact List.idxOf_lt_length_iff.1 (len ▸ this)
@[simp] theorem heard_forged (N : Notes) (t : ℕ) (s : String) (len : ℕ) (log x : Bytes) :
    (Second.heard N mac c p t s len log x).forged = if x.length = len ∧ (N.linkAt mac p t).Sealed s log x then
      (N.flag c p t s (log ++ x.take (len - 32))).forged else N.forged := by
  unfold Second.heard; split <;> rfl
theorem pair_drop {n : Note} {t u : ℕ} (h : n.Pair c t) : (n.drop u).Pair c t := h
theorem flag_of_forged {N : Notes} {t : ℕ} {s : String} {d : Bytes} (f : (N.flag c p t s d).forged = false)
    (pair : (N.party p).Pair c t) : (((N.party p).id t).1, s, d) ∈ N.sealed := sealed_of_flag f pair

/-- What the model does with an item of E₁'s message. -/
inductive ItemKind (N : Notes) (st : MState) (z : Session) (i : Item) : Outcome (List Bytes) → Prop
  | refused (e : Abort) : ItemKind N st z i ((.error e, N), st)
  | other (u : Stage) : (N.party p).steps[i.pos]? = some u → (∀ t log, u ≠ .answered t log) →
      ItemKind N st z i ((.error .Order, N.upd p fun y => (y.onSteps (·.set i.pos .done)).dropStage u), st)
  | spent (t : ℕ) (log : Bytes) : (N.party p).steps[i.pos]? = some (.answered t log) →
      ItemKind N st z i ((.error .Used, (N.upd p (·.onSteps (·.set i.pos .done))).upd p (·.drop t)), st)
  | start (t : ℕ) (m : NonceNote) (r : ARec) (n : NRec) : Second.gate N p k i z = .ok t →
      Placed p (N.party p) N.names st t m r n 1 → n.roles 2 = p → r.message 1 = none → n.spent 1 = false →
      (i.body.length = 832 → (N.linkAt mac p t).Sealed "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body →
        c.At n.roles 1 ∨ r.message 0 = some z.msg) →
      ItemKind N st z i (Outcome.after (fun y => .ok [y])
        (Second.answerOut N st mac c p t K r n (N.names.attempt ((N.party p).id t)) z i.body))
  | answered (t : ℕ) (log : Bytes) (m : NonceNote) (r : ARec) (n : NRec) (ch : Challenge) : i.kind ≠ 0 →
      (N.party p).steps[i.pos]? = some (.answered t log) → Placed p (N.party p) N.names st t m r n 1 → n.roles 2 = p →
      r.message 1 = some z.msg → r.challenge 1 = some ch → n.live 1 = some (N.names.attempt ((N.party p).id t)) →
      n.spent 1 = false → (i.kind = 1 → i.body.length = 8155 → (N.linkAt mac p t).Sealed "3" log i.body →
        c.At n.roles 1 ∨ r.message 0 = some z.msg) →
      ItemKind N st z i (Second.answeredOut (N.upd p (·.onSteps (·.set i.pos .done))) st mac c p t k K c r n
        (N.names.attempt ((N.party p).id t)) i log z.msg ch)

theorem answerOut_fst {N : Notes} {s₁ s₂ : MState} {t : ℕ} {r : ARec} {n : NRec} {j : ℕ} {z : Session} {x : Bytes} :
    (Second.answerOut N s₁ mac c p t K r n j z x).1 = (Second.answerOut N s₂ mac c p t K r n j z x).1 := by
  unfold Second.answerOut; dsimp only; split <;> rfl
theorem answerOut_logEq {N : Notes} {s₁ s₂ : MState} (l : LogEq s₁ s₂) {t : ℕ} {r : ARec} {n : NRec} {j : ℕ} {z : Session}
    {x : Bytes} : LogEq (Second.answerOut N s₁ mac c p t K r n j z x).2 (Second.answerOut N s₂ mac c p t K r n j z x).2 := by
  unfold Second.answerOut
  dsimp only
  split
  · split
    · exact (l.put _ _ _ _ _).endSession p
    · exact l
  · exact l.put _ _ _ _ _
theorem answerOut_forged {N : Notes} {st : MState} {t : ℕ} {r : ARec} {n : NRec} {j : ℕ} {z : Session} {x : Bytes} :
    (Second.answerOut N st mac c p t K r n j z x).1.2.forged =
      (Second.heard N mac c p t "1" 832 (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) x).forged := by
  unfold Second.answerOut; dsimp only; split
  · dsimp only; split <;> rfl
  · rfl
theorem answeredOut_fst {N : Notes} {s₁ s₂ : MState} {c₁ c₂ : Corruption} {t : ℕ} {r : ARec} {n : NRec} {j : ℕ} {i : Item}
    {log msg : Bytes} {ch : Challenge} :
    (Second.answeredOut N s₁ mac c p t k K c₁ r n j i log msg ch).1 =
      (Second.answeredOut N s₂ mac c p t k K c₂ r n j i log msg ch).1 := by
  unfold Second.answeredOut Second.closeOut Second.skipOut Second.testOut
  dsimp only
  split_ifs <;> (try split) <;> rfl
theorem answeredOut_logEq {N : Notes} {s₁ s₂ : MState} (l : LogEq s₁ s₂) {c₁ c₂ : Corruption} {t : ℕ} {r : ARec} {n : NRec}
    {j : ℕ} {i : Item} {log msg : Bytes} {ch : Challenge} :
    LogEq (Second.answeredOut N s₁ mac c p t k K c₁ r n j i log msg ch).2
      (Second.answeredOut N s₂ mac c p t k K c₂ r n j i log msg ch).2 := by
  unfold Second.answeredOut Second.closeOut Second.skipOut Second.testOut
  dsimp only
  split_ifs
  · split; exacts [l, l.put _ _ _ _ _]
  · exact l
  · exact l
  · split; exacts [l, l.put _ _ _ _ _]
  · split
    · split; exacts [l.endSession p, l]
    · exact l.put _ _ _ _ _

theorem closeOut_forged {N : Notes} {st : MState} {c' : Corruption} {t : ℕ} {r : ARec} {n : NRec} {j : ℕ} {i : Item}
    {log msg : Bytes} {ch : Challenge} (hk : i.kind = 2) (hb : i.body = (N.linkAt mac p t).tag "close" log) :
    (Second.answeredOut N st mac c p t k K c' r n j i log msg ch).1.2.forged = (N.flag c p t "close" log).forged := by
  unfold Second.answeredOut Second.closeOut notice
  rw [if_pos hk, hb, if_neg (by simp), if_neg (by simp)]; rfl
theorem open_forged {N : Notes} {st : MState} {c' : Corruption} {t : ℕ} {r : ARec} {n : NRec} {j : ℕ} {i : Item}
    {log msg : Bytes} {ch : Challenge} (hk : i.kind = 1) (unspent : (N.party p).spent t = false) (len : i.body.length = 8155)
    (sealed : (N.linkAt mac p t).Sealed "3" log i.body) :
    (Second.answeredOut N st mac c p t k K c' r n j i log msg ch).1.2.forged =
      ((N.upd p (·.drop t)).flag c p t "3" (log ++ i.body.take 8123)).forged := by
  have lk : (N.upd p (·.drop t)).linkAt mac p t = N.linkAt mac p t := Second.linkAt_upd _ _ _ _ _ (by simp)
  have hs : skipOf (N.linkAt mac p t) log i.body = .ok ((N.linkAt mac p t).tag "skip" (log ++ i.body)) := by
    unfold skipOf; rw [if_neg (by omega), if_neg (by simpa using sealed)]
  unfold Second.answeredOut
  rw [if_neg (by omega), if_neg (by omega), if_neg (by simp [unspent])]
  split_ifs
  · unfold Second.skipOut; rw [hs]; rfl
  · unfold Second.testOut; dsimp only
    split
    · simp only [upd_forged, heard_forged, lk, if_pos (And.intro len sealed)]
    · dsimp only
      split <;> simp only [seal_forged, Second.releasing_forged, heard_forged, lk, if_pos (And.intro len sealed)]

theorem cosign_spent (h : Host) {N : Notes} (st : MState) {i : Item} {t : ℕ} {log : Bytes} (hk : i.kind = 1)
    (o : (N.party p).steps[i.pos]? = some (.answered t log)) (s : (N.party p).spent t = true) :
    sem h (cosignItem mac c p k i) N st =
      pure ((.error .Used, (N.upd p (·.onSteps (·.set i.pos .done))).upd p (·.drop t)), st) := by
  unfold cosignItem
  rw [if_neg (by omega), sem_bind, sem_takeStep, o, pure_bind]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), sem_bind_ok _ _ _ (sem_me ..), if_pos (by rw [upd_party]; exact s), sem_fail]

variable (hc : Honest c p)
include hc
/-- **One item, on both hosts.** -/
theorem item_runs {S : ℕ → Signer → Prop} (i : Item) {N : Notes} {s₁ s₂ : MState} (l : LogEq s₁ s₂)
    (snd : Sound p (N.party p) N.names s₂) (L : Links c K S N s₂) {z : Session} (hz : (N.party p).session = some z) :
    ∃ o₁ o₂, sem (alone K) (cosignItem mac c p k i) N s₁ = pure o₁ ∧ (o₁.1.2.forged = false →
      sem (model c K) (cosignItem mac c p k i) N s₂ = pure o₂ ∧ o₁.1 = o₂.1 ∧ LogEq o₁.2 o₂.2 ∧
        ItemKind (c := c) (K := K) (p := p) (mac := mac) (k := k) N s₂ z i o₂) ∧ (o₁.1.2.forged = true →
      sem (model c K) (cosignItem mac c p k i) N s₂ = pure (o₁.1, o₂.2) ∨
      (∃ t, Second.gate N p k i z = .ok t ∧ (i.kind = 0 ∧ i.body.length = 832) ∧
        (N.linkAt mac p t).Sealed "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body ∧
        (N.flag c p t "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ i.body.take (832 - 32))).forged = true) ∨
      ∃ t log, i.kind ≠ 0 ∧ (N.party p).steps[i.pos]? = some (.answered t log) ∧
        (i.kind = 2 ∧ i.body = (N.linkAt mac p t).tag "close" log ∧
          ((N.upd p (·.onSteps (·.set i.pos .done))).flag c p t "close" log).forged = true ∨
        (i.kind = 1 ∧ (N.party p).spent t = false) ∧ i.body.length = 8155 ∧ (N.linkAt mac p t).Sealed "3" log i.body ∧
          (((N.upd p (·.onSteps (·.set i.pos .done))).upd p (·.drop t)).flag c p t "3"
            (log ++ i.body.take (8155 - 32))).forged = true)) := by
  have hm : z.msg.length < 2 ^ 30 := (L.shaped p z hz).1
  have steps : (N.party p).steps = z.steps := by simp [Note.steps, hz]
  by_cases e : i.kind = 0
  · simp only [Second.cosignItem_start _ mac c e]
    cases g : Second.gate N p k i z with
    | error a =>
      refine ⟨((.error a, N), s₁), ((.error a, N), s₂), sem_bind_error _ _ _ (Second.answerItem_refused _ mac c hz g),
        fun _ => ⟨sem_bind_error _ _ _ (Second.answerItem_refused _ mac c hz g), rfl, l, .refused a⟩,
        fun _ => .inl (sem_bind_error _ _ _ (Second.answerItem_refused _ mac c hz g))⟩
    | ok t =>
      obtain ⟨m, r, n, P, role, fresh, free⟩ := Second.gate_placed snd g
      have f₂ := P.find
      have f₁ : s₁.find (N.names.attempt ((N.party p).id t)) = some (r, n) := (l.find _).trans f₂
      have E₁ := Second.answerItem_eq (alone K) mac c (c' := peer n 1) (K := K) hz g rfl f₁ role fresh free (peer_two n)
        (fun x e => alone_step K e f₁) fun _ _ => ⟨received_peer 1 _ _, .inl (peer_one n)⟩
      refine ⟨_, Outcome.after (fun y => .ok [y])
        (Second.answerOut N s₂ mac c p t K r n (N.names.attempt ((N.party p).id t)) z i.body),
        sem_after E₁ (fun _ _ _ => rfl), fun u => ?_, fun u => ?_⟩
      swap
      · by_cases x : i.body.length = 832 ∧ (N.linkAt mac p t).Sealed "1"
            (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body
        · refine .inr (.inl ⟨t, rfl, ⟨e, x.1⟩, x.2, ?_⟩)
          have u' : (Second.answerOut N s₁ mac c p t K r n (N.names.attempt ((N.party p).id t)) z i.body).1.2.forged = true := u
          rwa [answerOut_forged, heard_forged, if_pos x] at u'
        · refine .inl ((sem_after (Second.answerItem_eq (model c K) mac c (c' := c) (K := K) hz g rfl f₂ role fresh free
            (honest_two hc role) (fun _ _ => rfl) fun a b => absurd ⟨a, b⟩ x) fun _ _ _ => rfl).trans ?_)
          simp only [Outcome.after]; rw [answerOut_fst (s₂ := s₁)]
      have got : (N.party p).session = some z → (i.body.length = 832 → (N.linkAt mac p t).Sealed "1"
          (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body →
          received (c.At n.roles 1) (read1 i.body) r.sent1 = some (read1 i.body) ∧
            (c.At n.roles 1 ∨ r.message 0 = some z.msg)) := fun _ a b => by
        refine L.got1 (mem_of_find f₂ snd.names.2.2.2.2.2) hm f₂ i.body fun x => ?_
        have u' : (Second.answerOut N s₁ mac c p t K r n (N.names.attempt ((N.party p).id t)) z i.body).1.2.forged = false := by
          simpa [Outcome.after] using u
        rw [answerOut_forged, heard_forged, if_pos ⟨a, b⟩] at u'
        exact flag_of_forged u' (pair_of P.roles.1 P.roles.2.1 x (honest_two hc role))
      have E₂ := Second.answerItem_eq (model c K) mac c (c' := c) (K := K) hz g rfl f₂ role fresh free (honest_two hc role)
        (fun _ _ => rfl) (got hz)
      exact ⟨sem_after E₂ (fun _ _ _ => rfl), by simp only [Outcome.after]; rw [answerOut_fst], answerOut_logEq l,
        .start t m r n g P role fresh free fun a b => (got hz a b).2⟩
  · cases ho : (N.party p).steps[i.pos]? with
    | none =>
      exact ⟨((.error .Order, N), s₁), ((.error .Order, N), s₂), Second.cosignItem_absent _ mac c e ho,
        fun _ => ⟨Second.cosignItem_absent _ mac c e ho, rfl, l, .refused _⟩, fun _ => .inl (Second.cosignItem_absent _ mac c e ho)⟩
    | some u =>
      by_cases d : ∀ t log, u ≠ .answered t log
      · exact ⟨_, _, Second.cosignItem_other _ mac c e ho d,
          fun _ => ⟨Second.cosignItem_other _ mac c e ho d, rfl, l, .other u ho d⟩,
          fun _ => .inl (Second.cosignItem_other _ mac c e ho d)⟩
      push_neg at d
      obtain ⟨t, log, rfl⟩ := d
      by_cases sp : i.kind = 1 ∧ (N.party p).spent t = true
      · exact ⟨_, _, cosign_spent _ _ sp.1 ho sp.2, fun _ => ⟨cosign_spent _ _ sp.1 ho sp.2, rfl, l, .spent t log ho⟩,
          fun _ => .inl (cosign_spent _ _ sp.1 ho sp.2)⟩
      have un (x : i.kind = 1) : (N.party p).spent t = false := by simpa [x] using sp
      have un' (x : i.kind = 1) : ((N.upd p (·.onSteps (·.set i.pos .done))).party p).spent t = false := by
        rw [upd_party]; exact un x
      have o : z.steps[i.pos]? = some (.answered t log) := steps ▸ ho
      obtain ⟨m, r, n, ch, P, role, took, hch, live, free⟩ := Second.answered_placed snd hz o
      have f₂ := P.find
      have f₁ : s₁.find (N.names.attempt ((N.party p).id t)) = some (r, n) := (l.find _).trans f₂
      have E₁ := Second.cosignItem_eq (alone K) mac c (c' := peer n 1) (K := K) (k := k) e ho rfl f₁ role took hch live free
        (peer_two n) (fun x e => alone_step K e f₁) (fun _ _ => .inl (peer_one n)) fun _ _ _ => received_peer 1 _ _
      refine ⟨_, Second.answeredOut (N.upd p (·.onSteps (·.set i.pos .done))) s₂ mac c p t k K c r n
        (N.names.attempt ((N.party p).id t)) i log z.msg ch, E₁, fun u => ?_, fun u => ?_⟩
      swap
      · have lk : (N.upd p (·.onSteps (·.set i.pos .done))).linkAt mac p t = N.linkAt mac p t :=
          Second.linkAt_upd _ _ _ _ _ (by simp)
        by_cases x : i.kind = 2 ∧ i.body = (N.linkAt mac p t).tag "close" log
        · exact .inr (.inr ⟨t, log, e, rfl, .inl ⟨x.1, x.2, (closeOut_forged x.1 (lk ▸ x.2)).symm.trans u⟩⟩)
        by_cases y : i.kind = 1 ∧ i.body.length = 8155 ∧ (N.linkAt mac p t).Sealed "3" log i.body
        · exact .inr (.inr ⟨t, log, e, rfl, .inr ⟨⟨y.1, un y.1⟩, y.2.1, y.2.2,
            (open_forged y.1 (un' y.1) y.2.1 (lk ▸ y.2.2)).symm.trans u⟩⟩)
        refine .inl ((Second.cosignItem_eq (model c K) mac c (c' := c) (K := K) (k := k) e ho rfl f₂ role took hch live free
          (honest_two hc role) (fun _ _ => rfl) (fun a b => absurd ⟨a, b⟩ x) fun a b d => absurd ⟨a, b, d⟩ y).trans ?_)
        rw [← answeredOut_fst (s₁ := s₂) (c₁ := c)]
      have hid := mem_of_find f₂ snd.names.2.2.2.2.2
      have hlog : ∃ y, y.length = 4736 ∧ log = header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ y :=
        (L.shaped p z hz).2 _ (List.mem_of_getElem? o) t rfl
      have pair (x : ¬ c.At n.roles 1) : ((N.upd p (·.onSteps (·.set i.pos .done))).party p).Pair c t := by
        rw [upd_party]; exact pair_of (by simpa using P.roles.1) P.roles.2.1 x (honest_two hc role)
      have lk : (N.upd p (·.onSteps (·.set i.pos .done))).linkAt mac p t = N.linkAt mac p t :=
        Second.linkAt_upd _ _ _ _ _ (by simp)
      have E₂ := Second.cosignItem_eq (model c K) mac c (c' := c) (K := K) (k := k) e ho rfl f₂ role took hch live free
        (honest_two hc role) (fun _ _ => rfl) (fun hk hb => L.gotClose hid hm f₂ hlog fun x => by
          rw [← lk] at hb
          have := flag_of_forged ((closeOut_forged hk hb).symm.trans u) (pair x)
          simpa using this) (fun hk len sealed => L.got3 hid hm f₂ hlog i.body fun x => by
          rw [← lk] at sealed
          have := flag_of_forged ((open_forged hk (un' hk) len sealed).symm.trans u) (by rw [upd_party]; exact pair_drop (by simpa using pair x))
          simpa using this)
      refine ⟨E₂, answeredOut_fst, answeredOut_logEq l, .answered t log m r n ch e ho P role took hch live free
        fun hk len sealed => ?_⟩
      by_cases x : c.At n.roles 1
      · exact .inl x
      rw [← lk] at sealed
      have y := flag_of_forged ((open_forged hk (un' hk) len sealed).symm.trans u) (by rw [upd_party]; exact pair_drop (by simpa using pair x))
      obtain ⟨w, -, rfl⟩ := hlog
      obtain ⟨r', n', f', told⟩ := L.told (sid := ((N.party p).id t).1) (num := ((N.party p).id t).2)
        (rest := w ++ i.body.take 8123) (s := "3") hid hm (by simpa using y)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (f₂.symm.trans f'))
      exact .inr (told.2.2.1 rfl).1

end Refine.Nunatak.Code
