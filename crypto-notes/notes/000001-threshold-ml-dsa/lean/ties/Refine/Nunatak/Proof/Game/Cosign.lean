import Refine.Nunatak.Proof.Game.SecondSince
/-! # The call cosign in lockstep -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

namespace Second
variable {c : Corruption} {K : Keys} {p : Party} {S : ℕ → Signer → Prop} {N₀ : Notes} {st₀ : MState}
  {N N' : Notes} {s : MState} {z : Session} {mac : Mac} {k t : ℕ} {i : Item}
theorem Walk.upd (w : Walk p N N' z) {f : Note → Note} (g : Grows (N'.party p) (f (N'.party p)))
    (e : (f (N'.party p)).session = (N'.party p).session) : Walk p N (N'.upd p f) z := by
  obtain ⟨z', hz', a, b, d⟩ := w.session
  refine ⟨fun p' x => by rw [upd_party_ne _ _ _ x]; exact w.others p' x, w.names, by rw [upd_party]; exact w.grows.trans g,
    z', by rw [upd_party, Option.mem_def, e]; exact hz', a, b, fun u hu t ht => ?_⟩
  rw [upd_party]
  exact (d u hu t ht).imp id fun x => ⟨x.1.grow g, x.2⟩
theorem Walk.same (w : Walk p N N' z) {N'' : Notes} (a : N''.party = N'.party) (b : N''.approvals = N'.approvals)
    (d : N''.names = N'.names) (e : N''.link = N'.link) : Walk p N N'' z :=
  ⟨by rw [a, b]; exact w.others, by rw [d, e]; exact w.names, by rw [a]; exact w.grows, by rw [a]; exact w.session⟩
theorem Walk.flag (w : Walk p N N' z) (u pu d) : Walk p N (N'.flag c p u pu d) z := w.same (by simp) (by simp) (by simp) (by simp)
theorem Walk.seal (w : Walk p N N' z) (u pu d) : Walk p N (N'.seal u pu d) z := w.same rfl rfl rfl rfl
theorem Walk.heard (w : Walk p N N' z) (u pu len log x) : Walk p N (Nunatak.Second.heard N' mac c p u pu len log x) z :=
  w.same (by simp) (by simp) (by simp) (by simp)
theorem Walk.drop (w : Walk p N N' z) (u) : Walk p N (N'.upd p (·.drop u)) z := w.upd (grows_drop _ _) rfl
theorem Walk.steps (w : Walk p N N' z) {g : Session → Session} (hg : ∀ y, (g y).msg = y.msg ∧ (g y).width = y.width ∧
    ∀ u ∈ (g y).steps, ∀ t ∈ u.attempt, u ∈ y.steps ∨ Taken (N.party p) (N'.party p) t ∧ Shaped ((N.party p).id t) z.msg u) :
    Walk p N (N'.upd p (·.inSession g)) z := by
  obtain ⟨z', hz', a, b, d⟩ := w.session
  refine ⟨fun p' x => by rw [upd_party_ne _ _ _ x]; exact w.others p' x, w.names,
    by rw [upd_party]; exact w.grows.trans (grows_same rfl rfl rfl), g z',
    by rw [upd_party]; simp [Note.inSession, Option.mem_def.1 hz'], (hg z').1.trans a, (hg z').2.1.trans b, fun u hu t ht => ?_⟩
  rw [upd_party]
  rcases (hg z').2.2 u hu t ht with x | x
  exacts [d u x t ht, .inr x]
theorem Walk.releasing (w : Walk p N N' z) : Walk p N (Nunatak.Second.releasing N' p k) z := by
  have v := w.steps (g := ({ · with released := true })) fun _ => ⟨rfl, rfl, fun _ x _ _ => .inl x⟩
  exact ⟨fun p' x => ⟨(v.others p' x).1, (update_of_ne x _ _).trans (w.others p' x).2⟩, v.names, v.grows, v.session⟩
theorem Walk.refl (hz : (N.party p).session = some z) : Walk p N N z :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, .refl _, z, hz, rfl, rfl, fun _ x _ _ => .inl x⟩
theorem walk_taken (hz : (N.party p).session = some z) (pos : ℕ) : Walk p N (N.upd p (·.onSteps (·.set pos .done))) z :=
  (Walk.refl hz).steps fun _ => ⟨rfl, rfl, fun u x t ht => (List.mem_or_eq_of_mem_set x).elim .inl (by rintro rfl; cases ht)⟩
theorem Walk.use (hz : (N.party p).session = some z) (w : Walk p N N' z) (e : N'.party p = N.party p) (t : ℕ) :
    Walk p N (N'.upd p fun y => y.use t) z :=
  ⟨fun p' x => by rw [upd_party_ne _ _ _ x]; exact w.others p' x, w.names, by rw [upd_party, e]; exact grows_use _ t, z,
    by rw [upd_party, e, Option.mem_def, use_session]; exact hz, rfl, rfl, fun _ hu _ _ => .inl hu⟩

theorem step2_ok {S : Setting} {L : Link} {log msg x : Bytes} {ch y} (e : step2 S L log msg x = .ok (ch, y)) :
    x.length = 832 ∧ L.Sealed "1" log x ∧ y.length = 3904 := by
  unfold step2 at e
  split_ifs at e with a b
  dsimp only at e
  split_ifs at e
  cases e
  exact ⟨by simpa using a, b, by simp⟩
theorem step2_tag {S : Setting} {L : Link} {log msg x : Bytes} (e : step2 S L log msg x = .error .Tag) :
    x.length = 832 ∧ L.Sealed "1" log x := by
  unfold step2 at e
  split_ifs at e with a b <;> first | exact ⟨by simpa using a, b⟩ | cases e
theorem step4_ok {S : Setting} {L : Link} {log x : Bytes} {ch y} (e : step4 S L log ch x = .ok y) :
    x.length = 8155 ∧ L.Sealed "3" log x := by
  unfold step4 at e
  split_ifs at e with a b
  exact ⟨by simpa using a, b⟩

variable (hc : Honest c p) (h₀ : Sound p (N₀.party p) N₀.names st₀) (h : Since c K p True z.msg S N₀ st₀ N s)
  (snd : Sound p (N.party p) N.names s) (hz : (N.party p).session = some z)
/-- What an item leaves. -/
def After (c : Corruption) (K : Keys) (p : Party) (S : ℕ → Signer → Prop) (N₀ : Notes) (st₀ : MState) (N : Notes) (z : Session)
    {β : Type} (o : Outcome β) : Prop := Since c K p True z.msg S N₀ st₀ o.1.2 o.2 ∧ Walk p N o.1.2 z
include h₀ h snd hz
theorem after_start {m r n} (g : Nunatak.Second.gate N p k i z = .ok t) (P : Placed p (N.party p) N.names s t m r n 1)
    (fresh : r.message 1 = none) (got : i.body.length = 832 →
      (N.linkAt mac p t).Sealed "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body →
      c.At n.roles 1 ∨ r.message 0 = some z.msg) :
    After c K p S N₀ st₀ N z (Nunatak.Second.answerOut N s mac c p t K r n (N.names.attempt ((N.party p).id t)) z i.body) := by
  obtain ⟨-, -, -, l, -, -, unused, -⟩ := Nunatak.Second.gate_ok N p t k g
  have w₀ := (Walk.refl hz).heard (mac := mac) (c := c) t "1" 832 (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body
  have w₁ := w₀.use hz (by simp) t
  have tk : Taken (N.party p) (((Nunatak.Second.heard N mac c p t "1" 832
      (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body).upd p fun y => y.use t).party p) t :=
    ⟨l, unused, by rw [upd_party, use_get, if_pos ⟨rfl, by simpa using l⟩]⟩
  have len := snd.names.2.2.2.2.2
  unfold Nunatak.Second.answerOut After
  dsimp only
  split
  · rename_i e E
    dsimp only
    split
    swap; exact ⟨w₀.since hz h (by simp), w₀⟩
    have w := w₁.upd (f := fun y => y.drop t) (grows_drop _ t) rfl
    rw [upd_upd] at w
    refine ⟨?_, w⟩
    · rename_i x; subst x
      obtain ⟨a, b⟩ := step2_tag E
      refine ended ?_ h₀
      apply w.put hz h len l P
      · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
          fun x => absurd fresh x, fun _ => rfl, id, fun _ => rfl, fun j x => by fin_cases j; exacts [x, rfl]⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
      · exact fun m x => .inr ⟨trivial, (Option.some.inj x).symm, l, unused, by
          rw [upd_party, Function.comp, Note.drop, mark_attempts, use_get, if_pos ⟨rfl, by simpa using l⟩]⟩
      · exact fun e x => .inl (by simpa using x)
      · intro e x
        obtain rfl := List.mem_singleton.1 x
        exact ⟨rfl, rfl, got a b, fun _ y => by cases y⟩
  · rename_i ch y E
    obtain ⟨a, b, d⟩ := step2_ok E
    have w := (w₁.seal ((N.party p).id t).1 "2" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ i.body ++
        body2 (Nunatak.Second.message2 K r n ch))).steps (g := fun v => { v with steps := v.steps ++
          [.answered t (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ i.body ++ y)] }) fun v =>
      ⟨rfl, rfl, fun u hu t' ht' => (List.mem_append.1 hu).imp id fun x => by
        obtain rfl := List.mem_singleton.1 x
        obtain rfl : t = t' := Option.some.inj ht'
        exact ⟨tk, i.body ++ y, by simp [a, d], by simp⟩⟩
    refine ⟨?_, w⟩
    dsimp only
    apply w.put hz h len l P
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
        fun x => absurd fresh x, fun _ => rfl, id, fun _ => rfl, fun _ => id⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact fun m x => .inr ⟨trivial, (Option.some.inj x).symm, by rw [upd_party]; exact tk⟩
    · intro e x
      rcases List.mem_cons.1 x with rfl | x
      · refine .inr ⟨"2", i.body ++ body2 (Nunatak.Second.message2 K r n ch), by simp, ?_⟩
        refine ⟨fun e => absurd e (by decide), fun _ => ⟨rfl, _, rfl, i.body, a, rfl⟩, fun e => absurd e (by decide),
          fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
      · exact .inl (by simpa using x)
    · intro e x
      obtain rfl := List.mem_singleton.1 x
      exact ⟨rfl, rfl, got a b, fun _ y => by cases y⟩
include hc in
theorem after_answered {log m r n ch} (o : (N.party p).steps[i.pos]? = some (.answered t log))
    (P : Placed p (N.party p) N.names s t m r n 1) (took : r.message 1 = some z.msg) (free : n.spent 1 = false)
    (got : i.kind = 1 → i.body.length = 8155 → (N.linkAt mac p t).Sealed "3" log i.body →
      c.At n.roles 1 ∨ r.message 0 = some z.msg) :
    After c K p S N₀ st₀ N z (Nunatak.Second.answeredOut (N.upd p (·.onSteps (·.set i.pos .done))) s mac c p t k K c r n
      (N.names.attempt ((N.party p).id t)) i log z.msg ch) := by
  have hu := List.mem_of_getElem? o
  have hu' : Stage.answered t log ∈ z.steps := by simpa [Note.steps, hz] using hu
  have l := ((snd.session z hz).2.2.2.2 _ hu' t rfl).1
  obtain ⟨v, hv, rfl⟩ := (h.links.shaped p z hz).2 _ hu' t rfl
  have len := snd.names.2.2.2.2.2
  have w₀ := walk_taken hz i.pos
  have lk : (N.upd p (·.onSteps (·.set i.pos .done))).linkAt mac p t = N.linkAt mac p t :=
    Nunatak.Second.linkAt_upd _ _ _ _ _ rfl
  have id' : ((N.upd p (·.onSteps (·.set i.pos .done))).party p).id t = (N.party p).id t := by rw [upd_party]; rfl
  have later (q : Option Msg4) : Later r { r with sent4 := some q } n ((n.spend 1).serve 1 none) :=
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, id,
      fun x => (by rw [free] at x; cases x), fun j x => by fin_cases j; exacts [x, rfl]⟩
  unfold Nunatak.Second.answeredOut After
  split_ifs with k₂ k₁ sp rel
  · unfold Nunatak.Second.closeOut
    split
    · exact ⟨(w₀.drop t).since hz h rfl, w₀.drop t⟩
    · have w := (w₀.flag (c := c) t "close" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ v)).upd
        (f := (·.free t)) (grows_free _ _) rfl
      exact ⟨w.put (n' := n.serve 1 none) (more := []) hz h len l P (.refl ⟨rfl, rfl, rfl⟩ fun _ => id) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (fun _ => .inl)
        (fun e x => .inl (by simpa using x)) (fun _ x => by cases x), w⟩
  · exact ⟨(w₀.drop t).since hz h rfl, w₀.drop t⟩
  · exact ⟨(w₀.drop t).since hz h rfl, w₀.drop t⟩
  · unfold Nunatak.Second.skipOut
    split
    · exact ⟨(w₀.drop t).since hz h rfl, w₀.drop t⟩
    · have w := ((w₀.drop t).flag (c := c) t "3" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ v ++
        i.body.take 8123)).seal (((N.upd p (·.onSteps (·.set i.pos .done))).party p).id t).1 "skip"
        (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ v ++ i.body)
      refine ⟨w.put (more := []) hz h len l P (later none) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (fun _ => .inl) (fun e x => ?_)
        (fun _ x => by cases x), w⟩
      rcases List.mem_cons.1 x with rfl | x
      · exact .inr ⟨"skip", v ++ i.body, by rw [id', List.append_assoc], fun e => absurd e (by decide),
          fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide),
          fun e => absurd e (by decide), fun _ => ⟨rfl, rfl⟩⟩
      · exact .inl (by simpa using x)
  · unfold Nunatak.Second.testOut
    dsimp only
    have w₁ := (w₀.drop t).heard (mac := mac) (c := c) t "3" 8155
      (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ v) i.body
    split
    · refine ⟨?_, w₁.drop t⟩
      have := (w₁.drop t).since hz h (by simp)
      dsimp only
      split
      exacts [ended this h₀, this]
    · rename_i pass y E
      obtain ⟨a, b⟩ := step4_ok E
      rw [lk] at b
      generalize hN : (if pass = true then Nunatak.Second.releasing _ p k else _) = N₂
      have w₂ : Walk p N N₂ z ∧ N₂.sealed = N.sealed ∧ (N₂.party p).spent t = true := by
        have sp : ((Nunatak.Second.heard ((N.upd p (·.onSteps (·.set i.pos .done))).upd p (·.drop t)) mac c p t "3" 8155
            (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ v) i.body).party p).spent t = true := by
          rw [Nunatak.Second.heard_party, upd_party]; exact drop_spent t
        subst hN
        split
        · exact ⟨w₁.releasing, by simp, by rw [Nunatak.Second.releasing_party]; exact sp⟩
        · exact ⟨w₁, by simp, sp⟩
      generalize ho : Nunatak.Second.message4 K r n ch ((read3 i.body).getD 0) = out
      have range : ∀ m ∈ out, MaskRange m.2.2.2.2 := by
        intro m hm
        subst ho
        unfold Nunatak.Second.message4 at hm
        dsimp only at hm
        split at hm
        · rw [← Option.some.inj hm]; exact maskRange _
        · exact absurd hm (by simp)
      have w := w₂.1.seal (((N.upd p (·.onSteps (·.set i.pos .done))).party p).id t).1 "4"
        (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ v ++ i.body ++ body4 out)
      refine ⟨w.put hz h len l P (later out) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (fun _ => .inl) (fun e x => ?_) (fun e x => ?_), w⟩
      · rcases List.mem_cons.1 x with rfl | x
        · exact .inr ⟨"4", v ++ i.body ++ body4 out, by simp only [id', List.append_assoc], fun e => absurd e (by decide),
            fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide),
            fun _ => ⟨took, rfl, out, rfl, v ++ i.body, by simp [hv, a], rfl, range⟩, fun e => absurd e (by decide)⟩
        · exact .inl (w₂.2.1 ▸ x)
      · rcases entry_cases c K (n := n) (r := r) z.msg with y | ⟨σ, y⟩
        · rw [y] at x; cases x
        · rw [y] at x
          obtain rfl := List.mem_singleton.1 x
          refine ⟨rfl, took, got (by simpa using k₁) a b, fun σ' e => ?_⟩
          cases e
          exact ⟨y, honest_two hc P.roles.2.2.2, ⟨_, hu, rfl⟩, w₂.2.2⟩
include hc in
theorem after_kind {o} (kd : ItemKind (c := c) (K := K) (p := p) (mac := mac) (k := k) N s z i o) :
    After c K p S N₀ st₀ N z o ∧ ∀ a, o.1.1 = .ok a → Sound p (o.1.2.party p) N.names o.2 := by
  have steps : (N.party p).steps = z.steps := by simp [Note.steps, hz]
  cases kd with
  | refused e => exact ⟨⟨h, .refl hz⟩, fun _ x => by cases x⟩
  | other u _ _ =>
    have w : Walk p N (N.upd p fun y => (y.onSteps (·.set i.pos .done)).dropStage u) z := by
      have := (walk_taken hz i.pos).upd (f := (·.dropStage u)) (by cases u <;> first | exact grows_drop _ _ | exact .refl _)
        (by cases u <;> rfl)
      rwa [upd_upd] at this
    exact ⟨⟨w.since hz h rfl, w⟩, fun _ x => by cases x⟩
  | spent t log _ => exact ⟨⟨((walk_taken hz i.pos).drop t).since hz h rfl, (walk_taken hz i.pos).drop t⟩, fun _ x => by cases x⟩
  | start t m r n g P _ fresh _ got =>
    refine ⟨after_start h₀ h snd hz g P fresh got, fun a x => ?_⟩
    have := Nunatak.Second.answerOut_settled (mac := mac) (c := c) (K := K) i.body snd hz g P
    unfold Nunatak.Second.Settled at this
    simp only [Outcome.after] at x ⊢
    split at this
    · exact this
    · rename_i e; rw [e] at x; cases x
  | answered t log m r n ch _ o P _ took _ _ free got =>
    refine ⟨after_answered hc h₀ h snd hz o P took free got, fun a x => ?_⟩
    have := Nunatak.Second.answeredOut_settled (mac := mac) (c := c) (K := K) (c' := c) (k := k) ch snd hz (steps ▸ o) P
    unfold Nunatak.Second.Settled at this
    rw [x] at this; exact this
omit h₀ h snd in
theorem caught_start (g : Nunatak.Second.gate N p k i z = .ok t) (e₁ : i.body.length = 832)
    (e₂ : (N.linkAt mac p t).Sealed "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body)
    (fl : (N.flag c p t "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ i.body.take (832 - 32))).forged = true)
    (H : Host) : Leaves (fun r => r.1.2.forged = true) (sem H (answerItem mac c p k i) N s) := by
  obtain ⟨a, o, fd, -, b, -, d₁, d₂, d₃, d₄⟩ := Nunatak.Second.gate_ok N p t k g
  unfold answerItem
  rw [sem_bind_ok _ _ _ (Nunatak.Second.sem_released ..)]
  simp only [a, Bool.false_eq_true, if_false, sem_bind, sem_me, pure_bind, hz, o, Nunatak.Second.sem_findAttempt, fd, b, d₁, d₂,
    d₃, d₄, ne_eq, not_true_eq_false, or_self, sem_check]
  rw [if_neg (not_not.2 e₁), if_neg (not_not.2 (by simpa only [e₁] using (sealed_iff _ _ _ _).1 e₂))]
  simp only [sem_bind, sem_use, sem_index, pure_bind]
  erw [sem_ask]
  rw [LawfulMonad.bind_assoc]
  refine leaves_bind (leaves_true _) fun y _ => ?_
  rw [pure_bind]
  dsimp only
  cases y.1 <;> exact fl
omit h₀ h snd hz in
theorem caught_answered {log} (e : i.kind ≠ 0) (o : (N.party p).steps[i.pos]? = some (.answered t log))
    (fl : i.kind = 2 ∧ i.body = (N.linkAt mac p t).tag "close" log ∧
        ((N.upd p (·.onSteps (·.set i.pos .done))).flag c p t "close" log).forged = true ∨
      (i.kind = 1 ∧ (N.party p).spent t = false) ∧ i.body.length = 8155 ∧ (N.linkAt mac p t).Sealed "3" log i.body ∧
        (((N.upd p (·.onSteps (·.set i.pos .done))).upd p (·.drop t)).flag c p t "3" (log ++ i.body.take (8155 - 32))).forged = true)
    (H : Host) : Leaves (fun r => r.1.2.forged = true) (sem H (cosignItem mac c p k i) N s) := by
  unfold cosignItem
  rw [if_neg e, sem_bind, sem_takeStep, o, pure_bind]
  have lk : (N.upd p (·.onSteps (·.set i.pos .done))).linkAt mac p t = N.linkAt mac p t :=
    Nunatak.Second.linkAt_upd _ _ _ _ _ rfl
  rw [← lk, show (N.party p).spent t = ((N.upd p (·.onSteps (·.set i.pos .done))).party p).spent t by rw [upd_party]; rfl] at fl
  generalize N.upd p (·.onSteps (·.set i.pos .done)) = N at *
  have ld : (N.upd p (·.drop t)).linkAt mac p t = N.linkAt mac p t := Nunatak.Second.linkAt_upd _ _ _ _ _ rfl
  have F := forged_plain' (p, k)
  dsimp only
  rcases fl with ⟨e₂, x₂, fl⟩ | ⟨⟨e₁, un⟩, x₁, x₂, fl⟩
  · have x₁ : i.body.length = 32 := by rw [x₂]; simp
    rw [if_pos e₂, sem_bind, sem_receive, pure_bind]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.append_nil, ne_eq]
    rw [if_neg (not_not.2 x₁), if_neg (not_not.2 x₂)]
    exact caught_of_keeps ((F.mark p _).bind fun _ => (Keeps.index p _).bind fun _ => (Keeps.ask rfl).bind fun _ => .pure _) H fl s
  · rw [if_neg (by omega), if_neg (not_not.2 e₁), sem_bind_ok _ _ _ (sem_me ..), if_neg (by simp [un]), sem_bind, sem_dropNonce,
      pure_bind]
    dsimp only
    rw [sem_bind, sem_receive', pure_bind, ld, if_neg (not_not.2 x₁), if_neg (not_not.2 x₂)]
    refine caught_of_keeps ((released_keeps p k).bind fun b => ?_) H fl s
    split_ifs
    · exact (Keeps.index p _).bind fun _ => (Keeps.ask rfl).bind fun _ => (F.tagOf mac p _ _ _).bind fun _ => .pure _
    · split
      · exact F.fail p _ _
      · refine (Keeps.index p _).bind fun _ => (Keeps.ask rfl).bind fun r => ?_
        split
        · exact F.fail p _ _
        · split_ifs
          exacts [(Plain.release p k F).bind fun _ => (F.send mac p _ _ _ _).bind fun _ => .pure _,
            (F.send mac p _ _ _ _).bind fun _ => .pure _]
omit h snd hz in
include hc in
/-- One item, in lockstep. -/
theorem both_item (m : Bytes) (w : ℕ) (i : Item) : Both c K (cosignItem mac c p k i)
    (fun N s => Since c K p True m S N₀ st₀ N s ∧ Sound p (N.party p) N.names s ∧ ∃ z ∈ (N.party p).session, z.msg = m ∧ z.width = w)
    fun e N s => Since c K p True m S N₀ st₀ N s ∧ ∀ a, e = .ok a →
      Sound p (N.party p) N.names s ∧ ∃ z ∈ (N.party p).session, z.msg = m ∧ z.width = w := by
  rintro N s₁ s₂ l ⟨h, snd, z, hz, rfl, rfl⟩ e N' s₁' E
  obtain ⟨o₁, o₂, E₁, rest, bad⟩ := item_runs (mac := mac) (k := k) hc i l snd h.links hz
  obtain rfl := pure_inj.1 (E₁.symm.trans E)
  refine ⟨fun u => ?_, fun u => ?_⟩
  · obtain ⟨F, a, b, kd⟩ := rest u
    obtain ⟨⟨x, y⟩, v⟩ := after_kind hc h₀ h snd hz kd
    obtain ⟨⟨e₂, N₂⟩, s₂'⟩ := o₂
    cases a
    obtain ⟨z', hz', m₁, m₂, -⟩ := y.session
    exact ⟨s₂', F, b, x, fun a q => ⟨y.names.1 ▸ v a q, z', hz', m₁, m₂⟩⟩
  · rcases bad u with F | ⟨t, g, a, b, f⟩ | ⟨t, log, a, b, f⟩
    · rw [F]; exact u
    · rw [Nunatak.Second.cosignItem_start _ mac c a.1, sem_bind]
      refine leaves_bind (caught_start hz g a.2 b f _) fun r x => ?_
      split <;> exact x
    · exact caught_answered a b f _
omit h snd hz in
theorem both_end {m : Bytes} (X : Prop) : Both c K (endSession p)
    (fun N s => Since c K p True m S N₀ st₀ N s ∧ (X → Sound p (N.party p) N.names s))
    fun e N s => e = .ok () ∧ Since c K p True m S N₀ st₀ N s ∧ (N.party p).session = none ∧ (X → Sound p (N.party p) N.names s) :=
  Both.of_eq fun N s₁ s₂ l i => ⟨_, _, sem_endSession _ _ _ p (alone_abandon K p), sem_endSession _ _ _ p (model_abandon c K p),
    rfl, l.endSession p, fun _ => ⟨rfl, finished i.1 h₀, by simp, fun x => by simpa using (i.2 x).ends.finish⟩⟩
omit h snd hz in
theorem both_stop {m : Bytes} {α : Type} (a : Abort) {W : Notes → Prop} (hW : ∀ N, (N.party p).session = none → W N) :
    Both c K (endSession p >>= fun _ => (throw a : Run α)) (fun N s => Since c K p True m S N₀ st₀ N s)
      fun e N s => (∃ b, e = .error b) ∧ Since c K p True m S N₀ st₀ N s ∧ W N :=
  ((both_end h₀ False).mono (fun _ _ x => ⟨x, False.elim⟩) fun _ _ _ x => x).bind
    (fun _ => Both.throw a fun N _ x => ⟨⟨a, rfl⟩, x.2.1, hW N x.2.2.1⟩) (fun _ _ _ x => by cases x.1) fun _ => .throw a
omit h₀ h snd hz in
theorem _root_.Refine.Nunatak.IsRoles.valid' {r : nunatak.Roles} {ρ : Roles} (h : IsRoles r ρ) : Valid r := by
  obtain ⟨a, b, d⟩ := h
  have ne {x y : Role} (e : x ≠ y) : (ρ x).val ≠ (ρ y).val := fun w => e (ρ.injective (Fin.ext w))
  refine ⟨a ▸ (ρ 0).isLt, b ▸ (ρ 1).isLt, d ▸ (ρ 2).isLt, fun w => ne (x := 0) (y := 1) (by decide) ?_,
    fun w => ne (x := 0) (y := 2) (by decide) ?_, fun w => ne (x := 1) (y := 2) (by decide) ?_⟩
  · rw [← a, ← b, w]
  · rw [← a, ← d, w]
  · rw [← b, ← d, w]
end Second

open Second in
theorem both_cosignFrame {c : Corruption} {K : Keys} {p : Party} (S : ℕ → Signer → Prop) (N₀ : Notes) (st₀ : MState) (mac : Mac)
    (honest : Honest c p) (k own m roles x) (short : m.length < 2 ^ 30) :
    Both c K (cosignFrame mac c p k own m roles x) (Start S N₀ st₀ (c := c) (K := K) (p := p)) fun _ N st =>
      Since c K p True m S N₀ st₀ N st ∧
      ∀ z ∈ (N.party p).session, z.width = 0 ∨ ∃ z₀ ∈ (N₀.party p).session, z.msg = z₀.msg ∧ z.width = z₀.width := by
  by_cases h₀ : Sound p (N₀.party p) N₀.names st₀
  swap
  · rintro N s₁ s₂ - ⟨rfl, rfl, x, -⟩; exact absurd x h₀
  let W (N : Notes) := ∀ z ∈ (N.party p).session, z.width = 0 ∨ ∃ z₀ ∈ (N₀.party p).session, z.msg = z₀.msg ∧ z.width = z₀.width
  have hW (N : Notes) (e : (N.party p).session = none) : W N := fun z hz => by rw [e] at hz; cases hz
  let G (N : Notes) (s : MState) := Since c K p True m S N₀ st₀ N s ∧ Sound p (N.party p) N.names s ∧ W N
  let Q (_ : Except Abort Bytes) (N : Notes) (s : MState) := Since c K p True m S N₀ st₀ N s ∧ W N
  have F := forged_plain' (p, k)
  have kStop {α : Type} (a : Abort) : Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true)
      (endSession p >>= fun _ => (throw a : Run α)) := (F.endSession p).bind fun _ => .throw a
  refine Both.mono (P := G) (Q := Q) ?_ (by
    rintro N s ⟨rfl, rfl, a, b⟩
    exact ⟨Since.start _ _ _ _ b, a, fun z hz => .inr ⟨z, hz, rfl, rfl⟩⟩) fun _ _ _ x => x
  have kLast (items : List Item) := Plain.cosignItems mac c p forged_pays k items F
  have last (items : List Item) : Both c K (cosignItems mac c p k items)
      (fun N s => G N s ∧ ∃ z ∈ (N.party p).session, z.msg = m) Q := by
    rintro N s₁ s₂ l ⟨g, z, hz, hm⟩
    have run := Both.mapM (c := c) (K := K) (f := cosignItem mac c p k) items
      (fun _ _ N s => Since c K p True m S N₀ st₀ N s ∧ Sound p (N.party p) N.names s ∧
        ∃ y ∈ (N.party p).session, y.msg = m ∧ y.width = z.width)
      (fun e N s => Since c K p True m S N₀ st₀ N s ∧ ∀ a, e = .ok a → W N)
      (fun i _ _ => (both_item honest h₀ m z.width i).mono (fun _ _ x => x) fun e _ _ x => by
        cases e
        exacts [⟨x.1, fun _ y => by cases y⟩, ⟨x.1, x.2 _ rfl⟩])
      (fun _ N s ⟨a, _, y, hy, b, d⟩ => ⟨a, fun _ _ y' hy' => by
        obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
        rw [b, d, ← hm]; exact g.2.2 z hz⟩) (fun i => Plain.cosignItem mac c p forged_pays k i F) []
    simp only [List.nil_append, bind_pure] at run
    have items' := Both.tryCatch (R := fun _ N s => Q (.ok []) N s) run
      (fun a => (both_stop h₀ a hW).mono (fun _ _ x => x.1) fun _ _ _ x => x.2) (fun _ _ _ x => ⟨x.1, x.2 _ rfl⟩) kStop
    refine items'.bind (fun out => Both.readMe fun n => ?_) (fun _ _ _ x => x) (fun out => (Keeps.me p).bind fun n => ?_)
      N s₁ s₂ l ⟨g.1, g.2.1, z, hz, hm, rfl⟩
    · dsimp only
      split_ifs
      · exact ((both_end h₀ False).mono (fun _ _ x => ⟨x.2.1, False.elim⟩) fun _ _ _ x => x).bind
          (fun _ => Both.pure _ fun N _ x => ⟨x.2.1, hW N x.2.2.1⟩) (fun _ _ _ x => by cases x.1) fun _ => .pure _
      · exact Both.pure _ fun _ _ x => x.2
    · dsimp only
      split_ifs
      exacts [(F.endSession p).bind fun _ => .pure _, .pure _]
  have mid (items : List Item) : Both c K (cosignSession mac c p k m roles x items) G Q := by
    refine Both.readMe fun n => ?_
    dsimp only
    split
    · rename_i z hz
      split_ifs with e
      · have := (both_stop (α := Bytes) h₀ .Order hW).mono (P' := fun N s => N.party p = n ∧ G N s) (Q' := Q)
          (fun _ _ x => x.2.1) fun _ _ _ x => x.2
        exact this
      · exact (last items).mono (fun N _ x => ⟨x.2, z, x.1 ▸ hz, not_not.1 (not_or.1 e).2⟩) fun _ _ _ x => x
    · rename_i hn
      split
      swap; exact Both.throw _ fun _ _ x => ⟨x.2.1, x.2.2.2⟩
      rename_i id _
      have kSet : Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true)
          (change p ({ · with session := some ⟨m, 0, roles, [], false⟩ }) >>= fun _ => cosignItems mac c p k items) :=
        (F.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => kLast items
      refine (Both.notes (P := fun N s => N.party p = n ∧ G N s) (Q := fun e N s => ((N.party p).session = none ∧ G N s) ∧
          ∀ t, e = .ok t → Nunatak.Second.found (N.party p) p id = some t) _
        (fun h N s => Nunatak.Second.sem_findAttempt h N s p id) fun N s x => ⟨⟨x.1 ▸ hn, x.2⟩, fun t e => ?_⟩).bind
        (fun t => Both.readMe fun n' => ?_) (fun _ _ _ x => ⟨x.1.2.1, x.1.2.2.2⟩) fun t => (Keeps.me p).bind fun _ => ?_
      · dsimp only at e
        split at e
        · cases e
        · cases e; assumption
      swap
      · split_ifs
        exacts [Keeps.throw_bind _ _, (F.check mac c p (fun _ => .throw _) _ _ _ _ _).bind fun _ => kSet]
      split_ifs with e
      · exact Both.throw _ fun _ _ x => ⟨x.2.1.2.1, x.2.1.2.2.2⟩
      let P (N : Notes) (s : MState) := N.party p = n' ∧ ((N.party p).session = none ∧ G N s) ∧
        ∀ t', (.ok t : Except Abort ℕ) = .ok t' → Nunatak.Second.found (N.party p) p id = some t'
      refine Both.bind (Q := fun _ => P) (Both.notes (fun N =>
          if (items.head?.elim [] (·.body)).length ≠ 832 then (.error .Malformed, N)
          else if (items.head?.elim [] (·.body)).drop (832 - 32) ≠ (N.linkAt mac p t).tag "1"
            (header id.1 id.2 m ++ (items.head?.elim [] (·.body)).take (832 - 32)) then (.error .Mac, N)
          else (.ok (), N.flag c p t "1" (header id.1 id.2 m ++ (items.head?.elim [] (·.body)).take (832 - 32))))
        (fun h N s => by rw [sem_check]; split_ifs <;> rfl) fun N s x => ?_) (fun _ => ?_)
        (fun _ _ _ x => ⟨x.2.1.2.1, x.2.1.2.2.2⟩) fun _ => kSet
      · split_ifs
        exacts [x, x, by
          unfold Notes.flag
          split
          exacts [⟨x.1, ⟨x.2.1.1, ⟨x.2.1.2.1.others, x.2.1.2.1.names, x.2.1.2.1.grows, x.2.1.2.1.frame, x.2.1.2.1.took,
            x.2.1.2.1.flying, x.2.1.2.1.unheld, x.2.1.2.1.links.ids, x.2.1.2.1.links.sealed, x.2.1.2.1.links.shaped,
            x.2.1.2.1.links.log⟩, x.2.1.2.2⟩, x.2.2⟩, x]]
      refine (Both.notes (P := fun N s => N.party p = n' ∧ ((N.party p).session = none ∧ G N s) ∧ ∀ t', (.ok t : Except Abort ℕ) = .ok t' →
          Nunatak.Second.found (N.party p) p id = some t') (Q := fun e N s => e = .ok () ∧ G N s ∧ ∃ z ∈ (N.party p).session, z.msg = m) _
        (fun h N s => sem_change' h N s p _) fun N s x => ⟨rfl, ?_⟩).bind
        (fun _ => (last items).mono (fun _ _ x => x.2) fun _ _ _ x => x) (fun _ _ _ x => by cases x.1) fun _ => kLast items
      obtain ⟨rfl, ⟨no, a, b, -⟩, f⟩ := x
      obtain ⟨l, -, ρ, hρ, second⟩ := Nunatak.Second.found_some _ _ _ (f t rfl)
      obtain ⟨m', r, n', i, P⟩ := b.placed l
      obtain rfl : m'.roles = ρ := Option.some.inj (P.roles.1.symm.trans hρ)
      obtain rfl : m'.roles = roles := Option.some.inj (P.roles.1.symm.trans (not_not.1 (not_or.1 e).2))
      refine ⟨⟨a.notes (f := ({ · with session := some ⟨m, 0, m'.roles, [], false⟩ })) (grows_same rfl rfl rfl)
        (fun u ⟨v, hv, _⟩ => by simp [Note.steps] at hv) fun z hz => ?_, ?_, fun z hz => ?_⟩, _, by rw [upd_party]; rfl, rfl⟩
      · cases hz; exact ⟨short, by simp⟩
      · rw [upd_party, upd_names]
        exact b.session_change (by simp [Note.steps, no]) fun z hz => by
          cases hz; exact ⟨P.roles.2.1.valid', second, fun y hy => by rw [no] at hy; cases hy⟩
      · rw [upd_party] at hz; cases hz; exact .inl rfl
  have kMid (items : List Item) := Plain.cosignSession mac c p forged_pays k m roles x items F
  rw [cosignFrame_eq]
  cases own
  · have := (both_stop (α := Bytes) h₀ .Order hW).mono (P' := G) (Q' := Q) (fun _ _ x => x.1) fun _ _ _ x => x.2
    exact this
  refine Both.bind (Q := fun e N s => match e with | .ok _ => G N s | .error _ => Q (.ok []) N s)
    (Both.tryCatch (Q := fun _ => G) ?_ (fun a => (both_stop h₀ a hW).mono (fun _ _ x => x.1) ?_) (fun _ _ _ x => x) kStop)
    (fun items => ?_) (fun _ _ _ x => x) fun items => ?_
  · cases readItems true x
    exacts [Both.throw _ fun _ _ x => x, Both.pure _ fun _ _ x => x]
  · rintro _ _ _ ⟨⟨b, rfl⟩, x⟩; exact x
  · dsimp only
    split_ifs
    · exact ((both_end h₀ True).mono (fun _ _ x => ⟨x.1, fun _ => x.2.1⟩) fun _ _ _ x => x).bind
        (fun _ => (mid items).mono (fun N _ x => ⟨x.2.1, x.2.2.2 trivial, hW N x.2.2.1⟩) fun _ _ _ x => x)
        (fun _ _ _ x => by cases x.1) fun _ => kMid items
    · exact mid items
  · dsimp only
    split_ifs
    exacts [(F.endSession p).bind fun _ => kMid items, kMid items]

end Refine.Nunatak.Code
