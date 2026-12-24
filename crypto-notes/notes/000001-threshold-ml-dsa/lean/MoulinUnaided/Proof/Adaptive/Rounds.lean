import MoulinUnaided.Proof.Adaptive.Core
import Common.Tools.Ring
/-! # The core's messages in the rounds of an attempt -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.Adaptive.Lead (Match left)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {n : Memo}
  {p' : Core.Public} {u' : Core.Secrets}

/-- The party of a session that is never corrupted. -/
def surv (b : Board) (bad : ℕ → Prop) (rem : List ℕ) (m : Name) : ℕ := lead (left (b.honest bad m) rem)
/-- The core's message, from the real run. -/
def value (b : Board) (bad : ℕ → Prop) (rem : List ℕ) (u' : Core.Secrets) (p : Place) : Val := match p.name with
  | (true, t) => (b.keyed t).elim 0 fun x =>
      klin x.old.isNone ((u'.keying t).total u'.s) (oldM u' x.old) p + x.own (u'.keying t).wide p
  | (false, t) => (b.batch t).elim 0 fun x =>
      lin x.k ((u'.batch t).total x.k.row) (shared u' x.old).1 p +
        x.own (x.elem (b.parties x.old) (b.point x.old) (surv b bad rem (false, t))).1
          (x.elem (b.parties x.old) (b.point x.old) (surv b bad rem (false, t))).2 p
theorem surv_mem {σ' : CS} (W : Twin g l rem plan bad b s b' n σ') (T : Tidy Q g bad b) {m : Name} (e : (b.set m).isSome) :
    surv b bad rem m ∈ b.honest bad m := _root_.Adaptive.Lead.left_subset _ _ (_root_.Adaptive.Lead.lead_mem (W.left T e).1)
theorem batch_of {t : ℕ} (e : (b.set (false, t)).isSome) : ∃ x, b.batch t = some x := by
  simpa [Board.set, Option.isSome_iff_exists] using e
theorem keyed_of {t : ℕ} (e : (b.set (true, t)).isSome) : ∃ x, b.keyed t = some x := by
  simpa [Board.set, Option.isSome_iff_exists] using e
theorem twins_of {σ' : CS} {sid : ℕ} {x x' : Session} {top : Elem} (e : b.batch sid = some x) (e' : b'.batch sid = some x')
    (L : Link (b.parties x.old) (b.point x.old) (b'.point x.old) x x' (b.honest bad (false, sid)) rem ((σ'.2.batch sid).total x.k.row) top)
    (y : ∀ a, σ'.2.y sid a = lift x.k (top.1.1 a) (top.2 a.1 a.2)) (ks : top.1.2 = n.ks sid + (shared σ'.2 x.old).2)
    (N : Notes b' n σ'.1 sid x.old (lead (left (b.honest bad (false, sid)) rem)) (b.honest bad (false, sid)) x.k x.pub fun p =>
      lin x.k ((σ'.2.batch sid).total x.k.row) (shared σ'.2 x.old).1 p + x.own top.1 top.2 p) : Twins rem bad b b' n σ' sid := by
  unfold Twins; rw [e]; exact ⟨x', top, e', L, y, ks, N⟩

/-- The result of asking the core at `q`. -/
def Asked (Q : Caps) (g : Table) (l rem : List ℕ) (plan : Plans) (bad : ℕ → Prop) (b : Board) (s : Pair) (b' : Board) (n : Memo)
    (p' : Core.Public) (u' : Core.Secrets) (q : Place) (prog : Cored (Val × Memo)) : Prop :=
  ∃ n₂ p₂, lawWith (core Q g) prog (p', u') = .pure ((value b bad rem u' q, n₂), (p₂, u')) ∧
    Twin g l rem plan bad b s b' n₂ (p₂, u') ∧ n₂.got q.ctx ≠ none ∧ n₂.ks = n.ks

/-- One round of an attempt. `hask` is the core's answer at the stage that the round before left. -/
theorem round (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {q : Place} {r : Req} {j : ℕ}
    (e : q.ctx = ((false, r.sid), some r.a, j + 1)) (hq : (surv b bad rem (false, r.sid), q) ∈ b.sent)
    (h1 : (surv b bad rem (false, r.sid), Place.one r) ∈ b.sent) {st : Core.TryStage}
    (prev : j = 0 ∧ st = .fresh ∨ n.got ((false, r.sid), some r.a, j) ≠ none ∧
      ∃ q₀, q₀.ctx = ((false, r.sid), some r.a, j) ∧ (surv b bad rem (false, r.sid), q₀) ∈ b.sent ∧ st = q₀.after)
    {ask : Cored (Option Val)} {sg : List Bytes} (hsg : ∀ m ∈ sg, m ∈ p'.signed ∨ ∃ r : Req, r.msg = m ∧ b.Full bad (.one r))
    (hlen : sg = p'.signed ∨ j = 0 ∧ sg.length = p'.signed.length + 1)
    (hask : (j = 0 → p'.signed.length < Q.attempts) → ∀ (x : Session) (h : Holding τ) (top : Elem), b.batch r.sid = some x → b.hold x.old = some h →
      p'.key = some h.key → p'.batch r.sid = some (x.old, x.k, x.pub, .ready r.D.1 r.dw) → p'.tries r.sid r.a = st →
      (∀ a, u'.y r.sid a = lift x.k (top.1.1 a) (top.2 a.1 a.2)) → top.1.2 = n.ks r.sid + (shared u' x.old).2 →
      lawWith (core Q g) ask (p', u') = .pure (some (lin x.k ((u'.batch r.sid).total x.k.row) (shared u' x.old).1 q + x.own top.1 top.2 q),
        ({ p'.setTry r.sid r.a q.after with signed := sg }, u'))) :
    Asked Q g l rem plan bad b s b' n p' u' q (n.once q ask) := by
  have es : q.name = (false, r.sid) := congrArg Prod.fst e
  obtain ⟨x, ex⟩ := batch_of (T.there _ _ h1)
  replace ex : b.batch r.sid = some x := ex
  obtain ⟨h, hh, act, hA⟩ := T.batch _ x ex
  obtain ⟨x', top, ex', L, y, ks, N⟩ := W.batch_some ex
  have key : p'.key = some h.key := (W.points hh).2.2.2.1
  have val : value b bad rem u' q = lin x.k ((u'.batch r.sid).total x.k.row) (shared u' x.old).1 q + x.own top.1 top.2 q := by
    simp only [value, es, ex, Option.elim, surv, L.top]
  cases old : n.got q.ctx with
  | some z =>
    obtain ⟨p, ep, hp, hz, -⟩ := N.got r.a (j + 1) z (e ▸ old)
    obtain rfl : p = q := T.once _ _ _ hq (W.sent ▸ hp) (ep.trans e.symm)
    exact ⟨n, p', by rw [once_old old, val, hz], W, by simp [old], rfl⟩
  | none =>
    obtain ⟨st', hb, -, -, ready⟩ := N.stage
    have := ready _ (surv_mem W T (T.there _ _ h1)) r.D r.dw (W.passed ▸ T.before _ _ h1)
    subst this
    have tries : p'.tries r.sid r.a = st := by
      rcases prev with ⟨rfl, rfl⟩ | ⟨c, q₀, e₀, h₀, rfl⟩
      · exact N.fresh _ (e ▸ old)
      · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
        obtain ⟨p, ep, hp, -, aft⟩ := N.got r.a j z hz
        obtain rfl : p = q₀ := T.once _ _ _ h₀ (W.sent ▸ hp) (ep.trans e₀.symm)
        exact aft (e ▸ old)
    obtain ⟨Ls, hL, len, gotL⟩ := W.spent
    have fresh (z : j = 0) : (r.sid, r.a) ∉ Ls := fun m => gotL _ m (by subst z; exact e ▸ old)
    have keep (t) (ht : t ∈ Ls) (y) : update n.got q.ctx (some y) ((false, t.1), some t.2, 1) ≠ none := by
      by_cases c : ((false, t.1), some t.2, 1) = q.ctx
      · rw [c]; simp
      · rw [update_of_ne c]; exact gotL t ht
    have room (z : j = 0) : p'.signed.length < Q.attempts := by
      have := card_le_card (insert_subset (T.begun _ _ h1) hL)
      rw [card_insert_of_notMem (fresh z)] at this
      have := T.room; rw [show p'.signed.length = _ from len]; omega
    refine ⟨{ n with got := update n.got q.ctx (some (lin x.k ((u'.batch r.sid).total x.k.row) (shared u' x.old).1 q + x.own top.1 top.2 q)) },
      _, by rw [once_law old (hask room x h top ex hh key hb tries y ks), val], ?_, by simp, rfl⟩
    refine W.renew (sid := r.sid) (fun c hc => update_of_ne (fun z => hc (by rw [z]; exact es)) ..)
      (twins_of ex ex' L y ks (N.put e (W.sent ▸ hq) old (fun pos => ?_) rfl (by simp [Core.Public.setTry]))) rfl rfl rfl rfl
      (fun s hs => ⟨rfl, by simp [Core.Public.setTry, update_of_ne hs]⟩) hsg ?_
    · rcases prev with ⟨rfl, -⟩ | ⟨c, -⟩
      · omega
      · exact c
    · rcases hlen with rfl | ⟨z, hl⟩
      · exact ⟨Ls, hL, len, fun t ht => keep t ht _⟩
      · refine ⟨insert (r.sid, r.a) Ls, insert_subset (T.begun _ _ h1) hL, by rw [card_insert_of_notMem (fresh z), ← len]; exact hl,
          fun t ht => (mem_insert.1 ht).elim (fun c => ?_) fun ht => keep t ht _⟩
        subst c z; rw [← e]; simp

theorem Asked.then {q q₀ : Place} {first : Cored (Val × Memo)} {next : Memo → Cored (Val × Memo)}
    (A : Asked Q g l rem plan bad b s b' n p' u' q₀ first)
    (h : ∀ n₂ p₂, Twin g l rem plan bad b s b' n₂ (p₂, u') → n₂.got q₀.ctx ≠ none → n₂.ks = n.ks →
      Asked Q g l rem plan bad b s b' n₂ p₂ u' q (next n₂)) :
    Asked Q g l rem plan bad b s b' n p' u' q (first >>= fun r => next r.2) := by
  obtain ⟨n₂, p₂, e, W, c, ks⟩ := A
  obtain ⟨n₃, p₃, e', W', c', ks'⟩ := h n₂ p₂ W c ks
  exact ⟨n₃, p₃, by rw [lawWith_seq, e, PMF.pure_bind, e'], W', c', ks'.trans ks⟩

theorem asked_one (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {r : Req} (F : b.Full bad (.one r)) :
    Asked Q g l rem plan bad b s b' n p' u' (.one r) (n.one r) := by
  have h1 := F.2 _ (surv_mem W T F.1)
  refine round W T (j := 0) rfl h1 h1 (.inl ⟨rfl, rfl⟩) (sg := r.msg :: p'.signed) (fun m hm => ?_) (.inr ⟨rfl, rfl⟩) fun room x h top _ _ _ hb ht _ _ => ?_
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact .inr ⟨r, rfl, F⟩
    · exact .inl hm
  · refine (law_call _ _).trans ?_
    simp only [core, Core.answer, hb, ht, room rfl, if_true, Hop.fixed_pure, lin, Session.own, add_zero]; rfl
theorem Tidy.full (T : Tidy Q g bad b) {p p₀ : Place} (F : b.Full bad p) (e : p₀.name = p.name)
    (h : ∀ j, b.Before j p → (j, p₀) ∈ b.sent) : b.Full bad p₀ :=
  ⟨e ▸ F.1, fun j hj => h j (T.before _ _ (F.2 j (e ▸ hj)))⟩
theorem asked_two (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {r : Req} {W' : Fin 768 → Fp} {p : Pick}
    (F : b.Full bad (.two r W' p)) : Asked Q g l rem plan bad b s b' n p' u' (.two r W' p) (n.two r W' p) := by
  have F1 : b.Full bad (.one r) := T.full F rfl fun _ => id
  refine (asked_one W T F1).then (next := fun m => m.once (.two r W' p) (call (Core.Call.test r.sid r.a W'))) fun n₂ p₂ W₂ c _ => ?_
  have h1 := F1.2 _ (surv_mem W T F.1); have h2 := F.2 _ (surv_mem W T F.1)
  refine round W₂ T (j := 1) rfl h2 h1 (.inr ⟨c, .one r, rfl, h1, rfl⟩) (sg := p₂.signed) (fun m hm => .inl hm) (.inl rfl)
    fun _ x h top ex hd key hb ht _ _ => ?_
  have pk := T.picked _ _ h2 _ ex _ hd
  refine (law_call _ _).trans ?_
  simp only [core, Core.answer, hb, ht, Place.after, key, Option.getD, Hop.fixed_bind, pk, PMF.pure_bind,
    Hop.fixed_pure, lin, Session.own, add_zero]; rfl
theorem asked_three (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {r : Req} {W' : Fin 768 → Fp} {p : Pick} {v : Fp}
    (F : b.Full bad (.three r W' p v)) : Asked Q g l rem plan bad b s b' n p' u' (.three r W' p v) (n.three r W' p v) := by
  have F2 : b.Full bad (.two r W' p) := T.full F rfl fun _ => id
  have F1 : b.Full bad (.one r) := T.full F2 rfl fun _ => id
  refine (asked_two W T F2).then (next := fun m => m.once (.three r W' p v) (call (Core.Call.mask r.sid r.a v))) fun n₂ p₂ W₂ c _ => ?_
  have m := surv_mem W T F.1
  refine round W₂ T (j := 2) rfl (F.2 _ m) (F1.2 _ m) (.inr ⟨c, .two r W' p, rfl, F2.2 _ m, rfl⟩) (sg := p₂.signed)
    (fun m hm => .inl hm) (.inl rfl) fun _ x h top _ _ _ hb ht _ _ => ?_
  refine (law_call _ _).trans ?_
  simp only [core, Core.answer, hb, ht, Place.after, Hop.fixed_pure, lin, Session.own, add_zero]; rfl
theorem asked_four (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {r : Req} {W' : Fin 768 → Fp} {p : Pick} {v : Fp}
    {σ : F} (F : b.Full bad (.four r W' p v σ)) : Asked Q g l rem plan bad b s b' n p' u' (.four r W' p v σ) (n.core b' bad (.four r W' p v σ)) := by
  have F3 : b.Full bad (.three r W' p v) := T.full F rfl fun _ => id
  have F1 : b.Full bad (.one r) := T.full (T.full F3 (p₀ := .two r W' p) rfl fun _ => id) rfl fun _ => id
  refine (asked_three W T F3).then (next := fun m => m.once (.four r W' p v σ)
    (call (Core.Call.respond r.sid r.a σ (scale p.c (n.ks r.sid))))) fun n₂ p₂ W₂ c ks₂ => ?_
  have m := surv_mem W T F.1
  refine round W₂ T (j := 3) rfl (F.2 _ m) (F1.2 _ m) (.inr ⟨c, .three r W' p v, rfl, F3.2 _ m, rfl⟩) (sg := p₂.signed)
    (fun m hm => .inl hm) (.inl rfl) fun _ x h top _ _ _ hb ht y ks => ?_
  refine (law_call _ _).trans ?_
  simp only [core, Core.answer, hb, ht, Place.after, Hop.fixed_pure, lin, Session.own, ← Field.of_add, y, ks, ks₂]
  rw [Common.scale_add, add_comm (scale p.c (n.ks r.sid)), ← add_assoc, add_comm (Shares.cover _ _)]; rfl

end MoulinUnaided.Adaptive
