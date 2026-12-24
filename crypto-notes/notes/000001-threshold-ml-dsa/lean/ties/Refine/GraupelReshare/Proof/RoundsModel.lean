import Refine.GraupelReshare.Proof.GameRel
import Refine.GraupelReshare.Proof.Task
/-! # What a round of resharing changes, and what it leaves -/
noncomputable section
namespace Refine.GraupelReshare.Rounds
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Deployment (Kept Round RunRel)
variable {C : Setting} {c c' : Core C.E C.L} {g g' g'' : Reshare.Ring C.M.kem} {r : ℕ} {α β : Type}

/-- The key store changed at most in the entries of run r. -/
def Only (r : ℕ) (g g' : Reshare.Ring C.M.kem) : Prop :=
  g'.dk = g.dk ∧ g'.hk = g.hk ∧ g'.held = g.held ∧ ∀ r' ≠ r, g'.sent r' = g.sent r' ∧ g'.made r' = g.made r'
theorem Only.refl : Only r g g := ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem Only.trans (h : Only r g g') (h' : Only r g' g'') : Only r g g'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun q hq =>
    ⟨(h'.2.2.2 q hq).1.trans (h.2.2.2 q hq).1, (h'.2.2.2 q hq).2.trans (h.2.2.2 q hq).2⟩⟩
/-- The program reads no seed, and changes the key store in the entries of run r alone. -/
def Calm (c : Core C.E C.L) (r : ℕ) (p : Steps C.E C.L Capsule α) : Prop :=
  ∀ g s, C.run c g p s = C.run c g p 0 ∧ Only r g (C.run c g p 0).2
theorem Calm.pure (a : α) : Calm c r (pure a) := fun _ _ => ⟨rfl, .refl⟩
theorem Calm.bind {p : Steps C.E C.L Capsule α} {f : α → Steps C.E C.L Capsule β} (hp : Calm c r p) (hf : ∀ a, Calm c r (f a)) :
    Calm c r (p >>= f) := fun g s => by
  rw [run_bind, run_bind, (hp g s).1]
  exact ⟨(hf _ _ s).1, (hp g s).2.trans (hf _ _ s).2⟩
theorem Calm.map {p : Steps C.E C.L Capsule α} (f : α → β) (hp : Calm c r p) : Calm c r (f <$> p) := fun g s => by
  rw [run_map, run_map, (hp g s).1]; exact ⟨rfl, (hp g s).2⟩
theorem Calm.ite {P : Prop} [Decidable P] {p q : Steps C.E C.L Capsule α} (hp : Calm c r p) (hq : Calm c r q) :
    Calm c r (if P then p else q) := by split <;> assumption
theorem Calm.each : ∀ (n : ℕ) {f : Fin n → Steps C.E C.L Capsule α}, (∀ i, Calm c r (f i)) → Calm c r (each n f)
  | 0, _, _ => .pure _
  | n + 1, _, h => (h 0).bind fun _ => (Calm.each n fun i => h i.succ).bind fun _ => .pure _
theorem Calm.whenever {n : ℕ} (P : Fin n → Prop) {f : Fin n → Steps C.E C.L Capsule α} (h : ∀ i, Calm c r (f i)) :
    Calm c r (whenever P f) := .each n fun i => .ite (.map _ (h i)) (.pure _)
theorem Calm.digest (x : RunInput C.L) : Calm c r (digestOf x) := fun g s => by
  rw [run_digest, run_digest]; exact ⟨rfl, .refl⟩
theorem Calm.oracle (z : Oracles) : Calm c r (call (Ask.oracle z)) := fun g s => by
  rw [run_oracle, run_oracle]; exact ⟨rfl, .refl⟩
theorem Calm.keys (x : KeyCall C.L Capsule)
    (h : ∀ g, Only r g (Reshare.Ring.answer (kem := C.M.kem) C.F C.ek c.seat.2 x g).2) : Calm c r (keys x) := fun g s => by
  rw [run_keys, run_keys]; exact ⟨rfl, h g⟩
theorem Calm.link (me k tid got) : Calm c r (Reshare.keys (.link r me k tid got)) := .keys _ fun g => by
  simp only [Reshare.Ring.answer]
  cases g.sent r k with
  | none => exact .refl
  | some y => exact ⟨rfl, rfl, rfl, fun q hq => ⟨Function.update_of_ne hq .., Function.update_of_ne hq ..⟩⟩
theorem Calm.tags (o : Role C.L) (P rid t view) : Calm c r (o.tags r P rid t view) :=
  .whenever _ fun _ => .keys _ fun _ => .refl
theorem Calm.heard (o : Role C.L) (P rid t view x) : Calm c r (o.heard r P rid t view x) :=
  .map _ (.whenever _ fun _ => .keys _ fun _ => .refl)

/-- Each outcome of a round up to the sixth: the run ends, or it reaches the stage P. -/
def Ends (c : Core C.E C.L) (r : ℕ) (P : Reply Capsule → Stage C.L → Prop) (y : Reply Capsule × Core C.E C.L) : Prop :=
  y = (.dropped, c.put r .idle) ∨ ∃ t st, y = (t, c.put r st) ∧ P t st
variable {o : Role C.L}
theorem two {tid nonce u caps} (h : c.runs r = .greeted o tid nonce) : Calm c r (advance c r (.greetings u caps)) ∧
    ∀ g, Ends c r (fun t st => ∃ x rid, t = .tags x ∧ st = .joined o rid) (C.run c g (advance c r (.greetings u caps))).1 := by
  unfold advance; simp only [h]
  refine ⟨.ite ((Calm.digest _).bind fun _ => (Calm.each _ fun k => ?_).bind fun _ => .map _ (.tags _ _ _ _ _)) (.pure _), fun g => ?_⟩
  · cases caps k; exacts [.pure _, .link _ _ _ _]
  · split
    · simp only [run_bind, run_map]; exact .inr ⟨_, _, rfl, _, _, rfl, rfl⟩
    · exact .inl rfl
theorem three {rid x} (h : c.runs r = .joined o rid) : Calm c r (advance c r (.tags x)) ∧
    ∀ g, Ends c r (fun t st => ∃ p d, t = .points p d ∧ st = .idle) (C.run c g (advance c r (.tags x))).1 := by
  unfold advance; simp only [h]
  refine ⟨.ite (.pure _) (.bind (.heard _ _ _ _ _ _) fun _ => .ite (.bind (.keys _ fun _ => .refl) fun _ =>
    .bind (.whenever _ fun _ => ?_) fun _ => .map _ (.tags _ _ _ _ _)) (.pure _)), fun g => ?_⟩
  · exact .keys _ fun _ => .refl
  split
  · exact .inl rfl
  · rw [run_bind]; split
    · simp only [run_bind, run_map]; exact .inr ⟨_, _, rfl, _, _, rfl, rfl⟩
    · exact .inl rfl
theorem four {rid x d} (h : c.runs r = .joined o rid) : Calm c r (advance c r (.points x d)) ∧
    ∀ g, Ends c r (fun t st => ∃ b p, t = .bytes b ∧ st = .added o rid p b) (C.run c g (advance c r (.points x d))).1 := by
  unfold advance; simp only [h]
  refine ⟨.ite (.bind (.heard _ _ _ _ _ _) fun _ => .ite (.bind (.whenever _ fun _ => ?_) fun _ =>
    .bind (.keys _ fun _ => .refl) fun _ => .pure _) (.pure _)) (.pure _), fun g => ?_⟩
  · exact .keys _ fun _ => .refl
  split
  · rw [run_bind]; split
    · simp only [run_bind, run_pure]; exact .inr ⟨_, _, rfl, _, _, rfl, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
theorem five {rid p b x} (h : c.runs r = .added o rid p b) : Calm c r (advance c r (.bytes x)) ∧
    ∀ g, Ends c r (fun t st => ∃ x view w, t = .tags x ∧ st = .weighed o rid view p w) (C.run c g (advance c r (.bytes x))).1 := by
  unfold advance; simp only [h]
  refine ⟨.ite ((Calm.digest _).bind fun _ => (Calm.oracle _).bind fun _ => .map _ (.tags _ _ _ _ _)) (.pure _), fun g => ?_⟩
  split
  · simp only [run_bind, run_map]; exact .inr ⟨_, _, rfl, _, _, _, rfl, rfl⟩
  · exact .inl rfl
theorem six {rid view p w x} (h : c.runs r = .weighed o rid view p w) : Calm c r (advance c r (.tags x)) ∧
    ∀ g, Ends c r (fun t st => ∃ v, t = .list v ∧ st = .listed o rid view p.1 v) (C.run c g (advance c r (.tags x))).1 := by
  unfold advance; simp only [h]
  refine ⟨(Calm.heard _ _ _ _ _ _).bind fun _ => .ite (.pure _) (.pure _), fun g => ?_⟩
  rw [run_bind]; split
  · exact .inr ⟨_, _, rfl, _, rfl, rfl⟩
  · exact .inl rfl
/-- Round 7 ends the run, or stores the share with new keys. -/
theorem seven {rid view share v l} (h : c.runs r = .listed o rid view share v) (g) (s : Seed) :
    C.run c g (advance c r (.lists l)) s = C.run c g (advance c r (.lists l)) 0 ∧
    (C.run c g (advance c r (.lists l)) 0 = ((.dropped, c.put r .idle), g) ∨ c.held = none ∧ ∃ t id K,
      C.run c g (advance c r (.lists l)) 0 = ((.stored t, { c.put r .idle with
        held := some ⟨⟨o.me.party, C.L.t o.q.new, C.L.n o.q.new, c.table, id, share, 0⟩, fun _ => .idle, fun _ => none⟩ }),
        { g with held := K })) := by
  unfold advance; simp only [h]
  split
  · rename_i d
    simp only [run_bind, run_map, run_digest, run_keys, run_tags]
    exact ⟨rfl, .inr ⟨Option.isNone_iff_eq_none.1 d.2.2.2, _, _, _, rfl⟩⟩
  · exact ⟨rfl, .inl rfl⟩

/-! ## The other runs -/
section
variable (seat : c'.seat = c.seat) (dk : g'.dk = g.dk) (hk : g'.hk = g.hk)
include seat hk in
theorem holds {x} (held : 128 ≤ o.me.val ∨ g'.held = g.held) (h : C.HoldsRun c g x o) : C.HoldsRun c' g' x o := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  refine ⟨a1, a2, a3, a4, a5, seat ▸ a6, a7, a8, ?_, a10, a11, fun k hm hne hn => ?_⟩
  · unfold Setting.coin at a9 ⊢
    rcases held with e | e
    · rw [if_neg (by omega)] at a9 ⊢; rwa [hk]
    · rwa [e, hk, seat]
  · rcases held with e | e
    · exact (hn ⟨hne, (mem_members.1 hm).elim (fun p => .inr ⟨p, e⟩) .inl⟩).elim
    · rw [e]; exact a12 k hm hne hn
include seat hk in
theorem coin (held : 128 ≤ o.me.val ∨ g'.held = g.held) : C.coin c' g' o.me = C.coin c g o.me := by
  unfold Setting.coin
  rcases held with e | e
  · rw [if_neg (by omega), if_neg (by omega), hk]
  · rw [e, hk, seat]
include seat dk hk in
theorem greeted {x host a b tid nonce} (held : 128 ≤ o.me.val ∨ g'.held = g.held) (sent : g'.sent r = g.sent r)
    (h : C.Greeted c g r x host a b o tid nonce) : C.Greeted c' g' r x host a b o tid nonce := by
  unfold Setting.Greeted at h ⊢
  rw [sent, dk, coin seat hk held]
  exact ⟨holds seat hk held h.1, h.2⟩
include seat hk in
theorem joined {x rid} (held : 128 ≤ o.me.val ∨ g'.held = g.held) (made : g'.made r = g.made r)
    (h : C.Joined c g r x o rid) : C.Joined c' g' r x o rid :=
  ⟨holds seat hk held h.1, h.2.1, made ▸ h.2.2⟩
include seat dk hk in
/-- A run keeps its relation if its entries stay, and the share stays or is stored now. -/
theorem frame {k e} (runs : c'.runs r = c.runs r) (sent : g'.sent r = g.sent r) (made : g'.made r = g.made r)
    (held : (c'.held = c.held ∧ g'.held = g.held) ∨ c.held = none) (h : RunRel C c g r k e) : RunRel C c' g' r k e := by
  have role : C.role c' r = C.role c r := by unfold Setting.role; rw [runs]
  have old (hs : c.held.isSome) : c'.held = c.held ∧ g'.held = g.held := held.resolve_right fun e => by simp [e] at hs
  rcases e with _ | ⟨q, me, round⟩
  · cases k <;> exact h
  cases k <;> cases round <;> simp only [RunRel] at h ⊢ <;> rw [role, seat]
  · obtain ⟨⟨o, tid, nonce, a, b, d⟩, p⟩ := h
    obtain ⟨e1, e2⟩ := old p.2.2.2
    exact ⟨⟨o, tid, nonce, runs.trans a, greeted seat dk hk (.inr e2) sent b, d.1, e1 ▸ d.2⟩, e1 ▸ p⟩
  · obtain ⟨⟨o, rid, a, b, d⟩, p⟩ := h
    obtain ⟨e1, e2⟩ := old p.2.2.2
    exact ⟨⟨o, rid, runs.trans a, joined seat hk (.inr e2) made b, d.1, e1 ▸ d.2⟩, e1 ▸ p⟩
  · obtain ⟨⟨o, tid, nonce, a, b, d⟩, p⟩ := h
    exact ⟨⟨o, tid, nonce, runs.trans a, greeted seat dk hk (.inl d.1) sent b, d⟩, p⟩
  · obtain ⟨⟨o, rid, a, b, d⟩, p⟩ := h
    exact ⟨⟨o, rid, runs.trans a, joined seat hk (.inl d.1) made b, d⟩, p⟩
  · obtain ⟨⟨o, rid, pt, by', a, b, d, e, f⟩, p⟩ := h
    exact ⟨⟨o, rid, pt, by', runs.trans a, joined seat hk (.inl d.1) made b, d, e, (coin seat hk (.inl d.1)).symm ▸ f⟩, p⟩
  · obtain ⟨⟨o, rid, view, pt, w, a, b, d⟩, p⟩ := h
    exact ⟨⟨o, rid, view, pt, w, runs.trans a, joined seat hk (.inl d.1.1) made b, d⟩, p⟩
  · obtain ⟨⟨o, rid, view, sh, v, a, b, d⟩, p⟩ := h
    exact ⟨⟨o, rid, view, sh, v, runs.trans a, joined seat hk (.inl d.1.1) made b, d⟩, p⟩
end
end Refine.GraupelReshare.Rounds
