import Gyre.Async.Proof.Keys.RelAhead
import Gyre.Async.Proof.Strong.IdealCall
open Gyre.Async.Circuit Gyre.Async.Coupling Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Coupling.Tell Classical
variable {L : Type} [Field L] [Algebra Fq L] {o : Outer} {m : Rec L} {w : World}

structure Tracks (o : Outer) (m : Rec L) (w : World) : Prop where
  order : w.g.order = m.keys.reverse
  key : ∀ κ, w.g.order[o.i]? = some κ → m.ω κ = o.ω ∧ m.t κ = o.k.t
  idle : ∀ j, m.fin j = [] → m.pre j = [] → w.s.attempts j = prepare o.k.A
  ready : ∀ j rd, m.fin j = [] → w.s.attempts j = .ret (some rd) →
    m.pre j ≠ [] ∧ (fun c : Fin (6 * 256) => ((m.pre j).getD 3 []).getD c 0) = rd.d
  made : ∀ f ∈ w.s.made, ∃ κ j msg, (κ, j, msg) ∈ w.l ∧ w.g.order[o.i]? = some κ ∧ m.pre j ≠ [] ∧ m.fin j ≠ [] ∧
    Shows o.H m o.k j msg f
def Keeps (o : Outer) (m : Rec L) (q : Game.Sim (Rec L)) : Prop := ∀ w r, Tracks o m w → o.May (o.run q w) r → Tracks o r.1 r.2

theorem shows_congr {m' : Rec L} {H k j msg f} (h : Shows H m k j msg f) (h1 : m'.pre j = m.pre j) (h2 : m'.fin j = m.fin j) :
    Shows H m' k j msg f := by
  rw [shows_iff] at h ⊢
  rwa [h1, h2]
theorem Tracks.congr {m' : Rec L} {w' : World} (h : Tracks o m w) (e1 : m'.keys = m.keys) (e2 : m'.ω = m.ω) (e3 : m'.t = m.t)
    (e4 : m'.pre = m.pre) (e5 : m'.fin = m.fin) (e6 : w'.l = w.l) (e7 : w'.g.order = w.g.order) (e8 : w'.s = w.s) :
    Tracks o m' w' := by
  refine ⟨by rw [e7, e1, h.order], by rw [e7, e2, e3]; exact h.key, by rw [e4, e5, e8]; exact h.idle,
    by rw [e4, e5, e8]; exact h.ready, fun f hf => ?_⟩
  obtain ⟨κ, j, msg, h1, h2, h3, h4, h5⟩ := h.made f (e8 ▸ hf)
  exact ⟨κ, j, msg, e6 ▸ h1, e7 ▸ h2, e4 ▸ h3, e5 ▸ h4, shows_congr h5 (congrFun e4 j) (congrFun e5 j)⟩
theorem keeps_ret : Keeps o m (.ret m) := fun w r h k => by rw [may_ret.1 k]; exact h
theorem keeps_fold {ι : Type} {f : Rec L → ι → Game.Sim (Rec L)} (hf : ∀ m x, Keeps o m (f m x)) :
    ∀ (l : List ι) (m : Rec L), Keeps o m (l.foldlM f m)
  | [], _ => keeps_ret
  | x :: l, m => fun w r h k => by
    rw [List.foldlM_cons, run_bind] at k
    obtain ⟨a, k1, k2⟩ := may_bind.1 k
    exact keeps_fold hf l _ _ _ (hf m x w a h k1) k2
theorem dAt_ne {c : Attempt} {n : ℕ} (h : DAt c n) (rd) : c ≠ .ret (some rd) := fun e => by
  subst e
  exact nomatch (show some rd = none from h)

attribute [local irreducible] prepare finish steps stepsOn Shows sigH
theorem keeps_join (κ j : ℕ) (m : Rec L) : Keeps o m (Tell.joinStep κ j m) := by
  unfold Tell.joinStep
  split
  swap
  · exact keeps_ret
  rename_i h0
  intro w r h k
  obtain ⟨a, k1, k2⟩ := may_bind.1 ((run_bind (o := o) (steps κ j 28) _ w) ▸ k)
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := on_steps 28 k1
  have ne : a.1 ≠ [] := fun e => by rw [e] at a0; cases a0
  rw [may_ret.1 k2]
  refine ⟨a2.trans h.order, fun κ' e => h.key κ' (a2 ▸ e), fun j' e1 e2 => ?_, fun j' rd e1 e2 => ?_, fun f hf => ?_⟩
  · by_cases e : j' = j
    · subst e
      exact (ne (by simpa using e2)).elim
    · exact (a4 j' e).trans (h.idle j' e1 (by simpa [Function.update_of_ne e] using e2))
  · by_cases e : j' = j
    · subst e
      simp only [Function.update_self]
      refine ⟨ne, ?_⟩
      have hp := h.idle j' e1 h0
      split at a5
      · rw [hp] at a5
        exact a5.walk.dAt (dAt_prepare _) (by omega) rd (e2 ▸ .ret _)
      · exact (dAt_ne (dAt_prepare o.k.A) rd (hp.symm.trans (a5 ▸ e2))).elim
    · simpa only [Function.update_of_ne e] using h.ready j' rd e1 ((a4 j' e).symm.trans e2)
  · obtain ⟨κ', j', msg, h1, h2, h3, h4, h5⟩ := h.made f (a3 ▸ hf)
    have e : j' ≠ j := fun e => h3 (e ▸ h0)
    exact ⟨κ', j', msg, a1 ▸ h1, a2 ▸ h2, by simpa only [Function.update_of_ne e] using h3, h4,
      shows_congr h5 (Function.update_of_ne e ..) rfl⟩
theorem keeps_fin (κ j : ℕ) (msg : Bytes) (mu : List Fq) (h0 : m.fin j = []) : Keeps o m (finStep κ j msg mu m) := by
  intro w r h k
  obtain ⟨a, k1, k2⟩ := may_bind.1 ((run_bind (o := o) (Coin.call (Ask.message κ j msg)) _ w) ▸ k)
  obtain ⟨b, k3, k4⟩ := may_bind.1 ((run_bind (o := o) (steps κ j 3) _ a.2) ▸ k2)
  obtain ⟨a1, a2, a3⟩ := on_message k1
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := on_steps 3 k3
  rw [a2] at b2 b5
  have other : ∀ j' ≠ j, b.2.s.attempts j' = w.s.attempts j' := fun j' e => (b4 j' e).trans (by
    split at a3
    · rcases message_may a3 with e' | ⟨rd, -, -, -, e'⟩
      · rw [e']
      · exact e' j' e
    · rw [a3])
  have far : ∀ j', Function.update m.fin j (a.1 :: b.1 ++ [mu]) j' = [] → j' ≠ j := fun j' e1 e => by
    subst e
    simp at e1
  have old : ∀ f ∈ w.s.made, ∃ κ' j' msg', (κ', j', msg') ∈ b.2.l ∧ b.2.g.order[o.i]? = some κ' ∧ m.pre j' ≠ [] ∧
      Function.update m.fin j (a.1 :: b.1 ++ [mu]) j' ≠ [] ∧
      Shows o.H { m with fin := Function.update m.fin j (a.1 :: b.1 ++ [mu]), sent := m.sent + 1 } o.k j' msg' f := fun f hf => by
    obtain ⟨κ', j', msg', h1, h2, h3, h4, h5⟩ := h.made f hf
    have e : j' ≠ j := fun e => h4 (e ▸ h0)
    exact ⟨κ', j', msg', by rw [b1, a1]; exact List.mem_cons_of_mem _ h1, b2 ▸ h2, h3,
      by simpa only [Function.update_of_ne e] using h4, shows_congr h5 rfl (Function.update_of_ne e ..)⟩
  rw [may_ret.1 k4]
  refine ⟨b2.trans h.order, fun κ' e => h.key κ' (b2 ▸ e), fun j' e1 e2 => ?_, fun j' rd e1 e2 => ?_, fun f hf => ?_⟩
  · have e := far j' e1
    exact (other j' e).trans (h.idle j' (by simpa only [Function.update_of_ne e] using e1) e2)
  · have e := far j' e1
    exact h.ready j' rd (by simpa only [Function.update_of_ne e] using e1) ((other j' e).symm.trans e2)
  · have hf' : f ∈ a.2.s.made := b3 ▸ hf
    by_cases hp : w.g.order[o.i]? = some κ
    swap
    · rw [if_neg hp] at a3
      exact old f (a3 ▸ hf')
    rw [if_pos hp] at a3 b5
    rcases message_may a3 with e' | ⟨rd, e1, e2, e3, -⟩
    · exact old f (e' ▸ hf')
    rw [e3] at hf'
    rcases List.mem_append.1 hf' with hn | ho
    swap
    · exact old f ho
    have path := (Path.cons e2 b5).still (still_finish _ _ _ _ _) 0
    rw [List.length_cons, b0] at path
    rw [← path, mem_givesH] at hn
    obtain ⟨r1, r2⟩ := h.ready j rd h0 e1
    refine ⟨κ, j, msg, by rw [b1, a1]; exact List.mem_cons_self, b2 ▸ hp, r1, by simp, ?_⟩
    have cut (n : ℕ) (hn : n < 4) : (a.1 :: b.1 ++ [mu]).getD n [] = (a.1 :: b.1).getD n [] :=
      List.getD_append _ _ _ _ (by rw [List.length_cons, b0]; exact hn)
    rw [shows_iff]
    simp only [Function.update_self]
    rw [cut 0 (by omega), cut 1 (by omega), cut 3 (by omega), r2]
    exact hn
theorem keeps_com (s : Sd L) (N κ l x) (m : Rec L) (z) : Keeps o m (comStep s N κ l x m z) := by
  unfold comStep
  split
  swap
  · exact keeps_ret
  intro w r h k
  obtain ⟨a, k1, k2⟩ := may_bind.1 ((run_bind (o := o) (Coin.call (Ask.commit κ z.2 (l z) (x z))) _ w) ▸ k)
  obtain ⟨a1, a2, a3⟩ := on_commit k1
  rw [may_ret.1 k2]
  exact h.congr rfl rfl rfl rfl rfl a1 a2 a3
theorem keeps_key {κ : ℕ} (h0 : κ ∉ m.keys) : Keeps o m (keyStep κ m) := by
  intro w r h k
  have hκ : κ ∉ w.g.order := by rw [h.order, List.mem_reverse]; exact h0
  obtain ⟨a, k1, k2⟩ := may_bind.1 ((run_bind (o := o) (Coin.call (Ask.omega κ)) _ w) ▸ k)
  obtain ⟨b, k3, k4⟩ := may_bind.1 ((run_bind (o := o) (Coin.call (Ask.tee κ)) _ a.2) ▸ k2)
  obtain ⟨a1, a2, a3, a4⟩ := on_omega hκ k1
  obtain ⟨b1, b2, b3, b4⟩ := on_tee k3
  have eo : b.2.g.order = w.g.order ++ [κ] := by rw [b2, a2]
  have es : b.2.s = w.s := b3.trans a3
  rw [may_ret.1 k4]
  refine ⟨by simp only [eo, h.order, List.reverse_cons], fun κ' e => ?_, fun j e1 e2 => es ▸ h.idle j e1 e2,
    fun j rd e1 e2 => h.ready j rd e1 (es ▸ e2), fun f hf => ?_⟩
  · have e' : (w.g.order ++ [κ])[o.i]? = some κ' := eo ▸ e
    by_cases ek : κ' = κ
    · subst ek
      simp only [Function.update_self]
      exact ⟨a4 e', b4 (a2 ▸ e')⟩
    · simp only [Function.update_of_ne ek]
      refine h.key κ' ?_
      by_cases hl : o.i < w.g.order.length
      · rwa [List.getElem?_append_left hl] at e'
      · rw [List.getElem?_append_right (not_lt.1 hl)] at e'
        exact (ek (List.mem_singleton.1 (List.mem_of_getElem? e'))).elim
  · obtain ⟨κ', j, msg, h1, h2, h3, h4, h5⟩ := h.made f (es ▸ hf)
    refine ⟨κ', j, msg, by rw [b1, a1]; exact h1, ?_, h3, h4, shows_congr h5 rfl rfl⟩
    show b.2.g.order[o.i]? = some κ'
    rw [eo, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1, h2]

variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L)
  (ς : SaltName (V L) → ℕ) (π : PadName L → V L) (m)
theorem keeps_before (x s pub st) : Keeps o m (p.before u H τ τ' υ π m x s pub st) := by
  by_cases hst : (∃ r, st = .w r) ∨ st = .coms ∨ st = .rho
  · rcases hst with ⟨r, rfl⟩ | rfl | rfl
    · rw [before_w]
      split
      · exact keeps_fin _ _ _ _ ‹_ ∧ _›.1
      · exact keeps_ret
    · rw [before_coms]
      exact keeps_fold (fun m z => keeps_com _ _ _ _ _ m z) _ _
    · rw [before_rho]
      split
      · exact keeps_key ‹_ ∧ _›.1
      · exact keeps_ret
  · rw [before_other _ _ _ _ _ _ _ _ _ _ hst]
    exact keeps_ret
attribute [local irreducible] Setup.move Setup.play Setup.own Setup.circuit Setup.before Ctx.gate in
theorem keeps_ahead (a : Act ℕ (V L)) : Keeps o m (p.ahead u H τ τ' υ ς π m a) := by
  by_cases h : (p.move τ (p.open ς) (p.play u H τ τ' υ π m) a m.σ).isNone = true
  · rw [ahead_refused _ _ _ _ _ _ _ _ h]
    exact keeps_ret
  by_cases h1 : ∃ pid s, a = .loc pid (.join s)
  · obtain ⟨pid, s, rfl⟩ := h1
    rw [ahead_join _ _ _ _ _ _ _ _ h]
    exact keeps_fold (fun m r => keeps_join _ _ m) _ _
  by_cases h2 : ∃ pid s st, Starts a pid s st
  · obtain ⟨pid, s, st, ha⟩ := h2
    cases hx : m.σ.running pid with
    | none =>
      have e : p.ahead u H τ τ' υ ς π m a = .ret m := by
        rcases ha with rfl | rfl <;> simp only [Setup.ahead, if_neg h, hx, Option.bind_none, Option.getD_none, pure_def]
      rw [e]
      exact keeps_ret
    | some x =>
      cases hg : (p.own u τ τ' υ π (p.circuit u H)).gate .none x s st 1 with
      | none =>
        have e : p.ahead u H τ τ' υ ς π m a = .ret m := by
          rcases ha with rfl | rfl <;>
            simp only [Setup.ahead, if_neg h, hx, hg, Option.bind_some, Option.map_none, Option.getD_none, pure_def]
        rw [e]
        exact keeps_ret
      | some pub =>
        rw [ahead_start _ _ _ _ _ _ _ _ ha h hx hg]
        exact keeps_before m p u H τ τ' υ π x s pub st
  · rw [ahead_other _ _ _ _ _ _ _ _ (fun pid s e => h1 ⟨pid, s, e⟩) fun pid s st e => h2 ⟨pid, s, st, e⟩]
    exact keeps_ret
attribute [local irreducible] Setup.move Setup.play Setup.ahead in
theorem tracks_answer (x : Call₂ (V L)) {r} (h : Tracks o m w) (k : o.May (o.run (p.answer u H τ τ' υ ς π x m) w) r) :
    Tracks o r.1.2 r.2 := by
  rcases x with (x | _ | x | a) | _ | _
  · rw [may_ret.1 k]; exact h
  · rw [may_ret.1 k]; exact h
  · obtain ⟨b, k1, e⟩ := may_map.1 ((run_map (o := o) (fun v => (v, m)) (Coin.call (Ask.hash x)) w) ▸ k)
    obtain ⟨a1, a2, a3⟩ := on_hash k1
    rw [e]
    exact h.congr rfl rfl rfl rfl rfl a1 (congrArg (·.order) a2) a3
  · obtain ⟨b, k1, k2⟩ := may_bind.1 ((run_bind (o := o) (p.ahead u H τ τ' υ ς π m a) _ w) ▸ k)
    rw [may_ret.1 k2]
    exact (keeps_ahead m p u H τ τ' υ ς π a w b h k1).congr rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [may_ret.1 k]; exact h
  · rw [may_ret.1 k]; exact h
attribute [local irreducible] Setup.answer in
theorem tracks_serve (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) : ∀ (m : Rec L) (w : World) {r}, Tracks o m w →
    o.May (o.run (a.serve (p.answer u H τ τ' υ ς π) m) w) r → Tracks o r.1.2 r.2 := by
  induction a with
  | ret f => intro m w r h k; rw [may_ret.1 k]; exact h
  | coin n f ih => intro m w r h k; obtain ⟨j, k⟩ := may_coin k; exact ih j m w h k
  | ask x f ih =>
    intro m w r h k
    rw [serve_ask, run_bind] at k
    obtain ⟨b, k1, k2⟩ := may_bind.1 k
    exact ih _ _ _ (tracks_answer m p u H τ τ' υ ς π x h k1) k2
end Gyre.Async.Strong
