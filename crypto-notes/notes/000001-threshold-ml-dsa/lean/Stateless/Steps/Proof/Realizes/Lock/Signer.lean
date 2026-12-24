import Stateless.Steps.Proof.Realizes.Lock.SignSpec
import Stateless.Steps.Proof.Realizes.Lock.Clear
import Stateless.Steps.Proof.Realizes.Lock.Mono
/-! # Two runs in step: replies `E + 5` to `E + 7` -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Stateless.Sessions (Index Book label)

variable {P : Setup} {X : Fix P} {a : St P} {b : St P × Book}
/-- An operation of the second kind in both games. -/
theorem Both.ext {x : Ext P Unit} {x' : Ext P Shown} {Q : Ext.Reply P x → Ext.Reply P x' → St P → St P × Book → Prop}
    (h : Q (X.real x) (X.sim x' b.2).1 a (b.1, (X.sim x' b.2).2)) : X.Both a b (Ops.ext x) (Ops.ext x') Q := by
  unfold Both Ops.ext
  rw [lawWith_call, lawWith_call]
  simp only [world, realHost, simHost, PMF.pure_map]
  exact Coupled.pure (.inr h)
/-- A test with one outcome, then a part with one answer in both games, then a value. -/
theorem Both.needHook {α γ δ : Type} {c c' : Prop} {p : Code P Unit (Option α)} {p' : Code P Shown (Option α)} {f : α → γ} {f' : α → δ}
    {R : Option γ → Option δ → St P → St P × Book → Prop} (e : c ↔ c') (stop : R none none a b)
    (go : c → X.Both a b p p' fun o o' a' b' => o' = o ∧ R (o.map f) (o.map f') a' b') :
    X.Both a b (Steps.need c >>= fun _ => OptionT.mk p >>= fun v => Pure.pure (f v)).run
      (Steps.need c' >>= fun _ => OptionT.mk p' >>= fun v => Pure.pure (f' v)).run R := by
  unfold Steps.need
  by_cases h : c
  · rw [if_pos h, if_pos (e.1 h), pure_bind, pure_bind]
    refine Both.obind (go h) fun o o' a' b' ⟨k, r⟩ => ?_
    subst k
    cases o'
    exacts [.inl ⟨rfl, rfl, r⟩, .inr ⟨_, _, rfl, rfl, .pure r⟩]
  · rw [if_neg h, if_neg (mt e.2 h)]
    exact .pure stop
theorem Cookied.fuller {b b' : Book} (c : Cookied b b') : Fuller b b' := ⟨c.1.ge, c.2.1.ge, c.2.2⟩
theorem Agree.cookied {b b' : Book} {x x' o m} (h : X.Agree b x x' o m) (c : Cookied b b') : X.Agree b' x x' o m :=
  { h with passed := c.1 ▸ h.passed }
theorem Late.cookied {b b' : Book} {s y g n n' w w'} (h : X.Late b s y g n w w') (c : Cookied b b')
    (k : y = 1 → s.C.E + 5 ≤ n' → s.C.E + 5 ≤ n) : X.Late b' s y g n' w w' :=
  ⟨h.memo, fun e => (h.agree e).cookied c, fun e l => h.seven e (k e l)⟩
theorem End.cookied {z : Notes} {b b' : Book} (h : X.End z b) (c : Cookied b b') : X.End z b' :=
  ⟨c.2.1 ▸ h.1, c.1 ▸ h.2.1, c.2.1 ▸ h.2.2.1, fun S k =>
    ⟨(h.2.2.2 S k).1, (h.2.2.2 S k).2.imp fun _ u => ⟨u.1, u.2.1, factsHold_mono c.2.2 u.2.2⟩⟩⟩
theorem Inv.cookied (hI : X.InvSpec) {D z b'} (i : X.Inv D z a b) (c : Cookied b.2 b') : X.Inv D z a (b.1, b') :=
  hI.book D z z a b b' i c.fuller subset_rfl (i.book.cookied c)
/-- The messages that are due from round `E + 4` on. -/
theorem due_across {s : Sess} {n : ℕ} (k : s.kind = .attempts) (h : s.C.E + 4 ≤ n) {y : Place} :
    s.blank.Due n (across y) y ↔ (n = s.C.E + 5 ∧ y = 2) ∨ ((n = s.C.E + 4 ∨ n = s.C.E + 6) ∧ y = 1) := by
  rw [Sess.blank_due, Sess.due_late h]
  rcases place_three y with rfl | rfl | rfl <;> simp [k]

/-- **Replies `E + 5` to `E + 7`.** -/
theorem signerSpec (hX : X.Ok) (hI : X.InvSpec) : X.SignerSpec := by
  intro D z a b s y g n slots d w w' inbox inbox' mu inv valid kind place hn hist L heard
  have ag := L.agree kind
  have sp := signSpec hX
  have halt {b'} (c : Cookied b.2 b') : X.Told D z a b s y g (n + 1) w w' none none a (b.1, b') :=
    ⟨inv.cookied hI c, .rfl, .rfl, c.fuller, .inl ⟨rfl, rfl⟩⟩
  have tells {m} (c : X.ClearAt s m) : X.Clear a.T (w.views (n + 1)) m := clear_of inv.twins.liveA.inj hist c
  unfold late
  rw [if_neg (by omega), if_neg (by omega), L.memo.1, L.memo.2]
  show X.Both a b (if n + 1 = _ then _ else _ : OptionT _ _).run (if n + 1 = _ then _ else _ : OptionT _ _).run _
  rw [if_neg (by omega), if_neg (by omega)]
  unfold signer
  have due := (heard.due (across y)).2.trans (due_across kind hn)
  rcases hd : d.from' (across y) with _ | ⟨m, t⟩
  · rw [(heard.none _ hd).1, (heard.none _ hd).2]
    rw [hd] at due
    refine .pure ⟨inv, .rfl, .rfl, Cookied.rfl.fuller, .inr ⟨_, _, rfl, rfl, rfl, L.cookied .rfl fun e _ => ?_, ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, fun _ _ e => (nomatch e), fun _ e => nomatch e⟩⟩
    by_contra c
    exact nomatch due.2 (.inr ⟨.inl (by omega), e⟩)
  have due := due.1 (by rw [hd]; rfl)
  have plain (ns : ∀ c, m ≠ .sealed c) : inbox (across y) = some m ∧ inbox' (across y) = some m ∧
      (s.party (across y) ≠ X.J → X.ClearAt s m) := by
    obtain ⟨e, e', k⟩ := heard.clear _ _ _ hd ns
    refine ⟨e, e', fun j => Clear.at ((inv.clear _ _ _ _ (k j)).2 fun c => ?_) (hist.take n.le_succ) rfl⟩
    exact (Sym2.mem_iff.1 c).elim j.symm ag.honest.symm
  have one {x o : Place} {m m' : Payload P} (e : toOne o m x = some m') : x = o ∧ m' = m := by
    unfold toOne at e; split_ifs at e with c; exact ⟨c, (Option.some.inj e).symm⟩
  rcases m with c | m6 | m7 | m8
  · have k := heard.sealed _ _ _ hd
    split_ifs at k
    · rw [k.2, k.1]; exact .pure (halt .rfl)
    · obtain ⟨ρ, -, -, -, -, -, e, e'⟩ := k
      rw [e, e']; exact .pure (halt .rfl)
  · obtain ⟨e, e', c⟩ := plain nofun
    rw [e, e']
    refine Both.needHook Iff.rfl (halt .rfl) fun hn' => ?_
    obtain rfl : y = 1 := due.elim (fun k => by omega) And.right
    obtain ⟨r, co, k⟩ := sp.seven _ _ _ _ w'.out _ m6 ag rfl c
    refine Both.ext ⟨r, ?_⟩
    rcases h7 : X.real (.step7 (ctxOf s (label mu) g 1 w) () w.out m6) with _ | m7
    · exact halt co
    obtain ⟨f, k⟩ := k m7 (r.trans h7)
    refine ⟨inv.cookied hI co, .rfl, .rfl, co.fuller, .inr ⟨_, _, rfl, rfl, rfl, ⟨L.memo, fun _ => ag.cookied co, fun _ _ =>
      ⟨rfl, rfl, h7, c⟩⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun x m e => ?_, by dsimp only; exact f⟩⟩
    obtain ⟨rfl, rfl⟩ := one e
    exact ⟨nofun, fun j => tells (k j)⟩
  · obtain ⟨e, e', c⟩ := plain nofun
    rw [e, e']
    refine Both.needHook Iff.rfl (halt .rfl) fun hn' => ?_
    obtain rfl : y = 2 := due.elim And.right fun k => by omega
    obtain ⟨r, co, k⟩ := sp.eight _ _ _ _ w'.out _ m7 ag rfl c
    refine Both.ext ⟨r, ?_⟩
    rcases h8 : X.real (.step8 (ctxOf s (label mu) g 2 w) () w.out m7) with _ | m8
    · exact halt co
    obtain ⟨f, k⟩ := k m8 (r.trans h8)
    refine ⟨inv.cookied hI co, .rfl, .rfl, co.fuller, .inr ⟨_, _, rfl, rfl, rfl, L.cookied co fun e => (nomatch e),
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun x m e => ?_, by dsimp only; exact f⟩⟩
    obtain ⟨rfl, rfl⟩ := one e
    exact ⟨nofun, fun j => tells (k j)⟩
  · obtain ⟨e, e', c⟩ := plain nofun
    rw [e, e']
    by_cases hn' : n + 1 = s.C.E + 7
    swap
    · exact Both.needHook (iff_of_false (fun k => hn' k.1) fun k => hn' k.1) (halt .rfl) fun k => absurd k.1 hn'
    obtain rfl : y = 1 := due.elim (fun k => by omega) And.right
    obtain ⟨e6, e7, h7, c6⟩ := L.seven rfl (by omega)
    rw [e6, e7]
    refine Both.needHook Iff.rfl (halt .rfl) fun fm => ?_
    obtain ⟨r, co, k⟩ := sp.nine _ _ _ _ w'.out _ _ _ m8 ag rfl h7 fm.2 fun j => ⟨c6 j, c j⟩
    refine Both.ext ⟨r, ?_⟩
    rcases h9 : X.real (.step9 (ctxOf s (label mu) g 1 w) () w.out w.m6 m8) with _ | σ
    · exact halt co
    exact ⟨inv.cookied hI co, .rfl, .rfl, co.fuller, .inr ⟨_, _, rfl, rfl, rfl, L.cookied co fun _ _ => by omega,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ e => (nomatch e), by
        dsimp only; exact k (Option.isSome_iff_exists.2 ⟨σ, r.trans h9⟩)⟩⟩
end Stateless.Steps.Ops.Fix
