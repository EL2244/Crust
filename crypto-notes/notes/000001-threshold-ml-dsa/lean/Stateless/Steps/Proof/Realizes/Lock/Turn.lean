import Stateless.Steps.Proof.Realizes.Lock.Request
import Stateless.Steps.Proof.Realizes.Lock.Mono
/-! # Two runs in step: the parts of one reply -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Stateless.Sessions (Index Item Book label)

variable {P : Setup} {X : Fix P}
theorem run_lift_bind {Memo α β : Type} (p : Code P Memo α) (f : α → OptionT (Code P Memo) β) :
    (OptionT.lift p >>= f).run = p >>= fun v => (f v).run := by
  rw [OptionT.run_bind]
  show (p >>= fun a => pure (some a)) >>= _ = _
  rw [bind_assoc]; simp only [pure_bind]; rfl
theorem run_round {Memo : Type} (F settle A s l g y n V inbox) (w : Run P Memo) : (round F settle A s l g y n V inbox w).run =
    streams s.blank y n V w >>= fun u => (speak F settle A s l g y n inbox u >>= fun v =>
      OptionT.lift ((fun sent => (v.1, { v.2 with sent })) <$> sendAll s.blank y n V v.1.out)).run := by
  unfold round
  rw [run_lift_bind]
  refine congrArg _ (funext fun u => congrArg _ (congrArg _ (funext fun ⟨said, z⟩ => ?_)))
  apply OptionT.ext
  rw [run_lift_bind]
  show _ = (_ <$> _) >>= _
  rw [bind_map_left]; rfl
theorem Both.lift {α β : Type} {a b} {p : Code P Unit α} {p' : Code P Shown β} {Q : Option α → Option β → St P → St P × Book → Prop}
    (h : X.Both a b p p' fun v v' => Q (some v) (some v')) : X.Both a b (OptionT.lift p).run (OptionT.lift p').run Q :=
  Both.bind h fun _ _ _ _ q => .pure q

variable {D : Recs P} {z : Notes} {a a' : St P} {b b' : St P × Book} {s : Sess} {y : Place} {g : Index → Vec 5 (ZMod 8)} {n : ℕ}
  {slots : ℕ → Slots} {d : Delivery P} {V : B64} {w u : Run P Unit} {w' u' : Run P Shown} {inbox inbox' : Place → Option (Payload P)}
/-- After the draws of a round. -/
structure After (X : Fix P) (D : Recs P) (z : Notes) (a : St P) (b : St P × Book) (s : Sess) (y : Place) (n : ℕ) (slots : ℕ → Slots)
    (V : B64) (w : Run P Unit) (w' : Run P Shown) (u : Run P Unit) (u' : Run P Shown) (a' : St P) (b' : St P × Book) : Prop where
  went : X.Went Streamed a b a' b'
  repA : X.Rep X.realHost a' (streams s.blank y n V w) u
  repB : X.Rep X.simHost b'.1 (streams s.blank y n V w') u'
  inv : X.Inv D z a' b'
  drewA : X.Drew a' s.blank (X.muAt s) y n slots u
  drewB : X.Drew b'.1 s.blank (X.muAt s) y n slots u'
  eqA : u = { w with views := update w.views n V, stA := u.stA, stB := u.stB }
  eqB : u' = { w' with views := update w.views n V, stA := u'.stA, stB := u'.stB }
theorem After.views (k : X.After D z a b s y n slots V w w' u u' a' b') : u.views = update w.views n V := by rw [k.eqA]
theorem After.views' (k : X.After D z a b s y n slots V w w' u u' a' b') : u'.views = u.views := by rw [k.eqB, k.views]
theorem After.view (k : X.After D z a b s y n slots V w w' u u' a' b') : u.views n = V := by rw [k.views, update_self]

theorem Opened.streams (hX : X.Ok) (hs : X.StreamSpec) (hi : X.InvSpec) (h : X.Opened D z a b s y g n slots d V w w' inbox inbox') :
    X.Both a b (streams s.blank y n V w) (streams s.blank y n V w') (X.After D z a b s y n slots V w w') := by
  refine Both.mono (hs hX a b s.blank (X.muAt s) y n slots V w w' h.inv.twins h.inv.streams h.started.valid rfl h.started.honest
    h.views h.hist ?_) fun u u' a' b' ⟨k, r, r', m, q⟩ => ⟨k, r, r', hi.streamed _ _ _ _ _ _ h.inv k m, q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  rcases n with _ | m
  · obtain ⟨rfl, rfl, -⟩ := h.zero rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨_, _, k⟩, -⟩ := h.prev m rfl
    exact ⟨k.drewA, k.drewB⟩

theorem Opened.ready (h : X.Opened D z a b s y g n slots d V w w' inbox inbox') (k : X.After D z a b s y n slots V w w' u u' a' b')
    (hn : n ≤ s.C.E + 4) : ∃ old old', X.Ready D z a' b' s.blank (X.muAt s) y n slots d old old' u u' inbox inbox' := by
  rcases n with _ | m
  · obtain ⟨rfl, rfl, -⟩ := h.zero rfl
    refine ⟨0, 0, k.inv, rfl, k.went.book ▸ h.started, k.drewA, k.drewB, k.views', fun _ => ?_, by simp⟩
    rw [k.eqA, k.eqB]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨_, _, t⟩, hd, hh, -⟩ := h.prev m rfl
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := t.early (by omega)
  dsimp only at h1 h7 h8
  have e : u.views m = w.views m := by rw [k.views, update_of_ne (by omega)]
  refine ⟨ρ.one.msg, ρ.two.msg, k.inv, rfl, k.went.book ▸ h.started, k.drewA, k.drewB, k.views', by simp, fun m' hm => ?_⟩
  obtain rfl : m = m' := by omega
  refine ⟨ρ, e ▸ h1, h2, h3, h4, h5, h6, rfl, rfl, by rw [h7, k.view, k.views], ?_, ?_, hd, ?_⟩
  · rw [h7, k.views]; exact k.eqA
  · rw [h8, k.views]; exact k.eqB
  · rw [e, show u.sent = w.sent by rw [k.eqA]]; exact hh.mono .rfl k.went.one.later

/-- A record at the view of the round was made on the same state and messages. -/
theorem Opened.same {ρ : Rec P} (h : X.Opened D z a b s y g n slots d V w w' inbox inbox') (e : D (s.party y, V) = some ρ) :
    ρ.s = s.blank ∧ ρ.mu = X.muAt s ∧ ρ.y = y ∧ ρ.n = n ∧ ρ.one.z.views n = V ∧ ρ.one.prev = w ∧ ρ.two.prev = w' ∧
      ρ.one.inbox = inbox ∧ ρ.two.inbox = inbox' := by
  have ok := h.inv.recs _ _ e
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ok.at_place (s := s.blank) (x := y) h.inv.inj rfl h.started.length h.hist (update_self ..)
  have hV : ρ.one.z.views n = V := h4 ▸ ok.view
  refine ⟨h1, h2, h3, h4, hV, ?_⟩
  rcases n with _ | m
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h.zero rfl
    exact ⟨(ok.againA.start h4).1, (ok.againB.start h4).1, (ok.againA.start h4).2, (ok.againB.start h4).2⟩
  obtain ⟨⟨_, _, t⟩, hd, hh, r, r'⟩ := h.prev m rfl
  obtain ⟨ρ₁, k1, -, -, -, -, -, k7, k8⟩ := t.early (by have := ok.early.1; rw [h1, h4] at this; exact Nat.le_of_succ_le this)
  obtain ⟨p1, p2, ρ₀, p3, p4, p5⟩ := ok.parent m h4
  rw [h1, h3, h5 m (by omega), update_of_ne (by omega)] at p3
  obtain rfl : ρ₀ = ρ₁ := Option.some.inj (p3.symm.trans k1)
  have ed : ρ.d = d := by
    have es : ρ.d.slots = d.slots := by rw [p1, h6 m (by omega), hd]
    have ef : ρ.d.from' = d.from' := funext fun x => by
      by_cases c : x = y
      · have n1 := (p2 x).1; have n2 := (hh.due x).2
        rw [h3, c] at n1; rw [c] at n2
        simp only [Sess.not_due_self, iff_false, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at n1 n2
        rw [c, n1, n2]
      · have := (p2 x).2 (h3 ▸ c)
        rw [h3, es] at this
        exact this.unique h.inv.inj (hh.slots x c).2
    cases hρ : ρ.d; cases d; rw [hρ] at es ef; cases es; cases ef; rfl
  have pa : ρ.one.prev = w := p4.symm.trans k7
  have pb : ρ.two.prev = w' := p5.symm.trans k8
  have oa := ok.againA.opens m h4
  have ob := ok.againB.opens m h4
  rw [h1, h3, ed, pa] at oa
  rw [h1, h3, ed, pb] at ob
  have : Nonempty Book := ⟨⟨∅, ∅, ∅⟩⟩
  exact ⟨pa, pb, (Prod.mk.inj (Option.some.inj (oa.unique h.inv.twins.liveA r))).1,
    (Prod.mk.inj (Option.some.inj (ob.unique h.inv.twins.liveB r'))).1⟩

/-- After a reply that has a record. -/
theorem at_rec {ρ : Rec P} {κ} (h : X.Inv D z a b) (e : D κ = some ρ) (h1 : ρ.s = s.blank) (h2 : ρ.mu = X.muAt s) (h3 : ρ.y = y)
    (h4 : ρ.n = n) (ha : y ≠ 0 → X.Asking z s y g) (ht : n = s.C.E + 3 → X.Through b.2 s y) :
    X.At D z a b s y g n ρ.slots (ρ.one.said, ρ.one.z) (ρ.two.said, ρ.two.z) := by
  have ok := h.recs _ _ e
  have st := ok.started; have dA := ok.baseA.drew; have dB := ok.baseB.drew; have ea := ok.early.1; have ke := ok.key
  rw [h1, h2, h3] at st; rw [h1, h2, h3, h4] at dA dB; rw [h1, h4] at ea; rw [h1, h3, h4] at ke
  refine ⟨h, st, ha, dA, dB, ok.views_eq, ok.sent.symm, ⟨?_, ?_, ?_⟩, fun _ => ⟨ρ, ?_, h1, h2, h3, h4, fun _ _ => rfl, rfl, rfl⟩, ht,
    fun c => absurd ea (by simp only [Sess.blank_C]; omega)⟩
  · rw [ok.baseA.quiet.1, ok.baseB.quiet.1]
  · rw [ok.baseA.quiet.2, ok.baseB.quiet.2]
  · rw [ok.baseA.quiet.1]; simp
  · rw [ke] at e; exact e
end Stateless.Steps.Ops.Fix
