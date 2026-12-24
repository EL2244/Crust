import Graupel.Moves.Proof.MirrorStepBase
import Graupel.Moves.Proof.MirrorTidy
/-! # Across resharing: the steps of signing, and what they share -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory At Live Content Fixed Seeds Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {m m' m'' : Memory E L} {i : Seat L} {B : Fixed E L} {K : Attempt → Prop}

/-- The memory changes in the records of the attempts K of the batch B at machine i alone, and no commitment is made. -/
structure Within (i : Seat L) (B : Fixed E L) (K : Attempt → Prop) (m m' : Memory E L) : Prop where
  (only : Only i m m') (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (next : m'.next = m.next)
  fixed : ∀ B' a, (m'.tries i.2 B' a).fixed = (m.tries i.2 B' a).fixed
  out : ∀ B' a, ¬ (B' = B ∧ K a) → m'.tries i.2 B' a = m.tries i.2 B' a
theorem Within.refl : Within i B K m m := ⟨.refl i m, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem Within.trans (g : Within i B K m m') (g' : Within i B K m' m'') : Within i B K m m'' :=
  ⟨g.1.trans g'.1, g'.2.trans g.2, g'.3.trans g.3, g'.4.trans g.4, fun _ _ => (g'.5 ..).trans (g.5 ..),
    fun _ _ n => (g'.6 _ _ n).trans (g.6 _ _ n)⟩
theorem Within.mono {K'} (g : Within i B K m m') (h : ∀ a, K a → K' a) : Within i B K' m m' :=
  { g with out := fun _ a n => g.out _ a fun c => n ⟨c.1, h a c.2⟩ }
theorem Within.at' (g : Within i B K m m') (B' a) : m'.at' i.2 B' a = m.at' i.2 B' a := by simp only [Memory.at', g.slot, g.bound, g.fixed]
theorem Within.live (g : Within i B K m m') {B' a} (n : ¬ (B' = B ∧ K a)) : m'.live i.2 B' a = m.live i.2 B' a := by
  simp only [Memory.live, g.at', g.out _ _ n]
theorem Still.within (g : Still m m') : Within i B K m m' :=
  ⟨g.only i, g.slot, g.bound, g.next, fun _ _ => by rw [g.tries], fun _ _ _ => by rw [g.tries]⟩
/-- One record changes. -/
theorem within_put (c : B.t.c = i.1) (g : Grows m m') {a y} (e : m'.tries = (m.put i.2 B a y).tries) (f : y.fixed = (m.tries i.2 B a).fixed)
    (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (next : m'.next = m.next)
    (marked : ∀ c, (m'.book c).marked = (m.book c).marked) (falling : m'.falling = m.falling) (held : m'.held = m.held) :
    Within i B (· = a) m m' := by
  refine ⟨⟨g, marked, falling, held, fun _ _ _ _ => by rw [slot], fun j B' n => ⟨by rw [bound], ?_⟩⟩, slot, bound, next, fun B' a' => ?_,
    fun B' a' n => ?_⟩
  · funext a'; rw [e, Memory.put_tries]; exact if_neg fun d => n (Prod.ext ((congrArg (·.t.c) d.2.1).trans c) d.1)
  · rw [e, Memory.put_tries]; split_ifs with d; exacts [by obtain ⟨-, rfl, rfl⟩ := d; exact f, rfl]
  · rw [e, Memory.put_tries, if_neg fun d => n d.2]
theorem within_many {I f} (c : B.t.c = i.1) (g : Grows m (m.many i.2 B I f)) (h : ∀ y, (f y).fixed = y.fixed) :
    Within i B (· ∈ I) m (m.many i.2 B I f) := by
  refine ⟨⟨g, fun _ => rfl, rfl, rfl, fun _ _ _ _ => .rfl, fun j B' n => ⟨rfl, ?_⟩⟩, rfl, rfl, rfl, fun B' a => ?_, fun B' a n => ?_⟩
  · funext a; rw [Memory.many_tries]; exact if_neg fun d => n (Prod.ext ((congrArg (·.t.c) d.2.1).trans c) d.1)
  · rw [Memory.many_tries]; split_ifs; exacts [h _, rfl]
  · rw [Memory.many_tries, if_neg fun d => n d.2]
/-- The same, with the views, the messages of W1 and the attempts on which w is fixed as they were. -/
structure Later (i : Seat L) (B : Fixed E L) (K : Attempt → Prop) (m m' : Memory E L) : Prop extends Within i B K m m' where
  (settled : m'.settled = m.settled) (asked : ∀ B' a, (m'.tries i.2 B' a).asked = (m.tries i.2 B' a).asked)
theorem Later.refl : Later i B K m m := ⟨.refl, rfl, fun _ _ => rfl⟩
theorem Later.trans (g : Later i B K m m') (g' : Later i B K m' m'') : Later i B K m m'' :=
  ⟨g.1.trans g'.1, g'.2.trans g.2, fun _ _ => (g'.3 ..).trans (g.3 ..)⟩
theorem Later.mono {K'} (g : Later i B K m m') (h : ∀ a, K a → K' a) : Later i B K' m m' := ⟨g.1.mono h, g.2, g.3⟩
theorem Later.took (g : Later i B K m m') (j B' a) : took m' j B' a = took m j B' a := by
  by_cases c : (B'.t.c, j) = i
  · obtain rfl : j = i.2 := congrArg Prod.snd c
    simp only [Mirror.took, g.asked]
  · simp only [Mirror.took, (g.only.rest j B' c).2]
theorem later_put (c : B.t.c = i.1) (g : Grows m m') {a y} (e : m'.tries = (m.put i.2 B a y).tries) (f : y.fixed = (m.tries i.2 B a).fixed)
    (f' : y.asked = (m.tries i.2 B a).asked) (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (next : m'.next = m.next)
    (marked : ∀ c, (m'.book c).marked = (m.book c).marked) (falling : m'.falling = m.falling) (held : m'.held = m.held)
    (settled : m'.settled = m.settled) : Later i B (· = a) m m' := ⟨within_put c g e f slot bound next marked falling held, settled, fun B' a' => by
  rw [e, Memory.put_tries]; split_ifs with d; exacts [by obtain ⟨-, rfl, rfl⟩ := d; exact f', rfl]⟩
theorem live_shape {j a} {y : Live E L} (e : m.live j B a = some y) : ∃ c b, y = ⟨⟨j, c, B, a, b⟩, y.W, y.o, y.pick⟩ := by
  obtain ⟨u, w, o, p, e1, -, -, rfl⟩ := Memory.live_eq.1 e
  obtain ⟨c, _, f, _, -, -, -, -, rfl⟩ := Memory.at'_eq.1 e1
  exact ⟨c, f.1, rfl⟩
namespace World
variable {G : World E L kem} {l l' : List (Hashed E L)} {w w' : Log (scheme G.F)}
/-- The link after a step of the run r₀, which takes the value ρ. -/
theorem Link.signing {k : Who L} {s : State E} {fx} (h : G.Link k w l m s fx) (sw : w.events ⊆ w'.events) (sl : l ⊆ l')
    (g : Within k.i B K m m') {r₀ ρ} {s' : State E} (same : s'.secrets = s.secrets)
    (runs : s'.run = update s.run r₀ ρ) (own : ∀ a, K a → ∀ r, r ≠ r₀ → ¬ Uses (s.run r) (B.rid G.P) a)
    (uses : ∀ d a, Uses ρ d a → ∀ r, r ≠ r₀ → ¬ Uses (s.run r) d a) (none : runString ρ = none)
    (batch : ∀ rid, s'.batch rid = some .dropped ∨
      (s'.batch rid = s.batch rid ∧ (rid = B.rid G.P → ∀ a, (m'.tries k.i.2 B a).asked = (m.tries k.i.2 B a).asked)) ∨
      ∃ t view x kept, s'.batch rid = some (.ready t view x kept) ∧ ∃ B ∈ fx rid, ∃ z ∈ m'.bound k.i.2 B, rid = B.rid G.P ∧ k.job t = B.t ∧
        view = G.P.F.hash (.bodies rid x) ∧ .inl (.bodies rid x) ∈ l' ∧ ∀ a, ∀ y ∈ kept a, ∃ f ∈ (m'.tries k.i.2 B a).fixed, y = ⟨z, f.1, 0, 0⟩ ∧
          (m'.tries k.i.2 B a).asked = .none ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 k.i.2 = some f.2)
    (opened : ∀ t rid view μ x kept, ρ = .opened t rid view μ x kept → ∃ (W : Content E L) (msg : Bytes), W.toFixed ∈ fx rid ∧
      ∃ z ∈ m'.bound k.i.2 W.toFixed, rid = W.rid G.P ∧ k.job t = W.t ∧ view = W.view G.P ∧ μ = W.μ ∧ x = W.x ∧ G.Began w' k.i.2 r₀ W msg ∧
        ∀ a, (a ∉ W.I → kept a = .none) ∧ (a ∈ W.I → ∃ f ∈ (m'.tries k.i.2 W.toFixed a).fixed, kept a = some ⟨z, f.1, 0, 0⟩ ∧
          (m'.tries k.i.2 W.toFixed a).asked = some (W, msg) ∧ On (· ∈ t.signers) (x a).2 ∧ (m'.tries k.i.2 W.toFixed a).sent ∧
          (m'.tries k.i.2 W.toFixed a).steered = .none ∧ ¬ (m'.tries k.i.2 W.toFixed a).told))
    (told : ∀ t rid view live, ρ = .told t rid view live → ∃ (W : Content E L) (msg : Bytes) (o : Seeds), W.toFixed ∈ fx rid ∧
      (m'.bound k.i.2 W.toFixed).isSome ∧ rid = W.rid G.P ∧ k.job t = W.t ∧ view = W.told G.P o ∧ .inl (.openers (W.view G.P) o) ∈ l' ∧
      G.Began w' k.i.2 r₀ W msg ∧ (∃ x, .step k.i r₀ (.inr (.inl (.openers o))) (.inl (.valueShares x)) [] ∈ w'.events) ∧
      ∀ a, ∀ u ∈ live a, ∃ y ∈ m'.live k.i.2 W.toFixed a, y.W = W ∧ y.o = o ∧ u = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧
        (m'.tries k.i.2 W.toFixed a).asked = some (W, msg) ∧ (m'.tries k.i.2 W.toFixed a).told ∧
        (m'.tries k.i.2 W.toFixed a).closed = .none) : G.Link k w' l' m' s' fx := by
  have old {r x} (e : s'.run r = x) : (r = r₀ ∧ ρ = x) ∨ (r ≠ r₀ ∧ s.run r = x) := by
    rw [runs] at e; by_cases c : r = r₀
    · subst c; exact .inl ⟨rfl, by rwa [update_self] at e⟩
    · exact .inr ⟨c, (update_of_ne c ..).symm.trans e⟩
  have ask {rid B'} (q : rid = B.rid G.P → ∀ a, (m'.tries k.i.2 B a).asked = (m.tries k.i.2 B a).asked) (e : rid = Fixed.rid G.P B') (a) :
      (m'.tries k.i.2 B' a).asked = (m.tries k.i.2 B' a).asked := by
    by_cases c : B' = B
    · subst c; exact q e a
    · rw [g.out _ _ fun d => c d.1]
  refine ⟨same ▸ h.secrets, fun r t z d o c e => ?_, fun r t z d o y e => ?_, fun r r' z e e' => ?_, fun B' c e => ?_, fun rid t kept e => ?_,
    fun rid t view x kept e => ?_, fun r t rid view μ x kept e => ?_, fun r t rid view live e => ?_, fun r r' d a e e' => ?_⟩
  · rcases old e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [(nomatch none), g.slot ▸ h.coin _ _ _ _ _ _ e]
  · rcases old e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [(nomatch none), g.slot ▸ h.listed _ _ _ _ _ _ e]
  · rcases old (r := r) rfl with ⟨-, a⟩ | ⟨-, a⟩
    · rw [← a, none] at e; cases e
    rcases old (r := r') rfl with ⟨-, b⟩ | ⟨-, b⟩
    · rw [← b, none] at e'; cases e'
    exact h.strings r r' z (a ▸ e) (b ▸ e')
  · rcases batch (B'.rid G.P) with a | ⟨a, -⟩ | ⟨_, _, _, _, a, -⟩ <;> rw [a]
    exacts [nofun, h.bound B' c (g.bound ▸ e), nofun]
  · rcases batch rid with a | ⟨a, q⟩ | ⟨_, _, _, _, a, -⟩ <;> rw [a] at e
    · cases e
    · obtain ⟨B', u, z, v, e1, e2, e3⟩ := h.committed _ _ _ e
      exact ⟨B', u, z, g.bound ▸ v, e1, e2, fun a => by rw [g.fixed, ask q e1]; exact e3 a⟩
    · cases e
  · rcases batch rid with a | ⟨a, q⟩ | ⟨_, _, _, _, a, b⟩ <;> rw [a] at e
    · cases e
    · obtain ⟨B', u, z, v, e1, e2, e3, e4, e5⟩ := h.ready _ _ _ _ _ e
      exact ⟨B', u, z, g.bound ▸ v, e1, e2, e3, sl e4, fun a => by rw [g.fixed, ask q e1]; exact e5 a⟩
    · cases e; exact b
  · rcases old e with ⟨rfl, a⟩ | ⟨n, e⟩
    · exact opened _ _ _ _ _ _ a
    obtain ⟨W, msg, u, z, v, e1, e2, e3, e4, e5, e6, e7⟩ := h.opened _ _ _ _ _ _ _ e
    refine ⟨W, msg, u, z, g.bound ▸ v, e1, e2, e3, e4, e5, e6.mono sw, fun a => ⟨(e7 a).1, fun q => ?_⟩⟩
    obtain ⟨f, -, y, -⟩ := (e7 a).2 q
    rw [g.out _ _ fun c => own a c.2 r n (by rw [e]; exact ⟨c.1 ▸ e1.symm, Option.isSome_of_mem y⟩)]
    exact (e7 a).2 q
  · rcases old e with ⟨rfl, a⟩ | ⟨n, e⟩
    · exact told _ _ _ _ a
    obtain ⟨W, msg, o, u, v, e1, e2, e3, e4, e5, ⟨x, e6⟩, e7⟩ := h.told _ _ _ _ _ e
    refine ⟨W, msg, o, u, g.bound ▸ v, e1, e2, e3, sl e4, e5.mono sw, ⟨x, sw e6⟩, fun a y q => ?_⟩
    have n' : ¬ (W.toFixed = B ∧ K a) := fun c => own a c.2 r n (by rw [e]; exact ⟨c.1 ▸ e1.symm, Option.isSome_of_mem q⟩)
    rw [g.live n', g.out _ _ n']; exact e7 a y q
  · rcases old (r := r) rfl with ⟨rfl, a1⟩ | ⟨n, a1⟩ <;> rcases old (r := r') rfl with ⟨rfl, b1⟩ | ⟨n', b1⟩
    exacts [rfl, (uses d a (a1 ▸ e) r' n' (b1 ▸ e')).elim, (uses d a (b1 ▸ e') r n (a1 ▸ e)).elim, h.uses r r' d a (a1 ▸ e) (b1 ▸ e')]
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right} {run : ℕ} {x₀ : Input' L kem} {z : Seed} {x : Input} {p : State E} {b b' : Base L}
  {v v' : Vault L kem}
theorem who_i : (t.who i p).i = i := rfl
variable (s t i run x₀ z) in
/-- The state on the right in the middle of a step. -/
structure Midway (v : Vault L kem) (m : Memory E L) (b : Base L) : Prop where
  (mid : G.Mid' s i run x₀ z v m b) (base : b.r = t.b.r ∧ b.s = t.b.s) (grown : t.h.vault.log ⊆ v.log)
variable (S : G.Begins Γ s t i run x₀ z x p)
include S
theorem Begins.midway : Midway i s t run x₀ z t.h.vault t.m t.b := ⟨S.mid, ⟨rfl, rfl⟩, List.Subset.refl _⟩
theorem Begins.request (h : Midway i s t run x₀ z v m b) (y : Wide.Call E L)
    (pre : G.Pre (G.hashed' s i run x₀ z) (attempts (G.log' s i run x₀ z)) v.claimed m b y)
    (n : ∀ c u a, y ≠ .give c u a := by nofun) (n' : ∀ j, y ≠ .mark j := by nofun) :
    Midway i s t run x₀ z v (G.ask m b y).2.1 (G.ask m b y).2.2 := by
  obtain ⟨γ, e⟩ := near_ask S.tools.stays m b y n n'
  exact ⟨h.mid.ask S.tools S.apart y pre n n', by rw [e]; exact h.base, h.grown⟩
/-- The notes of the pads on a value that is not w. -/
theorem Begins.noting (h : Midway i s t run x₀ z v m b) (f : m.falling = none) {k : Masked} (n : k ≠ .w) {P c}
    (u : ∀ j ∈ P.erase i.2, .prf j (.pad (min i.2 j) (max i.2 j) k c) ∈ asked (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z)) :
    ∃ v' q, go (G.host t i x₀) (pads i.2 P k c) (v, m, b) = ((), v', m, { b with pads := q }) ∧
      Midway i s t run x₀ z v' m { b with pads := q } ∧ v.log ⊆ v'.log ∧ G.D.Pads { b with pads := q } (G.D.keyed s.v i) i.1 k c P i.2 ∧
      (∀ j ∈ P.erase i.2, Done s.v v' i j (.pad (min i.2 j) (max i.2 j) k c)) ∧ ∀ e, e.2.1 ≠ (k, c) → q e = b.pads e := by
  obtain ⟨v', q, a1, a2, a3, a4⟩ := S.tools.padded _ _ _ G _ _ _ _ _ v m b i _ _ P k c S.seated h.mid f
    (fun ⟨_, _, _, _, _, e, _⟩ => n (Prod.mk.inj e).1) fun j a => S.used (u j a)
  exact ⟨v', q, a1, ⟨a2, h.base, List.Subset.trans h.grown a3⟩, a3, a4⟩
/-- The coins of a bound batch were noted. -/
theorem Begins.bound {c} (e : t.m.bound i.2 B = some c) (hc : B.t.c = i.1) (g : t.h.vault.log ⊆ v.log) (u k) :
    Done s.v v i i.2 (.coins i.2 c u k) := by
  obtain ⟨⟨y, e1, e2⟩, -⟩ := S.rel.low.good.slots.bound e
  exact (S.coins e1 ((S.rel.low.good.slots.toss e1 e2).1 ▸ hc) u k).mono g
/-- A refusal. -/
theorem Begins.refuses (runs : thin G.P i.1 p t.h.notes run x z = (pure (.refused, p, t.h.notes) : Chores E L kem.CT _))
    (real : stepWith (G.fill (t.who i p) p) run x z = pure (.refused, G.fill (t.who i p) p)) : G.Ends Γ s t i run x₀ z :=
  S.ends (by rw [runs]; rfl) (by rw [real]; rfl) rfl S.mid ⟨rfl, rfl⟩ (List.Subset.refl _) (by rw [real]; exact only_pure _) S.rel.tidy (.refl i t.m)
    (fun _ _ => rfl) ⟨List.Subset.refl _, fun B a _ => S.rel.signs.tries _ B a⟩ ⟨List.Subset.refl _, fun B a _ => S.rel.signs.views _ B a⟩
    (.inl rfl) (fun _ => .inl) (S.link.still (G.added_sub ..) S.hashed_sub) (fun _ _ _ _ => .inl) fun _ _ _ _ => .inl
/-- A step W2 or W3, which changes the records of attempts that the run uses. -/
theorem Begins.later {out : Output} {s' : State E} {ρ}
    (runs : go (G.host t i x₀) (thin G.P i.1 p t.h.notes run x z) (t.h.vault, t.m, t.b) = ((out, s', t.h.notes), v', m', b'))
    (real : eval (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z) = (out, G.fill (t.who i p) s')) (same : s'.secrets = p.secrets)
    (mid : Midway i s t run x₀ z v' m' b') (done : Only' (G.code s.v i) (Done s.v v' i) (stepWith (G.fill (t.who i p) p) run x z))
    (g : Later i B K t.m m') (own : ∀ a, K a → Uses (p.run run) (B.rid G.P) a) (new : s'.run = update p.run run ρ)
    (batch : ∀ rid, s'.batch rid = some .dropped ∨ s'.batch rid = p.batch rid)
    (next : ρ = .idle ∨ ∃ k rid view live, ρ = .told k rid view live ∧ (∀ a, (live a).isSome → Uses (p.run run) rid a) ∧
      ∃ (W : Content E L) (msg : Bytes) (o : Seeds), W.toFixed ∈ t.h.notes.fixed i rid ∧ (m'.bound i.2 W.toFixed).isSome ∧ rid = W.rid G.P ∧
      (t.who i p).job k = W.t ∧ view = W.told G.P o ∧ .inl (.openers (W.view G.P) o) ∈ G.hashed' s i run x₀ z ∧ G.Began s.g.log i.2 run W msg ∧
      x₀ = .inr (.inl (.openers o)) ∧ (∃ u, out = .valueShares u) ∧ ∀ a, ∀ u ∈ live a, ∃ y ∈ m'.live i.2 W.toFixed a,
        y.W = W ∧ y.o = o ∧ u = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧ (m'.tries i.2 W.toFixed a).asked = some (W, msg) ∧
        (m'.tries i.2 W.toFixed a).told ∧ (m'.tries i.2 W.toFixed a).closed = none)
    (closed : ∀ (B : Fixed E L) a, B.t.c = i.1 → ∀ v ∈ (m'.tries i.2 B a).closed, v ∈ (t.m.tries i.2 B a).closed ∨ ∀ y ∈ m'.live i.2 B a, ∃ msg,
      (m'.tries i.2 B a).asked = some (y.W, msg) ∧ G.Began s.g.log i.2 run y.W msg ∧
      (∃ u, .step i run (.inr (.inl (.openers y.o))) (.inl (.valueShares u)) [] ∈ s.g.log.events) ∧ x₀ = .inr (.inl (.values v.1)) ∧
      (∃ u, out = .responseShares u) ∧ (G.frees y v.2 → (i, run, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈
        entries G.F Tamper.Release.Opens s.g.κ s.g.core (.step i run x₀) (some (.inl out, G.noted s out)))) : G.Ends Γ s t i run x₀ z := by
  have other {d a} (u : Uses (p.run run) d a) (r) (n : r ≠ run) (v : Uses (p.run r) d a) : False := n (S.link.uses _ _ _ _ v u)
  refine S.ends runs real same mid.mid mid.base mid.grown done
    (S.rel.tidy.keep S.rel.low.good g.only.grows g.only.marked g.settled g.took) g.only (fun _ _ => rfl)
    ⟨List.Subset.refl _, fun B a _ u => S.rel.signs.tries _ B a (g.fixed .. ▸ u)⟩
    ⟨List.Subset.refl _, fun B a _ W u => S.rel.signs.views _ B a W (g.took .. ▸ u)⟩
    (.inl g.next) (fun _ u => .inl (g.slot ▸ u))
    (S.link.signing (G.added_sub ..) S.hashed_sub g.toWithin same new (fun a k => other (own a k)) (fun d a u => ?_) ?_
      (fun rid => (batch rid).imp_right fun e => .inl ⟨e, fun _ _ => g.asked ..⟩) (fun k rid view μ y kept e => ?_) fun k rid view live e => ?_)
    (fun B a _ y u => .inl (g.asked .. ▸ u)) closed
  · rcases next with rfl | ⟨k, rid, view, live, rfl, a1, -⟩
    · exact u.elim
    · obtain ⟨rfl, u⟩ := u; exact other (a1 a u)
  · rcases next with rfl | ⟨k, rid, view, live, rfl, -⟩ <;> rfl
  · rcases next with rfl | ⟨k, rid, view, live, rfl, -⟩ <;> cases e
  · rcases next with rfl | ⟨k, rid, view, live, rfl, -, W, msg, o, a1, a2, a3, a4, a5, a6, a7, rfl, ⟨u, rfl⟩, a8⟩ <;> cases e
    exact ⟨W, msg, o, a1, a2, a3, a4, a5, a6, a7.mono (G.added_sub ..), ⟨u, List.mem_cons_self⟩, a8⟩
end World
end Graupel.Reshare.Moves.Mirror
