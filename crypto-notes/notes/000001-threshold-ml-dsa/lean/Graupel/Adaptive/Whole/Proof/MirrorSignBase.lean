import Graupel.Adaptive.Whole.Proof.MirrorFrame
/-! # The steps of signing: what they share -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory At Live Content Fixed Seeds Grows)
variable {E : Evaluator} {m m' m'' : Memory E} {i : Party} {B : Fixed E} {K : Attempt → Prop}

/-- The memory changes in the records of the attempts K of the batch B at party i alone, and no commitment is made. -/
structure Within (i : Party) (B : Fixed E) (K : Attempt → Prop) (m m' : Memory E) : Prop where
  (only : Only i m m') (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (next : m'.next = m.next)
  fixed : ∀ B' a, (m'.tries i B' a).fixed = (m.tries i B' a).fixed
  out : ∀ B' a, ¬ (B' = B ∧ K a) → m'.tries i B' a = m.tries i B' a
theorem Within.refl : Within i B K m m := ⟨.refl i m, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem Within.trans (g : Within i B K m m') (g' : Within i B K m' m'') : Within i B K m m'' :=
  ⟨g.1.trans g'.1, g'.2.trans g.2, g'.3.trans g.3, g'.4.trans g.4, fun _ _ => (g'.5 ..).trans (g.5 ..),
    fun _ _ n => (g'.6 _ _ n).trans (g.6 _ _ n)⟩
theorem Within.mono {K'} (g : Within i B K m m') (h : ∀ a, K a → K' a) : Within i B K' m m' :=
  { g with out := fun _ a n => g.out _ a fun c => n ⟨c.1, h a c.2⟩ }
theorem Within.at' (g : Within i B K m m') (B' a) : m'.at' i B' a = m.at' i B' a := by simp only [Memory.at', g.slot, g.bound, g.fixed]
theorem Within.live (g : Within i B K m m') {B' a} (n : ¬ (B' = B ∧ K a)) : m'.live i B' a = m.live i B' a := by
  simp only [Memory.live, g.at', g.out _ _ n]
/-- One record changes. -/
theorem within_put (g : Grows m m') {a y} (e : m'.tries = (m.put i B a y).tries) (f : y.fixed = (m.tries i B a).fixed)
    (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (next : m'.next = m.next) (marked : m'.book.marked = m.book.marked)
    (falling : m'.falling = m.falling) : Within i B (· = a) m m' := by
  refine ⟨⟨g, marked, falling, fun j n => ⟨by rw [slot], by rw [bound], ?_⟩⟩, slot, bound, next, fun B' a' => ?_, fun B' a' n => ?_⟩
  · funext B' a'; rw [e, Memory.put_tries, if_neg fun c => n c.1]
  · rw [e, Memory.put_tries]; split_ifs with c; exacts [by obtain ⟨-, rfl, rfl⟩ := c; exact f, rfl]
  · rw [e, Memory.put_tries, if_neg fun c => n c.2]
/-- The same, with the views, the messages of W1 and the attempts on which w is fixed as they were. -/
structure Later (i : Party) (B : Fixed E) (K : Attempt → Prop) (m m' : Memory E) : Prop extends Within i B K m m' where
  (settled : m'.settled = m.settled) (asked : ∀ B' a, (m'.tries i B' a).asked = (m.tries i B' a).asked)
theorem Later.refl : Later i B K m m := ⟨.refl, rfl, fun _ _ => rfl⟩
theorem Later.trans (g : Later i B K m m') (g' : Later i B K m' m'') : Later i B K m m'' :=
  ⟨g.1.trans g'.1, g'.2.trans g.2, fun _ _ => (g'.3 ..).trans (g.3 ..)⟩
theorem Later.mono {K'} (g : Later i B K m m') (h : ∀ a, K a → K' a) : Later i B K' m m' := ⟨g.1.mono h, g.2, g.3⟩
theorem Later.took (g : Later i B K m m') (j B' a) : took m' j B' a = took m j B' a := by
  by_cases c : j = i
  · subst c; simp only [Mirror.took, g.asked]
  · simp only [Mirror.took, (g.only.rest j c).2.2]
theorem later_put (g : Grows m m') {a y} (e : m'.tries = (m.put i B a y).tries) (f : y.fixed = (m.tries i B a).fixed)
    (f' : y.asked = (m.tries i B a).asked) (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (next : m'.next = m.next)
    (marked : m'.book.marked = m.book.marked) (falling : m'.falling = m.falling) (settled : m'.settled = m.settled) :
    Later i B (· = a) m m' := ⟨within_put g e f slot bound next marked falling, settled, fun B' a' => by
  rw [e, Memory.put_tries]; split_ifs with c; exacts [by obtain ⟨-, rfl, rfl⟩ := c; exact f', rfl]⟩

theorem live_shape {j a} {y : Live E} (e : m.live j B a = some y) : ∃ c b, y = ⟨⟨j, c, B, a, b⟩, y.W, y.o, y.pick⟩ := by
  obtain ⟨u, w, o, p, e1, -, -, rfl⟩ := Memory.live_eq.1 e
  obtain ⟨c, _, f, _, -, -, -, -, rfl⟩ := Memory.at'_eq.1 e1
  exact ⟨c, f.1, rfl⟩
theorem input_inr {p : Secrets} {x₀ x} (h : input p x₀ = some x) (n : (∀ t, x ≠ .start t) ∧ ∀ S r I m, x ≠ .sign S r I m) : x₀ = .inr x := by
  unfold Graupel.input at h; split at h
  · cases h; exact (n.1 _ rfl).elim
  · split_ifs at h; cases h; exact (n.2 _ _ _ _ rfl).elim
  all_goals cases h
  rfl
theorem input_sign {p : Secrets} {x₀ S r I msg} (h : input p x₀ = some (.sign S r I msg)) :
    x₀ = .inl (.sign ⟨⟨p.table.pk, committee p.T p.N⟩, S, msg, .inr (r, I)⟩) := by
  unfold Graupel.input at h; split at h
  · cases h
  · split_ifs at h with c; cases h; rw [c]
  all_goals cases h
  rename_i a; exact (a _ _ _ _ rfl).elim
namespace World
variable {G : World E} {l l' : List (HashInput E)} {w w' : G.Log'} {s : State E} {fx : Digest → Option (Fixed E)}
theorem fill_putting (r x) : G.fill i (s.put r x) = (G.fill i s).put r (G.fillRun i x) := by
  simp only [fill, State.put, State.mk.injEq, true_and, and_true]
  exact comp_update (G.fillRun i) s.run r x
theorem fill_storing (rid x) : G.fill i (s.store rid x) = (G.fill i s).store rid (G.fillBatch i rid x) := by
  simp only [fill, State.store, State.mk.injEq, true_and]
  funext d; by_cases c : d = rid
  · subst c; simp
  · simp [c]
theorem fill_alive (rid) : (G.fill i s).Alive rid ↔ s.Alive rid := by
  simp only [State.Alive, fill]
  rcases s.batch rid with _ | _ | _ | _ <;> simp [fillBatch]
/-- The link after a step of the run r₀, which takes the value ρ. -/
theorem Link.signing (h : G.Link w l m i s fx) (sw : w.events ⊆ w'.events) (sl : l ⊆ l') (g : Within i B K m m') {r₀ ρ} {s' : State E}
    (runs : s'.run = update s.run r₀ ρ) (own : ∀ a, K a → ∀ r, r ≠ r₀ → ¬ Uses (s.run r) (B.rid G.P) a)
    (uses : ∀ d a, Uses ρ d a → ∀ r, r ≠ r₀ → ¬ Uses (s.run r) d a) (none : runString ρ = none)
    (batch : ∀ rid, s'.batch rid = some .dropped ∨
      (s'.batch rid = s.batch rid ∧ (rid = B.rid G.P → ∀ a, (m'.tries i B a).asked = (m.tries i B a).asked)) ∨
      ∃ t view x kept, s'.batch rid = some (.ready t view x kept) ∧ ∃ B ∈ fx rid, ∃ z ∈ m'.bound i B, rid = B.rid G.P ∧ t = B.t ∧
        view = G.F.hash (.bodies rid x) ∧ .bodies rid x ∈ l' ∧ ∀ a, ∀ k ∈ kept a, ∃ f ∈ (m'.tries i B a).fixed, k = ⟨z, f.1, 0, 0⟩ ∧
          (m'.tries i B a).asked = .none ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 i = some f.2)
    (opened : ∀ t rid view μ x kept, ρ = .opened t rid view μ x kept → ∃ (W : Content E) (msg : Bytes), W.toFixed ∈ fx rid ∧
      ∃ z ∈ m'.bound i W.toFixed, rid = W.rid G.P ∧ t = W.t ∧ view = W.view G.P ∧ μ = W.μ ∧ x = W.x ∧ G.Began w' i r₀ W msg ∧
        ∀ a, (a ∉ W.I → kept a = .none) ∧ (a ∈ W.I → ∃ f ∈ (m'.tries i W.toFixed a).fixed, kept a = some ⟨z, f.1, 0, 0⟩ ∧
          (m'.tries i W.toFixed a).asked = some (W, msg) ∧ On (· ∈ t.signers) (x a).2 ∧ (m'.tries i W.toFixed a).sent ∧
          (m'.tries i W.toFixed a).steered = .none ∧ ¬ (m'.tries i W.toFixed a).told))
    (told : ∀ t rid view live, ρ = .told t rid view live → ∃ (W : Content E) (msg : Bytes) (o : Seeds), W.toFixed ∈ fx rid ∧
      (m'.bound i W.toFixed).isSome ∧ rid = W.rid G.P ∧ t = W.t ∧ view = W.told G.P o ∧ .openers (W.view G.P) o ∈ l' ∧ G.Began w' i r₀ W msg ∧
      (∃ x, .step i r₀ (.inr (.openers o)) (.valueShares x) [] ∈ w'.events) ∧ ∀ a, ∀ k ∈ live a, ∃ y ∈ m'.live i W.toFixed a,
        y.W = W ∧ y.o = o ∧ k = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧ (m'.tries i W.toFixed a).asked = some (W, msg) ∧
        (m'.tries i W.toFixed a).told ∧ (m'.tries i W.toFixed a).closed = .none) : G.Link w' l' m' i s' fx := by
  have old {r x} (e : s'.run r = x) : (r = r₀ ∧ ρ = x) ∨ (r ≠ r₀ ∧ s.run r = x) := by
    rw [runs] at e; by_cases c : r = r₀
    · subst c; exact .inl ⟨rfl, by rwa [update_self] at e⟩
    · exact .inr ⟨c, (update_of_ne c ..).symm.trans e⟩
  have ask {rid B'} (q : rid = B.rid G.P → ∀ a, (m'.tries i B a).asked = (m.tries i B a).asked) (e : rid = Fixed.rid G.P B') (a) :
      (m'.tries i B' a).asked = (m.tries i B' a).asked := by
    by_cases c : B' = B
    · subst c; exact q e a
    · rw [g.out _ _ fun d => c d.1]
  refine ⟨fun r t z d o c e => ?_, fun r t z d o L e => ?_, fun r r' z e e' => ?_, fun B' e => ?_, fun rid t kept e => ?_,
    fun rid t view x kept e => ?_, fun r t rid view μ x kept e => ?_, fun r t rid view live e => ?_, fun r r' d a e e' => ?_⟩
  · rcases old e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [(nomatch none), g.slot ▸ h.coin _ _ _ _ _ _ e]
  · rcases old e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [(nomatch none), g.slot ▸ h.listed _ _ _ _ _ _ e]
  · rcases old (r := r) rfl with ⟨-, a⟩ | ⟨-, a⟩
    · rw [← a, none] at e; cases e
    rcases old (r := r') rfl with ⟨-, b⟩ | ⟨-, b⟩
    · rw [← b, none] at e'; cases e'
    exact h.strings r r' z (a ▸ e) (b ▸ e')
  · rcases batch (B'.rid G.P) with a | ⟨a, -⟩ | ⟨_, _, _, _, a, -⟩ <;> rw [a]
    exacts [nofun, h.bound B' (g.bound ▸ e), nofun]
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
    obtain ⟨f, -, k, -⟩ := (e7 a).2 q
    rw [g.out _ _ fun c => own a c.2 r n (by rw [e]; exact ⟨c.1 ▸ e1.symm, Option.isSome_of_mem k⟩)]
    exact (e7 a).2 q
  · rcases old e with ⟨rfl, a⟩ | ⟨n, e⟩
    · exact told _ _ _ _ a
    obtain ⟨W, msg, o, u, v, e1, e2, e3, e4, e5, ⟨x, e6⟩, e7⟩ := h.told _ _ _ _ _ e
    refine ⟨W, msg, o, u, g.bound ▸ v, e1, e2, e3, sl e4, e5.mono sw, ⟨x, sw e6⟩, fun a k q => ?_⟩
    have n' : ¬ (W.toFixed = B ∧ K a) := fun c => own a c.2 r n (by rw [e]; exact ⟨c.1 ▸ e1.symm, Option.isSome_of_mem q⟩)
    rw [g.live n', g.out _ _ n']; exact e7 a k q
  · rcases old (r := r) rfl with ⟨rfl, a1⟩ | ⟨n, a1⟩ <;> rcases old (r := r') rfl with ⟨rfl, b1⟩ | ⟨n', b1⟩
    exacts [rfl, (uses d a (a1 ▸ e) r' n' (b1 ▸ e')).elim, (uses d a (b1 ▸ e') r n (a1 ▸ e)).elim, h.uses r r' d a (a1 ▸ e) (b1 ▸ e')]
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {γ γ' : Gate.Record} {run x₀ x z}
/-- A refusal. -/
theorem Starts.refuses (S : G.Starts s h m γ i run x₀ x z)
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) =
      ((.refused, h.state i, noting h.notes i run x z), m, γ))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (.refused, G.fill i (h.state i))) : G.Ends s h m γ i run x₀ x z :=
  S.ends runs real rfl S.low S.rel.tidy (.refl i m) rfl (fun _ _ => rfl) ⟨List.Subset.refl _, S.rel.tries i⟩
    ⟨List.Subset.refl _, S.rel.views i⟩ (.inl rfl) (fun _ => .inl) nofun
    (S.link.frame (List.subset_cons_self ..) hashed_sub rfl rfl rfl) (fun _ _ _ => .inl) fun _ _ _ => .inl
/-- A step W2 or W3, which changes the records of attempts that the run uses. -/
theorem Starts.later (S : G.Starts s h m γ i run x₀ x z) {out : Output} {s' : State E} {ρ}
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) = ((out, s', noting h.notes i run x z), m', γ'))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (out, G.fill i s')) (same : s'.secrets = (h.state i).secrets)
    (low : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m' γ') (g : Later i B K m m')
    (own : ∀ a, K a → Uses ((h.state i).run run) (B.rid G.P) a) (new : s'.run = update (h.state i).run run ρ)
    (batch : ∀ rid, s'.batch rid = some .dropped ∨ s'.batch rid = (h.state i).batch rid) (quiet : ∀ d u v, out ≠ .openers d u v)
    (next : ρ = .idle ∨ ∃ t rid view live, ρ = .told t rid view live ∧ (∀ a, (live a).isSome → Uses ((h.state i).run run) rid a) ∧
      ∃ (W : Content E) (msg : Bytes) (o : Seeds), W.toFixed ∈ h.notes.fixed i rid ∧ (m'.bound i W.toFixed).isSome ∧ rid = W.rid G.P ∧
      t = W.t ∧ view = W.told G.P o ∧ .openers (W.view G.P) o ∈ hashed' s i run x₀ x z ∧ G.Began h.log i run W msg ∧
      x₀ = .inr (.openers o) ∧ (∃ u, out = .valueShares u) ∧ ∀ a, ∀ k ∈ live a, ∃ y ∈ m'.live i W.toFixed a,
        y.W = W ∧ y.o = o ∧ k = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧ (m'.tries i W.toFixed a).asked = some (W, msg) ∧
        (m'.tries i W.toFixed a).told ∧ (m'.tries i W.toFixed a).closed = none)
    (closed : ∀ B a, ∀ v ∈ (m'.tries i B a).closed, v ∈ (m.tries i B a).closed ∨ ∀ y ∈ m'.live i B a, ∃ msg,
      (m'.tries i B a).asked = some (y.W, msg) ∧ G.Began h.log i run y.W msg ∧
      (∃ u, .step i run (.inr (.openers y.o)) (.valueShares u) [] ∈ h.log.events) ∧ x₀ = .inr (.values v.1) ∧ (∃ u, out = .responseShares u) ∧
      (Wide.frees G.P G.κ y v.2 → (i, run, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈
        Adaptive.entries G.F G.T G.N s.g (.step i run x₀) (some (out, notes out)))) : G.Ends s h m γ i run x₀ x z := by
  have other {d a} (u : Uses ((h.state i).run run) d a) (r) (n : r ≠ run) (v : Uses ((h.state i).run r) d a) : False :=
    n (S.link.uses _ _ _ _ v u)
  refine S.ends runs real same low (S.rel.tidy.keep S.rel.low.good g.only.grows g.only.marked g.settled g.took) g.only rfl (fun _ _ => rfl)
    ⟨List.Subset.refl _, fun B a u => S.rel.tries i B a (g.fixed .. ▸ u)⟩ ⟨List.Subset.refl _, fun B a W u => S.rel.views i B a W (g.took .. ▸ u)⟩
    (.inl g.next) (fun _ u => .inl (g.slot ▸ u)) (fun d u v e => (quiet d u v e).elim)
    (S.link.signing (List.subset_cons_self ..) hashed_sub g.toWithin new (fun a k => other (own a k)) (fun d a u => ?_) ?_
      (fun rid => (batch rid).imp_right fun e => .inl ⟨e, fun _ _ => g.asked ..⟩) (fun t rid view μ y kept e => ?_) fun t rid view live e => ?_)
    (fun B a y u => .inl (g.asked .. ▸ u)) closed
  · rcases next with rfl | ⟨t, rid, view, live, rfl, a1, -⟩
    · exact u.elim
    · obtain ⟨rfl, u⟩ := u; exact other (a1 a u)
  · rcases next with rfl | ⟨t, rid, view, live, rfl, -⟩ <;> rfl
  · rcases next with rfl | ⟨t, rid, view, live, rfl, -⟩ <;> cases e
  · rcases next with rfl | ⟨t, rid, view, live, rfl, -, W, msg, o, a1, a2, a3, a4, a5, a6, a7, rfl, ⟨u, rfl⟩, a8⟩ <;> cases e
    exact ⟨W, msg, o, a1, a2, a3, a4, a5, a6, a7.mono (List.subset_cons_self ..), ⟨u, List.mem_cons_self⟩, a8⟩
end World
end Graupel.Falls.Mirror
