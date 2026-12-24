import MoulinHelped.Adaptive.Proof.LiesVerdictBase
/-! # The box that refuses each verdict on a false w, and what holds of its states -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar.Veil
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Call Trail Hosts honest back stage ideal Flat Good Sent Whole Marked Ok Fits sent_cons sent_open)
open scoped ENNReal
variable {G : Setup} {c x : Call G} {l : Trail G} {τ : ℕ}

/-- A box with no noise, the true sums, the moves that the noise gives, the noise under which no verdict has passed, and the verdicts that
were refused. -/
structure St (G : Setup) where
  (b : Brief.Box G) (t : Truth G) (sh : Noise G → Transcript G → Party G → Vals) (ns : Noise G → Transcript G → Vals) (ok : Noise G → Prop)
  (T : Finset (ℕ × ℕ × ℕ))
variable (z : St G) (δ : Noise G)
def St.lift : Brief.Box G := shift (z.sh δ) (z.ns δ) z.b
def St.K : PMF (Seen G) := (unif (Noise G)).map fun δ => (z.lift δ, z.t, decide (¬ z.ok δ))
def St.refused (c : Call G) : St G := { z with
  t := learn z.t (.inr c), ok := fun δ => z.ok δ ∧ ¬ c.holds ((z.lift δ).last c), T := insert (c.no, place c, c.ts.headD 0) z.T }
def St.sent (c : Call G) (u : Vals) : St G := { z with
  b := (z.b.sends c u (ideal c z.b u)).2, t := learn z.t (.inr c)
  sh := fun δ => update (z.sh δ) c.dg (update (z.sh δ c.dg) c.seat (hide c z.t δ))
  ns := fun δ => if z.b.Last c then update (z.ns δ) c.dg (spread (z.sh δ) c (hide c z.t δ)) else z.ns δ }
def strict : Hosts G (St G)
  | .inl no, z => (Brief.boxI (.inl no) z.b).map fun r => (r.1, { z with b := r.2 })
  | .inr c, z => if Tried z.t c then pure (none, z.refused c) else if c.holds (z.b.last c) then
      (unif Flat).map fun u => ((z.b.sends c (nth u) (ideal c z.b (nth u))).1, z.sent c (nth u))
    else pure (none, { z with t := learn z.t (.inr c) })
structure Inv (l : Trail G) (z : St G) : Prop where
  good : Good l
  marked : Marked l z.b
  kept : ∀ x y, (.inr x, y) ∈ l → z.t x.dg = x.true'
  noted : ∀ x : Call G, (.inr x, true) ∈ l → Whole l x.dg → stage x.step = 0 → z.b.notes x.dg = x.true'
  sh : ∀ x : Call G, (.inr x, true) ∈ l → ∀ δ, z.sh δ x.dg x.seat = hide x z.t δ
  free : ∀ d j, ¬ Sent l j d → ∀ δ, z.sh δ d j = 0
  pads : ∀ d j, Sent l j d → (z.b.pads d).isSome
  ns : ∀ d δ, (∀ k, (z.ns δ d k).1 = 0) ∧ ((∀ x : Call G, (.inr x, true) ∈ l → x.dg = d → stage x.step ≠ 2) → z.ns δ d = 0)
  rare : avg (unif (Noise G)) (fun δ => if z.ok δ then 0 else 1) ≤ #z.T * rateQ
  paid : ∀ p ∈ z.T, p.1 < G.maxRuns ∧ p.2.1 < 128 ∧ p.2.2 < 32 ∧
    ∃ x : Call G, ∃ r, (.inr x, r) ∈ l ∧ stage x.step = 3 ∧ x.no = p.1 ∧ place x = p.2.1 ∧ p.2.2 ∈ x.ts
variable {z δ}

theorem Inv.learn (I : Inv l z) (S : Same l (.inr c)) {r} (h : (.inr x, r) ∈ l) : learn z.t (.inr c) x.dg = z.t x.dg := by
  show update z.t c.dg c.true' x.dg = _
  by_cases e : x.dg = c.dg
  · rw [I.kept x r h, S x r h e, e, update_self]
  · rw [update_of_ne e]
theorem Inv.kept' (I : Inv l z) (S : Same l (.inr c)) {r} : ∀ x y, (.inr x, y) ∈ (.inr c, r) :: l → Liar.learn z.t (.inr c) x.dg = x.true' := by
  intro x y h
  rcases List.mem_cons.1 h with e | h
  · cases e; exact update_self c.dg c.true' z.t
  · rw [I.learn S h, I.kept x y h]
/-- The noise on a message stays as the table of true sums grows. -/
theorem Inv.hide (I : Inv l z) (o : Ok l (.inr c)) (S : Same l (.inr c)) {r} (h : (.inr x, r) ∈ (.inr c, r) :: l) :
    hide x (Liar.learn z.t (.inr c)) δ = hide x z.t δ := by
  unfold Veil.hide
  refine if_ctx_congr Iff.rfl (fun k => ?_) fun _ => rfl
  have g : Good ((.inr c, r) :: l) := ⟨o, I.good⟩
  obtain ⟨y, r', hy, e, st⟩ := Brief.Hid.chain g h _ le_rfl
  rw [false_congr (t := z.t)]
  rcases List.mem_cons.1 hy with q | hy
  · cases q
    rcases List.mem_cons.1 h with q | h
    · cases q; omega
    · obtain ⟨y', r', hy', e', -⟩ := Brief.Hid.chain I.good h _ le_rfl
      exact (show y'.dg = x.first from e') ▸ I.learn S hy'
  · exact (show y.dg = x.first from e) ▸ I.learn S hy
theorem Inv.none (I : Inv l z) (o : Ok l (.inr c)) {k} (hk : k ≤ stage c.step) (h2 : stage c.step ≠ k + 2) : z.ns δ (back c.dg k) = 0 := by
  have g : Good ((.inr c, true) :: l) := ⟨o, I.good⟩
  obtain ⟨y, r, hy, e, st⟩ := Brief.Hid.chain g List.mem_cons_self k hk
  refine (I.ns _ δ).2 fun x hx ex k2 => ?_
  have := (g.same hy (List.mem_cons_of_mem _ hx) (e.trans ex.symm)).2
  rw [this] at st; omega
theorem Inv.err (I : Inv l z) (o : Ok l (.inr c)) {k} (hk : k + 1 ≤ stage c.step) (h2 : stage c.step ≠ k + 3) :
    (z.lift δ).err c k = z.b.err c k := by rw [St.lift, shift_err, I.none o hk h2, sub_zero]
theorem Inv.ideal (I : Inv l z) (o : Ok l (.inr c)) (u : Vals) : ideal c (z.lift δ) u = ideal c z.b u := by
  have e {k} := I.err (δ := δ) (k := k) o
  have tr {τ} (k : 1 ≤ stage c.step) : (z.lift δ).True c τ ↔ z.b.True c τ := by
    unfold Brief.Box.True; rw [I.err o (by omega) (by omega)]
  unfold Brief.ideal
  rcases hs : c.step with _ | _ | _ | _ | gv | gv | _ <;> rw [hs] at e tr <;> try rfl
  · refine congrArg (cut _) (funext fun k => Prod.ext rfl (Brief.Hid.ite_iff ?_))
    rw [tr (show 1 ≤ 2 by decide), e (k := 0) (show 1 ≤ 2 by decide) (show 2 ≠ 3 by decide)]
  · have p (g) : ((z.lift δ).err c 0 g).1 = (z.b.err c 0 g).1 := by
      rw [St.lift, shift_err, Pi.sub_apply, Prod.fst_sub, (I.ns _ δ).1, sub_zero]
    refine congrArg (cut _) (funext fun k => Brief.Hid.ite_iff ?_)
    simp only [tr (show 1 ≤ 3 by decide), e (k := 1) (show 2 ≤ 3 by decide) (show 3 ≠ 4 by decide), p]
/-- When round 3 closes, the noted sum of round 1 is true, so a false w does not pass as true. -/
theorem Inv.untrue (I : Inv l z) (o : Ok l (.inr c)) (k : stage c.step = 2) (la : z.b.Last c) (τ) (lie : FalseW z.t c τ) : ¬ z.b.True c τ := by
  obtain ⟨x, hx, F⟩ := o.2.2.2 (by omega)
  have kx : stage x.step = 1 := by have := F.2.2.2.1; omega
  have w := I.good.whole_back hx (by omega) (F.2.2.1 ▸ Brief.whole_prev I.good o I.marked la (by omega))
  obtain ⟨y, hy, F'⟩ := I.good.follows hx (by omega)
  have e : y.dg = c.first := by rw [F'.2.2.1, F.2.2.1, Brief.back_back, Call.first, k]
  have nt := I.noted y hy (F'.2.2.1 ▸ w) (by have := F'.2.2.2.1; omega)
  obtain ⟨n, hn, ne⟩ := lie
  intro tr
  have := tr n hn
  rw [Brief.Box.err, show stage c.step - 1 + 1 = stage c.step by omega, show back c.dg (stage c.step) = c.first from rfl, ← e, nt, ← I.kept y _ hy, e,
    Pi.sub_apply, Prod.snd_sub] at this
  exact ne (sub_eq_zero.1 this)
theorem Inv.absorbs (I : Inv l z) (o : Ok l (.inr c)) : Absorbs c z.b (Veil.hide c z.t δ) ∧ Absorbs c z.b (spread (z.sh δ) c (Veil.hide c z.t δ)) := by
  have own := absorbs_hide o.1 rfl rfl (I.untrue o) δ
  refine ⟨own, own.add (sum_induction _ _ (fun _ _ => Absorbs.add) absorbs_zero fun j _ => ?_)⟩
  by_cases s : Sent l j c.dg
  · obtain ⟨x, hx, rfl, e⟩ := s
    rw [← e, I.sh x hx]
    exact absorbs_hide (I.good.formed hx) e ((o.2.2.1 x _ hx).same e).2 (I.untrue o) δ
  · rw [I.free _ _ s]; exact absorbs_zero
/-- The message that the verdict reads. -/
theorem Inv.last (I : Inv l z) (hx : (.inr x, true) ∈ l) (F : c.Follows x) : (z.lift δ).last c = z.b.last c + Veil.hide x z.t δ := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((I.marked c.seat (back c.dg 1)).2 ⟨x, hx, F.1, F.2.2.1⟩)
  simp only [Brief.Box.last, St.lift, shift, hm, Option.map_some, Option.getD_some]
  rw [← I.sh x hx, F.1, F.2.2.1]
theorem Inv.holds (I : Inv l z) (o : Ok l (.inr c)) (h : ¬ Tried z.t c) : c.holds ((z.lift δ).last c) ↔ c.holds (z.b.last c) := by
  by_cases k : stage c.step < 3
  · exact iff_of_true (Brief.Hid.holds_low o k _) (Brief.Hid.holds_low o k _)
  have k3 : stage c.step = 3 := by have := o.1.stage.1; omega
  obtain ⟨x, hx, F⟩ := o.2.2.2 (by omega)
  have : Veil.hide x z.t δ = 0 := by
    unfold Veil.hide
    split_ifs
    · funext n
      exact Prod.ext rfl (Brief.Hid.vec_off fun q => h ⟨k3, _, F.2.2.2.2.1 (by omega) ▸ Brief.Hid.tryAt_mem q.1, false_follows F (by omega) ▸ q.2⟩)
    · rfl
  rw [I.last hx F, this, add_zero]
theorem Inv.guess (I : Inv l z) (o : Ok l (.inr c)) (h : Tried z.t c) :
    avg (unif (Noise G)) (fun δ => if c.holds ((z.lift δ).last c) then 1 else 0) ≤ rateQ := by
  obtain ⟨k, τ, hτ, lie⟩ := h
  obtain ⟨x, hx, F⟩ := o.2.2.2 (by omega)
  have g : Good ((.inr c, false) :: l) := ⟨o, I.good⟩
  simp only [I.last hx F]
  exact pins o.1 k F (g.lt List.mem_cons_self) hτ lie _
end MoulinHelped.Adaptive.Liar.Veil
