import ExactSeeds.SlotBatch.Proof.Joined.BesideDefs
import ExactSeeds.SlotBatch.Proof.Joined.RunMessage
import SeedEngine.Proof.SharingTools
/-! # A message reads the wires that its view names, on any path -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)

section Paths
open SlotRuns.Engine SlotRuns.Proof.Sched SlotRuns.Proof.Setup.Congr
open ExactSeeds.Proof (chalOf step_band step_second step_third)
variable {X : SlotRuns.Proof.Setup} {u₀ u : X.G.Sight} {a : ℕ}
/-- The view comes from `u₀` by any replies. It keeps its names and slots, and it notes each gate at Low. -/
structure Keeping (u₀ u : X.G.Sight) : Prop where
  req : u₀.req = u.req
  plan : u₀.plan = u.plan
  names : ∀ a, (u₀.seen a).name = (u.seen a).name ∧ (u₀.seen a).kept = (u.seen a).kept ∧ (u₀.seen a).fresh = (u.seen a).fresh ∧
    (u₀.seen a).lay = (u.seen a).lay ∧ (u₀.seen a).tag = (u.seen a).tag
  chal : ∀ a, ((u.seen a).ct, (u.seen a).c) = chalOf X.Γ X.H X.pk u.req u.view.head? a
  skip : skipOf X.Γ (u.step X.t) = []
  noted : ∀ w a g, w <+: u.view → stepOn u w = .low a g → Noted u a
theorem keeping_first {ρ : Rule} (d : X.G.Mem ρ) (r l z) : Keeping (d.first r l z) (d.first r l z) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl, fun w a g q p => by
    obtain rfl : w = [] := List.prefix_nil.1 q
    cases p⟩
theorem Keeping.next (k : Keeping u₀ u) (e y) : Keeping u₀ (X.next u e y) := by
  have chal (a) : (((X.next u e y).seen a).ct, ((X.next u e y).seen a).c) =
      chalOf X.Γ X.H X.pk (X.next u e y).req (X.next u e y).view.head? a := by
    change chalOf X.Γ X.H X.pk u.req (u.view ++ [u.said X.t e]).head? a = chalOf X.Γ X.H X.pk u.req _ a
    congr 1
    by_cases n : u.view = []
    · rw [moves (ends_nil n), n]; rfl
    · rw [next_view, List.head?_append_of_ne_nil _ n, List.head?_append_of_ne_nil _ n]
  have same {w} (q : w <+: u.view) : stepOn (X.next u e y) w = stepOn u w := by
    by_cases n : u.view = []
    · obtain rfl : w = [] := by simpa [n] using q
      rfl
    · have c (a) : ((X.next u e y).seen a).c = (u.seen a).c := congrArg Prod.snd ((chal a).trans (by
        rw [next_view, List.head?_append_of_ne_nil _ n, k.chal a]; rfl : _ = ((u.seen a).ct, (u.seen a).c)))
      simp only [stepOn, next_req, c]
  refine ⟨k.req, k.plan, k.names, chal, ?_, fun w a g q p => ?_⟩
  · rw [← stepOn_self]
    by_cases n : u.Ends X.t
    · rw [moves n]; exact skip_skip
    · rw [moves_not n]; exact skip_skip
  have old (n : (X.next u e y).step X.t ≠ .low a g) : Noted u a := by
    by_cases c : w.length ≤ u.view.length
    · have q' := List.prefix_of_prefix_length_le q (next_view ▸ List.prefix_append _ _) c
      exact k.noted w a g q' (same q' ▸ p)
    by_cases c' : w.length = (X.next u e y).view.length
    · obtain rfl := q.eq_of_length c'
      exact (n p).elim
    have l := q.length_le
    by_cases m : u.Ends X.t
    · have m := moves (e := e) (y := y) m
      have : w.length = (u.view ++ [u.said X.t e]).length := by
        rw [m] at c' l
        rcases skip_cases (Γ := X.Γ) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨-, j, -⟩ | ⟨j, -⟩ <;>
          rw [j] at c' l <;> simp at c' l ⊢ <;> omega
      obtain rfl := List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le q (m ▸ List.prefix_append _ _) this.le) this
      rw [m, p] at c'
      exact (c' (by simp [skipOf])).elim
    · rw [moves_not m, same List.prefix_rfl, stepOn_self, k.skip, List.append_nil] at l
      exact (c l).elim
  unfold Noted
  rw [next_gate, next_gateAt]
  generalize m : (X.next u e y).step X.t = s at old
  cases s with
  | low a' g' =>
    dsimp only
    split_ifs with i
    · obtain ⟨_, _, _, _, _, _, -, -, l, -⟩ := spot_shape (u := X.next u e y) (a := a') (g := g') (by rw [m]; rfl)
      exact ⟨g', l, rfl, rfl⟩
    · exact old fun n => i (Step.low.inj n).1.symm
  | _ => exact old nofun
variable (k : Keeping u₀ u)
include k
theorem Keeping.holds : ∀ {c : Rg} {x : SlotRuns.Place X.Γ.σ c}, u.Holds X.t a (.plain c x) → Gated c x → Noted u a
  | .two, _, _, g => g.elim
  | .short, _, _, g => g.elim
  | .long, .release _, _, g => g.elim
  | .long, .low _, ⟨_, q⟩, _ => k.noted _ _ _ List.prefix_rfl q
  | .long, .band _, ⟨_, D, q, _⟩, _ => let ⟨_, _, _, e, l, _⟩ := step_band q; k.noted _ _ _ (by simp [e]) l
theorem Keeping.check {c} (q : u.check X.t = some (c, a)) (w : c = .second ∨ c = .third) : Noted u a := by
  rcases check_iff.1 q with ⟨g, s⟩ | ⟨-, -, rfl, -⟩
  · rcases w with rfl | rfl
    · obtain ⟨_, _, -, e, l, -⟩ := step_second s
      exact k.noted _ _ _ (by simp [e]) l
    · obtain ⟨_, _, _, -, e, l, -⟩ := step_third s
      exact k.noted _ _ _ (by simp [e]) l
  · rcases w with w | w <;> cases w
/-- A message reads the sharings that the first view needs, and the streams under the labels of its attempts. -/
theorem Keeping.message {w w' : X.G.Wires} {t t' : X.G.Streams} (gates : u.req.gates ≠ [])
    (wires : ∀ c y n, u₀.Needs c y n → w c y n = w' c y n)
    (labels : ∀ a < u.req.attempts.length, t.mask (u.seen a).tag = t'.mask (u.seen a).tag ∧ t.blind (u.seen a).tag = t'.blind (u.seen a).tag)
    (pad : t.pad = t'.pad) (verdict : t.verdict = t'.verdict) (cover : t.cover = t'.cover) (j) :
    message X.A X.t w t u j = message X.A X.t w' t' u j := by
  have s (a) (l : a < u.req.attempts.length) : Same u a (hand w t (u.seen a).tag (some j)) (hand w' t' (u.seen a).tag (some j)) :=
    ⟨fun s => funext fun y => by simp only [hand, (labels a l).1], fun c x y g r => wires c y _
      (needs_at k.req k.plan gates l (k.names a).1 (k.names a).2.1 (k.names a).2.2.1 (k.names a).2.2.2.1 c x y g r)⟩
  have ver (v) : toward X.A X.t w t u v j = toward X.A X.t w' t' u v j := by
    funext c
    simp only [toward, sealing, verdict]
    rcases q : u.check X.t with _ | ⟨κ, a⟩
    · simp only [Option.map_none]
    · have b := (check_lt q).1.1
      have e (z i) : (u.seen a).tested X.A (hand w t (u.seen a).tag (some j)) u.one κ z c i =
          (u.seen a).tested X.A (hand w' t' (u.seen a).tag (some j)) u.one κ z c i :=
        tested_congr (s a b).mask (fun x o => o.elim ((s a b).ring · x) fun o => (s a b).place fun g => k.check q (gated_check o g)) z i
      simp only [Option.map_some, blinded, (labels a b).2, e]
  refine Prod.ext ?_ (Prod.ext (funext fun v => if_congr Iff.rfl (ver v) rfl) (funext₂ fun c n => if_congr Iff.rfl ?_ rfl))
  · funext a x
    simp only [Engine.message]
    split_ifs with o
    · have q : u.Holds X.t a x := by
        by_contra q
        have o := o.1
        unfold Sight.senders at o
        rw [if_neg q] at o
        exact notMem_empty _ o
      have b := s a (SlotRuns.Proof.Sched.holds_lt q).1
      have : (u.seen a).term X.A (hand w t (u.seen a).tag (some j)) u.one x =
          (u.seen a).term X.A (hand w' t' (u.seen a).tag (some j)) u.one x := by
        rcases x with ⟨c, x⟩ | _ | _
        exacts [funext (b.place (k.holds q)).part, term_level b.mask (b.ring (level_iff.1 q.1).1) .., term_opened b.mask (b.ring q.1) _]
      simp only [weighted, padding, pad, this]
    · rfl
  · simp only [packet, cover, Sight.joined]
    refine congrArg (· + _) (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun x hx => congrArg _ ?_))
    have q := (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2.1
    exact ((s x.1 (SlotRuns.Proof.Sched.holds_lt q).1).place (k.holds q)).part i
end Paths

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
theorem onWire_same {φ : ℕ → ℕ} : ∀ (c : Rg) (w : Wire c), (∀ b ∈ Wire.batch c w, φ b = b) → onWire φ c w = w
  | .two, w, h | .short, w, h | .long, w, h => by
    cases w <;> first | rfl | (have := h _ rfl; simp only [onWire, onName, this])
/-- Two fills on one set that agree at more holders than this set has agree everywhere. -/
theorem fill_agree {H R : Type} [CommRing R] {π : SeedEngine.Points H R} {a : R} (z : π.Slot a) {B P : Finset H} (more : #B < #P) {v v' : R}
    {y y' : H → R} (same : ∀ j ∈ P, π.fill a B v y j = π.fill a B v' y' j) (l : H) : π.fill a B v y l = π.fill a B v' y' l := by
  obtain ⟨g, d, -, e⟩ := SeedEngine.Points.shares_fill z Set.univ B v y
  obtain ⟨g', d', -, e'⟩ := SeedEngine.Points.shares_fill z Set.univ B v' y'
  rw [← e l trivial, ← e' l trivial, SeedEngine.Interp.ext π.x P (fun i _ j _ => π.apart i j) g g' (d.trans_lt more) (d'.trans_lt more)
    fun j hj => by rw [e j trivial, e' j trivial, same j hj]]
end ExactSeeds.SlotBatch.Joined.Proof.Aside
