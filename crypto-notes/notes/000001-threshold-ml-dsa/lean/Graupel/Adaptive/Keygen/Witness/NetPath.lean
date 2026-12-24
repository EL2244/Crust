import Graupel.Adaptive.Keygen.Witness.NetSpec
import Graupel.Keygen.Links.Witness.JoinedRows
/-! # One honest run of the engine, round by round -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common
open Moulin.Engine (Setup Crs Got Coins Body Scene Quiet scene liftM_eq)
open Graupel.Keygen.Program (layout rules)
open MoulinUnaided.Engine.Witness (common held)
open MoulinUnaided.Engine.Witness.Enter (Hops Ahead Deaf sentOf echoAt crew obeys_crew together_round quiet_six)
open MoulinUnaided.EngineWire.Played (opens_lift opens_guard next_stops)

section
variable {G : Setup}
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Quiet Scene.middle Moulin.Engine.Front.back in
/-- In a task that deals nothing, the second message deals 0. -/
theorem undealt {D : Scene G} {j} (hj : j ∈ D.t.old) (no : D.t.to = none) :
    MoulinUnaided.EngineWire.Played.Opens (fun _ k => ∀ r, MoulinUnaided.EngineWire.Played.Opens (fun m _ => m.dealing = 0) (k r)) (crew D j) := by
  rw [crew, if_pos hj, liftM_eq]
  refine opens_lift (Quiet.drawn j) fun x => ?_
  unfold Scene.party Scene.front
  simp only [LawfulMonad.bind_assoc]
  rw [MoulinUnaided.Engine.Witness.Calm.run_fly]
  intro m k e
  cases e
  refine fun r => opens_guard ?_
  dsimp only [liftM_eq]
  refine opens_lift (quiet_six (Quiet.draw _)) fun ga => opens_lift (Quiet.unif _) fun c => ?_
  rw [MoulinUnaided.Engine.Witness.Calm.run_fly]
  intro m k e
  cases e
  funext i
  simp only [Scene.dealing, no]
  rfl
/-- The stops of all rounds from round i on. -/
theorem sequence {t : Moulin.Engine.Task G} {L n k h} (ho : h ∈ t.old ∪ t.new) (hk : ∀ j ∈ t.old ∪ t.new, (k j).isSome) :
    ∀ l i (r₀ : Fin G.n → Stop G (Option (Moulin.Engine.Kept G))) (Post : Fin G.n → List (Got G) → Moulin.Engine.Kept G → Prop),
    Ahead t L 0 k r₀ → (∀ j ∈ t.old ∪ t.new, MoulinUnaided.Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r₀ j)
      ((List.range' i l).map (echoAt t n j)) (Post j)) →
    ∃ r : ℕ → Fin G.n → Stop G (Option (Moulin.Engine.Kept G)), r i = r₀ ∧ (∀ j ∈ t.old ∪ t.new, r (i + l) j = .inl (k j)) ∧
      ∀ a, i ≤ a → a < i + l → ∀ j ∈ t.old ∪ t.new, ∃ m q, r a j = .inr (m, q) ∧ m.echo = echoAt t n j a ∧ Deaf (j ∈ t.old) m.echo q ∧
        Hops (q (MoulinUnaided.Engine.Witness.relay t L 0 (fun i => sentOf (r a i)) j)) (r (a + 1) j)
  | 0, i, r₀, _, hA, hO => by
    refine ⟨fun _ => r₀, rfl, hA.resolve_right fun c => ?_, fun a _ _ => by omega⟩
    have h1 := c.1 h ho
    have h2 := hO h ho
    rcases e : r₀ h with o | ⟨m, k⟩ <;> rw [e] at h1 h2
    · cases h1
    · obtain ⟨_, e, -⟩ := h2; cases e
  | l + 1, i, r₀, _, hA, hO => by
    obtain ⟨r', hA', step⟩ := next_stops ho hk hA hO
    obtain ⟨r, e, last, steps⟩ := sequence ho hk l (i + 1) r' _ hA' fun j hj => let ⟨_, _, _, _, _, _, o⟩ := step j hj; o
    refine ⟨update r i r₀, update_self .., fun j hj => ?_, fun a lo hi j hj => ?_⟩
    · rw [update_of_ne (by omega), ← last j hj, show i + (l + 1) = i + 1 + l by omega]
    · rw [update_of_ne (show a + 1 ≠ i by omega)]
      obtain rfl | lt := lo.eq_or_lt
      · obtain ⟨m, q, a1, a2, a3, a4, -⟩ := step j hj
        rw [update_self, e]
        exact ⟨m, q, a1, a2, a3, a4⟩
      · rw [update_of_ne lt.ne']
        exact steps a lt (by omega) j hj
end

variable {N : ℕ}
/-- The messages at the stops r. -/
def bodies (r : Seat N → Stop (Base N) (Option (Ends N))) (j : Seat N) : Body (Base N) := (said N (r j)).getD {}
/-- The reply to the messages m, with the toss x. -/
def reply (m : Seat N → Body (Base N)) (x : Option (Coins (Base N))) (j : Seat N) : Got (Base N) :=
  ⟨(summed N m).body, held (task (Base N)) (layout (task _)) m j, 0, x.getD (0, 0, 1, 0), 0, none⟩
/-- A run of all parties on the string s, with the stops r and the tosses τ, in which party j ends with a j. -/
structure Course (s : Crs (Base N)) (r : ℕ → Seat N → Stop (Base N) (Option (Ends N))) (τ : ℕ → Coins (Base N))
    (a : Seat N → Ends N) : Prop where
  first : ∀ j, Hops (code N s j) (r 0 j)
  next : ∀ i < 21, ∀ j, ∃ m k, r i j = .inr (m, k) ∧ m.echo = opens i ∧
    Hops (k (reply (bodies (r i)) ((opens i).map fun _ => τ i) j)) (r (i + 1) j)
  last : ∀ j, r 21 j = .inl (some (a j))
theorem bodies_eq (r : Seat N → Stop (Base N) (Option (Ends N))) : bodies r = fun j => (sentOf (r j)).body := by
  funext j; unfold bodies; rcases r j with (_ | _) | _ <;> rfl
theorem echo_eq (j : Seat N) (i : ℕ) : echoAt (task (Base N)) 14 j i = opens i := by simp [echoAt, opens, task, Moulin.Engine.Task.to, Moulin.Engine.Task.old]
attribute [local irreducible] layout Keygen.Program.held in
/-- Some run ends in rows that add up to those of a draw with small secrets and true bits. -/
theorem course (two : 2 ≤ N) (most : N ≤ 128) : ∃ s ∈ (Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))).support, ∃ r τ a, Course s r τ a ∧
    ∃ d ∈ Keygen.Whole.Drawn.law.support, d.made.bit = 1 ∧ (∀ p, 2 * |d.made.value p| < Keygen.Checks.P') ∧
      ∑ j, rows N s j (.inl (some (a j))) = d.whole := by
  open MoulinUnaided.Engine.Witness Moulin.Engine in
  obtain ⟨z, out, d, hd, bit, small, all⟩ := Keygen.Links.Control.rows
  let t := task (Base N)
  obtain ⟨yields, sum⟩ := all (Base N) t
  have hG : (Base N).Ok := Keygen.Program.setup_ok ⟨two, le_rfl, most, by simp; omega⟩
  have ht : t.Ok := ⟨nofun, Keygen.Program.Witness.on_zero.ge, by simp, by decide⟩
  have hF := Keygen.Program.fits _ t
  have hP : Plain t (layout t) 14 := Keygen.Program.Witness.plain (empty_subset _)
  obtain ⟨s, hs, τ, c, hD, hτ, hf, hg⟩ := reaches (Base N) t (layout t) 14 0 z hG ht hF hP
  obtain ⟨a, hk, -, exact, -, ha⟩ := calm_holds ownR sums_hold _ _ ⟨τ, c, 0⟩ hD (fun j _ => rangedOf _ j _ (hτ j)) out (yields _ _ _ rfl hf) hg
  let D : Scene (Base N) := scene (rules N N ∅ 0 0) s t
  have mem (j : Seat N) : j ∈ t.old ∪ t.new := mem_union_left _ (mem_univ j)
  let k (j : Seat N) := if j ∈ t.old ∪ t.new then some (a j) else none
  have run : k ∈ (honestRun D 0 fun j => do D.party j (← drawn j)).support := by
    rw [lifts, PMF.mem_support_bind_iff]
    refine ⟨τ, by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
    rw [PMF.mem_support_bind_iff]
    exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
  have some (j) (hj : j ∈ t.old ∪ t.new) : (k j).isSome := by simp only [k, if_pos hj]; rfl
  let h : Seat N := ⟨0, by omega⟩
  have head : (t.old.sort (· ≤ ·)).head? = Option.some h := by
    obtain ⟨b, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem_sort (s := t.old) (· ≤ ·)).2 (mem_univ h)))
    have so : (b :: l).Pairwise (· ≤ ·) := e ▸ pairwise_sort _ _
    have : h ∈ b :: l := e ▸ (mem_sort _).2 (mem_univ h)
    rw [e]
    exact congrArg _ ((List.mem_cons.1 this).elim Eq.symm fun m => le_antisymm (List.rel_of_pairwise_cons so m) (Nat.zero_le _))
  obtain ⟨r₀, h1, h2⟩ := together_round (p := crew D) ⟨h, mem h⟩ run some
  obtain ⟨r, e, last, steps⟩ := sequence (n := 14) (mem h) some 21 0 r₀ _ h2 fun j hj => (obeys_crew (D := D) hF hP hj).hops (h1 j hj)
  have first (j) : Hops (crew D j) (r 0 j) := e ▸ h1 j (mem j)
  refine ⟨s, (congrArg (s ∈ PMF.support ·) (Moulin.Engine.lawM_string (G := Base N) 0)).mpr hs, r,
    fun i => ((sentOf (r i h)).coin).getD (0, 0, 1, 0), a, ⟨fun j => ?_, fun i hi j => ?_, fun j => (last j (mem j)).trans (congrArg _ (if_pos (mem j)))⟩,
    d, hd, bit, small, Eq.trans (sum_congr rfl fun j _ => ?_) (sum D a rfl ⟨h, mem_univ _⟩ (hf ▸ exact))⟩
  · have := first j
    rwa [crew, if_pos (show j ∈ D.t.old from mem_univ j)] at this
  · obtain ⟨m, q, e1, e2, deaf, go⟩ := steps i (Nat.zero_le _) (by omega) j (mem j)
    rw [echo_eq] at e2
    refine ⟨m, q, e1, e2, ?_⟩
    rw [← deaf.apply (x := 0) (c := (((opens i).map fun _ => ((sentOf (r i h)).coin).getD (0, 0, 1, 0))).getD (0, 0, 1, 0)) _ (fun one => ?_)
      fun _ ne _ => ?_] at go
    · refine (congrArg (fun x => Hops (q x) _) ?_).mp go
      rw [reply, bodies_eq, Got.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, if_neg ?_, rfl⟩
      beta_reduce
      rw [e1, show (sentOf (Sum.inr (m, q))).echo = m.echo from rfl, e2, opens]
      split_ifs <;> nofun
    · obtain rfl : i = 1 := by rw [e2, opens] at one; split_ifs at one <;> first | assumption | cases one
      show 0 = ∑ b ∈ t.old, (sentOf (r 1 b)).dealing (Option.some j)
      refine (sum_eq_zero fun b _ => ?_).symm
      obtain ⟨m₀, q₀, a0, -, -, g0⟩ := steps 0 le_rfl (by omega) b (mem b)
      obtain ⟨m₁, q₁, a1, -⟩ := steps 1 (by omega) (by omega) b (mem b)
      rw [show sentOf (r 1 b) = m₁ by rw [a1]; rfl, undealt (D := D) (mem_univ b) rfl m₀ q₀ (a0 ▸ first b) _ m₁ q₁ (a1 ▸ g0)]
      rfl
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ne
      simp only [MoulinUnaided.Engine.Witness.relay, e1, show (sentOf (Sum.inr (m, q))).echo = m.echo from rfl, head, ← e2, hy, Option.bind_some, Option.map_some,
        Option.getD_some]
  · simp only [rows, Sum.getLeft?_inl, Option.join_some, Option.elim_some, (ha j (mem_univ j)).1]
    rfl
end Graupel.Adaptive.Keygen.Net.Control
