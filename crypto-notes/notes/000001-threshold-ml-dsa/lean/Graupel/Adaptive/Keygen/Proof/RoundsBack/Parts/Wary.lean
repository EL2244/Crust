import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
import Graupel.Adaptive.Keygen.Proof.Rounds.Hides
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
/-! # Part (b) on real messages: the split, where the adversary gives up at a fall of the party of its term -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part
open Classical Finset Function Common Common.Threshold
open Common.Channels (Cp win)
open Graupel.Keygen.Whole (lead)
open Graupel.Keygen.Whole.Mirror (with_left)
open Graupel.Keygen.Whole.Start (merge)
open Moulin.Engine (Crs distM)
open Moulin.Engine.End (stringP lawM_string)
open Net (Seat Base)
open Rounds (Joint Move Top truly close bottom tracked fell tracked_eq winning cells)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first fallen_corrupt)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} (s : Crs (Base N))

theorem watching_law {σ : Type} (H : (x : Move T J F) → σ → PMF (x.Ans T J F × σ)) (x u b) : under H (watching T J F h) x (u, b) =
    (H x b).map fun r => (r.1, (u.1 ∨ x = .late (.fall h.party) ∧ #u.2 + 1 < T, fell x r.1 u.2), r.2) := by
  simp only [under, watching, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem tracked_fell {Q σ : Type} {R : Q → Type} (H : (x : Q) → σ → PMF (R x × σ)) (P : Rounds.Parts T J F R) (x u) :
    ∀ r ∈ (under H (tracked 1 P) x u).support, r.2.1.2 = fell x r.1 u.1.2 := fun r m => by
  obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rw [tracked_eq] at q
  obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 q
  rfl
theorem wary_calls {A : Rounds.Adversary T J F} {o : Move T J F → Bool} {k : ℕ} (u : Law.Calls o (A s) k) : Law.Calls o (wary T J F h A s) k :=
  Law.calls_map.2 (Keygen.Whole.Counting.serve_one (h := watching T J F h) (fun _ _ => Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩) u _)
theorem wary_counted {A : Rounds.Adversary T J F} {qH q M m : ℕ} (u : Rounds.Counted T J F A qH q M m) : Rounds.Counted T J F (wary T J F h A) qH q M m :=
  ⟨fun s => wary_calls s (u.oracles s), fun s => wary_calls s (u.hashes s), fun s => wary_calls s (u.later s), fun s => wary_calls s (u.early s)⟩
namespace Split
/-- A fall of h that sets the flag is served in the game. -/
theorem served (hN : N ≤ 128) (a b : Top T J F) (e : Rounds.Joined h a b) (few : #a.1.2 + 1 < T) :
    ∀ r ∈ (under (truly loads) (tracked 1 (Rounds.own T J F s)) (.late (.fall h.party)) a).support, h.party ∈ fallen T N F r.2.2.1.2.2.2.1 := by
  obtain ⟨⟨u, C⟩, ⟨m, v, w, g, l⟩, y⟩ := a
  obtain ⟨-, safe, -, -, a₃, -⟩ := e
  dsimp only at safe a₃ few
  subst C
  intro r hr
  obtain ⟨y₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨y₂, h₂, rfl⟩ := mem_lawWith_map.1 h₁
  obtain ⟨y₃, h₃, rfl⟩ := mem_lawWith_map.1 h₂
  have h₃ : y₃ ∈ (truly loads (.inl (.fall h.party)) ((m, v, w, g, l), y)).support :=
    (congrArg (y₃ ∈ ·.support) (lawWith_call (truly loads) (.inl (.fall h.party)) _)).mp h₃
  obtain ⟨y₄, h₄, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₃
  have ans := (congrArg (cells J) (Rounds.answer_fall (loads := loads) h.party m v w g l)).trans
    (congrArg (cells J <| pure ·) (if_pos ⟨(Net.party_val hN h).trans_lt h.2, few, safe⟩))
  have h₄ : y₄ ∈ (lawWith (bottom J) (cells J (Wire.answer J.late T N loads F (.inl (.fall h.party)) (m, v, w, g, l))) y).support := h₄
  rw [ans] at h₄
  obtain rfl := mem_lawWith_pure.1 h₄
  exact (fallen_corrupt g h.party).symm ▸ mem_insert_self ..
variable (h) in
def Clean (a : Top T J F) (b : (Prop × Finset Party) × Top T J F) : Prop := Rounds.Joined h a b.2 ∧ ¬ b.1.1 ∧ b.1.2 = a.1.2
theorem clean_step (hN : N ≤ 128) (x : Move T J F) (a b) (e : Clean h a b) :
    Coupled (fun r r' => h.party ∈ fallen T N F r.2.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Clean h r.2 r'.2) 1 0
      (under (truly loads) (tracked 1 (Rounds.own T J F s)) x a)
      (under (under (close loads c h) (tracked 1 (Rounds.own T J F s))) (watching T J F h) x b) := by
  obtain ⟨⟨f, C⟩, b⟩ := b
  obtain ⟨join, no, rfl⟩ := e
  intro G G' one le
  rw [watching_law, mean_map]
  refine with_left (Rounds.move_step (loads := loads) (c := c) (n := 1) s hN x a b join) (I := fun r =>
    (x = .late (.fall h.party) ∧ #a.1.2 + 1 < T → h.party ∈ fallen T N F r.2.2.1.2.2.2.1) ∧ r.2.1.2 = fell x r.1 a.1.2)
    (fun r m => ⟨?_, tracked_fell _ _ x a r m⟩) G _ one fun r r' m => le _ _ ?_
  · rintro ⟨rfl, few⟩; exact served s hN a b join few r m
  by_cases p : x = .late (.fall h.party) ∧ #a.1.2 + 1 < T
  · exact .inl (m.1.1 p)
  · rcases m.2 with q | q
    exacts [.inl q, .inr ⟨q.1, q.2, fun z => z.elim no p, (congrArg (fell x · a.1.2) q.1).symm.trans m.1.2.symm⟩]
theorem share_le (A : Rounds.Adversary T J F) (room : T ≤ N) (most : N ≤ 128) :
    (mean (lawWith (under (truly loads) (tracked 1 (Rounds.own T J F s))) (A s) (Rounds.outset T J F)) fun r =>
      ind (#(fallen T N F r.2.2.1.2.2.2.1) < T ∧ lead N (fallen T N F r.2.2.1.2.2.2.1) = h.party) * winning c r.1 r.2.2) ≤
    mean (lawWith (under (close loads c h) (tracked 1 (Rounds.own T J F s))) (wary T J F h A s) (Rounds.outset T J F)) fun r =>
      win (bottom J) (cells J ((Rounds.host T J loads F c h).last r.1 r.2.2.1)) r.2.2.2 := by
  have run := Keygen.Whole.Mirror.run (Lost := fun u : Top T J F => h.party ∈ fallen T N F u.2.1.2.2.2.1) (Rel := Clean h)
    (fun x u lost r m => by
      obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact lawWith_inv (Inv := fun a : Rounds.Low T J F => h.party ∈ fallen T N F a.1.2.2.2.1)
        (fun x a i r m => (Rounds.truly_moves x a r m).1 i) _ lost y q)
    (clean_step (loads := loads) (c := c) s most) (A s) (s := Rounds.outset T J F) (t := ((False, ∅), Rounds.outset T J F))
    ⟨⟨rfl, notMem_empty _, rfl, rfl, fallen_first, fun _ _ => rfl⟩, id, rfl⟩
  rw [wary, mean_lawWith_map, mean_lawWith_serve]
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (Channels.win_le_one ..)) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨f, u, ⟨m, v⟩, y⟩ ⟨f', ⟨flag, C⟩, u', ⟨m', v'⟩, y'⟩ e
  by_cases q : #(fallen T N F v.2.2.1) < T ∧ lead N (fallen T N F v.2.2.1) = h.party
  swap
  · exact (mul_eq_zero_of_left (ind_neg q) _).le.trans zero_le
  obtain ⟨a₀, ⟨-, -, a₁, a₂, -⟩, no, -⟩ := e.resolve_left (Plays.mem_honest.1 (q.2 ▸ (Plays.lead_mem room most q.1).1)).2
  dsimp only at a₀ a₁ a₂ no ⊢
  subst f' v' y'
  refine ((congrArg (· * _) (ind_pos q)).trans (one_mul _)).trans_le ?_
  rw [if_neg no]
  simp only [win, Rounds.host, Wire.cellHost, Wire.verdict, Wire.onAsk, cells, via_map, mean_lawWith_map]
  exact mean_mono _ fun r _ => ind_mono fun won => ⟨q.2, won⟩
omit s in
attribute [local irreducible] Moulin.Engine.crs Rounds.near winning Rounds.outset wary in
theorem lays (A : Rounds.Adversary T J F) (pos : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) : .ofReal (Rounds.forge T J loads F c 1 A) ≤
    ∑ h : Seat N with h.val < T, win (bottom J) (Rounds.near T J loads F c 1 h (wary T J F h A)) (fun _ => none, .init _) := by
  rw [Rounds.forge_eq]
  refine le_trans (mean_mono _ fun s _ => ?_) ((mean_sum ..).trans (sum_congr rfl fun h _ => (Rounds.near_eq (wary T J F h A)).symm)).le
  refine le_trans (mean_mono _ fun r m => ?_) ((mean_sum ..).le.trans (sum_le_sum fun h _ => share_le (h := h) s A room most))
  have few : #(fallen T N F r.2.2.1.2.2.2.1) < T := lawWith_inv (Inv := fun u : Top T J F => #(fallen T N F u.2.1.2.2.2.1) < T)
    (fun x u few r m => by
      obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact lawWith_inv (Inv := fun a : Rounds.Low T J F => #(fallen T N F a.1.2.2.2.1) < T)
        (fun x a i r m => (Rounds.truly_moves x a r m).2 i) _ few y q)
    _ (by unfold Rounds.outset; exact (congrArg card fallen_first).trans_lt pos) r m
  have lt := (Plays.lead_mem room most few).2
  let k : Seat N := ⟨_, lt.trans_le room⟩
  refine le_trans ?_ (single_le_sum (f := fun h : Seat N => ind (#(fallen T N F r.2.2.1.2.2.2.1) < T ∧
    lead N (fallen T N F r.2.2.1.2.2.2.1) = h.party) * winning c r.1 r.2.2) (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ k, lt⟩))
  rw [ind_pos ⟨few, Fin.ext (Net.party_val most k).symm⟩, one_mul]
omit s in
theorem merged (t : Tab (Two (Wire.Cell.Ans J.late) fun _ : Rounds.Tag J => Key)) : t = merge (fun z => t (.inl z)) fun z => t (.inr z) :=
  funext fun z => by cases z <;> rfl
end Split
attribute [local irreducible] Rounds.near wary in
theorem wary_le : Wary := fun T N J loads E F c A qH q M m h1 h2 h3 u => by
  refine (Split.lays A (one_le_two.trans h1) h2 h3).trans (sum_le_sum fun h _ => ?_)
  refine (Rounds.hides T N J loads E F c 1 _ qH q M m h1 h2 h3 (wary_counted u) h).trans (add_le_add_left (le_of_eq ?_) _)
  rw [Rounds.near_mean]
  refine congrArg _ (funext fun s => congrArg _ (funext fun r => ?_))
  obtain ⟨f, u, v, t, z⟩ := r
  refine (congrArg (fun t => win _ _ (t, z)) (Split.merged t)).trans ?_
  exact (congrArg (mean · _) (Rounds.law_cells ..)).trans (mean_map ..)
end Graupel.Adaptive.Keygen.RoundsBack.Part
