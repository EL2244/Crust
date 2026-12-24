import MoulinHelped.Adaptive.Proof.MoreMendBase
import MoulinHelped.Adaptive.Proof.PatchMass
/-! # The right draws for rounds of four -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {k : ℕ} {p : Fin 32 × Fin 4}
open Mend

theorem coinLaw_round (c : Coins G) (r) : coinLaw G { c with round := r } = coinLaw G c := by
  rw [Patch.coinLaw_mass, Patch.coinLaw_mass]
  simp only [PMF.uniformOfFintype_apply]
namespace Mend
theorem table_add_zero (π : Table G) : π + 0 = π := by funext a b x; simp
theorem table_cancel {π a b : Table G} (e : π + a = π + b) : a = b := by
  funext x y u; exact add_left_cancel (congrFun (congrFun (congrFun e x) y) u)
theorem turn_first (h : Lane g Sx Sp ω₁ D zf nf who lf) (a : At zf nf k p d) (e : who d = some i) :
    (turn g P j zf nf who ω k i p.1 p.2).1 = (lot ω k i p).1 + bend P j zf nf ω d := by
  have ex : ∃ d, At zf nf k (p.1, p.2) d ∧ who d = some i := ⟨d, a, e⟩
  have := at_inj h a ex.choose_spec.1 (h.drawn.first _ _ e) (h.drawn.first _ _ ex.choose_spec.2)
  simp only [turn, dif_pos ex, this]
theorem turn_later (e : ¬ ∃ d, At zf nf k p d ∧ who d = some i) : (turn g P j zf nf who ω k i p.1 p.2).1 = (lot ω k i p).1 := by
  simp only [turn, dif_neg (show ¬ ∃ d, At zf nf k (p.1, p.2) d ∧ who d = some i from e), table_add_zero]
theorem turn_msg (h : Lane g Sx Sp ω₁ D zf nf who lf) (a : At zf nf k p d) (hi : i ∈ d.task.signers \ P) (m : zf.s.Marked i d) (c : ¬ Closer P zf.s i d) :
    (turn g P j zf nf who ω k i p.1 p.2).2.1 = toArc (want g P j zf nf d i) := by
  have ex : ∃ d, At zf nf k (p.1, p.2) d ∧ i ∈ d.task.signers \ P ∧ zf.s.Marked i d ∧ ¬ Closer P zf.s i d := ⟨d, a, hi, m, c⟩
  have := at_inj h a ex.choose_spec.1 (h.neat.marks _ _ m) (h.neat.marks _ _ ex.choose_spec.2.2.1)
  simp only [turn, dif_pos ex, this]
theorem turn_mute (e : ¬ ∃ d, At zf nf k p d ∧ i ∈ d.task.signers \ P ∧ zf.s.Marked i d ∧ ¬ Closer P zf.s i d) :
    (turn g P j zf nf who ω k i p.1 p.2).2.1 = (lot ω k i p).2.1 := by
  simp only [turn, dif_neg (show ¬ ∃ d, At zf nf k (p.1, p.2) d ∧ i ∈ d.task.signers \ P ∧ zf.s.Marked i d ∧ ¬ Closer P zf.s i d from e)]
theorem turn_mask : (turn g P j zf nf who ω k i p.1 p.2).2.2 = (lot ω k i p).2.2 := rfl
theorem want_short (fit : G.Fit) (ro : Roster zf.w) (said : Said g D zf nf lf) (hC : C ∈ crowds zf.w) (r : Round C d) :
    cut (2 ^ 21, 2 ^ 21) (want g P j zf nf d i) = want g P j zf nf d i := by
  unfold want
  dsimp only
  split_ifs
  · rw [find_crowd ro hC r.under, ← cutL_apply, map_add, cutL_apply, cutL_apply, pad_short]
    exact congrArg (· + _) (sum_short fit ro hC r _ nf).1
  · rw [← cutL_apply, map_add, cutL_apply, cutL_apply, pad_short, said.short]
  · rw [add_zero, said.short]
end Mend
theorem dealt_turn (fit : G.Fit) (_out : j ∉ P) (_bears : G.Bears (insert j P)) (h : Lane g Sx Sp ω (insert j P) zf nf who lf)
    (said : Said g (insert j P) zf nf lf) (e : ∀ k, (ω' k).round = turn g P j zf nf who ω k) : Dealt' g P j ω ω' (bend P j zf nf ω) zf nf who := by
  let _ := Bad.of P
  refine ⟨fun d k p i a q => ?_, fun k i p => ?_, fun d k p a i hi m c => ?_, fun d a b q => ?_⟩
  · rw [← turn_first h a q, lot, e]
  · rw [lot, e]; rfl
  · rw [lot, e, turn_msg h a hi m c, nth_toArc_fun]
    obtain ⟨C, hC, r, -⟩ := a
    exact want_short fit h.neat.roster said hC r
  · rw [bend_eq]
    split_ifs
    · rcases hh : (d.task.signers \ insert j P).min with _ | x
      · rfl
      · exact tug_away (fun m => (mem_sdiff.1 (mem_of_min hh)).2 (mem_insert_of_mem m)) q
    · rfl
theorem turn_far (h : Lane g Sx Sp ω (insert j P) zf nf who lf) {k : ℕ} (far : nf.coins.length ≤ k) : turn g P j zf nf who ω k = (ω k).round := by
  have no (p d) : ¬ At zf nf k p d := fun ⟨C, _, _, _, y, hy, e⟩ => (h.recs.2 _ y hy).1.not_ge (e ▸ far)
  funext i p q
  exact Prod.ext (turn_later (p := (p, q)) fun ⟨d, a, _⟩ => no _ d a) (Prod.ext (turn_mute (p := (p, q)) fun ⟨d, a, _⟩ => no _ d a) rfl)
namespace Mend
theorem free_eq (ro : Roster zf.w) (a : At zf nf k p d) (e : source P j zf d = some i) : free P j zf nf ω d = nth (lot ω k i p).2.1 := by
  have ex : ∃ x : ℕ × Fin 32 × Fin 4, At zf nf x.1 x.2 d := ⟨(k, p), a⟩
  obtain ⟨e₁, e₂⟩ := at_unique ro a ex.choose_spec
  simp only [free, dif_pos ex, e, e₁, e₂, Option.elim]
/-- A message that the right side reads and the left side does not is the one that goes into the stream. -/
theorem source_eq (h : Neat g zf) (hC : C ∈ crowds zf.w) (r : Round C d) (hi : i ∈ d.task.signers \ P)
    (m : zf.s.Marked i d) (c : ¬ Closer P zf.s i d) (e : i = j ∨ Closer (insert j P) zf.s i d) :
    source P j zf d = some i ∧ j ∈ d.task.signers ∧ (zf.s.Marked j d ∨ Shut (insert j P) zf d) := by
  by_cases ij : i = j
  · subst ij; exact ⟨if_pos ⟨m, c⟩, (mem_sdiff.1 hi).1, .inl m⟩
  have c' := e.resolve_left ij
  have hi' := (mem_split (j := j) hi).resolve_left ij
  obtain ⟨x, -, one⟩ := closer_one h.once ⟨i, hi'⟩ (closer_all c')
  have only (a) (ha : a ∈ d.task.signers \ insert j P) (ca : Closer (insert j P) zf.s a d) : a = i := (one a ⟨ha, ca⟩).trans (one i ⟨hi', c'⟩).symm
  have hj : j ∈ d.task.signers := by
    by_contra out
    exact c ⟨m, sdiff_out out ▸ c'.2⟩
  refine ⟨?_, hj, .inr ⟨⟨C, hC, r⟩, (closer_all c')⟩⟩
  refine (if_neg ?_).trans ((congrArg Finset.min (show (d.task.signers \ insert j P).filter (Closer (insert j P) zf.s · d) = {i} from
    eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hi', c'⟩, fun a ha => only a (mem_filter.1 ha).1 (mem_filter.1 ha).2⟩)).trans rfl)
  rintro ⟨mj, cj⟩
  obtain ⟨a, ⟨ha, ca⟩, -⟩ := closer_one (D := P) h.once ⟨i, hi⟩ fun a ha => (mem_split (j := j) ha).elim (· ▸ mj) (closer_all c' a)
  rcases mem_split (j := j) ha with rfl | ha'
  · exact cj ca
  · exact c (only a ha' (closer_mono ca (subset_insert _ _)) ▸ ca)
section
variable {Sx₁ Sp₁ : ℕ → ℕ → Prop} (h : Lane g Sx Sp ω (insert j P) zf nf who lf) (h₁ : Lane g Sx₁ Sp₁ ω₁ (insert j P) zf nf who l₁)
include h h₁
theorem link_same (a : At zf nf k p d) (q : who d = some i) : (lot ω₁ k i p).1 = (lot ω k i p).1 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Trod.link h.neat (h.drawn.first _ _ q))
  obtain ⟨i₀, q₀, t⟩ := h.drawn.links y hy
  obtain ⟨i₁, q₁, t₁⟩ := h₁.drawn.links y hy
  cases q.symm.trans q₀; cases q.symm.trans q₁
  exact (t₁ k p a).symm.trans (t k p a)
omit h₁ in
theorem free_same (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (hC : C ∈ crowds zf.w) (r : Round C d)
    (swap : j ∈ d.task.signers ∧ (zf.s.Marked j d ∨ Shut (insert j P) zf d)) (b : bend P j zf nf ω₁ d = bend P j zf nf ω d) :
    cut (2 ^ 21, 2 ^ 21) (free P j zf nf ω₁ d) = cut (2 ^ 21, 2 ^ 21) (free P j zf nf ω d) := by
  obtain ⟨x, hx⟩ := min_of_nonempty (round_left r fit bears h.neat.roster hC)
  have nj : j ∉ d.task.signers \ insert j P := fun q => (mem_sdiff.1 q).2 (mem_insert_self _ _)
  have form (ϑ : ℕ → Coins G) : bend P j zf nf ϑ d =
      tug P j x (free P j zf nf ϑ d - padAmong (linkAt zf d) (insert j (d.task.signers \ insert j P)) j) := by
    rw [bend_eq, if_pos swap, hx]; rfl
  rw [form, form] at b
  have b' := (pad_tug out (mem_of_min hx) nj).symm.trans ((congrArg (padAmong · (insert j (d.task.signers \ insert j P)) j) b).trans
    (pad_tug out (mem_of_min hx) nj))
  rwa [← cutL_apply, ← cutL_apply, map_sub, map_sub, sub_left_inj, cutL_apply, cutL_apply] at b'
theorem msg_same (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P))
    (e : ∀ i, (turn g P j zf nf who ω₁ k i p.1 p.2).1 = (turn g P j zf nf who ω k i p.1 p.2).1) (a : At zf nf k p d) (hi : i ∈ d.task.signers \ P)
    (m : zf.s.Marked i d) (c : ¬ Closer P zf.s i d) : (lot ω₁ k i p).2.1 = (lot ω k i p).2.1 := by
  by_cases t : i = j ∨ Closer (insert j P) zf.s i d
  swap
  · have hi' := (mem_split (j := j) hi).resolve_left fun q => t (.inl q)
    exact nth_inj ((h₁.drawn.sent d k _ a i hi' m fun q => t (.inr q)).symm.trans (h.drawn.sent d k _ a i hi' m fun q => t (.inr q)))
  obtain ⟨C, hC, r, -⟩ := id a
  obtain ⟨src, swap⟩ := source_eq h.neat hC r hi m c t
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Trod.link h.neat (h.neat.marks _ _ m))
  obtain ⟨i₀, q₀, -⟩ := h.drawn.links y hy
  have b := e i₀
  rw [turn_first h a q₀, turn_first h a q₀, link_same h h₁ a q₀] at b
  have b' := free_same h fit out bears hC r swap (table_cancel b)
  rw [free_eq h.neat.roster a src, free_eq h.neat.roster a src, cut_nth, cut_nth] at b'
  exact nth_inj b'
end
end Mend
/-- The right draws and the last state give the left draws. -/
theorem turn_inj {Sx₁ Sp₁ : ℕ → ℕ → Prop} (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (h : Lane g Sx Sp ω (insert j P) zf nf who lf)
    (h₁ : Lane g Sx₁ Sp₁ ω₁ (insert j P) zf nf who l₁) (e : ∀ k, turn g P j zf nf who ω₁ k = turn g P j zf nf who ω k) (k : ℕ) : (ω₁ k).round = (ω k).round := by
  have main (i) (p : Fin 32 × Fin 4) : lot ω₁ k i p = lot ω k i p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · by_cases ex : ∃ d, At zf nf k p d ∧ who d = some i
      · obtain ⟨d, a, t⟩ := ex; exact link_same h h₁ a t
      · rw [← turn_later (g := g) (P := P) (j := j) ex, ← turn_later (g := g) (P := P) (j := j) ex, e]
    · by_cases ex : ∃ d, At zf nf k p d ∧ i ∈ d.task.signers \ P ∧ zf.s.Marked i d ∧ ¬ Closer P zf.s i d
      · obtain ⟨d, a, hi, m, c⟩ := ex
        exact msg_same h h₁ fit out bears (fun i => by rw [e]) a hi m c
      · rw [← turn_mute (g := g) (j := j) (who := who) ex, ← turn_mute (g := g) (j := j) (who := who) ex, e]
    · rw [← turn_mask (g := g) (P := P) (j := j) (zf := zf) (nf := nf) (who := who), ← turn_mask (g := g) (P := P) (j := j) (zf := zf) (nf := nf) (who := who), e]
  funext i p q
  exact main i (p, q)
/-- At the end both sides have spent the same places, and agree on all others. -/
theorem rounds_meet (h : Lane g Sx Sp ω (insert j P) zf nf who lf) (h' : Drawn ω' P z' n' who) (hw : crowds z'.w = crowds zf.w)
    (marks : z'.s.fast.marks = zf.s.fast.marks) (moved : n'.moved = nf.moved) (e : ∀ k, (ω' k).round = turn g P j zf nf who ω k) (k : ℕ) :
    (now ω' n' k).round = (now ω nf k).round := by
  have at' (p d) : At z' n' k p d ↔ At zf nf k p d := by simp only [At, hw, moved]
  have mk (i d) : z'.s.Marked i d ↔ zf.s.Marked i d := by simp only [State.Marked, marks]
  funext i p q
  have a := h.drawn.round k i (p, q)
  have b := h'.round k i (p, q)
  simp only [at', mk] at b
  refine b.trans (Eq.trans ?_ a.symm)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> split_ifs with t
  · rfl
  · rw [lot, e]; exact turn_later t
  · rfl
  · rw [lot, e]; exact turn_mute fun ⟨d, x, _, m, _⟩ => t ⟨d, x, m⟩
  · rfl
  · rw [lot, e]; rfl
end MoulinHelped.Adaptive.More
