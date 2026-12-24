import Ml87.Glaze.SmallPool.Proof.Pool
-- At the constants of ML-DSA-87.
/-! # A run at List, Toss, Link and after -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Mode World Crs Halt Next PartyProg Var Moves Cell Results Heard Digest)
open Moulin.Engine.Redraw (runAfter after_eq runAfter_same)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {σ : Var → Fp}

abbrev wanted (d : Digest (setup Γ C)) : Pool (order d.1).quartets := pool d.1
/-- The values that opened in the rounds for the coins, the formulas of the outputs and of the links, and the replies from List on. -/
def noted (d : Digest (setup Γ C)) : List (List Fp) := (heardIn d).take (wanted d).R
def outputs (d : Digest (setup Γ C)) : List Form := (wanted d).held (cellsOf d) (noted d)
def linking (d : Digest (setup Γ C)) (lam : List Fp) : List Form := (wanted d).links (cellsOf d) (noted d) lam
def later (d : Digest (setup Γ C)) : List (List Fp) := (heardIn d).drop (wanted d).R
/-- The shares of the outputs on `σ`. -/
def holding (σ : Var → Fp) (a : Lane (setup Γ C)) : ℕ → Quartet := quartetAt ((outputs a.dg).map (portion a.dg.1 a.party σ))
variable {d : Digest (setup Γ C)} {x : Moulin.Engine.Common (setup Γ C)}
theorem past_cons : past (d.1, x :: d.2) = past d + 1 := by simp only [past, List.length_cons]; push_cast; ring
theorem long_of_past (h : 0 ≤ past d) : 3 ≤ d.2.length ∧ (wanted d).R ≤ (heardIn d).length := by rw [length_heardIn]; unfold past at h; unfold wanted; omega
theorem length_later (h : 0 ≤ past d) : ((later d).length : ℤ) = past d := by
  have := long_of_past h; rw [later, List.length_drop, length_heardIn] at *; unfold past wanted at *; omega
theorem later_cons (h : 0 ≤ past d) : later (d.1, x :: d.2) = later d ++ [x.body.vals] := by
  rw [later, heardIn_cons (long_of_past h).1, List.drop_append_of_le_length (long_of_past h).2]; rfl
theorem noted_cons (h : 0 ≤ past d) : noted (d.1, x :: d.2) = noted d := by
  rw [noted, heardIn_cons (long_of_past h).1, noted]; exact List.take_append_of_le_length (long_of_past h).2
theorem grown (h : 0 ≤ past d) {d' : Digest (setup Γ C)} (e : d'.1 = d.1) (l : d.2 <:+ d'.2) :
    past d ≤ past d' ∧ cellsOf d' = cellsOf d ∧ noted d' = noted d ∧ later d <+: later d' := by
  obtain ⟨t, _⟩ := d'; obtain rfl : t = d.1 := e; obtain ⟨u, rfl⟩ := l
  induction u with
  | nil => exact ⟨le_rfl, rfl, rfl, List.prefix_refl _⟩
  | cons y u ih =>
    have p := h.trans ih.1
    refine ⟨ih.1.trans ?_, (cellsOf_cons (d := (d.1, u ++ d.2)) (long_of_past p).1).trans ih.2.1, (noted_cons (d := (d.1, u ++ d.2)) p).trans ih.2.2.1, ih.2.2.2.trans ?_⟩
    · exact (lt_add_one _).le.trans_eq (past_cons (d := (d.1, u ++ d.2))).symm
    · exact (later_cons (d := (d.1, u ++ d.2)) p).symm ▸ List.prefix_append ..
theorem run_cases (t : Moulin.Engine.Task (setup Γ C)) (cells g) : (layout t).run cells g = .done none ∨ (layout t).run cells g = (pool t).rounds cells (pool t).R [] := by
  unfold layout Pool.layout; dsimp only; split_ifs
  exacts [.inr rfl, .inl rfl]
theorem place_at (h : 0 ≤ past d) : (placeIn (rules r) d).1 = .done none ∨
    ∃ h seen, placeIn (rules r) d = (later d).foldl Place.hear ((wanted d).rounds (cellsOf d) 0 (noted d), h, seen) := by
  rcases run_cases d.1 (cellsOf d) 0 with e | e
  · left; rw [placeIn, fold_done (o := none) e]; exact e
  have l : (noted d).length = (wanted d).R := by rw [noted, List.length_take, min_eq_left (long_of_past h).2]
  obtain ⟨h', seen, q⟩ := (wanted d).fold_rounds (S := setup Γ C) (cellsOf d) 0 (noted d) [] ⟨0, 0, []⟩ []
  refine .inr ⟨h', seen, ?_⟩
  rw [l, zero_add] at q
  rw [placeIn, ← List.take_append_drop (wanted d).R (heardIn d), List.foldl_append, outset, show (rules r).lay d.1 = layout d.1 from rfl, e, ← noted, q]; rfl
variable {a : Lane (setup Γ C)} {e k}
/-- A run that waits at List, Toss or Link. -/
theorem _root_.Glaze.Game.Joined.OnEngine.Stands.waits' (h : Stands (rules r) s σ a) (hw : a.wait = some (e, k)) (h0 : 0 ≤ past a.dg) (h2 : past a.dg ≤ 2) : e = none ∧ ∃ hd seen m,
    Poised a.dg.1 a.party σ (cellsOf a.dg) ((later a.dg).foldl Place.hear ((wanted a.dg).rounds (cellsOf a.dg) 0 (noted a.dg), hd, seen)) (.ask (.send m) fun r => (k r).run) := by
  have l := length_later h0
  rcases place_at (r := r) h0 with p | ⟨hd, seen, p⟩ <;> rcases h.wait e k hw with ⟨q, ne, m, u⟩ | ⟨⟨out, q⟩, -⟩
  · exact absurd p (ne _)
  · rw [p] at q; cases q
  · exact ⟨q, hd, seen, m, p ▸ u⟩
  · rw [p] at q
    rcases c : later a.dg with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [c] at q l <;> first | cases q | (simp at l; omega)
theorem _root_.Glaze.Game.Joined.OnEngine.Stands.next' (h : Stands (rules r) s σ a) (hw : a.wait = some (e, k)) (h0 : 0 ≤ past a.dg) (h1 : past a.dg ≤ 1) (g : Moulin.Engine.Got (setup Γ C)) :
    ∃ m f, (k g).run = .ask (.send m) f ∧ (past a.dg = 1 → m.body.vals = (linking a.dg g.body.vals).map (portion a.dg.1 a.party σ)) ∧
      (past a.dg = 0 → ∀ g', ∃ m' f', f g' = .ask (.send m') f' ∧ m'.body.vals = (linking a.dg g'.body.vals).map (portion a.dg.1 a.party σ)) := by
  have l := length_later h0
  obtain ⟨-, hd, seen, m, p⟩ := h.waits' hw h0 (by omega)
  rcases c : later a.dg with _ | ⟨v, _ | _⟩ <;> rw [c] at p l
  · obtain ⟨_, _, q, -, -, n⟩ := p.step rfl
    cases q
    obtain ⟨m, f, q, -, -, n⟩ := ((n g).1 (Nat.zero_le _)).step rfl
    refine ⟨m, f, q, fun z => by (rw [← l] at z; cases z), fun _ g' => ?_⟩
    obtain ⟨m', f', q, -, u, -⟩ := ((n g').1 (Nat.zero_le _)).step rfl
    exact ⟨m', f', q, u⟩
  · obtain ⟨_, _, q, -, -, n⟩ := p.step rfl
    cases q
    obtain ⟨m, f, q, -, u, -⟩ := ((n g).1 (Nat.zero_le _)).step rfl
    exact ⟨m, f, q, fun _ => u, fun z => by rw [← l] at z; cases z⟩
  · simp at l; omega
/-- The shares that are read off a run at List. -/
theorem _root_.Glaze.Game.Joined.OnEngine.Stands.shares' (h : Stands (rules r) s σ a) (hw : a.wait ≠ none) (h0 : past a.dg = 0) : shares a = holding σ a := by
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  have p (lam : Columns) : probe a lam = (linking a.dg (columns lam ++ [])).map (piece a.dg.1 a.party σ) := by
    obtain ⟨m, f, q, -, n⟩ := h.next' hw h0.ge (by omega) ⟨{ vals := [] }, 0, 0, (0, 0, 1, 0), 0, none⟩
    obtain ⟨m', f', q', u⟩ := n h0 ⟨{ vals := columns lam }, 0, 0, (0, 0, 1, 0), 0, none⟩
    simp only [probe, hw, q, q', OnEngine.next, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some, u, portion_eq, List.append_nil]
  funext g
  simp only [OnEngine.shares, p, holding, portion_eq, linking, outputs]
  by_cases hg : g < (order a.dg.1).quartets
  swap
  · have z (lam) {i} (hi : 4 * g ≤ i) : (((wanted a.dg).links (cellsOf a.dg) (noted a.dg) lam).map (piece a.dg.1 a.party σ)).getD i 0 = 0 :=
      List.getD_eq_default _ _ (by rw [List.length_map, Pool.length_links]; omega)
    rw [quartetAt_past (by rw [List.length_map, Pool.length_held]; omega)]
    exact Prod.ext (funext fun _ => by simp only [z _ le_rfl, sub_self, down_eq, map_zero]; rfl) (funext fun _ => by simp only [z _ (Nat.le_add_right ..), down_eq, map_zero]; rfl)
  have v (lam j) := Pool.link_value (wanted a.dg) (cellsOf a.dg) (noted a.dg) (piece a.dg.1 a.party σ) lam [] hg j
  refine Prod.ext (funext fun p => ?_) (funext fun j => (v 0 j).trans (by simp [linkOf]))
  have v0 := v 0 0; have v1 := v (Pi.single p 1) 0
  simp only [Fin.val_zero, add_zero, down_eq] at v0 v1
  simp only [down_eq, map_sub, v0, v1, linkOf, Pi.zero_apply, smul_zero, sum_const_zero, add_zero, Pi.add_apply, add_sub_cancel_left, Finset.sum_apply, Pi.smul_apply]
  rw [sum_eq_single p (fun b _ n => by simp [n]) (by simp)]; simp
/-- The end of a run holds the outputs of its digest. -/
theorem _root_.Glaze.Game.Joined.OnEngine.Stands.ended' (h : Stands (rules r) s σ a) {κ} (hk : κ ∈ a.kept) (h0 : 0 ≤ past a.dg) : κ.σ = σ ∧ ∃ v₀ v₁ v₂ rest seen, later a.dg = v₀ :: v₁ :: v₂ :: rest ∧
    κ.out = some ⟨v₂.drop (4 * (order a.dg.1).quartets), outputs a.dg⟩ ∧ κ.seen = seen ++ (linking a.dg v₁).zip v₂ := by
  obtain ⟨e, -, sn, out, q, o⟩ := h.kept κ hk
  refine ⟨e, ?_⟩
  rcases place_at (r := r) h0 with p | ⟨hd, seen, p⟩
  · rw [p] at q; cases q
  rw [p] at q sn
  rcases c : later a.dg with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩ <;> rw [c] at q sn <;> try cases q
  simp only [List.foldl_cons] at q sn
  rw [fold_done (o := some ⟨v₂.drop (4 * (order a.dg.1).quartets), outputs a.dg⟩) rfl] at q sn
  cases q
  exact ⟨v₀, v₁, v₂, rest, _, rfl, o, sn⟩
/-- A run ends only past Link. -/
theorem _root_.Glaze.Game.Joined.OnEngine.Stands.past_of_kept' (h : Stands (rules r) s σ a) {κ} (hk : κ ∈ a.kept) : 3 ≤ past a.dg := by
  by_cases h0 : 0 ≤ past a.dg
  · obtain ⟨-, _, _, _, _, _, q, -⟩ := h.ended' hk h0
    rw [← length_later h0, q]; simp only [List.length_cons]; omega
  obtain ⟨-, -, -, out, q, -⟩ := h.kept κ hk
  have l : (heardIn a.dg).length ≤ (wanted a.dg).R := by rw [length_heardIn]; unfold past at h0; unfold wanted; omega
  exfalso
  unfold placeIn outset at q
  rcases run_cases a.dg.1 (cellsOf a.dg) 0 with e | e <;> rw [show (rules r).lay a.dg.1 = layout a.dg.1 from rfl, e] at q
  · rw [fold_done (o := none) rfl] at q; cases q
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨_, _, u⟩ := (wanted a.dg).fold_rounds (S := setup Γ C) (cellsOf a.dg) m (heardIn a.dg) [] ⟨0, 0, []⟩ []
  rw [hm, u] at q
  cases m <;> cases q
/-- A member answers its own run. -/
theorem _root_.Glaze.Game.Joined.OnEngine.Stands.fed' {μ : Mode (bare (setup Γ C))} {w : World (setup Γ C)} {c held y} (h : Stands (rules r) s σ a) (ha : w.runs[c]? = some a) (hw : a.wait ≠ none)
    (h0 : 0 ≤ past a.dg) (h2 : past a.dg ≤ 2) (hy : y ∈ (replied μ c x held w).support) : ∃ b, y.2.runs[c]? = some b ∧ b.dg = (a.dg.1, x :: a.dg.2) ∧
      (past a.dg ≤ 1 → b.wait ≠ none) ∧ (past a.dg = 1 → ∃ m, y.1 = some m ∧ m.1.vals = (linking a.dg x.body.vals).map (portion a.dg.1 a.party σ)) := by
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  obtain rfl := (h.waits' hw h0 h2).1
  have ok : w.Admits c a none x := ⟨fun q => by (have := h.long; rw [q] at this; cases this), nofun⟩
  simp only [replied, ha, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_pos ok, reduceCtorEq, if_false] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨_, by rw [after_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1], (runAfter_same ..).2.1, fun h1 => ?_, fun h1 => ?_⟩ <;>
    obtain ⟨m, f, q, u, -⟩ := h.next' hw h0 (by omega) (w.got μ a none x held 0 0) <;> have n := next_upTo hz <;> rw [q] at n <;> cases n
  exacts [nofun, ⟨_, rfl, u h1⟩]

end Glaze.Game.Joined.OnEngine.Squares
