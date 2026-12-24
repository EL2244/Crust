import Ml87.Glaze.Groups.Proof.Engine.Orderly
import Ml87.Glaze.Groups.Proof.Engine.Gives
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Places` for keys on small groups.
/-! # A run at List, Toss, Link and after -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Mode World Crs Halt Next PartyProg Var Moves Cell Results Heard Digest)
open Moulin.Engine.Redraw (runAfter after_eq runAfter_same)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {σ : Var → Fp}

abbrev wanted (d : Digest (setup Γ C)) : Request := request (order d.1)
/-- The values that opened under the twins, the formulas of the outputs and of the links, and the replies from List on. -/
def noted (d : Digest (setup Γ C)) : Fresh × ℕ → Fp := ((wanted d).plan.zip (heardIn d)).foldl (fun t x => Request.note x.1 x.2 t) 0
def outputs (d : Digest (setup Γ C)) : List Form := (wanted d).held (cellsOf d) (noted d)
def linking (d : Digest (setup Γ C)) (lam : List Fp) : List Form := (wanted d).links (cellsOf d) (noted d) lam
def later (d : Digest (setup Γ C)) : List (List Fp) := (heardIn d).drop (wanted d).R
/-- The shares of the outputs on `σ`. -/
def holding (σ : Var → Fp) (a : Lane (setup Γ C)) : ℕ → Quartet := quartetAt ((outputs a.dg).map (portion a.dg.1 a.party σ))
variable {d : Digest (setup Γ C)} {x : Moulin.Engine.Common (setup Γ C)}
theorem length_heardIn (d : Digest (setup Γ C)) : (heardIn d).length = d.2.length - 3 := by simp [heardIn]
theorem length_plan (q : Request) : q.plan.length = q.R := by simp [Request.plan]
theorem past_cons : past (d.1, x :: d.2) = past d + 1 := by simp only [past, List.length_cons]; push_cast; ring
theorem long_of_past (h : 0 ≤ past d) : 3 ≤ d.2.length ∧ (wanted d).R ≤ (heardIn d).length := by rw [length_heardIn]; unfold past at h; unfold wanted; omega
theorem length_later (h : 0 ≤ past d) : ((later d).length : ℤ) = past d := by
  have := long_of_past h; rw [later, List.length_drop, length_heardIn] at *; unfold past wanted at *; omega
theorem later_cons (h : 0 ≤ past d) : later (d.1, x :: d.2) = later d ++ [x.body.vals] := by
  rw [later, heardIn_cons (long_of_past h).1, List.drop_append_of_le_length (long_of_past h).2]; rfl
theorem zip_take {α β : Type} : ∀ (l : List α) (m : List β), l.zip (m.take l.length) = l.zip m
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => congrArg ((a, b) :: ·) (zip_take l m)
theorem noted_cons (h : 0 ≤ past d) : noted (d.1, x :: d.2) = noted d := by
  have l : (wanted d).plan.length ≤ (heardIn d).length := (length_plan _).trans_le (long_of_past h).2
  rw [noted, heardIn_cons (long_of_past h).1, noted, ← zip_take, show wanted (d.1, x :: d.2) = wanted d from rfl, List.take_append_of_le_length l, zip_take]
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
theorem fold_done {G : Setup} {y : Place G} {o} (h : y.1 = .done o) (l : List (List Fp)) : l.foldl Place.hear y = y := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.foldl_cons, show y.hear v = y by unfold Place.hear; rw [h], ih]
theorem fold_rounds {G : Setup} (q : Request) (cells) : ∀ (ls : List (List (Fresh × ℕ))) (vs : List (List Fp)) t (h : Heard G) seen, vs.length = ls.length →
    ∃ h' seen', vs.foldl Place.hear (q.rounds cells ls t, h, seen) = (q.rounds cells [] ((ls.zip vs).foldl (fun t x => Request.note x.1 x.2 t) t), h', seen')
  | [], [], _, h, seen, _ => ⟨h, seen, rfl⟩
  | _ :: ls, _ :: vs, _, _, _, e => fold_rounds q cells ls vs _ _ _ (Nat.succ.inj e)
theorem place_at (h : 0 ≤ past d) : (placeIn (rules r) d).1 = .done none ∨
    ∃ h seen, placeIn (rules r) d = (later d).foldl Place.hear ((wanted d).rounds (cellsOf d) [] (noted d), h, seen) := by
  have dead (e : (layout d.1).run (cellsOf d) 0 = .done none) : (placeIn (rules r) d).1 = .done none := by
    rw [placeIn, fold_done (o := none) e]; exact e
  by_cases sv : Served d.1
  swap; · exact .inl (dead (if_neg sv))
  by_cases roots : ∀ k < (wanted d).A, ∀ a ∈ signs (wanted d).n (wanted d).w, root (uncurry (cellsOf d) ((wanted d).square k a)) ≠ 0
  swap; · exact .inl (dead ((if_pos sv).trans (if_neg roots)))
  have e : (layout d.1).run (cellsOf d) 0 = (wanted d).rounds (cellsOf d) (wanted d).plan 0 := (if_pos sv).trans (if_pos roots)
  have l : ((heardIn d).take (wanted d).R).length = (wanted d).plan.length := by rw [List.length_take, min_eq_left (long_of_past h).2, length_plan]
  obtain ⟨h', seen, q⟩ := fold_rounds (G := setup Γ C) (wanted d) (cellsOf d) _ _ 0 ⟨0, 0, []⟩ [] l
  refine .inr ⟨h', seen, ?_⟩
  rw [placeIn, ← List.take_append_drop (wanted d).R (heardIn d), List.foldl_append, outset, show (rules r).lay d.1 = layout d.1 from rfl, e, q, noted,
    ← length_plan, zip_take, later, length_plan]

/-! ## Shares -/
def constant : Form →ₗ[Fp] Fp := ⟨⟨(·.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def piece {G : Setup} (t : Moulin.Engine.Task G) (j : Moulin.Engine.Party G) (σ : Var → Fp) : Form →ₗ[Fp] Fp := ev σ - if ∀ i ∈ t.old, j ≤ i then 0 else constant
theorem portion_eq {G : Setup} (t : Moulin.Engine.Task G) (j) (σ : Var → Fp) : portion t j σ = piece t j σ := funext fun f => by
  unfold portion piece; split
  · rw [sub_zero]; rfl
  · exact (add_zero _).trans (add_sub_cancel_right _ f.2).symm
theorem columns_getD (lam : Columns) (rest : List Fp) (p j : Fin 4) : (columns lam ++ rest).getD (4 * p + j) 0 = up (lam p j) := by
  have lt : 4 * p.val + j.val < 16 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [columns] using lt), columns, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some]
  exact congrArg up (congrArg₂ lam (Fin.ext (by simp only [Fin.val_ofNat]; omega)) (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
/-- The formula of a link. -/
theorem link_form (q : Request) (cells t) (lam : Columns) (rest : List Fp) {g : ℕ} (hg : g < q.G) (j : Fin 4) : (q.links cells t (columns lam ++ rest))[4 * g + j]? =
    some ((q.held cells t).getD (2 * (4 * g + j) + 1) 0 + ∑ p : Fin 4, up (lam p j) • (q.held cells t).getD (2 * (4 * g + p)) 0) := by
  have lt (p : Fin 4) : 4 * g + p < q.A := by unfold Request.A; omega
  have id' {k} : (q.held cells t).getD k 0 = ((q.held cells t).map id).getD k 0 := by rw [List.map_id]
  simp only [id', (held_getD q cells t id (lt _)).1, (held_getD q cells t id (lt _)).2, id]
  rw [Request.links, List.getElem?_map, List.getElem?_range (lt j), Option.map_some, sub_eq_neg_add, ← Fin.sum_univ_eq_sum_range (fun p => (columns lam ++ rest).getD (4 * p + (4 * g + j) % 4) 0 •
    (q.wires cells t ((4 * g + j) / 4 * 4 + p)).E q.n q.far q.w), show (4 * g + j.val) % 4 = j by omega, show (4 * g + j.val) / 4 * 4 = 4 * g by omega]
  simp only [columns_getD]
theorem getD_map_zero {l : List Form} (e : Form →ₗ[Fp] Fp) (i : ℕ) : (l.map e).getD i 0 = e (l.getD i 0) := by
  rw [← e.map_zero]; exact List.getD_map ..
theorem link_value (q : Request) (cells t) (e : Form →ₗ[Fp] Fp) (lam : Columns) (rest : List Fp) {g : ℕ} (hg : g < q.G) (j : Fin 4) :
    down (((q.links cells t (columns lam ++ rest)).map e).getD (4 * g + j) 0) = linkOf lam (quartetAt ((q.held cells t).map e) g).1 (quartetAt ((q.held cells t).map e) g).2 j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, link_form q cells t lam rest hg]
  simp only [Option.map_some, Option.getD_some, linkOf, quartetAt, getD_map_zero, down_eq, map_add, map_sum, map_smul, smul_eq_mul, map_mul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, up_eq, RingEquiv.apply_symm_apply, mul_comm]
theorem links_in (q : Request) (cells t) (e : Form →ₗ[Fp] Fp) (lam : Columns) (rest : List Fp) : linksIn ((q.links cells t (columns lam ++ rest)).map e) q.G =
    (List.range q.G).map fun g => linkOf lam (quartetAt ((q.held cells t).map e) g).1 (quartetAt ((q.held cells t).map e) g).2 :=
  List.map_congr_left fun _ hg => funext fun j => link_value q cells t e lam rest (List.mem_range.1 hg) j

variable {a : Lane (setup Γ C)} {e k}
/-- A run that waits at List, Toss or Link. -/
theorem Stands.waits (h : Stands (rules r) s σ a) (hw : a.wait = some (e, k)) (h0 : 0 ≤ past a.dg) (h2 : past a.dg ≤ 2) : e = none ∧ ∃ hd seen m,
    Poised a.dg.1 a.party σ (cellsOf a.dg) ((later a.dg).foldl Place.hear ((wanted a.dg).rounds (cellsOf a.dg) [] (noted a.dg), hd, seen)) (.ask (.send m) fun r => (k r).run) := by
  have l := length_later h0
  rcases place_at (r := r) h0 with p | ⟨hd, seen, p⟩ <;> rcases h.wait e k hw with ⟨q, ne, m, u⟩ | ⟨⟨out, q⟩, -⟩
  · exact absurd p (ne _)
  · rw [p] at q; cases q
  · exact ⟨q, hd, seen, m, p ▸ u⟩
  · rw [p] at q
    rcases c : later a.dg with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [c] at q l <;> first | cases q | (simp at l; omega)
theorem Stands.next (h : Stands (rules r) s σ a) (hw : a.wait = some (e, k)) (h0 : 0 ≤ past a.dg) (h1 : past a.dg ≤ 1) (g : Moulin.Engine.Got (setup Γ C)) :
    ∃ m f, (k g).run = .ask (.send m) f ∧ (past a.dg = 1 → m.body.vals = (linking a.dg g.body.vals).map (portion a.dg.1 a.party σ)) ∧
      (past a.dg = 0 → ∀ g', ∃ m' f', f g' = .ask (.send m') f' ∧ m'.body.vals = (linking a.dg g'.body.vals).map (portion a.dg.1 a.party σ)) := by
  have l := length_later h0
  obtain ⟨-, hd, seen, m, p⟩ := h.waits hw h0 (by omega)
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
theorem Stands.shares (h : Stands (rules r) s σ a) (hw : a.wait ≠ none) (h0 : past a.dg = 0) : shares a = holding σ a := by
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  have p (lam : Columns) : probe a lam = (linking a.dg (columns lam ++ [])).map (piece a.dg.1 a.party σ) := by
    obtain ⟨m, f, q, -, n⟩ := h.next hw h0.ge (by omega) ⟨{ vals := [] }, 0, 0, (0, 0, 1, 0), 0, none⟩
    obtain ⟨m', f', q', u⟩ := n h0 ⟨{ vals := columns lam }, 0, 0, (0, 0, 1, 0), 0, none⟩
    simp only [probe, hw, q, q', OnEngine.next, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some, u, portion_eq, List.append_nil]
  funext g
  simp only [OnEngine.shares, p, holding, portion_eq, linking, outputs]
  by_cases hg : g < (wanted a.dg).G
  swap
  · have z (lam) {i} (hi : 4 * g ≤ i) : (((wanted a.dg).links (cellsOf a.dg) (noted a.dg) lam).map (piece a.dg.1 a.party σ)).getD i 0 = 0 :=
      List.getD_eq_default _ _ (by simp only [Request.links, List.length_map, List.length_range, Request.A]; omega)
    rw [quartetAt_past (by simp only [Request.held, List.length_map, List.length_range, Request.A]; omega)]
    exact Prod.ext (funext fun _ => by simp only [z _ le_rfl, sub_self, down_eq, map_zero]; rfl) (funext fun _ => by simp only [z _ (Nat.le_add_right ..), down_eq, map_zero]; rfl)
  have v (lam j) := link_value (wanted a.dg) (cellsOf a.dg) (noted a.dg) (piece a.dg.1 a.party σ) lam [] hg j
  refine Prod.ext (funext fun p => ?_) (funext fun j => (v 0 j).trans (by simp [linkOf]))
  have v0 := v 0 0; have v1 := v (Pi.single p 1) 0
  simp only [Fin.val_zero, add_zero, down_eq] at v0 v1
  simp only [down_eq, map_sub, v0, v1, linkOf, Pi.zero_apply, smul_zero, sum_const_zero, add_zero, Pi.add_apply, add_sub_cancel_left, Finset.sum_apply, Pi.smul_apply]
  rw [sum_eq_single p (fun b _ n => by simp [n]) (by simp)]; simp
/-- The end of a run holds the outputs of its digest. -/
theorem Stands.ended (h : Stands (rules r) s σ a) {κ} (hk : κ ∈ a.kept) (h0 : 0 ≤ past a.dg) : κ.σ = σ ∧ ∃ v₀ v₁ v₂ rest seen, later a.dg = v₀ :: v₁ :: v₂ :: rest ∧
    κ.out = some ⟨v₂.drop (wanted a.dg).A, outputs a.dg⟩ ∧ κ.seen = seen ++ (linking a.dg v₁).zip v₂ := by
  obtain ⟨e, -, sn, out, q, o⟩ := h.kept κ hk
  refine ⟨e, ?_⟩
  rcases place_at (r := r) h0 with p | ⟨hd, seen, p⟩
  · rw [p] at q; cases q
  rw [p] at q sn
  rcases c : later a.dg with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩ <;> rw [c] at q sn <;> try cases q
  simp only [List.foldl_cons] at q sn
  rw [fold_done (o := some ⟨v₂.drop (wanted a.dg).A, outputs a.dg⟩) rfl] at q sn
  cases q
  exact ⟨v₀, v₁, v₂, rest, _, rfl, o, sn⟩
/-- A run ends only past Link. -/
theorem Stands.past_of_kept (h : Stands (rules r) s σ a) {κ} (hk : κ ∈ a.kept) : 3 ≤ past a.dg := by
  by_cases h0 : 0 ≤ past a.dg
  · obtain ⟨-, _, _, _, _, _, q, -⟩ := h.ended hk h0
    rw [← length_later h0, q]; simp only [List.length_cons]; omega
  obtain ⟨-, -, -, out, q, -⟩ := h.kept κ hk
  have step {G : Setup} (q : Request) (cells) : ∀ (vs : List (List Fp)) (ls : List (List (Fresh × ℕ))) t (h : Heard G) seen o, vs.length ≤ ls.length →
      (vs.foldl Place.hear (q.rounds cells ls t, h, seen)).1 ≠ .done o := by
    intro vs
    induction vs with
    | nil => intro ls _ _ _ _ _; cases ls <;> nofun
    | cons v vs ih =>
      rintro (_ | ⟨l, ls⟩) t h seen o e
      · cases e
      · exact ih ls _ _ _ o (Nat.le_of_succ_le_succ e)
  have l : (heardIn a.dg).length ≤ (wanted a.dg).plan.length := by rw [length_heardIn, length_plan]; unfold past at h0; unfold wanted; omega
  exfalso
  unfold placeIn outset at q
  rw [show ((rules r).lay a.dg.1).run (cellsOf a.dg) 0 = if Served a.dg.1 then (wanted a.dg).program (cellsOf a.dg) else .done none from rfl, Request.program] at q
  split_ifs at q
  · exact step _ _ _ _ _ _ _ _ l q
  all_goals rw [fold_done (o := none) rfl] at q; cases q
/-- A member answers its own run. -/
theorem Stands.fed {μ : Mode (bare (setup Γ C))} {w : World (setup Γ C)} {c held y} (h : Stands (rules r) s σ a) (ha : w.runs[c]? = some a) (hw : a.wait ≠ none)
    (h0 : 0 ≤ past a.dg) (h2 : past a.dg ≤ 2) (hy : y ∈ (replied μ c x held w).support) : ∃ b, y.2.runs[c]? = some b ∧ b.dg = (a.dg.1, x :: a.dg.2) ∧
      (past a.dg ≤ 1 → b.wait ≠ none) ∧ (past a.dg = 1 → ∃ m, y.1 = some m ∧ m.1.vals = (linking a.dg x.body.vals).map (portion a.dg.1 a.party σ)) := by
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  obtain rfl := (h.waits hw h0 h2).1
  have ok : w.Admits c a none x := ⟨fun q => by (have := h.long; rw [q] at this; cases this), nofun⟩
  simp only [replied, ha, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_pos ok, reduceCtorEq, if_false] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨_, by rw [after_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1], (runAfter_same ..).2.1, fun h1 => ?_, fun h1 => ?_⟩ <;>
    obtain ⟨m, f, q, u, -⟩ := h.next hw h0 (by omega) (w.got μ a none x held 0 0) <;> have n := next_upTo hz <;> rw [q] at n <;> cases n
  exacts [nofun, ⟨_, rfl, u h1⟩]

end Glaze.Game.Joined.OnEngine
