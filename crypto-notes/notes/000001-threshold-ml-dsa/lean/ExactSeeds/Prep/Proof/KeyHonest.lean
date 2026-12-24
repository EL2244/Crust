import ExactSeeds.Prep.Statement.KeyHonest
import ExactSeeds.Prep.Proof.KeyTop
import ExactSeeds.Proof.KeyBatchEnough
import SeedEngine.Proof.Game.MidTestFacts
/-! # An honest run of key generation gives a key -/
noncomputable section
namespace ExactSeeds.Prep.Key.Honest
open Classical Finset Function KeyBatch Key.Design
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick real Plan)
open SeedEngine.Proof.Game (before_congr truth_before run_true)
open Prep.Proof.Sim (pick_plus known_pick)
open ExactSeeds.Proof.KeyBatch (earlyBy least least_true early_eq)
open scoped ENNReal

/-! ## The replies of honest code -/

section General
variable {G : Setting} (P : G.Program) (h : G.Hand) (x : G.H → G.Priv)
/-- True replies at all places through a round. -/
def honest : ℕ → G.Replies
  | 0 => 0
  | r + 1 => fun p => if P.round p = r + 1 then P.truth h x (honest r) p else honest r p
variable {P h x}
theorem honest_zero {p} (hp : P.round p = 0) (r) : honest P h x r p = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => exact (if_neg (by omega)).trans ih
theorem honest_stays {p r r'} (hp : P.round p ≤ r) (le : r ≤ r') : honest P h x r' p = honest P h x r p := by
  induction le with
  | refl => rfl
  | step le ih => exact (if_neg (by have : r ≤ _ := le; omega)).trans ih
variable [G.Chosen]
theorem honest_true {p d} (pos : 1 ≤ P.round p) (le : P.round p ≤ d) : honest P h x d p = P.truth h x (honest P h x d) p := by
  obtain ⟨r, e⟩ : ∃ r, P.round p = r + 1 := ⟨P.round p - 1, by omega⟩
  rw [honest_stays e.le (e ▸ le)]
  exact (if_pos e).trans (truth_before (before_congr fun p' lt => (honest_stays (by omega) (by omega)).symm) h x)
/-- Replies that are true through a round are fixed through this round. -/
theorem true_unique {a b : G.Replies} {r} (ha : ∀ p, P.round p ≤ r → a p = P.truth h x a p)
    (hb : ∀ p, P.round p ≤ r → b p = P.truth h x b p) (p) (le : P.round p ≤ r) : a p = b p := by
  generalize e : P.round p = n at le
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    subst e
    rw [ha p le, hb p le]
    exact truth_before (before_congr fun p' lt => ih _ lt p' rfl (lt.le.trans le)) h x
end General

/-! ## The programs of key generation -/

variable {D : Design} {π : D.Picker} {X : D.setting.Profile} {y : D.Order} {p : D.setting.Plan}
theorem roles (y : D.Order) (x) : match (program y).role x with | .idle | .input .. | .kept .. | .opened .. => True | _ => False := by
  change match role y x with | .idle | .input .. | .kept .. | .opened .. => True | _ => False
  cases x <;> simp only [role]
  split_ifs <;> trivial
theorem inView_eq (y : D.Order) (a) : (program y).inView a = a := funext fun x => if_pos <| by
  have := roles y x
  unfold Setting.Program.target
  split
  · rename_i e; rw [e] at this; exact this.elim
  · rfl
theorem showing_eq (y : D.Order) (j e got) : (program y).showing j e got = (program y).pub e := funext fun x => by
  have := roles y x
  unfold Setting.Program.showing
  split
  · rename_i e; rw [e] at this; exact this.elim
  · rename_i e; rw [e] at this; exact this.elim
  · rfl
theorem follows (hp : p.prog = program y) {t a r} (h : p.Follows t a r) (x) (le : (program y).round x ≤ r) :
    a x = (program y).truth (p.hand t) p.priv a x := by
  obtain ⟨d, -, h⟩ := h
  have e := h x (hp ▸ le)
  have := roles y x
  rw [hp, inView_eq] at e
  split at e
  · rename_i c; rw [c] at this; exact this.elim
  · rename_i c; rw [c] at this; exact this.elim
  · exact e
theorem follows_mono {t a r r'} (h : p.Follows t a r') (le : r ≤ r') : p.Follows t a r :=
  let ⟨d, z, h⟩ := h; ⟨d, z, fun x hx => h x (hx.trans le)⟩
theorem round_le (hX : (program y).Shape X) (x) : (program y).round x ≤ (program y).depth :=
  hX.round_depth fun ⟨_, _, _, c⟩ => by have := roles y x; rw [c] at this; exact this
theorem values (P : D.setting.Program) (t) : P.Values (p.hand t) := ⟨fun _ c => c.elim, fun _ l => l.elim⟩
/-- On replies that are true everywhere, all ties hold. -/
theorem gap_zero (hT : D.times.Ok) {h z e} (true : ∀ x, e x = (program y).truth h z e x) : (program y).gap h e = 0 := by
  funext ⟨_, x, rfl⟩
  by_cases u : D.Used x
  · rw [Rules.gap_column y h e hT u, Rules.entered_honest y h e hT u z fun q _ _ => true q]
    exact sub_self _
  · exact Rules.gap_column' y h e u
theorem all_true (hX : (program y).Shape X) (h z x) : honest (program y) h z (program y).depth x =
    (program y).truth h z (honest (program y) h z (program y).depth) x := by
  by_cases e : (program y).round x = 0
  · have f := (hX.places x).1
    have := roles y x
    rw [honest_zero e]
    unfold Setting.Program.Fitted at f
    unfold Setting.Program.truth
    split <;> first | rfl | (rename_i c; rw [c] at f; exact absurd f.1 (by omega))
  · exact honest_true (by omega) (round_le hX x)

section Run
variable (hD : D.Ok) (hX : (program y).Shape X) (hg : Generates π.link D.reading D.expandA (program y)) (hp : p.prog = program y)
  {t : D.setting.Sets → D.setting.Stream} {ξ κ} (built : t D.setting.plus = π.link.build (program y) (known t) ξ κ)
include hD hX hg hp built
/-- Honest replies are refused only if the openings before the seed do not suffice. -/
theorem refused {a} (h : p.Refused t a) : ¬ (earlyBy ξ).Full := fun full => by
  let A := honest (program y) (p.hand t) p.priv (program y).depth
  have true := all_true hX (p.hand t) p.priv
  have same {r} (f : p.Follows t a r) (x) (le : (program y).round x ≤ r) : a x = A x :=
    true_unique (follows hp f) (fun x _ => true x) x le
  rcases h with ⟨r, one, le, f, no⟩ | ⟨f, -, no⟩
  · have run : (program y).run (p.hand t) p.priv A (program y).depth = A :=
      (run_true (fun _ e => honest_zero e _) (fun x _ => true x) (fun _ _ => rfl) _ le_rfl).trans
        (funext fun x => if_pos (Nat.lt_succ_of_le (round_le hX x)))
    have v := (hg.values (p.hand t) p.priv A _ (least D.expandA ξ) κ (values ..) rfl (least_true _ _) built).2 le_rfl
    rw [run] at v
    have tests := (v.2 (v.1.1 fun _ => gap_zero hD.times true)).1.2 (early_eq (least_true _ _) ▸ full)
    rw [hp] at le no
    exact no (before_congr (fun x lt => same f x (Nat.le_of_lt_succ lt)) ▸ tests r one le)
  · rw [hp] at f no
    rw [inView_eq, show a = A from funext fun x => same f x (round_le hX x)] at no
    exact no (gap_zero hD.times true)
omit hD hX in
/-- A pass on replies that are not refused gives a key. -/
theorem keyed {rid a out} (pass : p.Passed t rid a out) (no : ¬ p.Refused t a) : D.Keyed p out := by
  obtain ⟨f, run, d, z, shares, res⟩ := pass
  have late : p.prog.depth ≤ p.prog.span := Setting.Program.depth_le_span _
  have gap : p.prog.Linked → p.prog.gap (p.hand t) (p.prog.inView a) = 0 := fun l =>
    not_not.1 fun n => no (.inr ⟨follows_mono f late, l, n⟩)
  have tests (r) (one : 1 ≤ r) (le : r ≤ p.prog.depth) : p.prog.test r (p.prog.pub (p.prog.before (r + 1) a)) :=
    not_not.1 fun n => no (.inl ⟨r, one, le, follows_mono f (le.trans late), n⟩)
  rw [← run] at shares res
  rw [hp] at gap tests shares res late run
  rw [inView_eq] at gap shares res run
  have v := (hg.values (p.hand t) p.priv a _ (least D.expandA ξ) κ (values ..) rfl (least_true _ _) built).2 late
  rw [← run] at v
  obtain ⟨full, outs⟩ := v.2 (v.1.1 gap)
  have key : (least D.expandA ξ).key = some _ := if_pos (full.1 tests)
  obtain ⟨s, s₁, s₂, e, image⟩ := ExactSeeds.Proof.keyHands _ _ _ (least_true _ _) _ key
  obtain ⟨rho, shown, wires⟩ := outs _ key
  have gives (k : Ring) (hk : k ≠ .bit) (x) : ∃ w, Design.out y k x = some w := by
    cases k
    exacts [absurd rfl hk, ⟨_, rfl⟩, ⟨_, rfl⟩]
  refine ⟨d, (least D.expandA ξ).rho, s, z, s₁, s₂, fun k hk x => ?_, fun j hj => ⟨_, res j hj, rfl, ?_, fun k hk x => ?_⟩⟩
  · obtain ⟨w, hw⟩ := gives k hk x
    have o : (program y).out k x = some ⟨w, some x, ∅⟩ := congrArg (Option.map _) hw
    have := shares k x _ o
    rw [wires k x _ o, e, (Rules.Made.out (B := fun _ => True) hw).2] at this
    exact this
  · rw [showing_eq]
    exact Prod.ext rho (Option.some.inj (shown.trans image))
  · obtain ⟨w, hw⟩ := gives k hk x
    have o : (program y).out k x = some ⟨w, some x, ∅⟩ := congrArg (Option.map _) hw
    simp only [o, Option.map_some]
end Run

/-- Each stream is built from some residues. -/
theorem exists_built {P} (hg : Generates π.link D.reading D.expandA P) (t : D.setting.Sets → D.setting.Stream) :
    ∃ ξ κ, t D.setting.plus = π.link.build P (known t) ξ κ := by
  have m : t D.setting.plus ∈ (unif D.setting.Stream).support := PMF.mem_support_uniformOfFintype _
  rw [hg.streams (known t)] at m
  obtain ⟨ξ, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨κ, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact ⟨ξ, κ, (PMF.mem_support_pure_iff ..).1 m⟩
theorem refusal_le (hD : D.Ok) (hX : (program y).Shape X) (hg : Generates π.link D.reading D.expandA (program y))
    (hp : p.prog = program y) : p.refusal X ≤ mean (openings D.c D.g) fun o => ind (¬ o.Full) := by
  refine SeedEngine.refusalBound _ X p _ fun rid => ?_
  have e := Sim.mean_keys (c := D.c) (g := D.g) fun o _ _ _ => ind (¬ o.Full)
  simp only [mean_const] at e
  rw [hg.streams (known (p.known.src rid)), ← e]
  simp only [mean_bind', mean_pure']
  refine mean_mono _ fun ξ _ => mean_le _ fun κ _ => ind_mono fun ⟨a, h⟩ => ?_
  exact refused hD hX hg hp ((pick_plus ..).trans (by rw [known_pick])) h
theorem short : (mean (openings 6308 630) fun o => ind (¬ o.Full)) ≤ 1 / 2 ^ 69 :=
  have picks : Picks 0 fun ξ : Residues 6308 630 => PMF.pure (least 0 ξ).T := fun ξ T h => by
    rw [(PMF.mem_support_pure_iff ..).1 h]
    exact least_true 0 ξ
  (ExactSeeds.Proof.KeyBatch.no_key 0 _ picks).symm.trans_le (ExactSeeds.Proof.keyEnough 0 _ picks)

theorem misses_le (hD : D.Ok) (h : π.Serves X) (fits : p.Fits X) :
    misses X p (real X) ≤ p.prog.nodeChance + mean (openings D.c D.g) fun o => ind (¬ o.Full) := by
  have parse := fits.parse p.salt fun _ _ => rfl
  obtain ⟨y, -, e⟩ := Top.order h parse
  have hp : p.prog = program y := e.symm
  have good := ((Top.profile_ok hD h).good _ _ parse).1
  have hg : Generates π.link D.reading D.expandA (program y) := hp ▸ Top.generates hD h _ _ parse
  refine le_trans ?_ (add_le_add_right (refusal_le hD (hp ▸ good.shape) hg hp) _)
  rw [misses, Env.mean_law, Plan.refusal, add_comm, ← mean_add_const]
  refine (mean_bind _ _ _).le.trans (mean_mono _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
  refine le_trans ?_ (add_le_add_right (SeedEngine.passes _ hD.setting X _ p good fits hid) _)
  rw [← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases no : p.Refused ((hid.mix p.known).src r.1.1) r.1.2.1
  · exact (ind_le_one _).trans (le_add_right (ind_pos no).ge)
  · obtain ⟨ξ, κ, built⟩ := exists_built hg ((hid.mix p.known).src r.1.1)
    exact le_add_left (ind_mono fun n k => n (keyed hg hp built (k.resolve_right no) no))
theorem _root_.ExactSeeds.Prep.Proof.keyPasses : Passes := fun D _ _ hD h _ fits =>
  ⟨misses_le hD h fits, fun hc hg => (misses_le hD h fits).trans (add_le_add_right (by
    generalize D.c = c at hc
    generalize D.g = g at hg
    subst hc hg
    exact short) _)⟩
end ExactSeeds.Prep.Key.Honest
