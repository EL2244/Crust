import Graupel.Proof.CommitTop
import Graupel.Proof.TwoWholeWideJoinHost
import Graupel.Proof.UpJoinCommit
open Common.Hop Graupel.Proof.Commit
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Listed Stem handle joined law_side seals val_more val_route yields_side)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide.Ground
export Graupel.Proof.Whole.Wide.Ground (Firm)
end Graupel.Proof.Two.Whole.Wide.Ground
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Up.Ground (avg_pair)
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel.Proof.Two.Sign (Engine)
open scoped ENNReal
variable {E : Engine} {S : Up.Setup E} {C : Caps} {G : Ground C S} {w : World C S} {ℓ ℓ' : State (seals C E)}
  {st st' : Stem} {c c' : Dig} {h : Handle (seals C E)} {δ : Type}

theorem look_opened (a : Commit.Apart ℓ) {y} (e : ℓ.stage h = .opened st (c, y)) : G.look ℓ st c = y := by
  have u : ∃ y h, ℓ.stage h = .opened st (c, y) := ⟨y, h, e⟩
  obtain ⟨h', e'⟩ := u.choose_spec
  obtain rfl := a.2 h h' c (by rw [e]; rfl) (by rw [e']; rfl)
  rw [look, dif_pos u]; exact (congrArg Prod.snd (Stage.opened.inj (e'.symm.trans e)).2 :)
theorem look_same (e : ℓ'.stage = ℓ.stage) : G.look ℓ' st c = G.look ℓ st c := by unfold look; rw [e]
structure Keeps (G : Ground C S) (ℓ ℓ' : State (seals C E)) : Prop where
  opened : ∀ h st y, ℓ.stage h = .opened st y → ℓ'.stage h = .opened st y
  firm : ∀ st c, Firm ℓ st c → Firm ℓ' st c ∧ G.look ℓ' st c = G.look ℓ st c
theorem Keeps.refl : G.Keeps ℓ ℓ := ⟨fun _ _ _ e => e, fun _ _ f => ⟨f, rfl⟩⟩
theorem keeps_seal (a : Commit.Apart ℓ) (e : ℓ.stage h = .new) (n : ¬ (ℓ.sealAt h st c).clash) :
    G.Keeps ℓ (ℓ.sealAt h st c) ∧ Commit.Apart (ℓ.sealAt h st c) := by
  have n' : (st, c) ∉ ℓ.named ∧ c ∉ ℓ.drawn := not_or.1 fun u => n (by simp [State.sealAt, u])
  have o (h' st' y) : (ℓ.sealAt h st c).stage h' = .opened st' y ↔ ℓ.stage h' = .opened st' y := by
    by_cases u : h' = h <;> simp [State.sealAt, u, e]
  refine ⟨⟨fun h' st' y => (o ..).2, fun st' c' f => ⟨⟨fun ⟨h', u⟩ => ?_, by simp only [o]; exact f.2⟩, by simp only [look, o]⟩⟩,
    a.sealAt _ _ n'.2⟩
  by_cases v : h' = h
  · obtain ⟨rfl, rfl⟩ : st = st' ∧ c = c' := by simpa [State.sealAt, v] using u
    rcases f.2 with u | ⟨h₀, y, u⟩
    exacts [n'.1 u, n'.2 (a.1 h₀ _ (by rw [u]; rfl))]
  · exact f.1 ⟨h', by simpa [State.sealAt, v] using u⟩
theorem keeps_open (e : ℓ.stage h = .sealed st c) (x n) : G.Keeps ℓ (ℓ.openAt h st (c, x) n) := by
  have o (h' st' y) (u : ℓ.stage h' = .opened st' y) : (ℓ.openAt h st (c, x) n).stage h' = .opened st' y :=
    kept_update (by simp [e]) _ _ _ _ u
  refine ⟨o, fun st' c' f => ?_⟩
  have ne : ¬ (st = st' ∧ c = c') := fun u => f.1 ⟨h, u.1 ▸ u.2 ▸ e⟩
  have o' (h' y) : (ℓ.openAt h st (c, x) n).stage h' = .opened st' (c', y) ↔ ℓ.stage h' = .opened st' (c', y) := by
    by_cases u : h' = h
    · simpa [State.openAt, u, e] using fun a b => (ne ⟨a, b⟩).elim
    · simp [State.openAt, u]
  refine ⟨⟨fun ⟨h', u⟩ => f.1 ⟨h', ?_⟩, by simp only [o']; exact f.2⟩, by simp only [look, o']⟩
  by_cases v : h' = h <;> simp_all [State.openAt]
theorem Keeps.seen (g : G.Keeps ℓ ℓ') {U : Task} {st : Graupel.Party → Stem} {L : Listed Dig} {k}
    (f : k ∉ G.R.bad U.target → Firm ℓ (st k) ((L k).getD 0)) : G.seen ℓ' U st L k = G.seen ℓ U st L k := by
  unfold Ground.seen; split_ifs with b; exacts [rfl, (g.firm _ _ (f b)).2]
theorem seen_eq {U : Task} {st : Graupel.Party → Stem} {L : Listed Dig} {k}
    (n : k ∈ G.R.bad U.target → ∀ h y, ℓ.stage h ≠ .opened (st k) y) : G.seen ℓ U st L k = G.look ℓ (st k) ((L k).getD 0) := by
  unfold seen; split_ifs with b; exacts [by rw [look, dif_neg fun ⟨_, h, e⟩ => n b h _ e], rfl]
structure Tested (G : Ground C S) (ℓ : State (seals C E)) (st : Stem) (c : Dig) (y : Option (Dig × Rounded))
    (ℓ' : State (seals C E)) : Prop where
  (stage : ℓ'.stage = ℓ.stage) (named : ℓ'.named = (st, c) :: ℓ.named) (drawn : ℓ'.drawn = ℓ.drawn) (clash : ℓ'.clash = ℓ.clash)
  passed : ∀ x, y = some x → Firm ℓ' st c ∧ x = G.look ℓ' st c
theorem Tested.keeps {y} (t : G.Tested ℓ st c y ℓ') : G.Keeps ℓ ℓ' :=
  ⟨fun _ _ _ e => t.stage ▸ e, fun _ _ f => ⟨⟨by simpa only [State.Waits, t.stage] using f.1,
    f.2.imp (fun u => t.named ▸ List.mem_cons_of_mem _ u) (by simp only [t.stage]; exact id)⟩, look_same t.stage⟩⟩
theorem tested (a : Commit.Apart ℓ) (n) : ∀ r ∈ (fixed G.own (ℓ.test (factored _) true st c n)).support, G.Tested ℓ st c r.1 r.2 := by
  intro r m
  obtain ⟨k1, k2⟩ := (knows _ G.own ℓ).1 st c n r m
  have s : r.2.stage = ℓ.stage ∧ r.2.named = (st, c) :: ℓ.named ∧ r.2.drawn = ℓ.drawn ∧ r.2.clash = ℓ.clash := by
    unfold State.test at m; split_ifs at m
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [fixed_map] at m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2, fun x e => ⟨⟨fun u => ?_, .inl (s.2.1 ▸ List.mem_cons_self)⟩, ?_⟩⟩
  · simp [k1 (by simpa only [State.Waits, s.1] using u)] at e
  · rw [look_same s.1]
    rcases k2 x e with ⟨h, -, u⟩ | ⟨u, -, v⟩
    · exact (look_opened a u).symm
    · rw [look, dif_neg fun ⟨y, h, o⟩ => v h y o]; exact u

theorem routeL (z s) : lawWith G.PL (call (Sum.inr (Sum.inr (Sum.inr z)))) s = .pure (G.own z, s) := law_side ..
theorem routeR (z s) : lawWith G.PR (call (Sum.inr z)) s = .pure (G.own z, s) := law_side ..
theorem ora_le (z) (L : Left C S) (L' : Right C S) (e : L.1.2.2.1 = L'.1.2.lots) {F F'} (le : ∀ a, F a L ≤ F' a L') :
    Hop.val G.HL F (op (.ora z)) L ≤ Hop.val G.HR F' (op (.ora z)) L' := by
  rcases z with z | z
  · exact (G.reads_left ..).trans_le ((le _).trans_eq (G.reads_right ..).symm)
  obtain ⟨⟨κ, d⟩, m⟩ := L
  obtain ⟨⟨T, l⟩, m'⟩ := L'
  rw [left_any, right_any, waiting, imitating, val_map, val_map]
  unfold Middle.cell cell
  rw [← read_via, ← read_via, val_route routeL, val_route routeR, show d.2.1 = l.lots from e]
  exact avg_le_avg fun _ _ => le _
theorem sim_ora (z) : G.Sim w (op (.ora z)) fun _ w' => w' = w := fun _ _ e _ => ora_le z _ _ rfl fun _ => e _ w rfl
theorem sim_test (a : Commit.Apart w.lots) (n) :
    G.Sim w (op (.test st c n)) fun y w' => ∃ ℓ', w' = { w with lots := ℓ' } ∧ G.Tested w.lots st c y ℓ' := fun F F' e _ => by
  rw [left_op, right_op, waiting, imitating, val_map, val_map]
  unfold Middle.cell cell
  rw [← test_via, ← test_via, val_route routeL, val_route routeR]
  exact avg_le_avg fun r m => e _ { w with lots := r.2 } ⟨_, rfl, tested a n r m⟩
theorem sim_coin (z : G.Stored w) (r j U) : G.Sim w (op (.coin r j U)) fun y w' => (y = none ∧ w' = w) ∨ ∃ h c,
    handle none r = some h ∧ (∃ x, w.Has U j x) ∧ w.lots.stage h = .new ∧ y = some c ∧
    w' = { w with lots := w.lots.sealAt h (G.coin U j) c } := fun F F' e _ => by
  rw [left_op, right_op, waiting, imitating]
  simp only [← z.2.1, Bool.decide_eq_true]
  rcases u : handle (C := C) (E := E) none r with _ | h
  · simp only [Option.filter_none, Option.elim, val_pure]; exact e _ w (.inl ⟨rfl, rfl⟩)
  rcases o : w.disks.disk U.target U.name j with _ | x <;>
    simp only [Option.filter_some, Option.isSome, Option.elim, val_pure, val_map, if_true, Bool.false_eq_true, if_false]
  · exact e _ w (.inl ⟨rfl, rfl⟩)
  by_cases ok : w.lots.stage h = .new ∧ (seals C E).kind (G.coin U j) = h.1
  · simp only [lot_new ok.1 ok.2, val_bind, val_sample, val_pure]
    exact avg_le_avg fun c _ => avg_le_avg fun _ _ => e _ _ (.inr ⟨h, c, u, ⟨x, o⟩, ok.1, rfl, rfl⟩)
  · simp only [lot_no ok, val_pure]; exact e _ w (.inl ⟨rfl, rfl⟩)
theorem sim_fix (a B) : G.Sim w (op (.fix a B)) fun y w' => (y = none ∧ w' = w) ∨ ∃ h c b, a.handle = some h ∧
    w.lots.stage h = .new ∧ y = some (c, b.2) ∧ w' = { w with
      lots := w.lots.sealAt h (.w (B.rid G.N) a.i a.party) c, body := update w.body h b,
      kept := update w.kept h (some (a, B, b)) } := fun F F' e _ => by
  rw [left_op, right_op, waiting, imitating]
  rcases u : a.handle (C := C) with _ | h <;> simp only [Option.elim, val_pure, val_map]
  · exact e _ w (.inl ⟨rfl, rfl⟩)
  by_cases ok : w.lots.stage h = .new ∧ (seals C E).kind (.w (B.rid G.N) a.i a.party) = h.1
  · simp only [lot_new ok.1 ok.2, val_bind, val_sample, val_pure, if_true, Hyb.avg_map]
    exact avg_le_avg fun c _ => avg_le_avg fun b _ => e _ _ (.inr ⟨h, c, b, u, ok.1, rfl, rfl⟩)
  · simp only [lot_no ok, val_pure]; exact e _ w (.inl ⟨rfl, rfl⟩)
theorem yields_looks (P st L) (fin : δ → _ → ℝ≥0∞) (s) : Yields (Hop.val G.PR fin · s) (w.looks P st L)
    fun k => if k ∈ P then G.look w.lots (st k) ((L k).getD 0) else 0 := .each fun k => by
  split_ifs
  · unfold Late.look look; split_ifs; exacts [.pure _, yields_side G.own _ _ fin s]
  · exact .pure _
def batch (G : Ground C S) (w : World C S) (j : Graupel.Party) (U : Task) (L : Listed Dig) : Sign.Batch :=
  let y k := (if k ∈ U.set.erase j then G.look w.lots (G.coin U k) ((L k).getD 0) else 0).1
  ⟨G.N.head (G.N.hash (.task U)) L ++ Up.joined (U.set.sort.filter (· < j)) y, Up.joined (U.set.sort.filter (j < ·)) y, U.nb⟩
theorem sim_reveal {r j U L} (u : handle none r = some h) (e : w.lots.stage h = .sealed st c)
    (cap : w.t.blocks.length + U.nb < C.blocks) : G.Sim w (op (.reveal r j U L)) fun y w' => ∃ x n, y = some n ∧
    w' = if ∀ k ∈ (U.hon G.R).erase j, (U, L, k) ∈ w.shown then { w with
      lots := w.lots.openAt h st (c, x) n, shown := (U, L, j) :: w.shown, made := w.made + U.nb + 1,
      base := update w.base U (update (w.base U) L w.made), t := w.t.grown G.top (G.batch w j U L) x.1 }
    else { w with lots := w.lots.openAt h st (c, x) n, shown := (U, L, j) :: w.shown } := fun F F' le _ => by
  rw [left_op, right_op, waiting, imitating, u]
  simp only [Option.elim, val_bind, val_sample, opens_sealed e, val_map, Late.piece]
  split_ifs with last
  · refine le_of_le_of_eq ?_ (yields_looks _ _ _ _ _ _).symm
    simp only [val_bind, val_sample, val_pure, Late.opening, opens_sealed e, val_map]
    refine le_of_le_of_eq ?_ ((G.sum_op (.more _) nofun ..).trans ((val_more (c := G.code w U) G.reads_PH ..).trans ((if_pos cap).trans (val_sample ..)))).symm
    rw [avg_pair]
    exact avg_le_avg fun a _ => avg_le_avg fun d _ => avg_le_avg fun n _ => le _ _ ⟨(a, d), n, rfl, (if_pos last).symm⟩
  · simp only [val_map, val_sample, Late.opening, opens_sealed e]
    exact avg_le_avg fun x _ => avg_le_avg fun n _ => le _ _ ⟨x, n, rfl, (if_neg last).symm⟩
end Graupel.Proof.Two.Whole.Wide.Ground
