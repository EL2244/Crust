import Graupel.Adaptive.Keygen.Proof.NetBack.Simulated
import Graupel.Adaptive.Keygen.Proof.NetBack.Exact.Link
/-! # Part (b) on the lattice engine: the simulator and the translator of one cell, over any host for the game with one party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Exact
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo scene lawD inIdeal simulator)
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Program (layout rules rest translator names)
open NetBack (cut mode)
theorem ideal_map {G : Moulin.Engine.Setup} {X : Moulin.Engine.Face G} {α β : Type} (f : α → β) (p : Moulin.Engine.Mid X α) :
    inIdeal (f <$> p) = f <$> inIdeal p := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih =>
    cases x with
    | base x => exact congrArg (Prog.ask _) (funext ih)
    | draw e l => exact congrArg (Prog.draw _) (funext ih)
    | enter v e => exact ih _
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} (c : Count) (n : ℕ) (h : Seat N) {σ : Type}
  (lo : (x : Solo.Call T N F ⊕ Names) → σ → PMF (Tamper.Named (Solo.Call.Ans T N F) Names x × σ))
abbrev face := (rest (alone T N F c h) N N (rivals N h) 0).face
abbrev Below (σ : Type) := Tab Nothing × Moulin.Engine.Tossed (Far N h) × σ
def below : (x : (face (T := T) (F := F) c h).Q ⊕ Empty) → Below h σ → PMF (Two (face c h).R Nothing x × Below h σ) :=
  under (under lo (translator (alone T N F c h) N N (rivals N h) 0)) (keeps (V' := Nothing) fun _ => pure ())
abbrev Stat (σ : Type) := ((Crs (Far N h) × Trapdoor (Far N h)) × Moulin.Engine.World (Far N h)) × Below h σ
def far : (x : Static T N F c h) → Stat h σ → PMF (x.Reply × Stat h σ) :=
  under (below c h lo) (simulator (F := face c h) (α := Forgery types) (rules N N (rivals N h) 0 n)).host
variable {h}
def state (s : Crs (Far N h)) (π : Trapdoor (Far N h)) (W : Moulin.Engine.World (Far N h)) (z : σ) : Stat h σ :=
  (((s, π), W), fun _ => none, [], z)
variable {c n lo} (hN : N ≤ 128) (s : Crs (Far N h)) (π : Trapdoor (Far N h)) (W : Moulin.Engine.World (Far N h)) (z : σ)
theorem far_eq (x) : far c n h lo x (state s π W z) = (lawWith (below c h lo) (inIdeal (Moulin.Engine.answer (rules N N (rivals N h) 0 n) s
    (mode (rules N N (rivals N h) 0 n) s π) x W)) (fun _ => none, [], z)).map fun r => (r.1.1, ((s, π), r.1.2), r.2) := by
  simp only [far, under, simulator, state, ideal_map, lawWith_map, PMF.map_comp]; rfl
theorem far_look : far c n h lo .look (state s π W z) = .pure (W.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), state s π W z) :=
  (far_eq ..).trans (PMF.pure_map ..)
include hN in
theorem far_coin {e : Echo} (ne : e ≠ .four) (d : Digest N) : far c n h lo (.coin e (named N h d)) (state s π W z) =
    .pure (if (W.tag e (named N h d) h).isSome then some (W.coin e (named N h d), 0) else none, state s π W z) := by
  have p : e.pieces (named N h d).1 \ (Far N h).C = {h} := by cases e <;> first | exact only hN | exact absurd rfl ne
  rw [far_eq]
  simp only [Moulin.Engine.answer, p, singleton_nonempty, mem_singleton, forall_eq, true_and, ne, false_imp_iff, and_true, if_false]
  split_ifs <;> exact PMF.pure_map ..
theorem below_left (x : Solo.Call T N F) : below c h lo (.inl (.inl x)) (fun _ => none, [], z) =
    (lo (.inl x) z).map fun r => (r.1, fun _ => none, [], r.2) := by
  simp only [below, under, keeps, translator, lawWith_map, lawWith_call, lawWith, PMF.map_bind, PMF.pure_map]
  rfl
theorem far_base (x : Solo.Call T N F) : far c n h lo (.base (.inl x)) (state s π W z) =
    (lo (.inl x) z).map fun r => (some r.1, state s π W r.2) := by
  rw [far_eq]
  simp only [Moulin.Engine.answer]
  rw [if_pos (by rfl), ideal_map, lawWith_map]
  erw [lawWith_call, below_left, PMF.map_comp, PMF.map_comp]; rfl
/-- Calls of the game with one party pass through. The layer names no shares by this way. -/
theorem far_onward {α : Type} (p : Solo.Caller T N F α) (few : Plays.Left p) :
    lawWith (far c n h lo) (p.via (onward T N F c h)) (state s π W z) = (lawWith lo p z).map fun r => (r.1, state s π W r.2) := by
  induction p generalizing z with
  | ret a => exact (PMF.pure_map (fun r : α × σ => (r.1, state s π W r.2)) (a, z)).symm
  | draw q k ih => exact (bind_congr_support _ fun b _ => ih b _ (few b)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with x | y
    · refine (lawWith_seq ..).trans ?_
      rw [onward]
      erw [lawWith_map, lawWith_call, far_base, PMF.map_comp, PMF.bind_map, lawWith, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2 (few.2 _))
    · exact absurd few.1 (by simp)
include hN in
theorem leads {a : Moulin.Engine.Run (Far N h)} (party : a.party = h) (t : a.dg.1 = task _) : a.Leads := by
  rw [Moulin.Engine.Run.Leads, t, party]; exact head hN
include hN in
theorem far_start (l : W.runs.length < n) : far c n h lo (.start h (task _)) (state s π W z) =
    (lawD true (Moulin.Engine.drawn (G := Far N h) h)).bind fun x =>
      (ahead ((scene (rules N N (rivals N h) 0 n) s (task _)).party h x).run).map fun y =>
        let a := Net.opened (G := Far N h) h (task _) x
        let r := settled { W with runs := W.runs ++ [a] } W.runs.length a (cut (rules N N (rivals N h) 0 n) s a y); (r.1, state s π r.2 z) := by
  have mem : h ∈ ((task (Far N h)).old ∪ (task (Far N h)).new) \ (Far N h).C :=
    mem_sdiff.2 ⟨mem_union_left _ (mem_univ _), (mem_sdiff.1 ((only hN).ge (mem_singleton_self h))).2⟩
  rw [far_eq, NetBack.law_start _ _ s π W _ task_ok mem l rfl (head hN)]
  exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun x => PMF.map_comp ..))
include hN in
theorem far_reply {i a e k} (d : Digest N) (r : Heard N) (held : Cells) (run : W.runs[i]? = some a) (wait : a.wait = some (e, k))
    (party : a.party = h) (dg : a.dg = named N h d) (given : a.given = 0) (four : e ≠ some .four) (small : i < n)
    (dealt : ∀ τ ∈ W.tags, τ.dealing = 0) (nonce : d = [] → r.nonces h = .inl i)
    (tags : ∀ e' ∈ e, (W.tag e' (named N h d) h).isSome) :
    far c n h lo (.reply i (heard h r) held 0) (state s π W z) =
      let rest := if a.dg.2 = [] then W.read π a (heard h r) else a.rest
      let b := { a with dg := named N h (r :: d), rest := rest, given := 0 }
      (ahead (k ⟨body r.body, held, 0, W.coin (e.getD .final) (named N h d), 0, rest⟩).run).map fun y =>
        let r := settled W i b (cut (rules N N (rivals N h) 0 n) s b y); (r.1, state s π r.2 z) := by
  have lt : i < W.runs.length := (List.getElem?_eq_some_iff.1 run).1
  have nil : a.dg.2 = [] → d = [] := by rw [dg]; exact List.map_eq_nil_iff.1
  rw [far_eq, NetBack.law_reply _ _ s π W _ (heard h r) held run wait given four dealt (leads hN party (by rw [dg]; rfl)) small
    ⟨fun l => ⟨?_, fun j m hj => ?_⟩, fun e' he => ?_⟩]
  · refine (PMF.map_comp ..).trans ?_
    rw [dg]
    rfl
  · rw [party]; exact (if_pos rfl).trans (nonce (nil l))
  · by_cases q : j = h
    · have : r.nonces j = .inl m := (if_pos q).symm.trans hj
      rw [q, nonce (nil l)] at this
      exact Sum.inl.inj this ▸ lt
    · cases (if_neg q).symm.trans hj
  · rw [Moulin.Engine.World.Tests, dg, if_pos (by exact mem_univ _)]
    exact tagged hN W (tags e' he)
include hN in
/-- At the pass the translator refuses, or it names the rows of the account. -/
theorem far_pass {i a k out} (d : Digest N) (run : W.runs[i]? = some a) (party : a.party = h) (dg : a.dg = named N h d)
    (kept : a.kept = some k) (ended : k.out = some out) (small : i < n) (new : W.passed = []) (tag : (W.tag .final (named N h d) h).isSome) :
    far c n h lo (.pass i ()) (state s π W z) = .pure (none, state s π W z) ∨ far c n h lo (.pass i ()) (state s π W z) =
      (lo (.inr (names (W.past (rules N N (rivals N h) 0 n) s a k) out)) z).map fun r =>
        (some (), state s π { W with passed := [i] } r.2) := by
  rw [far_eq, NetBack.law_pass (X := face c h) _ s π W () run kept ended small
    ⟨leads hN party (by rw [dg]; rfl), by rw [kept]; rfl, by rw [new]; nofun, dg ▸ tagged hN W tag⟩, ideal_map, lawWith_map]
  have e (x : (face (T := T) (F := F) c h).Q) (t) : lawWith (below c h lo) (inIdeal (Moulin.Engine.inTop (face c h) (Coin.call x))) t =
      below c h lo (.inl x) t := (PMF.bind_pure _)
  erw [e]
  simp only [below, under, keeps, translator, lawWith_map, lawWith_call, PMF.map_comp]
  split_ifs
  · right; simp only [lawWith, PMF.map_bind, PMF.pure_map, comp_def, new]; rfl
  · left; exact PMF.pure_map ..
/-- The same laws on any state. -/
theorem far_any (x) (u : Stat h σ) : far c n h lo x u = (lawWith (below c h lo) (inIdeal (Moulin.Engine.answer (rules N N (rivals N h) 0 n) u.1.1.1
    (mode (rules N N (rivals N h) 0 n) u.1.1.1 u.1.1.2) x u.1.2)) u.2).map fun r => (r.1.1, (u.1.1, r.1.2), r.2) := by
  simp only [far, under, simulator, ideal_map, lawWith_map, PMF.map_comp]; rfl
theorem base_any (x : Solo.Call T N F) (u : Stat h σ) :
    ∀ r ∈ (far c n h lo (.base (.inl x)) u).support, ∃ y ∈ (lo (.inl x) u.2.2.2).support, r.1 = some y.1 := fun r m => by
  rw [far_any] at m
  simp only [Moulin.Engine.answer] at m
  rw [if_pos (by rfl), ideal_map, lawWith_map] at m
  erw [lawWith_call] at m
  simp only [below, under, keeps, translator, lawWith_map, lawWith_call, lawWith, PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at m
  obtain ⟨y, hy, rfl⟩ := m
  exact ⟨y, hy, rfl⟩
end Graupel.Adaptive.Keygen.Net.Exact
