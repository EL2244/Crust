import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Natives
/-! # Part (b) on real messages: the simulator and the translator of one cell, over any host for the later rounds -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Native
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo scene lawD inIdeal simulator)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Program (layout rules translator names)
open Net (Seat Far Heard Cells rivals named heard task settled body head task_ok tagged)
open Net.Exact (Stat state ideal_map leads ahead)
open NetBack (mode)
variable {T N : ℕ} {J : Rounds.Joint N} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (c : Count) (n : ℕ) (h : Seat N) {σ : Type}
  (lo : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) σ)
variable (T J F) in
abbrev face := (Keygen.Program.rest (Rounds.after T J loads F c h) N N (rivals N h) 0).face
def below : (x : (face T J loads F c h).Q ⊕ Empty) → Net.Exact.Below h σ → PMF (Two (face T J loads F c h).R Nothing x × Net.Exact.Below h σ) :=
  under (under lo (translator (Rounds.after T J loads F c h) N N (rivals N h) 0)) (keeps (V' := Nothing) fun _ => pure ())
/-- The simulator and the translator over the host lo. -/
def remote : (x : Rounds.Static T J loads F c h) → Stat h σ → PMF (x.Reply × Stat h σ) :=
  under (below loads c h lo) (simulator (F := face T J loads F c h) (α := Forgery types) (rules N N (rivals N h) 0 n)).host
variable {h loads c n lo} (hN : N ≤ 128) (s : Crs (Far N h)) (π : Trapdoor (Far N h)) (W : Moulin.Engine.World (Far N h)) (z : σ)
theorem far_eq (x) : remote loads c n h lo x (state s π W z) = (lawWith (below loads c h lo) (inIdeal (Moulin.Engine.answer (rules N N (rivals N h) 0 n) s
    (mode (rules N N (rivals N h) 0 n) s π) x W)) (fun _ => none, [], z)).map fun r => (r.1.1, ((s, π), r.1.2), r.2) := by
  simp only [remote, under, simulator, state, ideal_map, lawWith_map, PMF.map_comp]; rfl
theorem far_look : remote loads c n h lo .look (state s π W z) = .pure (W.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), state s π W z) :=
  (far_eq ..).trans (PMF.pure_map ..)
include hN in
theorem far_coin {e : Echo} (ne : e ≠ .four) (d : Net.Digest N) : remote loads c n h lo (.coin e (named N h d)) (state s π W z) =
    .pure (if (W.tag e (named N h d) h).isSome then some (W.coin e (named N h d), 0) else none, state s π W z) := by
  have p : e.pieces (named N h d).1 \ (Far N h).C = {h} := by cases e <;> first | exact Net.only hN | exact absurd rfl ne
  rw [far_eq]
  simp only [Moulin.Engine.answer, p, singleton_nonempty, mem_singleton, forall_eq, true_and, ne, false_imp_iff, and_true, if_false]
  split_ifs <;> exact PMF.pure_map ..
theorem below_left (x : Wire.Call J.late T N F) : below loads c h lo (.inl (.inl x)) (fun _ => none, [], z) =
    (lo (.inl x) z).map fun r => (r.1, fun _ => none, [], r.2) := by
  simp only [below, under, keeps, translator, lawWith_map, lawWith_call, lawWith, PMF.map_bind, PMF.pure_map]
  rfl
theorem far_base (x : Wire.Call J.late T N F) : remote loads c n h lo (.base (.inl x)) (state s π W z) =
    (lo (.inl x) z).map fun r => (some r.1, state s π W r.2) := by
  rw [far_eq]
  simp only [Moulin.Engine.answer]
  rw [if_pos (by rfl), ideal_map, lawWith_map]
  erw [lawWith_call, below_left, PMF.map_comp, PMF.map_comp]; rfl
include hN in
theorem far_start (l : W.runs.length < n) : remote loads c n h lo (.start h (task _)) (state s π W z) =
    (lawD true (Moulin.Engine.drawn (G := Far N h) h)).bind fun x =>
      (ahead ((scene (rules N N (rivals N h) 0 n) s (task _)).party h x).run).map fun y =>
        let a := Net.opened (G := Far N h) h (task _) x
        let r := settled { W with runs := W.runs ++ [a] } W.runs.length a (NetBack.cut (rules N N (rivals N h) 0 n) s a y); (r.1, state s π r.2 z) := by
  have mem : h ∈ ((task (Far N h)).old ∪ (task (Far N h)).new) \ (Far N h).C :=
    mem_sdiff.2 ⟨mem_union_left _ (mem_univ _), (mem_sdiff.1 ((Net.only hN).ge (mem_singleton_self h))).2⟩
  rw [far_eq, NetBack.law_start _ _ s π W _ task_ok mem l rfl (head hN)]
  exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun x => PMF.map_comp ..))
include hN in
theorem far_reply {i a e k} (d : Net.Digest N) (r : Heard N) (held : Cells) (run : W.runs[i]? = some a) (wait : a.wait = some (e, k))
    (party : a.party = h) (dg : a.dg = named N h d) (given : a.given = 0) (four : e ≠ some .four) (small : i < n)
    (dealt : ∀ τ ∈ W.tags, τ.dealing = 0) (nonce : d = [] → r.nonces h = .inl i)
    (tags : ∀ e' ∈ e, (W.tag e' (named N h d) h).isSome) :
    remote loads c n h lo (.reply i (heard h r) held 0) (state s π W z) =
      let rest := if a.dg.2 = [] then W.read π a (heard h r) else a.rest
      let b := { a with dg := named N h (r :: d), rest := rest, given := 0 }
      (ahead (k ⟨body r.body, held, 0, W.coin (e.getD .final) (named N h d), 0, rest⟩).run).map fun y =>
        let r := settled W i b (NetBack.cut (rules N N (rivals N h) 0 n) s b y); (r.1, state s π r.2 z) := by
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
theorem far_pass {i a k out} (d : Net.Digest N) (run : W.runs[i]? = some a) (party : a.party = h) (dg : a.dg = named N h d)
    (kept : a.kept = some k) (ended : k.out = some out) (small : i < n) (new : W.passed = []) (tag : (W.tag .final (named N h d) h).isSome) :
    remote loads c n h lo (.pass i ()) (state s π W z) = .pure (none, state s π W z) ∨ remote loads c n h lo (.pass i ()) (state s π W z) =
      (lo (.inr (names (W.past (rules N N (rivals N h) 0 n) s a k) out)) z).map fun r =>
        (some (), state s π { W with passed := [i] } r.2) := by
  rw [far_eq, NetBack.law_pass (X := face T J loads F c h) _ s π W () run kept ended small
    ⟨leads hN party (by rw [dg]; rfl), by rw [kept]; rfl, by rw [new]; nofun, dg ▸ tagged hN W tag⟩, ideal_map, lawWith_map]
  have e (x : (face T J loads F c h).Q) (t) : lawWith (below loads c h lo) (inIdeal (Moulin.Engine.inTop (face T J loads F c h) (Coin.call x))) t =
      below loads c h lo (.inl x) t := (PMF.bind_pure _)
  erw [e]
  simp only [below, under, keeps, translator, lawWith_map, lawWith_call, PMF.map_comp]
  split_ifs
  · right; simp only [lawWith, PMF.map_bind, PMF.pure_map, comp_def, new]; rfl
  · left; exact PMF.pure_map ..
/-- The same laws on any state. -/
theorem far_any (x) (u : Stat h σ) : remote loads c n h lo x u = (lawWith (below loads c h lo) (inIdeal (Moulin.Engine.answer (rules N N (rivals N h) 0 n) u.1.1.1
    (mode (rules N N (rivals N h) 0 n) u.1.1.1 u.1.1.2) x u.1.2)) u.2).map fun r => (r.1.1, (u.1.1, r.1.2), r.2) := by
  simp only [remote, under, simulator, ideal_map, lawWith_map, PMF.map_comp]; rfl
end Graupel.Adaptive.Keygen.RoundsBack.Native
