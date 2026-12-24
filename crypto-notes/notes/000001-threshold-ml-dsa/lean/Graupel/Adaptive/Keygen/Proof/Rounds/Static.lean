import Graupel.Adaptive.Keygen.Proof.Rounds.Plan
import Graupel.Adaptive.Keygen.Proof.Net.Rounds
/-! # All rounds on real messages: the answers of the static game in one cell -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Mode scene nth lawD)
open Graupel.Keygen.Program (layout rules rest held)
open Net (Seat Base Heard Cells Far rivals named heard task settled ahead head party_val law_start law_reply law_pass tagged task_ok body)
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ) (h : Seat N)

abbrev afterwards := (rest (after T J loads F c h) N N (rivals N h) 0).after layout
abbrev Stat := ((Crs (Far N h) × Mode (rest (after T J loads F c h) N N (rivals N h) 0).face) × Moulin.Engine.World (Far N h) ×
  (afterwards T J loads F c h).σ)
abbrev Table' := Tab (Wire.Cell.Ans J.late)
/-- The static game as code on the oracles. -/
def stat (x : Static T J loads F c h) (t : Stat T J loads F c h) : Wire.Code J.late (x.Reply × Stat T J loads F c h) :=
  (fun r : (x.Reply × Moulin.Engine.World (Far N h)) × (afterwards T J loads F c h).σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Moulin.Engine.answer (rules N N (rivals N h) 0 n) t.1.1 t.1.2 x t.2.1)).serve (afterwards T J loads F c h).around t.2.2
abbrev remote := under (ro (Wire.Cell.law J.late)) (stat T J loads F c n h)
variable {T J F h}
/-- A state of the static game, with the table of the oracles. -/
def state (s : Crs (Far N h)) (W : Moulin.Engine.World (Far N h)) (b : Bool) (v : Wire.Stage J.late T N F) (t : Table' J) :
    Stat T J loads F c h × Table' J := (((s, Moulin.Engine.real (rules N N (rivals N h) 0 n) s), W, (b, v), []), t)
variable {loads c n} (hN : N ≤ 128) (s : Crs (Far N h)) (W : Moulin.Engine.World (Far N h)) (b : Bool) (v : Wire.Stage J.late T N F) (t : Table' J)

theorem remote_look : remote T J loads F c n h .look (state loads c n s W b v t) =
    .pure (W.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), state loads c n s W b v t) := PMF.pure_map ..
include hN in
theorem remote_coin {e : Echo} (ne : e ≠ .four) (d : Net.Digest N) : remote T J loads F c n h (.coin e (named N h d)) (state loads c n s W b v t) =
    .pure (if (W.tag e (named N h d) h).isSome then some (W.coin e (named N h d), 0) else none, state loads c n s W b v t) := by
  have p : e.pieces (named N h d).1 \ (Far N h).C = {h} := by cases e <;> first | exact Net.only hN | exact absurd rfl ne
  simp only [under, stat, state, Moulin.Engine.answer, p, singleton_nonempty, mem_singleton, forall_eq, true_and, ne, false_imp_iff,
    and_true, if_false]
  split_ifs <;> exact PMF.pure_map ..
theorem remote_base (x : Wire.Call J.late T N F) : remote T J loads F c n h (.base (.inl x)) (state loads c n s W b v t) =
    (lawWith (ro (Wire.Cell.law J.late)) ((host T J loads F c h).answer x v) t).map fun r =>
      (some r.1.1, state loads c n s W b r.1.2 r.2) := by
  have e : stat T J loads F c n h (.base (.inl x)) (state loads c n s W b v t).1 =
      (fun r => (some r.1, (state loads c n s W b r.2 t).1)) <$> (host T J loads F c h).answer x v := by
    simp only [stat, state, Moulin.Engine.answer]
    rw [if_pos (by rfl)]
    exact (congrArg _ (Prog.bind_assoc ..)).trans ((Prog.bind_assoc ..).trans ((Prog.bind_assoc ..).trans rfl))
  rw [remote, under, e]
  erw [lawWith_map, PMF.map_comp]; rfl
include hN in
theorem remote_start (l : W.runs.length < n) : remote T J loads F c n h (.start h (task _)) (state loads c n s W b v t) =
    (lawD false (Moulin.Engine.drawn (G := Far N h) h)).bind fun x =>
      (ahead ((scene (rules N N (rivals N h) 0 n) s (task _)).party h x).run).map fun y =>
        let a := Net.opened (G := Far N h) h (task _) x
        let r := settled { W with runs := W.runs ++ [a] } W.runs.length a y; (r.1, state loads c n s r.2 b v t) := by
  have mem : h ∈ ((task (Far N h)).old ∪ (task (Far N h)).new) \ (Far N h).C :=
    mem_sdiff.2 ⟨mem_union_left _ (mem_univ _), (mem_sdiff.1 ((Net.only hN).ge (mem_singleton_self h))).2⟩
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_start (afterwards T J loads F c h)
    (ro (Wire.Cell.law J.late)) (rules N N (rivals N h) 0 n) s W _ t task_ok mem l rfl (head hN))))).trans ?_
  exact (PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun x => PMF.map_comp ..)))
include hN in
theorem remote_reply {i a e k} (d : Net.Digest N) (r : Heard N) (held : Cells) (run : W.runs[i]? = some a) (wait : a.wait = some (e, k))
    (party : a.party = h) (dg : a.dg = named N h d) (given : a.given = 0) (four : e ≠ some .four)
    (dealt : ∀ τ ∈ W.tags, τ.dealing = 0) (nonce : d = [] → r.nonces h = .inl i)
    (tags : ∀ e' ∈ e, (W.tag e' (named N h d) h).isSome) :
    remote T J loads F c n h (.reply i (heard h r) held 0) (state loads c n s W b v t) =
      let rest := if a.dg.2 = [] then none else a.rest
      (ahead (k ⟨body r.body, held, 0, W.coin (e.getD .final) (named N h d), 0, rest⟩).run).map fun y =>
        let r := settled W i { a with dg := named N h (r :: d), rest := rest, given := 0 } y
        (r.1, state loads c n s r.2 b v t) := by
  have lt : i < W.runs.length := (List.getElem?_eq_some_iff.1 run).1
  have nil : a.dg.2 = [] → d = [] := by rw [dg]; exact List.map_eq_nil_iff.1
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_reply (afterwards T J loads F c h)
    (ro (Wire.Cell.law J.late)) (rules N N (rivals N h) 0 n) s W _ t (heard h r) held run wait given four dealt
      ⟨fun l => ⟨?_, fun j m hj => ?_⟩, fun e' he => ?_⟩)))).trans ?_
  · rw [party]; exact (if_pos rfl).trans (nonce (nil l))
  · by_cases q : j = h
    · have : r.nonces j = .inl m := (if_pos q).symm.trans hj
      rw [q, nonce (nil l)] at this
      exact Sum.inl.inj this ▸ lt
    · cases (if_neg q).symm.trans hj
  · rw [Moulin.Engine.World.Tests, dg, if_pos (by exact mem_univ _)]
    exact tagged hN W (tags e' he)
  · refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ?_)
    rw [dg]
    rfl
include hN in
theorem remote_pass {i a k out} (d : Net.Digest N) (run : W.runs[i]? = some a) (first : W.run (named N h d) h = some a)
    (party : a.party = h) (dg : a.dg = named N h d) (kept : a.kept = some k) (ended : k.out = some out) (new : W.passed = [])
    (tag : (W.tag .final (named N h d) h).isSome) :
    remote T J loads F c n h (.pass i ()) (state loads c n s W false v t) = .pure (some (), state loads c n s { W with passed := [i] } true
      (true, update v.2.1 h.party { v.2.1 h.party with
        held := held (Keygen.Program.unlisted (out.held.map ((scene (rules N N (rivals N h) 0 n) s (task _)).share h k.σ)))
        round := 22 }, v.2.2) t) := by
  have mem : h ∈ (univ : Finset (Fin N)) \ (Far N h).C := (Net.only hN).ge (mem_singleton_self h)
  have e := law_pass (afterwards T J loads F c h) (rules N N (rivals N h) 0 n) s W ((false, v), []) () run kept ended
    ⟨by rw [Moulin.Engine.Run.Leads, dg, party]; exact head hN, by rw [kept]; rfl, by rw [new]; nofun, dg ▸ tagged hN W tag⟩
  refine (congrArg (fun p => PMF.map _ (lawWith (ro (Wire.Cell.law J.late)) (_ <$> p) t)) e).trans ?_
  have enter (e : Moulin.Engine.Outputs (Far N h)) (old : e.t.old = univ) : (afterwards T J loads F c h).enter () e ((false, v), []) =
      pure (some (), (true, true, update v.2.1 h.party { v.2.1 h.party with
        held := held (Keygen.Program.unlisted (e.shares h)), round := 22 }, v.2.2), []) := by
    have : nth (fun i => held (Keygen.Program.unlisted ((MoulinUnaided.Engine.honestPart e).shares i))) h.party =
        held (Keygen.Program.unlisted (e.shares h)) := by
      simp only [MoulinUnaided.Engine.honestPart, nth, party_val hN, h.2, dif_pos, Fin.eta, old]
      rw [if_pos mem]
    rw [← this]
    exact (if_pos old).trans rfl
  rw [enter _ (by rw [dg]; rfl)]
  refine (PMF.pure_map ..).trans (congrArg PMF.pure ?_)
  simp only [state, new, dg, first, Option.bind_some, kept]
  rfl
end Graupel.Adaptive.Keygen.Rounds
