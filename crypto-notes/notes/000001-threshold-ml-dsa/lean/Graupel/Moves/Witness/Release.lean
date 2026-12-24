import Graupel.Moves.Witness.ReleaseBase
import Graupel.Moves.Witness.ReleaseSpec
/-! # The counts at the last message and at a release, after moves -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
namespace Recorded
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all Constant Dealt stopped)
open Graupel.Adaptive.After.Control (passes Keyed)
open Graupel.Luck.Tie (Only)
open Graupel.Release (nearest)
open Graupel.Reshare.AfterKeygen.Control (Tied noted_carried tame_stopped opens_fixed)
open Graupel.Reshare.Control (Tame carried raised requestAt)
open Graupel.Tamper.Release (Test Opens)
variable {E : Evaluator} {L : Line} {kem : Kem} {F F' : Prims E L kem.CT} {α : Type} {g : (z : Query kem.CT) → z.Ans} {test : Test E} {κ : Keys}
  {c : L.Place} {v' : Fin P4} {t : Task} {I : Finset Attempt} {msg : Bytes} {w : Conf F} {x₀ y₀ : RQ}
set_option maxRecDepth 100000
attribute [local irreducible] rings Tamper.Short chance passes

/-! ## The moves of the programs -/
/-- The input reports the value v' alone. -/
def Reports {γ δ : Type} (v' : Fin P4) (x : γ ⊕ Input ⊕ δ) : Prop := ∀ vs, x = .inr (.inl (.values vs)) → ∀ a, ∀ v ∈ vs a, v = v'
/-- A move of the coordinator goes to a party of P, in one of its first two runs, and reports v' alone. -/
def Fine {G : Primitives E} {T N : ℕ} (P : Finset Party) (v' : Fin P4) : Move (Graupel.scheme G T N) → Prop
  | .step j run x => j ∈ P ∧ run ≤ 1 ∧ ∀ vs, x = .inr (.values vs) → ∀ a, ∀ v ∈ vs a, v = v'
  | _ => True
theorem fine_stopped {G : Primitives E} {T N : ℕ} (pk) : Only (Fine t.signers v') (stopped G T N (fun _ => v') pk t I msg t.signers) := by
  have r {run x} (le : run ≤ 1) (h : ∀ vs, x = .inr (.values vs) → ∀ a, ∀ v ∈ vs a, v = v') :
      Only (Fine t.signers v') (Graupel.Control.round G T N run x t.signers.toList) := by
    have all (l : List Party) (sub : ∀ j ∈ l, j ∈ t.signers) : Only (Fine t.signers v') (Graupel.Control.round G T N run x l) := by
      induction l with
      | nil => trivial
      | cons j l ih => exact ⟨⟨sub j (.head _), le, h⟩, fun _ => (ih fun i m => sub i (.tail _ m)).bind fun _ => trivial⟩
    exact all _ fun _ => mem_toList.1
  have a {β : Type} (p : Prog Oracle Oracle.Ans β) : Only (Fine t.signers v') (Graupel.Control.asks G T N p) := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ⟨trivial, ih⟩
  unfold stopped Graupel.Control.requested Graupel.Control.prepare
  refine Only.bind (Only.bind ?_ fun _ => Only.bind (r le_rfl fun _ e => nomatch e) fun _ => trivial) fun ⟨⟨_, _⟩, _⟩ => (a _).bind fun _ =>
    (a _).bind fun _ => (a _).bind fun _ => Only.bind (r le_rfl fun _ e => nomatch e) fun _ => Only.bind (r le_rfl ?_) fun _ => trivial
  · iterate 4 refine Only.bind (r zero_le_one fun _ e => nomatch e) fun _ => ?_
    trivial
  rintro _ ⟨⟩ a v m
  obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 m
  exact e.symm
theorem only_carried {K : Move (scheme F) → Prop} {P} {p : Graupel.Control.Player F'.base (L.t c) (L.n c) α} (h : Only (Fine P v') p)
    (ora : ∀ z, K (.oracle z)) (step : ∀ j ∈ P, ∀ run x, Reports v' (raised (kem := kem) c x) → K (.step (c, j) run (raised c x))) :
    Only K (lifted F (carried F' c p)) := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih =>
    rcases x with z | ⟨j, run, x⟩ | i | ⟨_, x⟩
    · exact ⟨ora _, fun _ => ih _ (h.2 _)⟩
    · refine ⟨step j h.1.1 _ x fun vs e => h.1.2.2 vs ?_, fun _ => ih _ (h.2 _)⟩
      rcases x with (_ | _ | _ | _ | _) | _ <;> cases e
      rfl
    · exact ih _ (h.2 _)
    · exact x.elim
theorem lifted_stopped (lie pk P) : lifted F (carried F c (stopped F.base _ _ lie pk t I msg P)) =
    lifted F (carried (under F g) c (stopped (under F g).base _ _ lie pk t I msg P)) := by
  let up : (x : Move (Adaptive.scheme F.base (L.t c) (L.n c))) → Player F x.Reply := fun
    | .oracle (.inl z) => call (Move.oracle (S := scheme F) (.inl (.inl z)))
    | .oracle (.inr z) => call (Move.oracle (S := scheme F) (.inr (z.1, .base z.2)))
    | .step j run x => Option.map (fun y => let o := y.1.elim id fun _ => Output.refused; (o, Graupel.notes o)) <$>
        call (Move.step (S := scheme F) (c, j) (run + 1) (raised c x))
    | .corrupt _ => pure none
    | .ideal _ x => x.elim
  have e := congrArg (Prog.via up) (Adaptive.Control.relay_stopped (F := F.base) (T := L.t c) (N := L.n c)
    (prf := fun k x => prfOf g k (.base x)) lie pk t I msg P)
  rw [Adaptive.Control.lifted, via_via, via_via] at e
  rw [lifted, lifted, carried, carried, via_via, via_via]
  refine Eq.trans (congrArg (Prog.via · _) (funext ?_)) (e.symm.trans (congrArg (Prog.via · _) (funext ?_))) <;>
    rintro (_ | _ | _ | ⟨_, x⟩) <;> first | rfl | exact x.elim
/-- The move reports v' alone. -/
def Calm (v' : Fin P4) : Move (scheme F) → Prop | .step _ _ x => Reports v' x | _ => True
theorem calm_asks (p : Prog (Query kem.CT) Query.Ans α) : Only (Calm (F := F) v') (asks F p) := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, ih⟩
theorem calm_tour (y c name l z) : Only (Calm (F := F) v') (tour F y c name l z) := by
  have fall (l z) : Only (Calm (F := F) v') (takes F l z) := by
    induction l generalizing z with
    | nil => trivial
    | cons s l ih => exact ⟨trivial, fun _ => ih _⟩
  have go {q run} {x : Number → Input' L kem} (h : ∀ k, Reports v' (x k)) (l z) : Only (Calm (F := F) v') (round F y.2 q run x l z) := by
    induction l generalizing z with
    | nil => trivial
    | cons k l ih =>
      refine Only.bind ?_ fun _ => (ih _).bind fun _ => trivial
      cases z (q.seat k)
      exacts [⟨h k, fun _ => trivial⟩, (calm_asks _).bind fun _ => trivial]
  induction l generalizing c name z with
  | nil => trivial
  | cons x l ih =>
    refine Only.bind ?_ fun _ => ih ..
    unfold moving
    iterate 7 refine Only.bind ((fall ..).bind fun _ => go (fun _ _ e => by cases e) ..) fun _ => ?_
    trivial
theorem quiet (fixed : Constant E x₀ y₀) (shut : ¬ (nearest P4 (coefficients x₀ 0) = v' ∧ nearest P (coefficients y₀ 0) = 0))
    {z : Move (scheme F)} (u : Calm v' z) (core r) : entries F Opens κ core z r = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun e m => ?_
  unfold entries at m
  split at m
  swap; · cases m
  generalize Core.held _ = held at m
  cases held; · cases m
  dsimp only [Option.elim] at m
  split at m
  swap; · cases m
  obtain ⟨b, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, -, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨v, value, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m with o
  exact shut (u _ rfl b v value ▸ (opens_fixed fixed ..).1 o)

/-! ## The log without the runs of the moves -/
def kept : Threshold.Event (scheme F) → Bool | .step _ run .. => run < 3 | _ => true
/-- The state with the events of runs 3 and above left out. -/
def cut (w : Conf F) : Conf F := { w with log := ⟨w.log.pub, w.log.events.filter kept⟩ }
theorem cut_sub : (cut w).log.events ⊆ w.log.events := fun _ m => (List.mem_filter.1 m).1
theorem corrupt_cut : (cut w).log.Corrupt = w.log.Corrupt := funext fun _ => propext (List.mem_filter.trans (and_iff_left rfl))
theorem count_cut : count (cut w).log ≤ count w.log := List.Sublist.countP_le List.filter_sublist
theorem answer_cut {i run x} (low : run < 3) (few : count w.log < 2 ^ 30) :
    (model F).answer (.step i run x) (cut w) = (fun r => (r.1, cut r.2)) <$> (model F).answer (.step i run x) w := by
  have same : Steps F (cut w).log i run x ↔ Steps F w.log i run x := and_congr (congrFun corrupt_cut i).to_iff.not (and_congr
    (iff_of_true (allows_few (count_cut.trans_lt few) ..) (allows_few few ..)) (imp_congr_right fun _ => forall_congr' fun _ =>
      (exists₂_congr fun _ _ => ⟨(cut_sub ·), fun m => List.mem_filter.2 ⟨m, by exact decide_eq_true low⟩⟩).not))
  erw [Model.answer.eq_2, Model.answer.eq_2]
  by_cases ok : Steps F w.log i run x
  swap; · erw [if_neg ok, if_neg (mt same.1 ok)]; rfl
  erw [if_pos ok, if_pos (same.2 ok), corrupt_cut]
  refine Eq.trans (bind_congr fun _ => Eq.trans (bind_congr fun r => ?_) (Tamper.mb ..).symm) (Tamper.mb ..).symm
  exact congrArg (fun l => pure (some r.1.1, (⟨⟨_, l⟩, _, _⟩ : Conf F))) (List.filter_cons_of_pos (p := kept) (by exact decide_eq_true low)).symm
theorem runs_cut {p : Graupel.Control.Player F'.base (L.t c) (L.n c) α} {S n P l f} (tame : Tame S p n) (fine : Only (Fine S v') p)
    (few : count w.log + n < 2 ^ 30) (h : Runs g test κ (lifted F (carried F' c p)) (cut w, l, f) P) :
    Runs g test κ (lifted F (carried F' c p)) (w, l, f) fun r => P (r.1, cut r.2.1, r.2.2) := by
  induction p generalizing w n l f with
  | ret => exact h
  | draw _ _ ih => exact fun b m => ih b (tame b) (fine b) few (h b m)
  | ask x _ ih =>
    rcases x with z | ⟨j, run, x⟩ | i | ⟨_, x⟩
    · exact ih _ (tame _) (fine.2 _) few h
    · have h := sure_map.1 (sure_bind.1 h)
      have pos := tame.2.2.1; have low := fine.1.2.1
      erw [answer_cut (by omega) (by omega)] at h
      refine sure_bind.2 (sure_map.2 (Sure.mono (Sure.and (sure_map.1 h) (answer_any w ..)) fun r u => ih _ (tame.2.2.2 _) (fine.2 _) ?_ u.1))
      rcases u.2.1 with e | ⟨o, m, e⟩ <;> rw [e]
      · omega
      · exact lt_of_le_of_lt (Nat.add_le_add_right (List.countP_cons_of_pos rfl).le _) (by unfold count at few; omega)
    · exact tame.elim
    · exact x.elim

/-! ## The run of the signers -/
/-- The log w' extends w by steps of signing at the members P of committee c. -/
structure Extends (c : L.Place) (P : Finset Party) (w w' : Log (scheme F)) : Prop where
  (pub : w'.pub = w.pub) (corrupt : ∀ i, w'.Corrupt i ↔ w.Corrupt i) (grows : w.events ⊆ w'.events)
  started : ∀ i run x, w'.Started i run x → w.Started i run x ∨ (∃ j ∈ P, i = (c, j)) ∧ ∀ h new aux, x ≠ .reshare h new aux
theorem runs_extends {p : Graupel.Control.Player F'.base (L.t c) (L.n c) α} {S l f} (fine : Only (Fine S v') p) :
    Runs g test κ (lifted F (carried F' c p)) (w, l, f) fun r => Extends c S w.log r.2.1.log := by
  refine Runs.keeps (c := fun | .oracle _ => True | .step i _ x => (∃ j ∈ S, i = (c, j)) ∧ ∀ h new aux, x ≠ .inl (.reshare h new aux) | _ => False)
    (only_carried fine (fun _ => trivial) fun j m _ x _ => ⟨⟨j, m, rfl⟩, by rcases x with (_ | _ | _ | _ | _) | _ <;> nofun⟩)
    (I := fun u => Extends c S w.log u.1.log) ?_ ⟨rfl, fun _ => .rfl, fun _ => id, fun _ _ _ => .inl⟩
  rintro (z | ⟨i, run, x⟩ | _ | _) u k h
  · exact h
  any_goals exact k.elim
  refine sure_map.2 ((answer_any u.1 i run x).mono fun r e => ?_)
  rcases e.1 with e | ⟨o, n, e⟩ <;> dsimp only <;> rw [e]
  exacts [h, ⟨h.pub, fun _ => corrupt_add.trans (h.corrupt _), fun _ m => .tail _ (h.grows m), fun _ _ _ s => (started_add s).elim
    (h.started _ _ _) fun ⟨a, _, b⟩ => .inr ⟨a ▸ k.1, fun _ _ _ e => k.2 _ _ _ (e ▸ b)⟩⟩]
theorem runs_signed {y : Given L kem} {C C' D n cmd z key name l f} (fixed : Constant E x₀ y₀) (st : Stand y C D n cmd w z) (seat : Sound w.log (coresOf w))
    (small : n ≤ 2 ^ 20) (late : ∀ i n x, cmd i n x → 3 ≤ n ∧ ∀ q, x ≠ .sign q) (h : Holder y C' key c name (now z w)) (pos : 0 < L.t c)
    (many : L.t c ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < L.n c ∧ (c, j) ∉ C ∧ (c, j) ∉ C' ∧ (c, j) ∉ D) (any : I.Nonempty)
    (has : ∀ a ∈ I, t.Has a) (pass : ∀ table streams, E.passes (E.eval table streams)) :
    Runs g Opens κ (lifted F (carried F c (stopped F.base _ _ (fun _ => v') y.1.pk t I msg t.signers))) (w, l, f) fun r =>
      ((∀ x, GoodChallenge (sampleInBall (g (.inl (.inl (.H x)))))) → ∃ a, (r.1 a).isSome) ∧ ((∃ a, (r.1 a).isSome) → ∃ rid u,
        let q := requestAt y.1.pk c t rid I msg
        (∀ j ∈ t.signers, Finished r.2.1.log u (c, j) q ∧ r.2.1.log.Started (c, j) 2 (.sign q)) ∧
        (nearest P4 (coefficients x₀ 0) = v' ∧ nearest P (coefficients y₀ 0) = 0 → ∃ b, ∀ j ∈ t.signers, ((c, j), 2, b) ∈ r.2.2.1)) := by
  obtain ⟨share, -, -, held⟩ := h.shares
  have now' (j) (m : j ∈ t.signers) := st.now (good j m).2.1 (good j m).2.2.2
  let ring (i j : Party) := (w.state (c, i)).1.2.held j
  let D' : Dealt := ⟨y.1, name, fun j => share (point j), fun p => if p.1 ∈ t.signers then ring p.1 p.2 else ring p.2 p.1⟩
  have nil : (D'.start (T := L.t c) (N := L.n c) (under F g).base ∅).log.events = [] := congrArg (List.map _) toList_empty
  have free {i run x} (s : (down (under F g) (cut w)).log.Started i run x) : False :=
    let ⟨_, _, m⟩ := started_down.1 s
    (late _ _ _ (st.started _ _ _ ⟨_, _, cut_sub m⟩)).1.not_gt (of_decide_eq_true (List.mem_filter.1 m).2)
  have tied : Tied c t.signers 896 D' (D'.start (under F g).base ∅) [] (down (under F g) (cut w), l, f) := by
    refine ⟨⟨fun i m => ⟨_, (now' i m ▸ held i (good i m).1 (good i m).2.2.1 :), ?_, seat.seat _, (seat.table _).trans (congrArg (·.1) st.pub), rfl, rfl⟩,
      fun i m => ⟨fun z : _ ∈ _ => List.not_mem_nil (nil ▸ z :), corrupt_down.not.2 fun u => (good i m).2.2.2 ((st.corrupt _).1 (cut_sub u))⟩,
      fun i _ run => iff_of_false (fun ⟨_, _, _, z⟩ => List.not_mem_nil (nil ▸ z :)) fun ⟨_, z⟩ => free z,
      ⟨by erw [nil]; show 0 + 896 < _; norm_num, by have := (count_down (under F g) _).trans_le (count_cut.trans st.short); dsimp only [down]; omega⟩,
      (congrArg (·.1) st.pub).symm⟩, .start, nofun, fun _ _ _ _ _ z => (List.not_mem_nil (nil ▸ z :)).elim, fun _ _ _ z => (free z).elim⟩
    refine congrArg (fun K => (⟨⟨i, _, _, _, _, _, K⟩, _, _⟩ : State E)) (funext fun j => show (if _ then _ else _) = ring i j from ?_)
    rcases le_total i j with u | u
    · rw [min_eq_left u, max_eq_right u, if_pos m]
    rw [min_eq_right u, max_eq_left u]
    split_ifs with m'
    swap; · rfl
    rcases eq_or_ne j i with rfl | ne
    · rfl
    have := h.pairs j i (good j m').1 (good i m).1 (good j m').2.2.1 (good i m).2.2.1 ne
    rwa [now' j m', now' i m] at this
  have few : #(∅ : Finset Party) < L.t c := by simpa using pos
  have fine j (m : j ∈ t.signers) : j.val < L.n c ∧ j ∉ (∅ : Finset Party) := ⟨(good j m).1, notMem_empty _⟩
  have got : Graupel.Control.Noted (Reshare.Control.inner (oraOf g)) (stopped (under F g).base (L.t c) (L.n c) (fun _ => v') D'.table.pk t I msg t.signers)
      (D'.start _ ∅) [] fun r => ((∀ x, GoodChallenge (sampleInBall (g (.inl (.inl (.H x)))))) → ∃ a, (r.1 a).isSome) ∧
        (nearest P4 (coefficients x₀ 0) = v' ∧ nearest P (coefficients y₀ 0) = 0 → ∀ a, (r.1 a).isSome → ∃ b, ∀ j ∈ t.signers, (j, 1, b) ∈ r.2.2) := by
    refine Sure.and ?_ ?_
    · by_cases lucky : ∀ x, GoodChallenge (sampleInBall (g (.inl (.inl (.H x)))))
      exacts [Sure.mono (Graupel.Control.Plays.lift (OnRequest.plays_picks (g := Reshare.Control.inner (oraOf g)) D' (fun _ => pass ..) few many fine any has lucky _) .start)
        fun _ u _ => any.imp u.1, sure_all _ fun _ => (lucky · |>.elim)]
    · by_cases opens : nearest P4 (coefficients x₀ 0) = v' ∧ nearest P (coefficients y₀ 0) = 0
      exacts [Sure.mono (Graupel.Control.noted_stopped D' (fun _ => pass ..) few many fine any has fixed opens) fun _ u _ => u,
        sure_all _ fun _ => (opens · |>.elim)]
  rw [lifted_stopped (g := g)]
  refine Sure.mono (runs_cut (tame_stopped ..) (fine_stopped _) (st.short.trans small |> fun _ => by omega) (runs_lifted seat.seat
    (noted_carried (m := 0) fixed pos (tame_stopped ..) tied (Sure.and (Graupel.Control.Plays.lift ((Graupel.Control.plays_stopped D'
      (fun _ => pass ..) few many fine any has _ (Subset.refl _)).and (Graupel.Control.plays_within (Graupel.Control.within_stopped D'.table.pk
        t.signers) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) .start) got)))) ?_
  rintro ⟨_, W, l', _⟩ ⟨v, l, tied, ⟨⟨⟨rid, view, o, vs, -, picks, h⟩, placed⟩, -⟩, lucky, got⟩
  refine ⟨lucky, fun ⟨b, pick⟩ => ⟨rid, (view, o, vs), fun j m => ?_, fun opens => (got opens b pick).imp fun _ u j m => tied.record _ (u j m)⟩⟩
  have up {i run x o n} (e : .step i run x o n ∈ (down (under F g) (cut W)).log.events) : .step i run x o n ∈ W.log.events := cut_sub (step_down.1 e)
  obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, _, o', _, ev, note⟩, ⟨_, second⟩, _, third⟩ := h j m
  obtain rfl : run = 1 := placed _ s
  obtain ⟨-, _, _, s, -⟩ := tied.up _ _ _ _ _ s
  obtain ⟨-, _, _, second, e⟩ := tied.up _ _ _ _ _ second
  obtain rfl := e nofun
  obtain ⟨-, _, _, third, e⟩ := tied.up _ _ _ _ _ third
  obtain rfl := e nofun
  obtain ⟨rfl, _, _, ev, e⟩ := tied.up _ _ _ _ _ ev
  obtain ⟨_, _, rfl⟩ : ∃ k k', o' = Output.openers view k k' := by
    cases o' <;> simp [Graupel.notes] at note
    exact ⟨_, _, by rw [note]⟩
  obtain rfl := e nofun
  exact ⟨⟨⟨b, picks b pick⟩, 2, _, _, ⟨_, _, up s⟩, ⟨_, _, _, up ev, List.mem_singleton_self _⟩, up second, up third⟩, _, _, up s⟩
theorem Extends.signed {w w' : Log (scheme F)} {pk rid did} (h : Extends c t.signers w w') (none : ∀ i run q, ¬ w.Started i run (.sign q))
    (key : w'.pub.1.pk = pk) (covered : Covered w' c) (many : L.t c ≤ #t.signers) (inside : ∀ j ∈ t.signers, j.val < L.n c ∧ Holds w' (c, j))
    (all : ∀ j ∈ t.signers, did (c, j) (requestAt pk c t rid I msg)) : ¬ New w' did msg := fun new => by
  refine new c covered ?_
  replace all : ∀ j ∈ t.signers, (fun c q => did c q ∧ Holds w' c) (c, j) (requestAt pk c t rid I msg) := fun j m => ⟨all j m, (inside j m).2⟩
  generalize (fun c q => did c q ∧ Holds w' c) = both at all ⊢
  refine ⟨requestAt pk c t rid I msg, ⟨key ▸ rfl, rfl⟩, many.trans (card_le_card_of_injOn (Prod.mk c) (fun j m => mem_coe.2
    (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (inside j m).1⟩, .inl (all j m)⟩)) fun _ _ _ _ e => congrArg Prod.snd e), fun i m _ => ?_, ?_⟩
  · obtain ⟨j, v, rfl⟩ := mem_image.1 m
    exact all j v
  · rintro - i - ⟨_, _, rfl, run, s, -⟩
    obtain ⟨⟨j, m, rfl⟩, -⟩ := (h.started _ _ _ s).resolve_left (none _ _ _)
    exact ⟨mem_image_of_mem _ m, nofun⟩
theorem plays_of_runs {p : Player F α} {P l f} (h : Runs g test κ p (w, l, f) fun r => P (r.1, r.2.1)) : Plays g p w P := by
  induction p generalizing w l f with
  | ret => exact h
  | draw _ _ ih => exact fun b m => ih b (h b m)
  | ask x _ ih => exact sure_bind.2 ((sure_map.1 (sure_bind.1 h)).mono fun _ u => ih _ u)
theorem runs_forger {y : Given L kem} {u} (key : ∃ s, Graupel.Control.Opens y.1.pk s) :
    Runs g test κ (forger F y msg) u fun r => r.1.1 = msg ∧ r.2 = u ∧ Verdict g y.1.pk r.1 id := by
  have valid := Graupel.Control.forged_accepted (T := 0) (N := 0) (g := fun z => g (.inl (.inl z))) (msg := msg) key
  exact ⟨rfl, rfl, valid⟩
theorem lost {pk shy} {p : ByAttempt Pick} {f : Bytes × Sig} {Q : Bytes → Prop} (some : shy ∨ ∃ a, (p a).isSome) (h : (∃ a, (p a).isSome) → ¬ Q f.1) :
    let o := if shy ∧ ∀ a, p a = none then (f.1, Reuse.void) else f; Verdict g pk o fun v => ¬ (v ∧ Q o.1) := by
  dsimp only
  split_ifs with u
  · have void := Reuse.void_rejected (g := fun z => g (.inl (.inl z))) (pk := pk) (msg := f.1)
    exact Verdict.mono (P := Not) void fun _ n c => n c.1
  · refine verdict_all fun _ c => h (some.elim (fun s => ?_) id) c.2
    simpa [s, Option.isSome_iff_ne_none] using u
end Recorded
open Classical Finset Function Common Common.Threshold Recorded
open Graupel.Control (Sure sure_map sure_all stopped)
open Graupel.Adaptive.After.Control (Keyed)
open Graupel.Release (nearest)
open Graupel.Reshare.Control (Matched carried)
open Graupel.Tamper.Release (Opens)
set_option maxRecDepth 100000
attribute [local irreducible] rings Tamper.Short chance Adaptive.After.Control.passes Verdict in
theorem releases : Releases := fun _ L kem F _ C c d _ l sized opened aligned path len few miss pass t I msg many good any has x y fixed v' => by
  let p (shy : Prop) (z : Given L kem) : Player F (Bytes × Sig) := do
    let _ ← toured F d l z
    let p ← lifted F (carried F (stop l) (stopped F.base _ _ (fun _ => v') z.1.pk t I msg t.signers))
    let f ← forger F z msg
    pure (if shy ∧ ∀ a, p a = none then (f.1, Reuse.void) else f)
  have run (shy) {g k κ a w} (m : Matched k) (key : Keyed κ) (short : Short (d.moved κ)) (at' : Changed C d k κ a w) :
      Runs g Opens (d.moved κ) (p shy ((d.moved κ).table, k.1)) (w, [], []) fun u => Fit u.2.1.log ∧ (¬ shy → Verdict g κ.table.pk u.1 id) ∧
        (shy ∨ (∀ x, GoodChallenge (sampleInBall (g (.inl (.inl (.H x)))))) →
          Verdict g κ.table.pk u.1 (fun v => ¬ (v ∧ ∀ b, New u.2.1.log (Finished u.2.1.log b) u.1.1)) ∧
          (nearest P4 (coefficients x 0) = v' ∧ nearest P (coefficients y 0) = 0 →
            Verdict g κ.table.pk u.1 fun v => ¬ (v ∧ ∀ b b', New u.2.1.log (Released u.2.1.log u.2.2.1 b b') u.1.1))) := by
    refine Runs.bind (sure_noting Opens (Sure.and (plays_toured at' sized m aligned short path len few) (plays_sound at'.sound))
      fun _ m => absurd m List.not_mem_nil) ?_
    rintro ⟨z, w₁, _, _⟩ ⟨⟨⟨_, u⟩, sound⟩, -⟩
    refine Runs.bind (Sure.and (runs_signed fixed u.stand sound (by omega) (fun _ _ _ => told_late) u.holder (sized _).1 many (fun j v =>
      have o := (good j v).2; ⟨(good j v).1, fun x => o (mem_union_left _ x), fun x => o (mem_union_left _ x), o⟩) any has pass)
      (runs_extends (fine_stopped _))) fun r ⟨⟨lucky, done⟩, ext⟩ => Runs.bind (runs_forger ⟨_, key.opens⟩) ?_
    rintro ⟨⟨m', σ⟩, _⟩ ⟨e, rfl, valid⟩
    obtain rfl : msg = m' := e.symm
    have signed {rid did} := ext.signed (I := I) (msg := msg) (rid := rid) (did := did) (fun _ _ _ s => (told_late (u.stand.started _ _ _ s)).2 _ rfl)
      (congrArg (·.1.pk) (ext.pub.trans u.stand.pub)) (covered_mono ext.pub ext.grows (u.covered _ (visits_stop l))) many
      fun j v => ⟨(good j v).1, holds_mono ext.grows (u.holds j (good j v).1 (good j v).2)⟩
    refine ⟨fit_of (fun i => (ext.corrupt i).trans (u.stand.corrupt i)) (fun _ => visited (.inl rfl) fun i n _ _ _ s =>
      ⟨i, n, u.stand.started _ _ _ ((ext.started _ _ _ s).resolve_right fun v => v.2 _ _ _ rfl)⟩) few, fun n => ?_, fun some =>
      ⟨lost (Q := fun m => ∀ b, New _ (Finished _ b) m) (some.imp_right lucky) fun pick new => ?_, fun opens =>
        lost (Q := fun m => ∀ b b', New _ (Released _ _ b b') m) (some.imp_right lucky) fun pick new => ?_⟩⟩
    · exact (congrArg (Verdict g _ · id) (if_neg fun v => n v.1)).mpr valid
    all_goals obtain ⟨_, b, all, record⟩ := done pick
    · exact signed (fun j v => (all j v).1) (new b)
    · obtain ⟨b', e⟩ := record opens
      exact signed (fun j v => ⟨(all j v).1, 2, (all j v).2, e j v⟩) (new b b')
  have late (shy) {g k κ a w} (m : Matched k) (key : Keyed κ) (short : Short (d.moved κ)) (at' : Changed C d k κ a w)
      (some : shy ∨ ∀ x, GoodChallenge (sampleInBall (g (.inl (.inl (.H x)))))) : Runs g (fun _ _ _ _ _ => True) (d.moved κ)
        (p shy ((d.moved κ).table, k.1)) (w, [], []) fun u => Verdict g κ.table.pk u.1
          (¬ Counted d (fun _ w m => ∀ b, New w (Finished w b) m) u ·) := by
    have a := Sure.mono (run shy m key short at') fun _ u => (u.2.2 some).1
    have b := plays_of_runs (P := fun u => Verdict g κ.table.pk u.1 fun v => ¬ (v ∧ ∀ b, New u.2.log (Finished u.2.log b) u.1.1)) a
    exact Sure.mono (sure_noting _ b fun _ m => absurd m List.not_mem_nil) fun _ u => u.1.mono fun _ n v => n v.2.2
  refine ⟨Eq.trans (Recorded.chance_sure C c d (p True) _ opened False fun _ _ _ _ _ m key short at' => Sure.mono
    (late True m key short at' (.inl trivial)) fun _ u => u.mono fun _ => iff_false_intro) (if_neg id), fun some =>
    chance_lt C c d (p False) _ opened some fun _ _ _ _ _ lucky m key short at' => late False m key short at' (.inr lucky), ?_⟩
  split_ifs with opens
  · exact ⟨Eq.trans (Recorded.chance_sure C c d (p True) _ opened False fun _ _ _ _ _ m key short at' => Sure.mono (run True m key short at')
      fun _ u => ((u.2.2 (.inl trivial)).2 opens).mono fun _ n => iff_false_intro fun v => n v.2.2) (if_neg id), fun some =>
      chance_lt C c d (p False) _ opened some fun _ _ _ _ _ lucky m key short at' => Sure.mono (run False m key short at')
        fun _ u => ((u.2.2 (.inr lucky)).2 opens).mono fun _ n v => n v.2.2⟩
  refine Eq.trans (Recorded.chance_sure C c d (p False) _ opened True fun g k κ _ w m key short at' => ?_) (if_pos trivial)
  refine Sure.mono (Sure.and (Sure.and (run False m key short at') (sure_noting Opens (P := fun _ => True) (sure_all _ fun _ => trivial)
    fun _ m => absurd m List.not_mem_nil)) (Runs.keeps (c := Calm v') (I := fun u => u.2.1 = []) ((calm_tour ..).bind fun _ =>
      (only_carried (fine_stopped _) (fun _ => trivial) fun _ _ _ _ => id).bind fun _ => ?_) (fun z u k e => sure_map.2
        (sure_all _ fun r => by rw [quiet fixed opens k]; exact e)) rfl)) fun u ⟨⟨⟨fit, valid, _⟩, _, formed⟩, empty⟩ =>
    (valid id).mono fun _ v => iff_true_intro ⟨fun h n i => let ⟨_, _, e⟩ := formed h i; miss h n _ _ e.symm, fit, v,
      fun _ _ r covered ⟨_, _, enough, _⟩ => ?_⟩
  · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
  · obtain ⟨_, -, ⟨-, _, -, i⟩, -⟩ := one_of (fit r covered) enough
    exact List.not_mem_nil (empty ▸ i)
end Graupel.Reshare.Moves.Control
