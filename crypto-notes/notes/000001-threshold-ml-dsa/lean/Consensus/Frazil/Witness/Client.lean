import Consensus.Frazil.Proof.Client
import Consensus.Witness.Start
/-! # Runs for older headers and passed turns

The runs are those of the toy suite of `Consensus.Witness`: four members, so f = 1 and the quorum is 3. In `signs` and
`noGate` the toy scheme beside the chain has one member, its verifier takes any signature, and its messages all name genesis. -/
noncomputable section
namespace Consensus.Frazil.Witness
open Common Common.Threshold Consensus.Witness Finset Classical

/-- The three facts from which the claims on a run follow: each call keeps its rule, no forgery and no collision. -/
def Good (G : Setting) (log : Log) : Prop := 2 ≤ G.length ∧ Sound G log ∧ Clean G log ∧ Consensus.Apart G log
theorem good_of {log L z us} (hL : 2 ≤ L) (g : goodB real log L z us = true) : Good (chain L z) log := by
  simp only [goodB, Bool.and_eq_true] at g
  exact ⟨hL, sound_real _ _ ▸ sound g.1.1, clean_real _ _ ▸ clean g.1.2, apart _ g.2⟩
instance (log : Log) (x : Header) (older : List Header) : Decidable (Below log x older) := by
  unfold Below; infer_instance

section honest
open Honest
/-- The honest run across a turn, in which a client goes on to take parents down to genesis. -/
def downSteps : Log := steps ++ [(.fetch b2 b1, none), (.fetch b1 b0, none)]
def down : Log := downSteps.reverse
theorem down_good : Good G down := good_of le_rfl (us := inputs) (by decide +kernel)
theorem log_down : log <:+ down := ⟨[(.fetch b1 b0, none), (.fetch b2 b1, none)], by decide +kernel⟩

/-- Witness: in an outcome of the game with no forgery and no collision the turn into a second term is passed, a header of
this term is trusted and tested while the premises hold, four older headers down to genesis are taken below it, it
stands, and the views hold. -/
theorem downToGenesis : ∃ (G : Setting) (n : ℕ) (A : Adversary) (log early : Log) (t h : Header) (older : List Header),
    log ∈ (Env.closed.law (play G n A)).support ∧ Good G log ∧ t.IsTurn ∧ t.height = 3 ∧ Passed log t ∧ h.height = 4 ∧
    Once log h ∧ Below log h older ∧ older.map (·.height) = [3, 2, 1, 0] ∧ Stands G log h ∧
    Covered G early (digest (S G) h) ∧ Views G log [((), digest (S G) h, early)] := by
  obtain ⟨hL, hS, hC, hA⟩ := down_good
  have once : Once down b4 := ⟨log, log_down, trusted4⟩
  refine ⟨G, 8, _, down, log, b3, b4, [b3, b2, b1, b0], in_support downSteps hS (by decide +kernel), down_good,
    by decide +kernel, rfl, ⟨b0, by decide +kernel, .turn (T := T0) (c := cert T0 [0, 1, 2]) (early := down) .start
      List.suffix_rfl (by decide +kernel) (by decide) (.inr (settled (v := real) 16 (by decide +kernel)))⟩,
    rfl, once, by decide +kernel, by decide +kernel, stands hS hC hA hL (once.line hS hC hA hL), Side.covered.2.2,
    views hS hC hA hL fun a d early m => ?_⟩
  have e := List.mem_singleton.1 m
  have ed : d = digest (S G) b4 := congrArg (·.2.1) e
  have ee : early = log := congrArg (·.2.2) e
  rw [ed, ee]
  exact ⟨log_down, Side.covered.2.1⟩

/-- A rival of the turn at height 3. -/
def rival := header 3 2 0 nothing 9
/-- Control: after the honest run, a header of the right height that is taken as a parent with no test of its digest
leaves a trusted header that does not stand, with no forgery and no collision. -/
theorem noDigest : ∃ (G : Setting) (early : Log) (x y : Header), let log := (.fetch x y, none) :: early
    Good G early ∧ Clean G log ∧ Consensus.Apart G log ∧ (x.height : ℕ) = y.height + 1 ∧ x.parent ≠ digest (S G) y ∧
      Once log x ∧ ¬ Stands G log x := by
  have up : log <:+ (Call.fetch b4 rival, none) :: log := List.suffix_cons _ _
  refine ⟨G, log, b4, rival, good_of le_rfl good, clean_real _ _ ▸ clean (v := real) (by decide +kernel),
    apart (hd rival :: inputs) (by decide +kernel), by decide +kernel, by decide +kernel, ⟨log, up, trusted4⟩,
    fun st => ?_⟩
  have on := ((st.2 [rival] (by decide +kernel)).1 rival (by simp)).1
  rcases on.2.2 b3 (.inl ⟨log, up, trusted3⟩) with c | c
  all_goals rcases above_height c with e | e
  all_goals revert e; decide +kernel
end honest

section control
open Control
/-- Control: a header that is taken as the parent of genesis by its digest, with no test of the height, leaves a genesis
that does not stand, with no forgery and no collision. -/
theorem noHeight : ∃ (G : Setting) (early : Log) (x y : Header), let log := (.fetch x y, none) :: early
    Good G early ∧ Clean G log ∧ Consensus.Apart G log ∧ x.parent = digest (S G) y ∧ x.height = 0 ∧
      Once log x ∧ Passed log x ∧ ¬ Stands G log x := by
  have gen : Did [(Call.fetch b0 under, none), (Call.launch b0, none)] (.launch b0) := by decide +kernel
  refine ⟨chain 2 b0, [(.launch b0, none)], b0, under, good_of le_rfl (us := inputs) (by decide +kernel),
    clean_real _ _ ▸ clean (v := real) (by decide +kernel), apart inputs (by decide +kernel), by decide +kernel, rfl,
    ⟨_, List.suffix_rfl, .genesis gen⟩, ⟨b0, gen, .start⟩, fun st => ?_⟩
  have up := ((st.2 [under] (by decide +kernel)).1 under (by simp)).2
  rcases above_height up with e | e
  all_goals revert e; decide +kernel

/-- Control: with late leaks and no erasure, in a run that keeps the rules with no forgery and no collision, a turn that is
entered on attestations of a quorum while its term is neither settled nor has few faulty members does not stand beside
a turn that was passed. -/
theorem passedLate : ∃ (G : Setting) (log : Log) (t t' : Header), Good G log ∧ Passed log t ∧ Stands G log t ∧
    t'.IsTurn ∧ Strict log t' ∧ ¬ Stands G log t' := by
  have g : Good (chain 2 b0) noErasureRun := good_of le_rfl (us := inputs) (by decide +kernel)
  have gen : Did noErasureRun (.launch b0) := by decide +kernel
  have p : Passed noErasureRun z1 := ⟨b0, gen, .turn (T := T0) (c := cert T0 [0, 1, 2]) (early := noErasureRun.drop 4)
    .start (List.drop_suffix _ _) (by decide +kernel) (by decide) (.inl (few (v := real) (by decide +kernel)))⟩
  obtain ⟨hL, hS, hC, hA⟩ := g
  refine ⟨_, noErasureRun, z1, z1', ⟨hL, hS, hC, hA⟩, p, stands hS hC hA hL (p.line hS hC hA hL), by decide +kernel,
    .turn (T := T0) (c := cert T0 [0, 1, 2]) (.genesis gen) (by decide +kernel) (by decide), fun st => ?_⟩
  rcases st.1.2.2 z1 (.inr p) with c | c
  all_goals rcases above_height c with e | e
  all_goals revert e; decide +kernel

def noErasures (log : Log) : Bool := log.all fun | (.erase _, _) => false | _ => true
theorem not_settled {log early : Log} (h : noErasures log = true) (he : early <:+ log) (T : Term) : ¬ Settled early T := by
  rintro ⟨e, hee, -, c⟩
  obtain ⟨j, hj⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) c)
  obtain ⟨-, i, -, ⟨r, m⟩, -⟩ := mem_filter.1 hj
  have := List.all_eq_true.1 h _ ((hee.trans he).subset m)
  simp at this
/-- The pairs of headers that a log fetches. -/
def fetched (log : Log) : List (Header × Header) := log.filterMap fun | (.fetch x y, _) => some (x, y) | _ => none
theorem mem_fetched {log x y} (d : Did log (.fetch x y)) : (x, y) ∈ fetched log := by
  obtain ⟨r, m⟩ := d
  exact List.mem_filterMap.2 ⟨_, m, rfl⟩

/-- A turn at height 3, on the block of the second term. -/
def z3 := header 3 7 4 (names 4 3) 12
/-- The first turn is passed while its term has few faulty members, nobody erases, and two keys of this term leak. The
honest second term then finalizes and attests its own turn. -/
def twoTurns : Log := List.reverse (draws 8 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 z1 ++
  accepts T0 z1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ attests T0 0 [0, 1, 2] z1 ++
  accepts T0 z1 (.attested (cert T0 [0, 1, 2])) ++ leaks [0, 1] ++ round T1 4 [0, 1, 2] [] 1 1 0 z1 new2 ++
  round T1 4 [0, 1, 2] [0, 1, 2] 1 2 1 new2 z3 [(.notarize (proposal 1 1 0 new2), cert T1 [0, 1, 2])] ++
  accepts T1 z3 (.finalized 1 2 1 (cert T1 [0, 1, 2])) ++ attests T1 4 [0, 1, 2] z3 ++
  accepts T1 z3 (.attested (cert T1 [0, 1, 2])))
/-- Witness: in a run with no forgery and no collision, where old keys leak with no erasure, the turn that ends the second
term is passed and stands, though it is at no time trusted in the sense of the safety claim. -/
theorem passedNotOnce : ∃ (G : Setting) (log : Log) (t : Header), Good G log ∧ t.IsTurn ∧ t.height = 3 ∧ Passed log t ∧
    Stands G log t ∧ ¬ Once log t := by
  have g : Good (chain 2 b0) twoTurns := good_of le_rfl (us := hd z3 :: inputs) (by decide +kernel)
  have p : Passed twoTurns z3 := ⟨b0, by decide +kernel,
    .turn (T := T1) (c := cert T1 [0, 1, 2]) (early := twoTurns)
      (.turn (T := T0) (c := cert T0 [0, 1, 2]) (early := twoTurns.drop 16) .start (List.drop_suffix _ _)
        (by decide +kernel) (by decide) (.inl (few (v := real) (by decide +kernel))))
      List.suffix_rfl (by decide +kernel) (by decide) (.inl (few (v := real) (by decide +kernel)))⟩
  obtain ⟨hL, hS, hC, hA⟩ := g
  refine ⟨_, twoTurns, z3, ⟨hL, hS, hC, hA⟩, by decide +kernel, rfl, p, stands hS hC hA hL (p.line hS hC hA hL), ?_⟩
  rintro ⟨early, he, h⟩
  have quiet : noErasures twoTurns = true := by decide +kernel
  have none : ∀ {x y}, ¬ Did early (.fetch x y) := fun d => by
    have := mem_fetched (d.mono he)
    rw [show fetched twoTurns = [] by decide +kernel] at this
    cases this
  have terms : ∀ x ∈ Side.taken twoTurns, (x.2 = z3 → x.1 = T1) ∧ (x.2 = z1 → x.1 = T0) := by decide +kernel
  have late : ∀ e ∈ twoTurns.tails, Accepted e T1 z3 → manyB e T0 = true := by decide +kernel
  have mono : ∀ {T h}, Accepted early T h → Accepted twoTurns T h := fun ⟨w, d⟩ => ⟨w, d.mono he⟩
  generalize e : z3 = x at h
  cases h with
  | genesis d => subst e; have := d.mono he; revert this; decide +kernel
  | @few T h t a f =>
    subst e
    cases (terms _ (Side.mem_taken (mono a))).1 rfl
    have bad := many (late early (List.mem_tails _ _ |>.2 he) a)
    generalize e' : T1.turn = y at t
    cases t with
    | genesis d => subst e'; have := d.mono he; revert this; decide +kernel
    | @few T' h' _ a' f' =>
      subst e'
      cases (terms _ (Side.mem_taken (mono a'))).2 rfl
      exact bad f'
    | settled _ _ _ s => exact not_settled quiet he _ s
    | parent _ d => exact none d
  | settled _ _ _ s => exact not_settled quiet he _ s
  | parent _ d => exact none d

/-- A block at height 2 on the block b1. -/
def b2 := header 2 1 0 nothing 20
/-- Epochs hold three heights. Block 1 is notarized, block 2 is finalized on it and accepted, two keys leak, and only then
a client takes block 1 as the parent of block 2. -/
def lateFetch : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [] 0 1 0 b0 b1 ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 2 1 b1 b2 [(.notarize (proposal 0 1 0 b1), cert T0 [0, 1, 2])] ++
  accepts T0 b2 (.finalized 0 2 1 (cert T0 [0, 1, 2])) ++ leaks [0, 1] ++ [(.fetch b2 b1, none)])
/-- Witness: in a run with no forgery and no collision, a parent that a client takes after keys have leaked is on the chain
and under a header that was trusted, though the game of lists counts it as trusted at no time. -/
theorem lateParent : ∃ (G : Setting) (log : Log) (x y : Header), Good G log ∧ Once log x ∧ Below log x [y] ∧
    OnChain G log y ∧ Above G log y x ∧ ¬ Once log y := by
  have g : Good (chain 3 b0) lateFetch := good_of (by decide) (us := hd b2 :: inputs) (by decide +kernel)
  have o : Once lateFetch b2 := ⟨lateFetch.drop 3, List.drop_suffix _ _,
    .few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (v := real) (by decide +kernel))⟩
  obtain ⟨hL, hS, hC, hA⟩ := g
  have b : Below lateFetch b2 [b1] := by decide +kernel
  have st := ((stands hS hC hA hL (o.line hS hC hA hL)).2 _ b).1 b1 (by simp)
  refine ⟨_, lateFetch, b2, b1, ⟨hL, hS, hC, hA⟩, o, b, st.1, st.2, ?_⟩
  rintro ⟨early, he, h⟩
  have quiet : noErasures lateFetch = true := by decide +kernel
  have only : ∀ {x y}, Did early (.fetch x y) → x = b2 ∧ y = b1 := fun d => by
    have := mem_fetched (d.mono he)
    rw [show fetched lateFetch = [(b2, b1)] by decide +kernel] at this
    simpa using this
  have terms : ∀ x ∈ Side.taken lateFetch, x.1 = T0 ∧ x.2 = b2 := by decide +kernel
  have late : ∀ e ∈ lateFetch.tails, Did e (.fetch b2 b1) → manyB e T0 = true := by decide +kernel
  have mono : ∀ {T h}, Accepted early T h → Accepted lateFetch T h := fun ⟨w, d⟩ => ⟨w, d.mono he⟩
  generalize e : b1 = y at h
  cases h with
  | genesis d => subst e; have := d.mono he; revert this; decide +kernel
  | few _ a _ =>
    subst e
    have : b1 = b2 := (terms _ (Side.mem_taken (mono a))).2
    revert this; decide +kernel
  | settled _ _ _ s => exact not_settled quiet he _ s
  | @parent x _ t d =>
    subst e
    obtain ⟨rfl, -⟩ := only d
    have bad := many (late early (List.mem_tails _ _ |>.2 he) d)
    generalize e' : b2 = x at t
    cases t with
    | genesis d' => subst e'; have := d'.mono he; revert this; decide +kernel
    | few _ a f =>
      cases (terms _ (Side.mem_taken (mono a))).1
      exact bad f
    | settled _ _ _ s => exact not_settled quiet he _ s
    | parent _ d' =>
      have : b2 = b1 := e'.trans (only d').2
      revert this; decide +kernel
end control

theorem off_falls {G : Setting} {log : Log} {h : Header} (off : Off G log h) : ¬ (Once log h ∧ Stands G log h) := by
  rintro ⟨o, st⟩
  rcases off with a | a | ⟨x, hx, a, b⟩
  · exact a o
  · exact a st.1.1
  · exact (st.1.2.2 x (.inl hx)).elim a b

/-- The event of the claim on client and views holds the event of the claim for a client on a group key, so its chance is
at least as large. -/
theorem larger (τ : Types) (O : Type) (RO : O → Type) (TS : Scheme τ O RO) (M : Model TS) (E : Env O RO)
    (C : Finset τ.Id) (G : Setting) (n : ℕ) (sg : Signing TS) (J : Joint TS) (late : Bool) (level : Fin 5) :
    M.adv E C (clientWrong TS M G sg late level) (embed TS G n sg J) ≤
      M.adv E C (wrong G TS M sg late level) (embed TS G n sg J) := by
  unfold Model.adv Model.game
  rw [pr_eq, pr_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' (ex_le_const fun _ => ind_le_one _)).trans
      E.start.tsum_coe.le)) (ENNReal.tsum_le_tsum fun s => ?_)
  gcongr
  simp only [bind_eq, serve_bind, ex_bind]
  refine ex_mono _ ?_
  rintro ⟨⟨⟨⟨f, h⟩, log, tests⟩, g⟩, s'⟩
  simp only [clientWrong, wrong, bind_eq, pure_eq, serve_bind, serve_ret, ex_bind, ex_ret]
  refine ex_mono _ fun ok => ?_
  by_cases hw : ok.1 ∧ sg.names f.msg = some (digest (S G) h) ∧
      M.New g.log (Misled TS G sg late tests g.log) late level f ∧ Off G log h
  · exact (ind_le_one _).trans (ind_true (Or.inr ⟨hw.1, hw.2.1, hw.2.2.1, off_falls hw.2.2.2⟩)).ge
  · exact (ind_false hw).le.trans zero_le

open Side in
/-- The client accepts under the premises of its clause, the header was trusted and stands, and the views hold. -/
def accepted : Goal one ((Forgery (Common.Threshold.Witness.ListTypes 1 plain) × Header) ×
    Record (Tag (Common.Threshold.Witness.ListTypes 1 plain))) := fun ((f, h), log, tests) g => do
  let M := Common.Threshold.Witness.listModel (Γ := plain) (N := 1) fun _ => []
  pure ((← M.valid g.log 0 f) ∧ signing.names f.msg = some (digest toy h) ∧
    M.New g.log (Misled one (chain 2 gen) signing false tests g.log) false 0 f ∧ Once log h ∧
    Stands (chain 2 gen) log h ∧ Views (chain 2 gen) log tests ∧ tests ≠ [])
open Side in
/-- Witness: in the joint game on a toy scheme with one member, a run passes the node's test on genesis and reaches a valid
signature under the premises of the client's clause, the header stands, and the views hold, with chance 1. -/
theorem signs : (Common.Threshold.Witness.listModel fun _ => []).adv .closed ∅ accepted
    (embed one (chain 2 gen) 0 signing (joint true)) = 1 := by
  have a1 : Allowed (chain 2 gen) [] (.launch gen) := ⟨rfl, fun _ ⟨_, h⟩ => by cases h⟩
  have a2 : Held (chain 2 gen) [(.launch gen, none)] (digest toy gen) := ⟨gen, rfl, .inl (.genesis ⟨none, by simp⟩)⟩
  have a3 : Once [(.launch gen, none)] gen := ⟨_, List.suffix_rfl, .genesis ⟨none, by simp⟩⟩
  have a4 : Covered (chain 2 gen) [(.launch gen, none)] (digest toy gen) :=
    ⟨fun _ _ _ ⟨_, _, h⟩ => by simp at h, fun _ _ _ _ ⟨_, _, h⟩ => by simp at h⟩
  obtain ⟨hL, hS, hC, hA⟩ : Good (chain 2 gen) [(.launch gen, none)] :=
    good_of le_rfl (us := Honest.inputs) (by decide +kernel)
  have a5 := stands hS hC hA hL (a3.line hS hC hA hL)
  have a6 : Views (chain 2 gen) [(.launch gen, none)] [(((0 : Fin 1), 0), digest toy gen, [(.launch gen, none)])] :=
    views hS hC hA hL fun a d early m => by
      simp only [List.mem_singleton, Prod.mk.injEq] at m
      obtain ⟨-, rfl, rfl⟩ := m
      exact ⟨List.suffix_rfl, a2⟩
  unfold Model.adv
  rw [pr_eq]
  simp [Env.closed, Env.fixed, Model.game, Model.play, embed, fronted, joint, nodes, test, chainInside, sideAnswer,
    answer, a1, a2, a3, a5, Call.shows, Call.act, lift, Prog.via, Model.answer, each_one, serve_bind, Log.Corrupt,
    Log.Started, Common.Threshold.Witness.listModel, Model.static, Common.Threshold.Witness.statementFor,
    Common.Threshold.Witness.statementOf, onOracles, accepted, Model.valid, Log.add]
  have fin : ∀ (a : ENNReal) (P : Prop), a = 1 → P → a.toReal * (ind P).toReal = 1 := fun a P e h => by
    simp [e, ind_true h]
  refine fin _ _ (PMF.pure_apply_self ()) ?_
  refine ⟨⟨.inl rfl, fun h r => ?_⟩, fun h _ ⟨r, _, c, _, i, _, run, _, _, d, early, _, m, no⟩ => ?_, a6⟩
  · have : h = hold := by
      induction r with
      | first => rfl
      | next _ ag => obtain ⟨_, _, _, _, _, _, _, _, e⟩ := ag; simp at e
    subst this
    simp [Model.Fit, Model.Honest, Log.Party, Log.Corrupt, Common.Threshold.Witness.committeeOf]
  · simp only [List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨-, rfl, rfl⟩ := m
    exact no a4

open Side in
/-- Control: in a toy run with no test before signing, the event of the claim on client and views has chance at least 1,
while both terms of its bound are 0. -/
theorem noGate : let M := Common.Threshold.Witness.listModel (Γ := plain) (N := 1) fun _ => []
    1 ≤ M.adv .closed ∅ (wrong (chain 2 gen) one M ungated false 0) (embed one (chain 2 gen) 0 ungated (joint false)) ∧
    M.adv .closed ∅ (M.unapproved 0) (groupForger one (chain 2 gen) 0 ungated (joint false)) = 0 ∧
    listsTerm (chain 2 gen) 0 (around one M ungated .closed ∅ (joint false)) = 0 :=
  ⟨Side.noGate.1.ge.trans (larger ..), Side.noGate.2⟩

end Consensus.Frazil.Witness
