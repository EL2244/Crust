import SeedEngine.Witness.GameFlatLink
import SeedEngine.Witness.ProgramSplit
/-! # Control in the game: a tie of a modulus that nobody runs keeps a side

In the program of `Witness.ProgramSplit` all holders pick 1021, and here the tie modulo `q` has the side 1. The program meets all rules but
`Shape.unused`. Verdict leaves out the ring of `q`, so the engine runs as it does with the side zero and honest holders pass. The
functionality tests this tie, which is false on all values, so it never gives a result. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise Proof.Plain
open scoped ENNReal

/-! ## All rules but one -/

section Rules
variable {G : Setting} [G.Chosen]

/-- The program with the side zero in each tie of a modulus that no dealer runs. -/
def cleared (P : G.Program) : G.Program :=
  { P with side := fun ι => if P.dealing ι.1 = ∅ then .public' G.base 0 else P.side ι }

/-- All rules but `Shape.unused`. The shape is asked once these sides are cleared, and all else is asked of the program itself. -/
structure GoodButUnused (P : G.Program) (M : G.Matching) (X : G.Profile) : Prop where
  shape : (cleared P).Shape X
  sides : ∀ ι, P.Placed False (P.side ι)
  separates : P.Separates
  meets : P.Meets
  splits : P.Splits M
  ordered : P.Ordered M
  unread : P.Unread M
  cancels : P.Cancels M
  apart : P.Apart M
  gaps : P.Gaps M

/-- **This drops one rule only.** A program meets all rules exactly if it meets these and `Shape.unused`. -/
theorem good_iff_unused {P : G.Program} {M : G.Matching} {X : G.Profile} : P.Good M X ↔ GoodButUnused P M X ∧
    (P.Linked → ∀ ι, P.dealing ι.1 = ∅ → ∀ o h e, P.wire (P.side ι) o h e = 0) := by
  refine ⟨fun g => ⟨{ g with
    shape := { g.shape with sides := fun ι => ?_, unused := fun _ ι b o h e => ?_ }
    sides := g.shape.sides }, g.shape.unused⟩, fun ⟨g, u⟩ => { g with shape := { g.shape with sides := g.sides, unused := u } }⟩
  · simp only [cleared]
    split_ifs
    exacts [placed_public _ _ _, g.shape.sides ι]
  · rw [show (cleared P).side ι = .public' G.base 0 from if_pos b]
    exact wire_public _ _ _ _ _ _

/-- The premises on a profile, with these rules for its programs. -/
structure OkButUnused (X : G.Profile) (M : G.Program → G.Matching) : Prop where
  good : ∀ x y, X.parse x = some y → GoodButUnused y.prog (M y.prog) X ∧ #y.fields ≤ X.width
  two : 2 ≤ X.width
  used : X.used.Nonempty
  rowed : X.rowed ⊆ X.used
end Rules

/-- The claim `Realizes` without the rule `Shape.unused`. -/
def RealizesUnused : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), OkButUnused X M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((real X).law A) ((ideal X M).law A) ≤ bound X N k link

/-- The claim `AtSizePaired` without this rule. -/
def AtSizeUnused : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), OkButUnused X M →
  ∀ l, G.Paired l → G.Rings l X.used → ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A → N.Capped X →
    statDist ((real X).law A) ((ideal X M).law A) < 1 / 2 ^ 120

/-! ## The engine under other sides -/

namespace Sided
open Void (moved named_id)
variable {G : Setting} (b b' : (ι : G.Ties) → G.Wire (G.residue ι.1))

/-- The program, the run and the profile with the sides `b`. Verdict tests the rings of the profile. -/
@[reducible] def prog (Q : G.Program) : G.Program := { Q with side := b, rings := none }
@[inherit_doc prog] def live (L : G.Live) : G.Live := { L with req := { L.req with prog := prog b L.req.prog } }
@[inherit_doc prog, reducible] def profile (X : G.Profile) : G.Profile :=
  { X with parse := fun x => (X.parse x).map fun y => { y with prog := prog b y.prog } }

variable {b b'} {X : G.Profile}

theorem folded_eq (Q : G.Program) (c o W v) : ∀ i, (prog b Q).folded c o W v i = (prog b' Q).folded c o W v i
  | 0 => rfl
  | i + 1 => by
    simp only [Program.folded, folded_eq Q c o W v i]
    rfl

theorem term_eq (Q : G.Program) (o W v) : (prog b Q).term o W v = (prog b' Q).term o W v := by
  funext y
  cases y <;> simp only [Program.term, folded_eq (b := b) (b' := b')] <;> rfl

theorem tested_eq (Q : G.Program) {c} (h : ∀ ι : G.Ties, c = .odd ι.1 → b ι = b' ι) (o W v) :
    (prog b Q).tested c o W v = (prog b' Q).tested c o W v := by
  funext i s
  cases i
  · cases c with
    | odd m =>
      simp only [Program.tested, Program.delta, fun ι => h ⟨m, ι⟩ rfl]
      rfl
    | _ => rfl
  · simp only [Program.tested, folded_eq (b := b) (b' := b')]
    rfl

theorem message_eq (L : G.Live) (t j y z) : (live b L).message t j y z = (live b' L).message t j y z := by
  have padded : (live b L).padded t j y = (live b' L).padded t j y := by
    funext x
    simp only [Live.padded, live, term_eq (b := b) (b' := b')]
    rfl
  funext x
  simp only [Live.message, padded]
  rfl

theorem toward_eq (L : G.Live) (t) (hb : ∀ ι, .odd ι.1 ∈ X.used → b ι = b' ι) (w j) :
    (live b L).toward (profile b X) t w j = (live b' L).toward (profile b' X) t w j := by
  funext c
  by_cases hc : c ∈ X.used
  · simp only [Live.toward, live, Program.blinded, tested_eq L.req.prog fun ι e => hb ι (e ▸ hc)]
    rfl
  · exact (if_neg hc).trans (if_neg hc).symm

theorem send_eq (L : G.Live) (t) (hb : ∀ ι, .odd ι.1 ∈ X.used → b ι = b' ι) (j y) : (live b L).send (profile b X) t j y =
    (fun o => (o.1, live b o.2)) <$> (live b' L).send (profile b' X) t j y := by
  simp only [Live.send, message_eq (b := b) (b' := b'), toward_eq L t hb]
  refine Eq.trans ?_ (apply_ite _ _ _ _).symm
  refine if_congr Iff.rfl (Eq.trans ?_ (apply_ite _ _ _ _).symm) rfl
  exact if_congr Iff.rfl (by rw [map_bind]; rfl) rfl

theorem advance_eq (Q : G.Program) (hr : X.read (prog b Q) = X.read (prog b' Q)) (j u sent e) :
    advance (call (R := Hash.Ans G)) (profile b X) (prog b Q) j u sent e = advance call (profile b' X) (prog b' Q) j u sent e := by
  have same (g m) : ∀ l, trees (call (R := Hash.Ans G)) (prog b Q) g m l = trees call (prog b' Q) g m l := fun l => by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [trees, ih]
  unfold advance
  dsimp only
  rw [hr]
  simp only [same]
  rfl

variable [G.Chosen] {κ : G.Program → G.Program} (hb : ∀ ι, .odd ι.1 ∈ X.used → b ι = b' ι) (hκ : ∀ Q, κ (prog b Q) = prog b' Q)
  (hr : ∀ Q, X.read (prog b Q) = X.read (prog b' Q))
include hκ

theorem table_eq (s : G.Real) (F F' g g') (Q) : (moved F g κ s).table (prog b Q) = (moved F' g' id s).table (prog b' Q) := by
  unfold Real.table moved
  cases s.known <;> simp [hκ]

include hb hr

theorem engine_eq (c : G.Call) (s : G.Real) : (Void.named κ c).serve (engine (profile b X)) (moved (live b) (prog b) κ s) =
    (fun r => (r.1, moved (live b) (prog b) κ r.2)) <$> engine (profile b' X) c (moved (live b') (prog b') id s) := by
  have tb (Q) := table_eq hκ s (live b) (live b') (prog b) (prog b') Q
  have put' (u : G.Real) (i n) (r : G.Run) : (moved (live b) (prog b) κ { u with runs := put u.runs i n r }).runs =
      put (moved (live b) (prog b) κ u).runs i n (match r with | .joining L => .joining (live b L) | .live L => .live (live b L) | r => r) := by
    funext j m
    rcases put_cases u.runs i n r j m with ⟨rfl, rfl, e⟩ | ⟨ne, e⟩
    · simp only [moved, put_self]
      rfl
    · simp only [moved, e, put_ne _ _ ne]
  have again : moved (live b) (prog b) κ (moved (live b') (prog b') id s) = moved (live b) (prog b) κ s := by
    simp only [moved, Option.map_map, Real.mk.injEq, true_and, and_true]
    refine ⟨by cases s.known <;> rfl, funext fun i => funext fun n => by cases s.runs i n <;> rfl,
      funext fun i => funext fun n => by cases s.joined i n <;> rfl⟩
  have set {u u' : G.Real} (a : u.hid = u'.hid) (b : u.known = u'.known) (c : u.store = u'.store) (e : u.count = u'.count)
      (f : u.salt = u'.salt) (g : u.runs = u'.runs) (h : u.joined = u'.joined) (i : u.memory = u'.memory) (j : u.stood = u'.stood) :
      u = u' := by cases u; cases u'; congr
  have kn := congrArg Real.known again
  have rn := congrArg Real.runs again
  have jn := congrArg Real.joined again
  have one (i n) (r : G.Run) := (put' (moved (live b') (prog b') id s) i n r).trans (congrArg (put · i n _) rn)
  cases c with
  | hash z => simp only [Void.named, serve_call, engine, Functor.map_map, again]
  | fix k =>
    simp only [Void.named, serve_call, engine, map_pure]
    refine congrArg (fun u => (pure ((), u) : Prog G.Hash (Hash.Ans G) _)) ?_
    refine set rfl ?_ rfl rfl rfl rn.symm jn.symm rfl rfl
    simp only [moved]
    cases s.known <;> rfl
  | store k l v y =>
    simp only [Void.named, serve_call, engine, map_pure]
    refine congrArg (fun u => (pure ((), u) : Prog G.Hash (Hash.Ans G) _)) ?_
    exact set rfl kn.symm rfl rfl rfl rn.symm jn.symm rfl rfl
  | result i n =>
    simp only [Void.named, serve_call, engine, map_pure, again]
    simp only [moved]
    cases s.runs i n <;> rfl
  | peek i n late =>
    simp only [Void.named, serve_call, engine, map_pure, again]
    have ps (rid) : Passed (moved (live b) (prog b) κ s).runs rid ↔ Passed (moved (live b') (prog b') id s).runs rid :=
      exists_congr fun j => exists_congr fun m => exists_congr fun out => by simp only [moved]; cases s.runs j m <;> simp
    refine congrArg (fun a => pure (a, _)) ?_
    show ((s.joined i n).map _).bind _ = ((s.joined i n).map _).bind _
    cases s.joined i n with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some, tb, ps]
  | draw i =>
    simp only [Void.named, serve_call, engine]
    refine Eq.trans ?_ (apply_ite _ _ _ _).symm
    refine if_congr (by simp [moved]) ?_ (by rw [map_pure, again])
    rw [Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => congrArg (Prod.mk _) (set rfl kn.symm rfl rfl rfl rn.symm jn.symm rfl rfl))
  | start i x priv =>
    simp only [Void.named, serve_call, engine]
    cases X.parse x with
    | none => exact congrArg (fun u => pure (none, u)) again.symm
    | some y =>
      simp only [Option.map_some, tb]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr Iff.rfl ?_ (by rw [map_pure, again])
      refine congrArg (Prog.ask _) (funext fun rid => congrArg (fun u => Prog.ret (_, u)) ?_)
      exact set rfl kn.symm rfl rfl rfl (one _ _ (.joining (opening (moved (live b') (prog b') id s) i
        { y with prog := prog b' y.prog } priv rid))).symm jn.symm rfl rfl
  | join i n y entry =>
    simp only [Void.named, serve_call, engine]
    cases h : s.runs i n with
    | joining L =>
      rw [show (moved (live b) (prog b) κ s).runs i n = .joining (live b L) by simp only [moved, h],
        show (moved (live b') (prog b') id s).runs i n = .joining (live b' L) by simp only [moved, h]]
      dsimp only
      rw [show (moved (live b) (prog b) κ s).table (live b L).req.prog = _ from tb _, send_eq L _ hb]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr Iff.rfl ?_ (congrArg (fun u => pure (_, u)) ?_)
      swap
      · exact set rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl
      rw [map_bind, bind_map_left]
      refine congrArg _ (funext fun o => congrArg (fun u => pure (_, u)) ?_)
      refine set rfl kn.symm rfl rfl rfl (one i n (.live o.2)).symm ?_ rfl rfl
      funext j m
      rcases put_cases (moved (live b') (prog b') id s).joined i n (some ((live b' L).req.prog, (live b' L).view.rid)) j m with
        ⟨rfl, rfl, e⟩ | ⟨ne, e⟩
      · simp only [moved, put_self]; rfl
      · exact (put_ne _ _ ne).trans ((congrFun₂ jn j m).symm.trans (congrArg (Option.map _) e.symm))
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm
  | reply i n e entry =>
    simp only [Void.named, serve_call, engine]
    cases h : s.runs i n with
    | live L =>
      rw [show (moved (live b) (prog b) κ s).runs i n = .live (live b L) by simp only [moved, h],
        show (moved (live b') (prog b') id s).runs i n = .live (live b' L) by simp only [moved, h]]
      dsimp only
      have stop := congrArg (fun u => (pure (Sent.stop, u) : Prog G.Hash (Hash.Ans G) (G.Sent × G.Real)))
        (set (u := { moved (live b) (prog b) κ s with runs := put (moved (live b) (prog b) κ s).runs i n .stopped })
          (u' := moved (live b) (prog b) κ { moved (live b') (prog b') id s with
            runs := put (moved (live b') (prog b') id s).runs i n .stopped }) rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl)
      rw [show (moved (live b) (prog b) κ s).table (live b L).req.prog = _ from tb _,
        show advance call (profile b X) (live b L).req.prog i (live b L).view (live b L).sent e = _ from
          advance_eq L.req.prog (hr _) i L.view L.sent e]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr Iff.rfl ?_ stop
      rw [map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o with
      | none => exact stop
      | some v =>
        refine (congrArg (· >>= _) (send_eq { L with view := v } _ hb i entry)).trans ?_
        dsimp only
        rw [map_bind, bind_map_left]
        refine congrArg _ (funext fun o => congrArg (fun u => pure (_, u)) ?_)
        exact set rfl kn.symm rfl rfl rfl (one i n (.live o.2)).symm jn.symm rfl rfl
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm
  | aside i n p y =>
    simp only [Void.named, serve_call, engine]
    cases h : s.runs i n with
    | live L =>
      rw [show (moved (live b) (prog b) κ s).runs i n = .live (live b L) by simp only [moved, h],
        show (moved (live b') (prog b') id s).runs i n = .live (live b' L) by simp only [moved, h]]
      dsimp only
      by_cases c : L.req.prog.target p = some i ∧ L.got p = none
      · rw [if_pos (by exact c), if_pos (by exact c)]
        refine congrArg (fun u => pure (_, u)) ?_
        exact set rfl kn.symm rfl rfl rfl (one i n (.live { live b' L with got := update L.got p (some y) })).symm jn.symm rfl rfl
      · rw [if_neg (by exact c), if_neg (by exact c)]
        refine congrArg (fun u => pure (_, u)) ?_
        exact set rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm
  | verdict i n y =>
    simp only [Void.named, serve_call, engine]
    cases h : s.runs i n with
    | live L =>
      rw [show (moved (live b) (prog b) κ s).runs i n = .live (live b L) by simp only [moved, h],
        show (moved (live b') (prog b') id s).runs i n = .live (live b' L) by simp only [moved, h]]
      dsimp only
      rw [show (moved (live b) (prog b) κ s).table (live b L).req.prog = _ from tb _, toward_eq L _ hb]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr Iff.rfl ?_ ?_ <;> refine congrArg (fun u => pure (_, u)) ?_
      · exact set rfl kn.symm rfl rfl rfl (one i n (.passed _ _)).symm jn.symm rfl rfl
      · exact set rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm

/-- **The engine reads only the sides of ties in the rings that Verdict tests.** -/
theorem law_eq {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    (real (profile b X)).law (A.via (Void.named κ)) = (real (profile b' X)).law A := by
  have side {b κ} (hb : ∀ ι, .odd ι.1 ∈ X.used → b ι = b' ι) (hκ : ∀ Q, κ (prog b Q) = prog b' Q)
      (hr : ∀ Q, X.read (prog b Q) = X.read (prog b' Q)) (t) :
      Prod.fst <$> (A.via (Void.named κ)).serve (engine (profile b X)) (begin t) =
        Prod.fst <$> A.serve (fun c s => engine (profile b' X) c (moved (live b') (prog b') id s)) (begin t) := by
    have := serve_abs (moved (live b) (prog b) κ) (fun c s => (engine_eq hb hκ hr c s).symm) A (begin t)
    rw [serve_via]
    exact (congrArg (Prod.fst <$> ·) this.symm).trans (Functor.map_map ..)
  have both (t) : Prod.fst <$> (A.via (Void.named κ)).serve (engine (profile b X)) (begin t) =
      Prod.fst <$> A.serve (engine (profile b' X)) (begin t) := by
    have := side (κ := id) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) t
    rw [funext named_id, via_self] at this
    exact (side hb hκ hr t).trans this.symm
  have law (Y : G.Profile) (A : Prog G.Call (Call.Ans G) α) : (real Y).law A = (unif G.Table).bind fun t =>
      (lawWith G.oracle.answer (Prod.fst <$> A.serve (engine Y) (begin t)) fun _ => none).map Prod.fst := by
    refine ext_mean fun φ => ?_
    rw [Env.mean_law, mean_bind]
    refine (mean_bind _ _ _).trans (mean_congr _ fun t _ => (mean_map _ _ _).trans ((mean_pure _ _).trans ?_))
    refine Eq.symm ((mean_map _ _ _).trans ((mean_lawWith_map ..).trans ?_))
    exact mean_lawWith_serve ..
  simp only [law, both]

end Sided

/-! ## The control -/

namespace Unused
variable (Z : Sizes)

/-- The setting with the moduli 1021 (`false`) and `q` (`true`). -/
abbrev G := Short.G Z
/-- The program and the profile in which all holders pick 1021. -/
abbrev good : (G Z).Program := Split.program Z fun _ => false
@[inherit_doc good] abbrev X : (G Z).Profile := Split.profile Z fun _ => false
/-- The sides of this program, with 1 in the tie modulo `q`. -/
def sides (ι : (G Z).Ties) : (G Z).Wire ((G Z).residue ι.1) := if ι.1 = false then (good Z).side ι else .public' 0 fun _ => 1
/-- The program and the profile with these sides. -/
def bad : (G Z).Program := { good Z with side := sides Z }
@[inherit_doc bad] abbrev Y : (G Z).Profile := Sided.profile (sides Z) (X Z)
/-- An honest plan. -/
def plan : (G Z).Plan := Split.plan Z (fun _ => false) (Classical.arbitrary _) ⟨0, by have := Z.many; omega⟩
/-- The environment runs one honest batch and asks if a holder has a result. -/
def honest : Prog (G Z).Call (Call.Ans (G Z)) Prop := (fun r => ∃ j out, r.2.2 j = some out) <$> (plan Z).run (X Z)
/-- The same environment, which names one table for all sides. -/
def attack : Prog (G Z).Call (Call.Ans (G Z)) Prop := (honest Z).via (Void.named (Sided.prog (good Z).side))

theorem linked : (bad Z).Linked := ⟨⟨0, by have := Z.many; omega⟩, mem_univ _⟩

theorem nobody : (bad Z).dealing true = ∅ := eq_empty_of_forall_notMem fun _ a => nomatch (Program.mem_dealing.1 a).2

theorem left_out : Ring3.odd true ∉ (Y Z).used := fun h => nomatch ((mem_filter.1 h).2 true rfl).choose_spec

theorem run_eq (h x named) : ∀ r, (bad Z).run h x named r = (good Z).run h x named r
  | 0 => rfl
  | r + 1 => by
    simp only [Program.run, run_eq h x named r]
    rfl

theorem gap_false (h e) : (bad Z).gap h e ⟨false, ()⟩ = (good Z).gap h e ⟨false, ()⟩ := by
  unfold Program.gap
  rw [show (bad Z).side ⟨false, ()⟩ = (good Z).side ⟨false, ()⟩ from if_pos rfl]
  rfl

theorem gap_true (h e) : (bad Z).gap h e ⟨true, ()⟩ = -1 := by
  have f (j l e) : (bad Z).factor j l ⟨true, ()⟩ e = 0 := show Split.factor Z (fun _ => false) true j = 0 from if_neg (by simp)
  unfold Program.gap
  rw [show (bad Z).side ⟨true, ()⟩ = .public' 0 fun _ => 1 from if_neg (by simp), wire_public,
    sum_eq_zero fun j _ => sum_eq_zero fun l _ => by rw [f, zero_mul]]
  exact zero_sub _

/-- A matching with the gap `-1` in the tie modulo `q`. -/
def matching (M : (G Z).Matching) : (G Z).Matching :=
  { M with gap := fun t x e s ι => if ι.1 = false then M.gap t x e s ι else -1 }

theorem gap_eq (h e) : (bad Z).gap h e = fun ι => if ι.1 = false then (good Z).gap h e ι else -1 := by
  funext ⟨m, ()⟩
  cases m
  exacts [(gap_false Z h e).trans (if_pos rfl).symm, (gap_true Z h e).trans (if_neg nofun).symm]

theorem placed {P : (G Z).Program} {k} (w : (G Z).Wire k) : P.Placed False w := ⟨fun _ c => c.elim, fun _ c => c.elim⟩

theorem shape : (cleared (bad Z)).Shape (Y Z) :=
  have s := Split.shape Z fun _ => false
  { s with
    sides := fun _ => placed Z _
    unused := fun _ ι b o h e => by
      rw [show (cleared (bad Z)).side ι = .public' (G Z).base 0 from if_pos b]
      exact wire_public _ _ _ _ _ _
    joins := Program.joins_alone rfl }

theorem others {M} (g : (good Z).Good M (X Z)) : GoodButUnused (bad Z) (matching Z M) (Y Z) := by
  refine ⟨shape Z, fun _ => placed Z _, pairsSeparate _ _ (fun _ a b _ _ h => ?_) fun _ _ _ => isUnit_one, fun _ _ _ c => c.elim,
    g.splits, g.ordered, g.unread, fun h h' x named r a b c => ?_, fun k => absurd (fun _ => trivial) k, fun l h x y e a b c => ?_⟩
  · have h : Short.pairs Z a = Short.pairs Z b := h
    cases a <;> cases b <;> first | exact Empty.elim ‹Empty› | simp_all [Short.pairs]
  · simp only [run_eq, gap_eq]
    intro k
    obtain ⟨u, v⟩ := g.cancels h h' x named r a b c k
    refine ⟨u, fun d => ?_⟩
    obtain ⟨v₁, v₂, -, v₄⟩ := v d
    exact ⟨v₁, by rw [v₂], fun _ => trivial, v₄⟩
  · rw [gap_eq, g.gaps l h x y e a b c]
    rfl

theorem rules : ∃ M, OkButUnused (Y Z) M := by
  obtain ⟨M, hM⟩ := (Split.split_ok Z fun _ => false).2.2.2.2.1
  refine ⟨fun _ => matching Z (M (good Z)), fun x y e => ?_, hM.two, hM.used, hM.rowed⟩
  cases e
  exact ⟨others Z (hM.good x _ rfl).1, (hM.good x _ rfl).2⟩

theorem no_pass (B : (G Z).Record) (t x e rid i g got y) (hB : B.req.prog = bad Z) (ok : B.Allows t x e) :
    (fun _ => False) (B.result t x rid i g got y) := by
  have tie := ok.2.2.2.2.2.2.1
  simp only [hB] at tie
  exact absurd ((gap_true Z _ _).symm.trans (congrFun (tie (linked Z)) ⟨true, ()⟩)) (by decide : (-1 : ZMod q) ≠ 0)

theorem ideal (M t) : Always (Y Z) M (attack Z) (first t, fun _ => none) fun a _ => ¬ a :=
  always_named (A := honest Z) (Always.bind ((always_run (J := Only (bad Z) fun _ => False)
    (fun _ _ _ _ => Only.step (fun _ _ e => by cases e; rfl) (no_pass Z)) (fun _ h => h.2) _ _
    ⟨fun _ _ k => (by cases k), fun _ _ _ k => (by cases k)⟩).mono fun _ _ h ⟨j, out, e⟩ => h j out e))

theorem real : mean ((Setting.real (Y Z)).law (attack Z)) (fun a => ind (¬ a)) ≤ (good Z).nodeChance := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Z.corrupt := by
    by_contra! all
    have := card_le_card (show (univ : Finset (Fin Z.N)) ⊆ Z.plus.1 from fun j _ => Z.within (all j))
    rw [card_fin, Z.plus.2] at this
    have := Z.many
    omega
  have e := Sided.law_eq (X := X Z) (b := sides Z) (b' := (good Z).side) (κ := Sided.prog (good Z).side)
    (fun ι h => if_pos ((mem_filter.1 h).2 ι.1 rfl).choose_spec) (fun _ => rfl) (fun _ => rfl) (honest Z)
  rw [attack, e]
  change mean ((Setting.real (X Z)).law (honest Z)) _ ≤ _
  rw [honest, Env.law_map, mean_map]
  refine le_trans ?_ (Split.split_passes Z _ (Classical.arbitrary _) ⟨0, by have := Z.many; omega⟩)
  refine mean_ind_mono _ fun r _ h k => h ?_
  obtain ⟨out, ho⟩ := Option.isSome_iff_exists.1 (k j ⟨mem_univ _, hj⟩)
  exact ⟨j, out, ho⟩

theorem node : (good Z).nodeChance = 6 * (15 / 2 ^ 256) := by
  unfold Program.nodeChance
  rw [Fintype.sum_eq_single Ring3.two fun c hc => by rw [show (good Z).blocks c = [] from if_neg hc]; simp,
    show (good Z).blocks .two = List.replicate 6 8 from if_pos rfl, show residues ((G Z).ring .two).Λ = 2 ^ 256 from (Short.paired Z).two]
  norm_num

theorem small : ∃ N : Counts, N.Bound (attack Z) ∧ N.Capped (Y Z) := by
  have s := Split.shape Z fun _ => false
  have c : (good Z).last ≤ 12 := by
    have : (good Z).height ≤ 6 := Finset.sup_le fun c _ => (s.blocks c).1
    have : (good Z).depth = 5 := rfl
    rw [Program.last_eq_closing rfl]
    unfold Program.closing
    split_ifs <;> omega
  have n : Fintype.card (Fin Z.N) ≤ 255 := (Fintype.card_fin _).trans_le Z.few
  have a : (plan Z).calls ≤ 2 ^ 27 := by
    change 2 + Fintype.card ((s : Bool) × Empty) + Fintype.card (Fin Z.N) * (4 + Fintype.card Bool) +
      ((good Z).last + 1) * ((Fintype.card (Fin Z.N) + 1) * (2 + Fintype.card (Fin Z.N) * parts 11)) ≤ _
    rw [show parts 11 = 66 from rfl, @Fintype.card_eq_zero _ _ ⟨fun c => c.2.elim⟩, Fintype.card_bool]
    calc _ ≤ 2 + 0 + 255 * (4 + 2) + (12 + 1) * ((255 + 1) * (2 + 255 * 66)) := by gcongr
      _ ≤ _ := by norm_num
  have k {c} : (honest Z).Calls c (plan Z).calls := .map (Proof.Honest.run_calls s)
  refine ⟨⟨_, _, _, _, 1⟩, bound_named ⟨k, k, k, k, Proof.Game.Layer.few_map _ Proof.Honest.run_names⟩, ?_, by norm_num,
    a.trans (by norm_num), a.trans (by norm_num), Z.few.trans (by norm_num)⟩
  change (plan Z).calls + (2 + (Fintype.card (Fin Z.N) + 1) * parts 11) * (plan Z).calls ≤ _
  rw [show parts 11 = 66 from rfl]
  calc _ ≤ 2 ^ 27 + (2 + (255 + 1) * 66) * 2 ^ 27 := by gcongr
    _ ≤ _ := by norm_num

/-- **The rule on ties of a modulus that nobody runs is needed.** At the sizes with two moduli, the program has a link, nobody runs the sums
of `q`, the profile leaves the ring of `q` out of Verdict, the tie modulo `q` has the side 1, and all other rules hold. Some holder gets a result
in the engine but for `2⁻²⁴⁹`, and never in any use of the functionality under any matching, at capped counts for which the bound is under
`2⁻¹²⁰`. -/
theorem control : (G Z).Ok ∧ (G Z).Paired 256 ∧ (G Z).Rings 256 (Y Z).used ∧ (∀ x, ∃ y, (Y Z).parse x = some y ∧ y.prog = bad Z) ∧
    (bad Z).Linked ∧ (G Z).modulus true = .large 9 ∧ (bad Z).dealing true = ∅ ∧ .odd true ∉ (Y Z).used ∧
    (∀ o h e, (bad Z).wire ((bad Z).side ⟨true, ()⟩) o h e = 1) ∧ (∃ M, OkButUnused (Y Z) M) ∧
    1 - .ofReal (1 / 2 ^ 249) ≤ (Setting.real (Y Z)).law (attack Z) True ∧
    (∀ M (S : Use (G Z)), (idealWith (Y Z) M S).law (attack Z) True = 0) ∧
    ∃ N : Counts, N.Bound (attack Z) ∧ N.Capped (Y Z) ∧ bound (Y Z) N (q ^ 11) 1 < 1 / 2 ^ 120 := by
  obtain ⟨N, b, cap⟩ := small Z
  obtain ⟨M, hM⟩ := rules Z
  have rings : (G Z).Rings 256 (Y Z).used := ⟨.inl rfl, fun r => r.elim⟩
  refine ⟨Short.ok Z, Short.paired Z, rings, fun _ => ⟨_, rfl, rfl⟩, linked Z, rfl, nobody Z, left_out Z, fun o h e => ?_, ⟨M, hM⟩,
    ?_, fun M => never (ideal Z M), N, b, cap, Proof.whole_paired (Short.paired Z) (Proof.rings_mono hM.rowed rings) cap⟩
  · rw [show (bad Z).side ⟨true, ()⟩ = .public' 0 fun _ => 1 from if_neg (by simp), wire_public]
    rfl
  · have few : (6 * (15 / 2 ^ 256) : ℝ≥0∞) ≤ .ofReal (1 / 2 ^ 249) := by
      rw [show (6 * (15 / 2 ^ 256) : ℝ≥0∞) = .ofReal (90 / 2 ^ 256) by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc]; norm_num]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    rw [← mean_ind_true, tsub_le_iff_right, ← mean_ind_add_not ((Setting.real (Y Z)).law (attack Z)) id]
    exact add_le_add_right ((real Z).trans ((node Z).trans_le few)) _

/-- The claim at the sizes with two moduli fails without the rule. The attack is that of `control`, on a profile that leaves the ring of `q` out
of Verdict. No attack is shown on a profile that tests this ring. -/
theorem atSize_fails : ¬ AtSizeUnused := fun k => by
  have Z : Sizes := ⟨3, 1, le_rfl, le_rfl, by norm_num, {0}, ⟨{0}, rfl⟩, Subset.rfl⟩
  obtain ⟨ok, paired, rings, -, -, -, -, -, -, ⟨M, hM⟩, re, id, N, b, cap, -⟩ := control Z
  have a := k _ ok (Y Z) M hM 256 paired rings _ (attack Z) N b cap
  have c := abs_apply_sub_le ((Setting.real (Y Z)).law (attack Z)) ((Setting.ideal (Y Z) M).law (attack Z)) True
  rw [← idealWith_own, id, idealWith_own, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at c
  have d := ENNReal.toReal_mono (PMF.apply_ne_top _ _) re
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (by norm_num)) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at d
  have := (d.trans c).trans_lt a
  norm_num at this

/-- The theorem fails without the rule, by the same attack on the same profile. -/
theorem fails : ¬ RealizesUnused := fun k => atSize_fails fun G _ ok X M hX l s r α A N hN cap =>
  (k G ok X M hX (q ^ 11) 1 (by norm_num) (Proof.least_paired s r) (.inl rfl) α A N hN).trans_lt
    (Proof.whole_paired s (Proof.rings_mono hX.rowed r) cap)

end Unused
end SeedEngine.Witness
