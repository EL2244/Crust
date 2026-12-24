import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRoundTwin
/-! # What a helper sends, and the end of a round -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω ω₁ : Table c.p lock} {k k' : Notes c} {T : Tab c} {C C' : Cells c} {t t' : Trace c} {e : Entry c} {n : ℕ}
  {w : Where c} {B B' : Back c} {τ : Bool} {α : Type} {pk : Rho × Vec 6 Fq} {s s' : Rec c}

/-- The moves of a batch process that ask no oracle. -/
def round_loud : Move c.p lock → Bool
  | .pass (.inl _) | .take (.inl _) .. | .shown (.inl _) _ | .lists (.inl _) _ | .deal (.inl _) _ | .send (.inl _) | .echo (.inl _) => false
  | _ => true
theorem round_asks {mv : Move c.p lock} (h : round_loud mv = false) :
    AsksOnly (fun _ => False) (answer H GyreHelped.expand slots ω mv s : Host c _) := by
  have key (m : ℕ) (nt : ∀ p, mv ≠ .toss p) : AsksOnly (fun _ => False)
      (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv (.inl m) s : Host c _) := by
    unfold procStep
    dsimp only
    split
    · split
      · refine AsksOnly.map _ ?_
        unfold stepPlan
        dsimp only
        split
        · trivial
        split <;> first | trivial | exact absurd rfl (nt _)
      · trivial
    · trivial
  cases mv with
  | pass p | send p | echo p | shown p _ | lists p _ | deal p _ | take p _ _ => rcases p with p | p; exacts [key p fun _ => nofun, nomatch h]
  | _ => cases h
theorem round_silent {p : Moves c α} (no : p.Calls round_loud 0) {a} (h : Go D.u τ (serveT (back ω w) p B) t (a, B') t') :
    B'.T = B.T ∧ B'.C = B.C ∧ t' = t := by
  induction p generalizing B t with
  | ret b => obtain ⟨-, rfl, rfl⟩ := serves_pure.1 h; exact ⟨rfl, rfl, rfl⟩
  | draw l f ih => obtain ⟨v, h⟩ := serves_draw.1 h; exact ih v (no v) h
  | ask mv f ih =>
    obtain ⟨v, B₁, t₁, h1, h2⟩ := serves_ask.1 h
    have q : round_loud mv = false := by have := no.1; cases e : round_loud mv <;> simp_all
    obtain ⟨e1, g⟩ := (go_back (by cases mv <;> first | rfl | cases q) (by cases mv <;> first | rfl | cases q)).1 h1
    obtain ⟨e2, e3⟩ := cached_keep (fun T x => T = B.T ∧ x = t) (fun _ _ _ _ _ f => f.elim) (round_asks q) ⟨rfl, rfl⟩ g
    obtain ⟨f1, f2, f3⟩ := ih v (by simpa [q] using no.2 v) h2
    exact ⟨f1.trans e2, f2.trans e1, f3.trans e3⟩
theorem round_third {p : Moves c α} (no : p.Calls round_loud 0) : p.Calls third 0 :=
  Prog.Calls.of_le (fun mv h => by cases mv <;> first | rfl | cases h) no
theorem round_speak_calls (O key) : (Play.speak O key n e).Calls round_loud 0 := by
  unfold Play.speak
  dsimp only
  split <;> (try split) <;>
    first
    | trivial
    | exact quiet_seq rfl fun _ => trivial
    | exact quiet_seq rfl fun _ => by split <;> first | trivial | exact quiet_seq rfl fun _ => trivial
theorem round_hear_calls (O key kb b) : (Play.hear O key n e kb b).Calls round_loud 0 := by
  have tk (e : Entry c) (v) : (e.taken O key n v).Calls round_loud 0 := quiet_seq rfl fun _ => trivial
  unfold Play.hear
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | trivial
    | exact (tk _ _).map
    | exact quiet_seq rfl fun _ => trivial
    | exact quiet_seq rfl fun _ => (tk _ _).map

/-- Streams come from the list of an entry's corrupt peers alone. -/
theorem round_values {l : List (Point × Bool)} (h : ∀ z ∈ l, ∃ x, z.1 = .mac x) (x d) :
    (oraclesOf (update (D.fetched e.r (bought D.zero e ++ l)) (.dig x) d)).values = (D.cor e).values ∧
    (oraclesOf (D.fetched e.r (bought D.zero e ++ l))).values = (D.cor e).values := by
  have one (z) : D.fetched e.r (bought D.zero e ++ l) (.val z) = D.fetched e.r (bought D.zero e) (.val z) := by
    have no (o) : (Point.val z, o) ∉ l := fun m => by obtain ⟨_, q⟩ := h _ m; cases q
    by_cases m : (Point.val z, false) ∈ bought D.zero e
    · rw [fetched_hit m fun o ho => (round_bought ho).1, fetched_hit (List.mem_append_left _ m) fun o ho =>
        (List.mem_append.1 ho).elim (fun ho => (round_bought ho).1) fun ho => absurd ho (no o)]
    · have m' (o) : (Point.val z, o) ∉ bought D.zero e := fun ho => m ((round_bought ho).1 ▸ ho)
      rw [fetched_miss m', fetched_miss fun o ho => (List.mem_append.1 ho).elim (m' o) (no o)]
  constructor <;> funext a p i <;> simp only [oraclesOf, Lot.cor, one]
  rw [update_of_ne (by simp), one]
/-- A MAC that was fetched is the crate's. -/
theorem round_mac (S : D.Sound) (hj : e.j ∉ c.Ch) {st out} {P : List (Fin c.M)} {b} (hb : b ∈ P) (ne : b ≠ e.j) (A) {O : Oracles}
    (hO : O.short = (oraclesOf (D.fetched e.r (bought D.zero e ++ P.map (echoAt D.zero e st out)))).short) :
    let x := if out then e.j else b
    let y := if out then b else e.j
    e.y.mac D.O (e.part D.key A) x y st = e.y.mac O (e.part D.zero A) x y st := by
  intro x y
  have peer : (if x = e.j then y else x) = b := by cases out <;> simp [x, y, ne]
  have two : e.y.mac O (e.part D.zero A) x y st =
      ofFn (D.fetched e.r (bought D.zero e ++ P.map (echoAt D.zero e st out)) (echoAt D.zero e st out b).1 : Fin 32 → Fin 256) := by
    unfold Helper.mac
    rw [show (if x = (e.part D.zero A).me then y else x) = b from peer, hO]; rfl
  rw [two]
  rw [fetched_hit (own := decide (b ∉ c.Ch)) (List.mem_append_right _ (List.mem_map.2 ⟨b, hb, rfl⟩)) fun o ho => ?_]
  · unfold Helper.mac
    rw [show (if x = (e.part D.key A).me then y else x) = b from peer]
    refine congrArg ofFn ?_
    by_cases bad : b ∈ c.Ch
    · rw [if_neg (by simpa using bad)]
      show D.u (.mac (_, [ofFn (D.key e.r (.inl e.j) (.inl b)), _, _, _, _, _])) = _
      rw [S.bad e.r (.inl e.j) (.inl b) (.inr bad)]; rfl
    · rw [if_pos (by simpa using bad)]
      have num (a : Fin c.M) : number (le 4 a.val) = a := by rw [number_le, Nat.mod_eq_of_lt (by have := helper_lt a; omega)]
      have hx : x ∉ c.Ch ∧ y ∉ c.Ch := by cases out <;> simp [x, y, bad, hj]
      have := S.hid e.r (echoAt D.zero e st out b).1 (.inl x) (.inl y) (by
        simp only [echoAt, Point.inp, pairOf]
        rw [if_neg (by decide), if_pos trivial]
        simp only [List.getD_cons_succ, List.getD_cons_zero, num, Fin.is_lt, _root_.dite_true, Fin.eta, x, y]
        rfl) hx.1 hx.2
      have ek : D.key e.r (.inl x) (.inl y) = D.key e.r (.inl e.j) (.inl b) := by
        cases out
        exacts [S.symm _ _ _ bad hj, rfl]
      rw [ek] at this
      exact (eq_of_heq this).symm
  · rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨-, _, q⟩ := round_bought ho; cases q
    · obtain ⟨a, -, q⟩ := List.mem_map.1 ho
      simp only [echoAt, Prod.mk.injEq, Point.mac.injEq, List.cons.injEq] at q
      obtain rfl : a = b := by
        cases out
        · exact Fin.ext (le4_inj (helper_lt _) (helper_lt _) q.1.2.2.2.1)
        · exact Fin.ext (le4_inj (helper_lt _) (helper_lt _) q.1.2.2.2.2.1)
      exact q.2.symm
theorem round_speak_keeps {g : Geometry} {β : Type} {O} {p : Part g β} {y y' : Helper g} {v} (h : y.speak O p = .ok (v, y')) :
    y'.dg = y.dg ∧ (y'.view = y.view ∨ y'.view = y.view ++ [.dealt]) := by
  unfold Helper.speak at h
  split at h
  · split_ifs at h; cases h; exact ⟨rfl, .inr rfl⟩
  all_goals cases h <;> exact ⟨rfl, .inl rfl⟩

/-- What the helper sends: the process follows, and so does the specification under the crate's oracles. -/
def Told (D : Lot c) (ω : Table c.p lock) (n : ℕ) (pk : Rho × Vec 6 Fq) (s s' : Rec c) (e : Entry c) :
    Except Abort (Bytes × Entry c × Bool) → Prop
  | .ok (v, e', made) => ∃ y' own, e' = { e with y := y', own := own } ∧ y'.rid = e.y.rid ∧ y'.dg = e.y.dg ∧
      (y'.view = e.y.view ∨ y'.view = e.y.view ++ [.dealt]) ∧
      (y'.stage = e.y.stage ∨ y'.stage = .passed ∧ (nodeOf (D.cor e) D.zero ω pk e').Passed) ∧ Up (D.cor e) D.zero ω n pk s' e' ∧
      Moved n s s' (if made then [(e.j, .echo e.rid y'.view)] else []) ∧ (∀ x f, nodeOf (D.cor e) D.zero ω pk e' = .list x f → own = x.map (·.1)) ∧
      ((∃ f, nodeOf (D.cor e) D.zero ω pk e' = .echo f) → made = true) ∧
      (D.Sound → Feeds D ω e → e.y.speak D.O (partOf D.key pk e) = .ok (v, y'))
  | .error a => s' = s ∧ (D.Sound → Feeds D ω e → e.y.speak D.O (partOf D.key pk e) = .error a)
/-- The MACs that `speak` fetches. -/
def round_out (D : Lot c) (e : Entry c) : List (Point × Bool) := match e.blank blank D.zero with
  | .deal _ _ (.echo _) => if 2 ^ 28 < e.y.pairs then [] else ((List.finRange c.M).filter (· ≠ e.j)).map (echoAt D.zero e 0 true)
  | .echo f => ((List.finRange c.M).filter (· ≠ e.j)).map (echoAt D.zero e (e.y.echoStage (.echo f)) true)
  | _ => []
theorem round_out_macs : ∀ z ∈ round_out D e, ∃ x, z.1 = .mac x := by
  intro z hz
  unfold round_out at hz
  split at hz <;> (try split_ifs at hz) <;> first | (cases hz; done) | (obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; exact ⟨_, rfl⟩)
attribute [local irreducible] Helper.node Proc.signAt base in
theorem round_real {O O' : Oracles} (u : Up O D.zero ω₁ n pk s e) (hv : O.values = (D.cor e).values) (sv : Serves O D.zero ω₁ n e O')
    (sh : O'.short = (oraclesOf (D.fetched e.r (bought D.zero e ++ round_out D e))).short) (S : D.Sound) (F : Feeds D ω₁ e) :
    e.y.speak D.O (partOf D.key pk e) = e.y.speak O' (partOf D.zero pk e) := by
  obtain ⟨hj, hc⟩ := counted_of u.reach u.proc
  have tw := F.twin sv hv (GyreHelped.expand pk.1)
  have nd : e.y.node D.O (partOf D.key pk e) = nodeOf O D.zero ω₁ pk e := tw.node.trans (u.node sv)
  have sk := node_skel' (O := O) (key := D.zero) (ω := ω₁) (pk := pk) e
  have lk := sk.trans (blank_skel (O := blank) (key := D.zero) e).symm
  rw [← nd] at sk lk
  refine tw.speak ⟨fun r a f hn => u.deals ▸ skel_deals (by rw [← sk, hn]; rfl), fun hn => skel_takes (c := c) (t := e.t) fun q =>
    hn (Plan.map_eq_stop (sk.trans q))⟩ fun st hs j hne => ?_
  have el : round_out D e = ((List.finRange c.M).filter (· ≠ e.j)).map (echoAt D.zero e st true) := by
    unfold round_out
    rcases hs with ⟨r, a, f, hn, rfl, small⟩ | ⟨f, hn, rfl⟩
    · rw [hn] at lk
      obtain ⟨x, hb, hx⟩ := Plan.map_eq_deal lk.symm
      obtain ⟨z, rfl, -⟩ := Plan.map_eq_echo hx.symm
      rw [hb]; exact if_neg small
    · have st := stage_like e.y lk
      rw [hn] at lk st
      obtain ⟨x, hb, -⟩ := Plan.map_eq_echo lk.symm
      rw [hb] at st ⊢
      rw [st]
  rw [el] at sh
  exact round_mac (st := st) (out := true) S hj (P := (List.finRange c.M).filter (· ≠ e.j)) (b := j)
    (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true hne⟩) hne (GyreHelped.expand pk.1) sh
attribute [local irreducible] Helper.node Proc.signAt base Helper.speak in
theorem round_told {O : Oracles} (hO : O = oraclesOf (D.fetched e.r (bought D.zero e ++ round_out D e))) (u : Up (D.cor e) D.zero ω₁ n pk s e)
    {g r} (did : Did g ω₁ T (Play.speak O D.zero n e) s r s') : Told D ω₁ n pk s s' e r := by
  have hv : O.values = (D.cor e).values := hO ▸ (round_values (D := D) (e := e) round_out_macs ([], []) 0).2
  obtain ⟨hj, hc⟩ := counted_of u.reach u.proc
  have u' := round_up hv.symm u
  have sv := serves_base (O := O) (key := D.zero) (ω := ω₁) (n := n) hj
  have sh : (base O D.zero ω₁ n e).short = O.short := by unfold base; exact foldl_short _ _
  have real := round_real u' hv sv (sh.trans (congrArg _ hO))
  have sp := speak_spec u' did
  rcases r with a | ⟨v, e', made⟩
  · exact ⟨sp.1, fun S F => (real S F).trans (sp.2 _ sv)⟩
  · obtain ⟨y', own, rfl, f1, f2, f3, f4, f5, f6, f7⟩ := sp
    obtain ⟨g1, g2⟩ := round_speak_keeps (f7 _ sv sh)
    rw [round_nodeOf hv] at f2 f5 f6
    exact ⟨y', own, rfl, f1, g1, g2, f2, round_up hv f3, f4, f5, f6, fun S F => (real S F).trans (f7 _ sv sh)⟩
theorem round_speak (sol : Solid ω B) {r} (h : Go D.u τ (serveT (serve ω w) (speak D.zero n e) B) t (r, B') t') :
    B'.T = B.T ∧ B'.C = B.C ∧ Grows t t' ∧ Solid ω B' ∧ ∀ C' pk, B.C.Le C' → Up (D.cor e) D.zero (tableOf ω C') n pk B.s e →
      Told D (tableOf ω C') n pk B.s B'.s e r := by
  change Go D.u τ (serveT (serve ω w) (fetch e.r (bought D.zero e ++ round_out D e) >>= fun F =>
    moves (Play.speak (oraclesOf F) D.zero n e)) B) t (r, B') t' at h
  obtain ⟨F, B₁, t₁, h1, h2⟩ := serves_bind.1 h
  obtain ⟨rfl, rfl, gr⟩ := go_fetch h1
  rw [go_moves] at h2
  obtain ⟨e1, e2, rfl⟩ := round_silent (round_speak_calls _ _) h2
  obtain ⟨sol', -, -, did⟩ := did_moves (round_third (round_speak_calls _ _)) sol h2
  exact ⟨e1, e2, gr, sol', fun C' pk le u => round_told rfl u (did 0 B'.T C' (.refl _) (e2 ▸ le))⟩
end Refine.GyreHelpedBatch.Play.Hashed
