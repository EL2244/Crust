import RobustTables.Proof.Joined.Whole.RanStays
import RobustTables.Proof.Joined.Whole.Holdings
import RobustTables.Proof.Both.KeepsTurn
import RobustTables.Proof.Both.RowsHand
import RobustTables.Proof.Chain.Over.Own

/-! # Steps of a run: the seats of tallies, own points, and the pass -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Both.Turning (Lasts)
open RobustTables.Chain.Onto.Values (Alike)
variable {Z : Setup E J} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J} {j : p.Party} {b : Name} {ε : ℝ}
namespace Running

/-! ## The tools -/
variable (a) in
/-- The functions of the holders and of the run. -/
def plain : Both.Under J.toJoint C | .inl z => a.low z | .inr z => a.links z
theorem hall_act (x : (J.R.tallying C).commits.Act (J.R.tallying C).Own) (u : Seats J.toJoint C) (e : Eng E) : lawWith (hall Z a) (Course.tool (.inr x)) (u, e) =
    (lawWith (Both.Turning.tooling (Z.w, Z.t) (plain a)) (Course.tool (.inr x)) u).map fun r => (r.1, r.2, e) := by
  rw [Both.Turning.law_act]
  exact lawWith_call (hall Z a) (.inr (.inr x)) (u, e)
theorem mem_commit {κ j fr d} {u : Seats J.toJoint C} {e r} (hr : r ∈ (lawWith (hall Z a) (Course.tool (.inr (.commit κ j fr d))) (u, e)).support) :
    r.2.2 = e ∧ Lasts u r.2.1 ∧ (r.1 ≠ none → ∃ x, r.2.1.1.seat κ j = some x ∧ x.m = Tallying.real Z.t (.enter κ j fr d)) := by
  rw [hall_act] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨rfl, Both.Turning.mem_commit hy⟩
theorem mem_root {κ j ρ} {u : Seats J.toJoint C} {e r} (hr : r ∈ (lawWith (hall Z a) (Course.tool (.inr (.root κ j ρ))) (u, e)).support) :
    r.2.2 = e ∧ Lasts u r.2.1 ∧ ∀ y, r.1 = some y → ∃ x, u.1.seat κ j = some x ∧ y.1 = x.m := by
  rw [hall_act] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨rfl, Both.Turning.mem_root hy⟩
theorem mem_list {κ j l} {u : Seats J.toJoint C} {e r} (hr : r ∈ (lawWith (hall Z a) (Course.tool (.inr (.list κ j l))) (u, e)).support) : r.2.2 = e ∧ Lasts u r.2.1 := by
  rw [hall_act] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨rfl, Both.Turning.mem_list hy⟩

/-! ## Own points -/
/-- Equal points of the nonces give equal messages and entries. -/
theorem same_ground {key : Key} {k o r} {m m' : Mine F} (h : ∀ n ∈ Y.firm.attempts b, (m (some (.attempt n))).x₁ = (m' (some (.attempt n))).x₁ ∧
    (m (some (.attempt n))).x₂ = (m' (some (.attempt n))).x₂) (u : J.R.Sight) :
    u.sending C {j} (Chain.ground C' key k o r m j) b j = u.sending C {j} (Chain.ground C' key k o r m' j) b j ∧
      Chain.entering (C := C) C' u (Chain.ground C' key k o r m j) b j = Chain.entering C' u (Chain.ground C' key k o r m' j) b j := by
  have e : Alike {j} {j} (Chain.ground (R := J.R) C' key k o r m j) (Chain.ground C' key k o r m' j) b j := by
    refine ⟨rfl, fun n hn => ?_, fun _ _ => rfl, rfl, fun _ => rfl⟩
    simp only [Course.Ground.nonce, Chain.ground, (h n hn).1, (h n hn).2]
  unfold Course.Sight.sending Chain.entering
  rw [e.terms, e.tested]
  exact ⟨rfl, rfl⟩
/-- A step on a batch is refused, or runs for a party that is ready, on a ground that gives the messages of its description. -/
theorem onOwn_cases (good : Good Z ε) (k : Kept Z a s L) (j : p.Party) (b : Name) :
    (∀ (β : Type) (no : β) f u, lawWith (hall Z a) (Chain.onOwn (C' := C') Z.key s.1.1.home s.1.1.track j b no f) u = .pure (no, u)) ∨
    ∃ G ∈ groundOf Z a s L j b, ∃ G', s.1.1.home.front.stage j b = .ready ∧
      (∀ u : J.R.Sight, u.sending C {j} G' b j = u.sending C {j} G b j ∧ Chain.entering (C := C) C' u G' b j = Chain.entering C' u G b j) ∧
      ∀ (β : Type) (no : β) f u, lawWith (hall Z a) (Chain.onOwn (C' := C') Z.key s.1.1.home s.1.1.track j b no f) u = lawWith (hall Z a) (f G') u := by
  rcases hk : s.1.1.track.known with _ | n
  · exact .inl fun _ _ _ _ => by rw [hall_onOwn, hk]
  rcases ho : s.1.1.track.offers b with _ | o
  · exact .inl fun _ _ _ _ => by rw [hall_onOwn, hk, ho]
  by_cases c : Chain.Runs s.1.1.home j b
  swap
  · exact .inl fun _ _ _ _ => by rw [hall_onOwn, hk, ho]; exact if_neg c
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (k.own.ready j b (.inl c.1))
  have made {i} (hi : i ∈ Y.firm.attempts b) : .attempt i ∈ s.1.1.home.has j ↔ d.order.Makes Y d.rid (.attempt i) := by
    refine (k.ties.has j _).trans ⟨fun ⟨b', d', e, made'⟩ => ?_, fun made' => ⟨b, d, hd, made'⟩⟩
    obtain rfl : b = b' := (Rowing.batch_of good.tied.joined.fine.ok hi).symm.trans ((Holding'.at_iff good k.own e _).1 (made'.imp fun _ z => z.1))
    exact Option.some.inj (e.symm.trans hd) ▸ made'
  refine .inr ⟨_, mem_ground.2 ⟨n, o, d, hk, ho, hd, rfl⟩, Chain.ground C' Z.key n o
    (fun n => if n ∈ Y.firm.attempts b ∧ d.order.Makes Y d.rid (.attempt n) then pieceOf a L n else 0) (Chain.readPoints s.1.1.home j) j, c.1, same_ground fun i hi => ?_, fun _ _ _ _ => ?_⟩
  · have at' := Rowing.batch_of good.tied.joined.fine.ok hi
    by_cases w : .attempt i ∈ s.1.1.home.has j
    · rw [show Chain.readPoints s.1.1.home j (some (.attempt i)) = _ from if_pos fun z hz => Option.some.inj hz ▸ w, ← (k.own.kept j b d hd).2.2.2.2.2 (.attempt i) at']
      exact ⟨rfl, rfl⟩
    · have h := (Holding'.at_iff good k.own hd _).2 at'
      have no : ¬ h.choose.val < d.order.nonces := fun lt => w ((made hi).2 ⟨_, h.choose_spec, lt⟩)
      rw [show Chain.readPoints s.1.1.home j (some (.attempt i)) = {} from if_neg fun z => w (z _ rfl)]
      simp only [heldOf, learn, dif_pos h, owned, Told.result, Request.program, Request.out, no, false_and, if_false, Option.map_none, Option.getD_none, map_zero]
      exact ⟨rfl, rfl⟩
  · rw [hall_onOwn, hk, ho]
    simp only [if_pos c, k.ties.pieces]
    congr 3
    funext i
    by_cases hi : i ∈ Y.firm.attempts b
    · simp only [Chain.readPieces, hi, made hi, true_and, if_true]
    · simp only [Chain.readPieces, hi, false_and, if_false, ite_self]

/-! ## States -/
/-- The state after a step with no pass. -/
abbrev amid (s : Inside E J.toJoint) (T : J.R.Track) (u : Seats J.toJoint C) : Inside E J.toJoint := (({ s.1.1 with track := T }, u), s.2)
theorem own_amid (h : Own Z a s L) {T u kn of K} (lift : ∀ i n, Lifted a s.1.1 L i n → Lifted a (amid s T u).1.1 { L with known := kn, offers := of, records := K } i n) :
    Own Z a (amid s T u) { L with known := kn, offers := of, records := K } :=
  ⟨h.dealt, h.kept, h.ready, fun i n e => lift i n (h.passed i n e), fun i y e => ⟨(h.marks i y e).1, fun n c => lift _ _ ((h.marks i y e).2 n c)⟩,
    fun i c e => by have := h.said i c e; cases c <;> exact this⟩
theorem grew_amid {T u K} (hk : T.known = s.1.1.track.known) (ho : T.offers = s.1.1.track.offers) : Grew s L (amid s T u) { L with records := K } :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => hk, fun n _ => congrFun ho n, fun _ _ _ => rfl⟩
theorem note_pass (G : Y.firm.Front) (K) (i n) : (G.note ∅ (.pass j b K)).stage i n = G.stage i n ∨
    i = j ∧ n = b ∧ (G.note ∅ (.pass j b K)).stage i n = .passed := by
  simp only [Front.note]
  split_ifs
  · by_cases c : i = j ∧ n = b
    · exact .inr ⟨c.1, c.2, (Both.Turning.twice ..).trans (if_pos c)⟩
    · exact .inl ((Both.Turning.twice ..).trans (if_neg c))
  · exact .inl rfl
/-- The pass keeps the invariants. -/
theorem kept_pass (rear : RearStays) (good : Good Z ε) (k : Kept Z a s L) {u r} (run : s.1.1.track.runs j b = some (u, .over)) (record : L.records j b = some r)
    (now : u = r.now) (ready : s.1.1.home.front.stage j b = .ready) (won : Prop) :
    Kept Z a (({ s.1.1 with home := passedHome a s.1.1.home j b u, split := won }, s.1.2), s.2) L := by
  have ok := good.tied.joined.fine.ok
  set h := passedHome a s.1.1.home j b u with hh
  have other {i} (c : i ≠ j) : h.mine i = s.1.1.home.mine i := update_of_ne c ..
  have mine (y) : h.mine j y = match y with
      | some (.attempt n) => if n ∈ Y.firm.attempts b then
          { s.1.1.home.mine j (some (.attempt n)) with second := fun c _ => lifted (pieceOf a L n) (r.now.first.1 n) c j } else s.1.1.home.mine j (some (.attempt n))
      | y => s.1.1.home.mine j y := by
    simp only [hh, passedHome, update_self, k.ties.pieces, now]
    rcases y with _ | _ | _ | _ <;> rfl
  have first (i) : h.mine i none = s.1.1.home.mine i none := by
    by_cases c : i = j
    · subst c; exact mine none
    · rw [other c]
  have rest (i y) : bare (h.mine i (some y)) = bare (s.1.1.home.mine i (some y)) := by
    by_cases c : i = j
    swap
    · rw [other c]
    subst c
    rw [mine]
    rcases y with n | _ | _ <;> try rfl
    dsimp only
    split_ifs <;> rfl
  have new : Lifted a { s.1.1 with home := h, split := won } L j b := ⟨⟨u, run⟩, r, record, fun n hn => by
    show (h.mine j _).second = _
    rw [mine]; simp only [if_pos hn]⟩
  have lift (i n) (e : Lifted a s.1.1 L i n) : Lifted a { s.1.1 with home := h, split := won } L i n := by
    by_cases c : i = j ∧ n = b
    · rw [c.1, c.2]; exact new
    obtain ⟨c₁, t, c₂, c₃⟩ := e
    refine ⟨c₁, t, c₂, fun m hm => .trans ?_ (c₃ m hm)⟩
    show (h.mine i _).second = _
    by_cases d : i = j
    · subst d
      rw [mine]
      simp only [if_neg fun z => c ⟨rfl, (Rowing.batch_of ok hm).symm.trans (Rowing.batch_of ok z)⟩]
    · rw [other d]
  refine ⟨k.engine, ⟨k.ties.fixed, k.ties.salts, k.ties.runs, k.ties.known, k.ties.offers, k.ties.takers, k.ties.set, k.ties.named, k.ties.keyed, k.ties.dealt, k.ties.has⟩,
    ⟨fun m e => ⟨(k.own.dealt m e).1, fun i => (first i).trans ((k.own.dealt m e).2 i)⟩, fun i n d e => ?_, fun i n e => ?_, fun i n e => ?_,
      fun i y e => ⟨(k.own.marks i y e).1, fun n c => lift _ _ ((k.own.marks i y e).2 n c)⟩, fun i c e => by have := k.own.said i c e; cases c <;> exact this⟩,
    (rear _ _ _ _ _ _ _ Z ε good _ _ _ h.mine k.rear).1 fun i y e => ⟨?_, first i⟩, ⟨k.ran.seats, k.ran.runs, k.ran.records⟩⟩
  · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := k.own.kept i n d e
    refine ⟨c₁, c₂, c₃, ?_, ?_, fun y hy => (rest i y).trans (c₆ y hy)⟩ <;>
      rcases note_pass (j := j) (b := b) s.1.1.home.front u.first.2 i n with z | ⟨-, -, z⟩
    exacts [z.trans_ne c₄, z.trans_ne nofun, z.trans_ne c₅, z.trans_ne nofun]
  · rcases note_pass (j := j) (b := b) s.1.1.home.front u.first.2 i n with z | ⟨rfl, rfl, -⟩
    · exact k.own.ready i n (e.imp z.symm.trans z.symm.trans)
    · exact k.own.ready i n (.inl ready)
  · rcases note_pass (j := j) (b := b) s.1.1.home.front u.first.2 i n with z | ⟨rfl, rfl, -⟩
    · exact lift i n (k.own.passed i n (z.symm.trans e))
    · exact new
  · by_cases c : i = j
    swap
    · rw [other c]
    subst c
    rw [mine]
    rcases y with n | _ | _ <;> try rfl
    dsimp only
    split_ifs with hn
    swap
    · rfl
    obtain ⟨-, t, c₂, c₃⟩ := (k.own.marks i _ e).2 n rfl
    rw [show Y.batch (.attempt n) = b from Rowing.batch_of ok hn] at c₂ c₃
    obtain rfl : t = r := Option.some.inj (c₂.symm.trans record)
    rw [← c₃ n hn]
end Running

end RobustTables.Whole.Knit.Hop
