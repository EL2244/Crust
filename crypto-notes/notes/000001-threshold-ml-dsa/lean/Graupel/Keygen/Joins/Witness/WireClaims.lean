import Graupel.Keygen.Joins.Witness.WireRun
import Graupel.Keygen.Links.Witness.Splits
/-! # On real messages: the relay hands on true values, a win follows, and without two echoes the stores differ -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Relay
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins Links.Relay Links.Relay.Store
open Graupel.Control (Sure sure_map sure_bind)
open _root_.Graupel.Keygen.Links.Joins.Control (order asks deliver common viewOf upTo trial splitVows winning asMoves)
open _root_.Graupel.Keygen.Joins (ledger Differ)
open Links.Control (sums)
open Whole.Control (rate)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {Λ : Tools} {T N : ℕ} {α β : Type} {F : After Λ.Hist α}

/-! ## From fixed answers to chances -/
variable (F) in
def first : Stage F := (false, (Seat.blank, fun _ => none, F.init), ⟨default, 0, fun _ => none⟩)
theorem trial_eq (cut) (p : Player F β) (test) : .ofReal (trial T N F cut p test) = mean Whole.Drawn.law fun d =>
    Links.Relay.worth Links.Relay.law ((fun r => test d r.2.2.1) <$> p.serve (answers T N F cut d.whole) (first F)) fun _ => none := by
  rw [trial, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun d => ?_)))
  refine congrArg₂ (fun ν a => mean (lawWith (Env.random ν).answer ((fun r : β × Stage F => test d r.2.2.1) <$> p.serve a (first F)) fun _ => none)
    fun r => ind r.1) rfl (funext fun x => funext fun s => ?_)
  cases x <;> rfl
theorem trial_nonneg (cut) (p : Player F β) (test) : 0 ≤ trial T N F cut p test := Env.pr_nonneg ..
theorem trial_ge {mark pads} {p : Player F β} {test} (h : ∀ x : Links.Relay.Seed, x.d ∈ Whole.Drawn.law.support → ∀ g, Links.Relay.Agrees g (x.table T N) →
      x.Good T N (·.bit = 1) → Walk.Plays F (x.walk T N g mark pads) x.d.whole p (first F) fun _ u => test x.d u.2.1) :
    rate T N ∅ (·.bit = 1) ≤ trial T N F (cutting mark pads) p test := by
  refine (ENNReal.ofReal_le_ofReal_iff (trial_nonneg ..)).1 ?_
  rw [rate_eq, (trial_eq _ p test).trans (worth_seeds (T := T) (N := N) _)]
  exact overSeeds_mono fun x m => le_worth _ _ fun g e c => sure_map.2 (h x m g e c)
theorem plays_name {K : Store Λ} {w p} {P : β → _} (h : Plays T F K w p (true, (fun i => { Seat.blank i with
      held := handed K.N ∅ 0 w i, round := 22 }, fun _ => none, F.init), ⟨default, 0, fun _ => none⟩) P) :
    Plays T F K w ((.ask (.inr 0) .ret : Player F Unit) >>= fun _ => p) (first F) P := h
theorem plays_good (x : Links.Relay.Seed) {g mark pads k} (h : (x.walk (Λ := Λ) T N g mark pads).Tied) (hk : k ≤ 9) (good : x.Good T N (·.bit = 1)) :
    let W := x.walk T N g mark pads
    Walk.Plays F W x.d.whole (upTo F k) (first F) fun y u => y = (W.parts k, W.said (23 + k)) ∧ Walk.At W (W.spot (23 + k)) u :=
  plays_name (Walk.plays_all (keys := 0) h good.1 good.2 hk (Walk.waits true _))

/-! ## Counts -/
section
variable {o : Call Λ F ⊕ Names → Bool} {a b : ℕ}
theorem upTo_calls (name : ∀ σ, (o (.inr σ)).toNat ≤ a) (step : ∀ x, (o (.inl (.inr (.inr (.inr x))))).toNat ≤ a) (k) :
    (upTo F k).Calls o (a + (128 * a + k * (128 * a))) := by
  have round (f : Party → Order Λ) : (each 128 fun i => order F i (f i)).Calls o (128 * a) :=
    Prog.Calls.each fun i => ⟨step (i, f i), fun _ => trivial⟩
  have rounds (l : List ℕ) (y) : (l.foldlM (fun y ι => common F (sums ι) y) y).Calls o (l.length * (128 * a)) := by
    induction l generalizing y with
    | nil => trivial
    | cons ι l ih => exact ((round _).map.bind fun y => ih y).mono (by rw [List.length_cons, add_mul, one_mul, add_comm])
  exact ((Prog.Calls.call _).mono (name 0)).bind fun _ => (round _).bind fun m => (rounds _ _).mono (by rw [List.length_range'])
open Whole.Relay.Rates in
theorem view_calls (ask : ∀ z, (o (.inl (.inr (.inl z)))).toNat ≤ b) (l : List Part) : (viewOf F l).Calls o (b * 6) := by
  have go (l : List Part) (k : ℕ) (v : View) : ((l.zipIdx k).foldlM (fun v y => asks F ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v))) v).Calls o
      (b * if k = 0 then 6 else if k ≤ 2 then 3 else if k ≤ 4 then 2 else if k ≤ 6 then 1 else 0) := by
    induction l generalizing k v with
    | nil => trivial
    | cons p l ih =>
      refine ((Prog.Calls.via (k := b) (o := fun _ => true) (fun z => (Prog.Calls.call _).mono ((ask z).trans (mul_one b).ge)) (take_calls v (23 + k) _)).bind
        fun v => ih (k + 1) v).mono ?_
      rw [← mul_add]
      refine Nat.mul_le_mul_left _ ?_
      unfold cost
      rcases k with _ | k
      · exact le_rfl
      · simp only [Nat.succ_ne_zero, if_false]
        split_ifs <;> omega
  exact go l 0 _
theorem winning_calls {c : F.Q ⊕ Oracle → Bool} {p k j} (name : ∀ σ, (o (.inr σ)).toNat ≤ a) (step : ∀ x, (o (.inl (.inr (.inr (.inr x))))).toNat ≤ a)
    (ask : ∀ z, (o (.inl (.inr (.inl z)))).toNat ≤ b) (move : ∀ x, Law.Calls o (asMoves F x) (j * (c x).toNat))
    (hp : ∀ t, Law.Calls c (p t) k) : Law.Calls o (winning F p ()) (1281 * a + (b * 6 + j * k)) :=
  Hop.calls_le (upTo_calls name step 9).law (fun y => Hop.calls_le (view_calls ask y.1).law
    (fun v => Hop.calls_via (hp v.table) move) le_rfl) (by omega)
end

/-! ## The witnesses -/
theorem same : Control.Same := fun Λ T N test A => by
  refine (ENNReal.ofReal_eq_ofReal_iff (trial_nonneg ..) (Env.pr_nonneg ..)).1 ((trial_eq prim (A ()) _).trans
    (Eq.trans (congrArg (mean Whole.Drawn.law) (funext fun d => ?_)) (Trials.chance_eq (wire Λ T N ∅ (fun _ => True) (ledger test)) N ∅ A).symm))
  rw [answers_prim]
  rfl
theorem hands : Control.Hands := fun Λ T N two room most => by
  dsimp only
  rw [← cutting_none]
  refine trial_ge fun x _ g e good => ?_
  have h := x.tied (by omega) room most e (fun _ => False) True
  refine (plays_good x h le_rfl good).mono ?_
  rintro _ u ⟨-, ⟨l, held, hl⟩, -⟩
  rw [held, show l.foldr (ledger fun _ => True).store (ledger fun _ => True).init = l from List.foldr_cons_nil]
  exact Walk.handed h good.2 hl
theorem won : Control.Won := fun Λ T N two room most α F p k m sure few => by
  refine ⟨⟨?_, ?_, ?_⟩, (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1
    (le_of_le_of_eq ?_ (Trials.chance_eq (wire Λ T N ∅ (fun _ => True) F) N ∅ (winning F p)).symm)⟩
  · exact Law.calls_mono (winning_calls (a := 0) (b := 1) (j := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun x => by cases x <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) fun t => (few t).1) (by omega)
  · exact Law.calls_mono (winning_calls (a := 0) (b := 0) (j := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun x => by cases x <;> exact ⟨Nat.zero_le _, fun _ => trivial⟩) fun t => (few t).1) (by omega)
  · refine Law.calls_mono (winning_calls (a := 1) (b := 0) (j := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun x => ?_) fun t => (few t).2) (by omega)
    rcases x with x | z
    exacts [⟨by cases e : F.isOracle x <;> simp [isMessage, isOracle, isHash, e], fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  refine (rate_eq _).trans_le (le_of_le_of_eq (overSeeds_mono fun x m => le_worth _ _ fun g e good => sure_bind.2 ?_)
    (worth_seeds (T := T) (N := N) fun d => (winning F p ()).serve (Early.known N ∅ (wire Λ T N ∅ (fun _ => True) F) d.whole)
      (first F) >>= fun r => (wire Λ T N ∅ (fun _ => True) F).last r.1 r.2.2).symm)
  have h := x.tied (by omega) room most e (fun _ => False) True
  rw [← answers_prim, ← cutting_none]
  have := (plays_good (F := F) x h le_rfl good).bind (f := fun y => closer F p y.1) fun _ _ e => by
    rw [e.1]; exact Walk.plays_closer h good.2 m e.2 (sure.all _)
  exact this

/-! ## Two lists of commitments -/
theorem plays_some {K : Store Λ} {w X t A} {u : Stage F} {o : Party → Order Λ} {Q : Party → Spot Λ → Prop} (h : At K X t A u) (late : Late K A)
    (does : ∀ i, i.val < K.N → (A i).kept = none ∧ ∃ m a, K.Does T t i (o i) (A i) m a ∧ 29 ≤ a.seat.round ∧ Q i a) :
    Plays T F K w (each 128 fun i => order F i (o i)) u fun _ u' => ∃ A', At K X t A' u' ∧ ∀ i, i.val < K.N → Q i (A' i) := by
  have : Nonempty Message := ⟨{}⟩
  have : Nonempty (Spot Λ) := ⟨A 0⟩
  choose! fresh m a does high Q using does
  refine (plays_orders (m := fun i => if i.val < K.N then m i else {}) h (fun _ _ => ⟨late, high⟩) (fun i l => ?_) fun i l => if_neg l).mono
    fun _ _ e => ⟨a, e.2, Q⟩
  rw [if_pos l]; exact ⟨does i l, fresh i l, fun _ => .inl (late i l)⟩
namespace Walk
open Links.Relay.Walk
variable {W : Links.Relay.Walk Λ} (h : W.Tied) {w : Held} (mark : ∀ e, e ≠ .weights → W.mark e) {u : Stage (ledger (D := Λ.Hist) fun _ => True)}
include mark
theorem does_opened {c r sealed tags} {i : Party} (own : r i = (W.vowOf i).2) (rest : ∀ j : Party, ¬ j.val < W.N → r j = 0)
    (opens : ∃ x : Party → Moulin.F, ∑ k with k.val < W.N, x k = 0 ∧ ∀ k, k.val < W.N →
      let y := W.hash (Λ.sid W.name, k, r k); c k = (y.1, y.2 + MoulinUnaided.shareBits (x k))) :
    ∃ m a, W.Does W.T (W.view 32).table i (.reply (.openings r) sealed tags) (W.holding c i) m a ∧ 29 ≤ a.seat.round ∧
      a.kept.isSome ∧ a.seat.hist.2.head? = some (.inr (.openings r)) :=
  ⟨_, _, does_store (v := W.view 32) rfl (by decide : 31 ≠ 22) (congrArg Part.openings (cut_same rest)) (Whole.Relay.moves_pure rfl)
    ⟨own, fun _ _ => .inl (mark _ nofun), opens⟩ trivial rfl rfl, (by decide : 29 ≤ 32), rfl, rfl⟩
include h
theorem plays_opens (two : (1 : Party).val < W.N) {o : Party → Message} (opened : ∀ j, (o j).opening = W.openings j) {A}
    (hu : At W A u) (now : ∀ i, A i = W.holding (if i = 1 then W.remade else W.vows) i) :
    Plays _ W w (deliver _ (fun i => .openings fun j => (o j).opening + if i = 1 ∧ j = 0 then 1 else 0) o) u fun _ u => Differ u.2.1.2.2 := by
  have zero : (0 : Party).val < W.N := h.pos.trans_le h.room
  simp only [opened]
  let r (i j : Party) := W.openings j + if i = 1 ∧ j = 0 then 1 else 0
  have same {i j : Party} (e : ¬ (i = 1 ∧ j = 0)) : r i j = W.openings j := (congrArg _ (if_neg e)).trans (add_zero _)
  have moved : r 1 0 = W.openings 0 + 1 := congrArg (W.openings 0 + ·) (if_pos ⟨rfl, rfl⟩)
  refine (plays_some (Q := fun i a => a.kept.isSome ∧ a.seat.hist.2.head? = some (.inr (.openings (r i)))) hu
    (fun j _ => by rw [now]; exact (by decide : 29 ≤ 31)) fun i l => ?_).mono ?_
  · obtain ⟨x, sum, fits⟩ := opens h
    rw [now]
    refine ⟨rfl, does_opened mark ((same fun e => one_ne_zero (e.1.symm.trans e.2)).trans (if_pos l))
      (fun j l => (same (j := j) fun e => l (e.2 ▸ zero)).trans (if_neg l)) ⟨x, sum, fun k l => ?_⟩⟩
    show _ = ((W.hash (_, k, r i k)).1, (W.hash (_, k, r i k)).2 + _)
    by_cases e : i = 1 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := e
      rw [moved, if_pos rfl, remade, update_self, fits 0 l, add_sub_assoc, add_sub_cancel_left]
    · rw [same e, ← fits k l]
      split_ifs with c
      exacts [update_of_ne (fun a => e ⟨c, a⟩) .., rfl]
  rintro _ u ⟨A, ⟨⟨l, held, -, lb⟩, -⟩, last⟩
  rw [held, show l.foldr (ledger fun _ => True).store (ledger fun _ => True).init = l from List.foldr_cons_nil]
  obtain ⟨y, m, -, oy⟩ := lb 0 zero _ (Option.get_mem (last 0 zero).1)
  obtain ⟨z, m', -, oz⟩ := lb 1 two _ (Option.get_mem (last 1 two).1)
  refine ⟨y, m, z, m', .inr (.inr (.inl fun e => ?_))⟩
  rw [oy, oz] at e
  have := congrFun (Part.openings.inj (Sum.inr.inj (Option.some.inj ((last 0 zero).2.symm.trans (e ▸ (last 1 two).2))))) 0
  rw [moved, same fun e => zero_ne_one e.1] at this
  exact absurd (congrFun (left_eq_add.1 this) 0) (by decide)
theorem plays_vows (two : (1 : Party).val < W.N) (name : default = W.name)
    (run : Plays _ W w (upTo _ 7) u fun y u => y = (W.parts 7, W.said 30) ∧ At W (W.spot 30) u) :
    Plays _ W w (splitVows _) u fun _ u => Differ u.2.1.2.2 := by
  have zero : (0 : Party).val < W.N := h.pos.trans_le h.room
  have vows : (fun j => (W.said 30 j).vow) = W.vows := funext fun j => apply_ite Message.vow ..
  have out (j : Party) (l : ¬ j.val < W.N) : W.vows j = 0 := if_neg l
  unfold splitVows
  rw [name]
  refine run.bind ?_
  rintro _ u ⟨rfl, hu⟩
  dsimp only
  rw [vows, congrFun vows 0]
  let m (c : Party → Vow) (i : Party) : Message :=
    { opening := (W.vowOf i).2, tags := W.tags (W.holding c i).seat (.opening (W.vowOf i).2) }
  refine (plays_round (m := fun i => if i = 1 then {} else if i.val < W.N then m W.vows i else {})
    (A' := fun i => if i = 1 then W.spot 30 i else W.holding W.vows i) hu (fun i c => ?_) fun i => ?_).bind ?_
  · split_ifs at c <;> cases c
  · by_cases c : i = 1
    · exact .inl ⟨if_pos c, if_pos c, if_pos c⟩
    · refine .inr ⟨_, if_neg c, ?_⟩
      simp only [if_neg c]
      split_ifs with l
      exacts [⟨does_vows mark (if_pos l) out, rfl, fun _ => .inl (by decide : 29 ≤ 30)⟩, rfl]
  rintro o u ⟨ho, hu⟩
  have opened (j) (e : j ≠ 1) : (o j).opening = W.openings j := by
    rw [ho]; exact (congrArg Message.opening (if_neg e)).trans (apply_ite Message.opening ..)
  rw [opened 0 zero_ne_one]
  refine (plays_hash _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (plays_hash _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (plays_order (a := W.holding W.remade 1) hu two (by
    rw [if_pos rfl]
    exact ⟨does_vows mark (c := W.remade) ((update_of_ne one_ne_zero _ W.vows).trans (if_pos two))
      fun j l => (update_of_ne (by rintro rfl; exact l zero) ..).trans (out j l), rfl, fun _ => .inl (by decide : 29 ≤ 30)⟩) nofun).bind ?_
  rintro _ u ⟨rfl, hu⟩
  refine (plays_opens h mark two (fun j => ?_) hu fun i => ?_).bind fun _ _ => id
  · by_cases e : j = 1
    · rw [e, update_self, openings, if_pos two]
    · rw [update_of_ne e, opened j e]
  · by_cases e : i = 1
    · rw [e, update_self, if_pos rfl]
    · rw [update_of_ne e, if_neg e, if_neg e]
end Walk
theorem noEchoes : Control.NoEchoes := fun Λ T N two room most => by
  dsimp only
  rw [noEcho_eq]
  refine trial_ge fun x _ g e good => ?_
  have h := x.tied (by omega) room most e (· ≠ .weights) True
  exact Walk.plays_vows h (fun _ => id) (show 1 < N by omega) rfl (plays_good x h (by decide) good)
end Graupel.Keygen.Links.Joins.Relay
