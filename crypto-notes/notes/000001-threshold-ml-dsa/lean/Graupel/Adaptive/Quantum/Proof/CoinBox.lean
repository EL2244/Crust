import Common.Hops.Proof.BoxRedraw
import Graupel.Adaptive.Quantum.Proof.CoinPlan
/-! # The points that a fresh piece makes due get fresh values -/
noncomputable section
namespace Graupel.Falls.Toss.Steady
open Classical Function Common Common.Hop Common.Hop.Moment Common.Hop.Rule
open scoped ENNReal
variable {S : Setup}

/-- The states after each call. -/
def State.plain (s : State S) (p : S.X) : State S := { s with bad := s.bad || decide (p ∈ s.pending ∨ p ∈ s.claimed) }
def State.claim (s : State S) (p : S.X) : State S := { s with
  pending := s.pending.filter (· ≠ p), claimed := p :: s.claimed
  bad := s.bad || decide (p ∉ s.pending ∨ ∃ p' ∈ s.claimed, S.key p' = S.key p) }
def due (f : Digest → List S.X) (u : Digest) : List S.X := (f u).filter fun p => u ∈ (S.pieces p).take 128
def State.opens (s : State S) (f : Digest → List S.X) (u : Digest) : State S := { s with
  draws := s.draws + 1, pending := if s.draws < S.cap then due f u else [], bad := s.bad || decide (s.pending ≠ []) }
def State.close (s : State S) : State S := { s with pending := [], bad := s.bad || decide (s.pending ≠ []) }
/-- A piece with the points that it makes due. -/
def drawing (f : Digest → List S.X) : PMF (List S.X × Digest) := (unif Digest).map fun u => (due f u, u)
abbrev Lists (S : Setup) := ReprogramMany.Call.Reply (X := S.X) (S := Digest) Digest
/-- The verdict. -/
def verdict (b : Bool) (s : State S) : Bool := b && @decide (¬ s.bad) (propDecidable _)
/-- A caller of the games as a player of the game on lists of points. -/
def played : Prog (Call S) (fun _ => Digest) Bool → State S → ReprogramMany.Player S.X Digest Digest Bool
  | .ret b, s => .ret (verdict b s)
  | .draw d k, s => .draw d fun a => played (k a) s
  | .ask (.look p) k, s => if p ∈ s.pending ∨ p ∈ s.claimed then played (k 0) s else .ask (.ask p) fun y => played (k y) s
  | .ask (.plain p) k, s => .ask (.ask p) fun y => played (k y) (s.plain p)
  | .ask (.claim p) k, s => .ask (.ask p) fun y => played (k y) (s.claim p)
  | .ask (.opens f) k, s => if s.draws < S.cap then .ask (.set (drawing f)) fun z => played (k z.2) (s.opens f z.2)
      else .draw (unif Digest) fun u => played (k u) (s.opens f u)
  | .ask .close k, s => played (k 0) s.close
def relaying : Call S → State S → Prog (ReprogramMany.Call S.X Digest ⊕ Empty) (Two (Lists S) Nothing) (Digest × State S)
  | .look p, s => if p ∈ s.pending ∨ p ∈ s.claimed then .ret (0, s) else .ask (.inl (.ask p)) fun y => .ret (y, s)
  | .plain p, s => .ask (.inl (.ask p)) fun y => .ret (y, s.plain p)
  | .claim p, s => .ask (.inl (.ask p)) fun y => .ret (y, s.claim p)
  | .opens f, s => if s.draws < S.cap then .ask (.inl (.set (drawing f))) fun z => .ret (z.2, s.opens f z.2)
      else .draw (unif Digest) fun u => .ret (u, s.opens f u)
  | .close, s => .ret (0, s.close)
def start (S : Setup) : State S := ⟨0, [], [], false⟩
/-- The same as a layer. -/
def relay (S : Setup) : Layer Unit (fun _ : Call S => Digest) Bool Unit (Lists S) Bool :=
  ⟨State S, Empty, Nothing, fun z => z.elim, fun _ => .ret ((), start S), relaying, fun b s => .ret (verdict b s)⟩
theorem run_relay (B : Caller fun _ : Call S => Digest) : (relay S).run B () = played (B ()) (start S) := by
  have all : ∀ (p : Prog (Call S) (fun _ => Digest) Bool) (s : State S) T, Prod.fst <$> down (relay S).ν
      ((p.serve relaying s).bind fun r => (relay S).last r.1 r.2) T = played p s := by
    intro p
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q k ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
    | ask x k ih =>
      intro s T
      cases x with
      | look p =>
        rw [Prog.serve, played, relaying]; split_ifs
        exacts [ih _ s T, congrArg _ (funext fun r => ih r s T)]
      | plain p => exact congrArg _ (funext fun r => ih r _ T)
      | claim p => exact congrArg _ (funext fun r => ih r _ T)
      | opens f =>
        rw [Prog.serve, played, relaying]; split_ifs
        exacts [congrArg _ (funext fun z => ih _ _ T), congrArg _ (funext fun u => ih _ _ T)]
      | close => exact ih _ _ T
  unfold Layer.run aside
  rw [serve_keeps]; exact all _ _ _
theorem fits_relay {B : Caller fun _ : Call S => Digest} {n : ℕ} (h : Law.Calls Call.reads (B ()) n)
    {a : ReprogramMany.Call S.X Digest → Bool} (a1 : ∀ x, a (.ask x) = true) (a2 : ∀ p, a (.set p) = false) :
    (relayOf (relay S) (start S)).Fits (Frame.mark Call.isLook) a a (framed B) 1 n := by
  obtain rfl : a = fun | .ask _ => true | .set _ => false := funext fun x => by cases x; exacts [a1 _, a2 _]
  refine fits_relayOf _ _ ?_ fun _ => ?_
  · rintro (p | _ | _ | _ | _) s h <;> try cases h
    by_cases c : p ∈ s.pending ∨ p ∈ s.claimed
    · exact ⟨.ret 0, trivial, if_pos c⟩
    · exact ⟨.ask (.inl (.ask p)) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, if_neg c⟩
  · show (relay S).Mine _ _ (B ()) (start S) n
    generalize start S = s
    generalize B () = p at h
    induction p generalizing s n with
    | ret a => trivial
    | draw q k ih => exact fun b hb => ih b s (h b hb)
    | ask x k ih =>
      cases x with
      | look p => exact (if_pos rfl).mpr fun r => ih r s (h.2 r)
      | plain p => exact (if_neg Bool.false_ne_true).mpr ⟨h.1, fun r => ih r _ (h.2 r)⟩
      | claim p => exact (if_neg Bool.false_ne_true).mpr ⟨h.1, fun r => ih r _ (h.2 r)⟩
      | opens f =>
        refine (if_neg Bool.false_ne_true).mpr ?_
        show Law.Spends _ (relaying (.opens f) s) n _
        rw [relaying]; split_ifs
        exacts [⟨Nat.zero_le _, fun z => ih _ _ (h.2 _)⟩, fun u _ => ih _ _ (h.2 _)]
      | close => exact (if_neg Bool.false_ne_true).mpr (ih _ _ (h.2 _))
set_option exponentiation.threshold 600 in
theorem drawing_mass (f : Digest → List S.X) (x : S.X) : ((drawing f).map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 505) := by
  have card : Fintype.card Digest = 2 ^ 512 := by simp [Fintype.card_pi]
  have a : ((drawing f).map fun z => x ∈ z.1) True ≤ avg (unif Digest) fun u => if u ∈ (S.pieces x).take 128 then 1 else 0 := by
    rw [drawing, PMF.map_comp, PMF.map, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun u => mul_le_mul_right ?_ _
    beta_reduce
    split_ifs with c
    · exact PMF.coe_le_one ..
    · refine le_of_eq (PMF.pure_apply_of_ne _ _ fun e => c ?_)
      have : x ∈ due f u := of_eq_true e.symm
      simpa using (List.mem_filter.1 this).2
  refine a.trans ((unif_mem _).trans ?_)
  rw [card, one_div, ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow,
    Nat.cast_ofNat]
  refine (mul_le_mul_left (Nat.cast_le.2 (List.length_take_le 128 _)) _).trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) ^ 512 = 2 ^ 7 * 2 ^ 505 from pow_add 2 7 505, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc,
    show ((128 : ℕ) : ℝ≥0∞) = 2 ^ 7 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
theorem sets_played (p : Prog (Call S) (fun _ => Digest) Bool) (s : State S) :
    ReprogramMany.Sets (.ofReal (1 / 2 ^ 505)) (played p s) (S.cap - s.draws) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b s
  | ask x k ih =>
    cases x with
    | look p => rw [played]; split_ifs; exacts [ih _ s, fun y => ih y s]
    | plain p => exact fun y => ih y (s.plain p)
    | claim p => exact fun y => ih y (s.claim p)
    | opens f =>
      rw [played]; split_ifs with c
      · exact ⟨Nat.sub_pos_of_lt c, drawing_mass f, fun z _ => ih _ (s.opens f z.2)⟩
      · intro u _
        have := ih u (s.opens f u)
        rwa [show S.cap - (s.opens f u).draws = S.cap - s.draws by simp only [State.opens]; omega] at this
    | close => exact ih _ s.close

/-! ## The two worlds -/
theorem real_eq (p : Prog (Call S) (fun _ => Digest) Bool) : ∀ (s : State S) T,
    lazy (fun _ => unif Digest) (rest (host S call none) (¬ ·.bad) p s) T = ReprogramMany.law false (played p s) T := by
  induction p with
  | ret b => exact fun _ _ => rfl
  | draw q k ih => exact fun s T => congrArg q.bind (funext fun b => ih b s T)
  | ask x k ih =>
    intro s T
    have read (x : S.X) (s' : State S) : lazy (fun _ => unif Digest) (.ask x fun y => rest (host S call none) (¬ ·.bad) (k y) s') T =
        ReprogramMany.law false (.ask (.ask x) fun y => played (k y) s') T := by
      cases e : T x with
      | some y => rw [law_some false _ e]; exact (lazy_ask_some _ e).trans (ih y s' T)
      | none => rw [law_none false _ e]; exact (lazy_ask_none _ e).trans (congrArg _ (funext fun y => (ih y s' _).trans (by congr!)))
    rw [rest_ask]
    cases x with
    | look x => rw [played, host]; split_ifs; exacts [ih _ s T, read x s]
    | plain x => exact read x _
    | claim x => exact read x _
    | opens f =>
      have e : lazy (fun _ => unif Digest) (host S call none (.opens f) s >>= fun r => rest (host S call none) (¬ ·.bad) (k r.1) r.2) T =
          (unif Digest).bind fun u => ReprogramMany.law false (played (k u) (s.opens f u)) T :=
        congrArg (PMF.bind _) (funext fun u => ih u _ T)
      rw [e, played]; split_ifs
      · rw [law_set, drawing, PMF.bind_map]; rfl
      · rfl
    | close => exact ih _ _ T
theorem played_dead (new : Bool) (p : Prog (Call S) (fun _ => Digest) Bool) :
    ∀ (s : State S) T, s.bad → ReprogramMany.law new (played p s) T true = 0 := by
  induction p with
  | ret b => intro s T d; show PMF.pure (verdict b s) true = 0; simp [verdict, d]
  | draw q k ih => exact fun s T d => (bind_true ..).trans (by simp only [ih _ s T d, avg_const])
  | ask x k ih =>
    intro s T d
    have read (x : S.X) (s' : State S) (d : s'.bad) : ReprogramMany.law new (.ask (.ask x) fun y => played (k y) s') T true = 0 := by
      cases e : T x with
      | some y => rw [law_some new _ e]; exact ih y s' T d
      | none => rw [law_none new _ e]; exact (bind_true ..).trans (by simp only [ih _ s' _ d, avg_const])
    cases x with
    | look x => rw [played]; split_ifs; exacts [ih _ s T d, read x s d]
    | plain x => exact read x _ (by simp [State.plain, d])
    | claim x => exact read x _ (by simp [State.claim, d])
    | opens f =>
      have d' (u) : (s.opens f u).bad := by simp [State.opens, d]
      rw [played]; split_ifs
      · rw [law_set]; exact (bind_true ..).trans (by simp only [ih _ _ _ (d' _), avg_const])
      · exact (bind_true ..).trans (by simp only [ih _ _ _ (d' _), avg_const])
    | close => exact ih _ _ T (by simp [State.close, d])
/-- The tables agree at the points that were never due, a point that is due has no value, and the fresh cells of keys that
were not claimed are unread. -/
structure Tied (s : State S) (T : S.X → Option Digest) (T' : Tab fun _ : S.X ⊕ S.K × Digest => Digest) : Prop where
  same : ∀ p ∉ s.pending, p ∉ s.claimed → T p = T' (.inl p)
  new : ∀ p ∈ s.pending, p ∉ s.claimed → T p = none
  fresh : ∀ k u, (∀ p ∈ s.claimed, S.key p ≠ k) → T' (.inr (k, u)) = none
variable (S) in
abbrev idealHost := host S (V := fun _ : S.X ⊕ S.K × Digest => Digest) (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u)))
theorem new_le (p : Prog (Call S) (fun _ => Digest) Bool) : ∀ (s : State S) T T', Tied s T T' →
    ReprogramMany.law true (played p s) T true ≤ lazy (fun _ => unif Digest) (rest (idealHost S) (¬ ·.bad) p s) T' true := by
  induction p with
  | ret b => exact fun _ _ _ _ => le_rfl
  | draw q k ih => exact fun s T T' t => (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b s T T' t).trans_eq (bind_true ..).symm)
  | ask x k ih =>
    intro s T T' t
    have gone (x : S.X) (s' : State S) (d : s'.bad) : ReprogramMany.law true (.ask (.ask x) fun y => played (k y) s') T true = 0 := by
      cases e : T x with
      | some y => rw [law_some _ _ e, played_dead _ _ _ _ d]
      | none => rw [law_none _ _ e, bind_true]; simp only [played_dead _ _ _ _ d, avg_const]
    have read (x : S.X) (s' : State S) (a : x ∉ s.pending) (b : x ∉ s.claimed) (e1 : s'.pending = s.pending) (e2 : s'.claimed = s.claimed) :
        ReprogramMany.law true (.ask (.ask x) fun y => played (k y) s') T true ≤
          lazy (fun _ => unif Digest) (.ask (.inl x) fun y => rest (idealHost S) (¬ ·.bad) (k y) s') T' true := by
      cases e : T x with
      | some y =>
        rw [law_some _ _ e, ask_some ((t.same x a b).symm.trans e)]
        exact ih y s' T T' ⟨e1 ▸ e2 ▸ t.same, e1 ▸ e2 ▸ t.new, e2 ▸ t.fresh⟩
      | none =>
        rw [law_none _ _ e, ask_none ((t.same x a b).symm.trans e), bind_true]
        refine avg_le_avg fun y _ => ih y s' _ _ ⟨fun p c d => ?_, fun p c d => ?_, fun κ u c => ?_⟩
        · by_cases q : p = x
          · subst q; rw [Moment.upd_self, Moment.upd_self]
          · rw [Moment.upd_ne q, Moment.upd_ne (by simpa using q)]; exact t.same p (e1 ▸ c) (e2 ▸ d)
        · exact (Moment.upd_ne fun q : p = x => a (q ▸ e1 ▸ c)).trans (t.new p (e1 ▸ c) (e2 ▸ d))
        · exact (Moment.upd_ne (by simp)).trans (t.fresh κ u (e2 ▸ c))
    rw [rest_ask]
    cases x with
    | look x =>
      rw [played, idealHost, host]; split_ifs with c
      exacts [ih _ s T T' t, read x s (fun a => c (.inl a)) (fun a => c (.inr a)) rfl rfl]
    | plain x =>
      by_cases d : (s.plain x).bad
      · exact (gone x _ d).trans_le zero_le
      · have c : x ∉ s.pending ∧ x ∉ s.claimed := by
          simp only [State.plain, Bool.or_eq_true, decide_eq_true_eq, not_or] at d; exact d.2
        exact read x _ c.1 c.2 rfl rfl
    | claim x =>
      by_cases d : (s.claim x).bad
      · exact (gone x _ d).trans_le zero_le
      have c : x ∈ s.pending ∧ ∀ p ∈ s.claimed, S.key p ≠ S.key x := by
        simp only [State.claim, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not, not_exists, not_and] at d; exact d.2
      have e : lazy (fun _ => unif Digest) (idealHost S (.claim x) s >>= fun r => rest (idealHost S) (¬ ·.bad) (k r.1) r.2) T' true =
          avg (unif Digest) fun u => lazy (fun _ => unif Digest) (.ask (.inr (S.key x, u)) fun y =>
            rest (idealHost S) (¬ ·.bad) (k y) (s.claim x)) T' true := bind_true ..
      rw [e, played, law_none _ _ (t.new x c.1 fun a => c.2 x a rfl), bind_true]
      refine (avg_const (unif Digest) _).ge.trans (avg_le_avg fun u _ => ?_)
      rw [ask_none (t.fresh _ u c.2)]
      refine avg_le_avg fun y _ => ih y _ _ _ ⟨fun p a b => ?_, fun p a b => ?_, fun κ w a => ?_⟩
      · have q : p ≠ x := fun q => b (q ▸ List.mem_cons_self)
        rw [Moment.upd_ne q, Moment.upd_ne (by simp)]
        exact t.same p (fun m => a (List.mem_filter.2 ⟨m, by simpa using q⟩)) fun m => b (List.mem_cons_of_mem _ m)
      · exact (Moment.upd_ne fun q : p = x => b (q ▸ List.mem_cons_self)).trans
          (t.new p (List.mem_filter.1 a).1 fun m => b (List.mem_cons_of_mem _ m))
      · refine (Moment.upd_ne fun q => a x List.mem_cons_self ?_).trans (t.fresh κ w fun p m => a p (List.mem_cons_of_mem _ m))
        exact (congrArg Prod.fst (Sum.inr.inj q)).symm
    | opens f =>
      have e : lazy (fun _ => unif Digest) (idealHost S (.opens f) s >>= fun r => rest (idealHost S) (¬ ·.bad) (k r.1) r.2) T' true =
          avg (unif Digest) fun u => lazy (fun _ => unif Digest) (rest (idealHost S) (¬ ·.bad) (k u) (s.opens f u)) T' true := bind_true ..
      have step (u) (U : S.X → Option Digest) (a : ∀ p ∈ (s.opens f u).pending, U p = none) (b : ∀ p ∉ (s.opens f u).pending, U p = T p) :
          ReprogramMany.law true (played (k u) (s.opens f u)) U true ≤
            lazy (fun _ => unif Digest) (rest (idealHost S) (¬ ·.bad) (k u) (s.opens f u)) T' true := by
        by_cases d : (s.opens f u).bad
        · exact (played_dead _ _ _ _ d).trans_le zero_le
        have c : s.pending = [] := by
          simp only [State.opens, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at d; exact d.2
        exact ih u _ _ _ ⟨fun p x y => (b p x).trans (t.same p (by simp [c]) y), fun p x _ => a p x, t.fresh⟩
      rw [e, played]; split_ifs with c
      · rw [law_set, drawing, PMF.bind_map, bind_true]
        refine avg_le_avg fun u _ => step u _ (fun p m => ?_) fun p m => ?_ <;> simp only [State.opens, if_pos c] at m
        exacts [if_pos m, if_neg m]
      · refine (bind_true ..).trans_le (avg_le_avg fun u _ => step u _ (fun p m => ?_) fun _ _ => rfl)
        simp [State.opens, c] at m
    | close =>
      by_cases d : s.close.bad
      · exact (played_dead _ _ _ _ d).trans_le zero_le
      have c : s.pending = [] := by
        simp only [State.close, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at d; exact d.2
      exact ih _ _ T T' ⟨fun p _ y => t.same p (by simp [c]) y, nofun, t.fresh⟩
theorem bound : Bound := fun S B v n _ gains few => by
  have rule := ((gains 1 n).1 (1 / 2 ^ 505) (by positivity)).2.2.2 S.cap S.X Digest Digest (relayOf (relay S) (start S)) 
    (fits_relay few (fun _ => rfl) fun _ => rfl)
  rw [(run_relayOf (relay S) (start S) B).trans (run_relay B)] at rule
  have left : (real S).chance B = ReprogramMany.chance false (played (B ()) (start S)) := by
    rw [real, chance_box]; exact congrArg (fun p : PMF Bool => (p true).toReal) (real_eq ..)
  have right : ReprogramMany.chance true (played (B ()) (start S)) ≤ (ideal S).chance B := by
    rw [ideal, chance_box]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (new_le _ _ _ _ ⟨fun _ _ _ => rfl, nofun, fun _ _ _ => rfl⟩)
  rw [left]
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left right _) le_rfl (rule (sets_played (B ()) (start S))).1
end Graupel.Falls.Toss.Steady
