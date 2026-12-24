import Ml87.Nilas.Proof.CountTools
-- A copy of `Nilas.Proof.CountStep` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From the late box to the one-signer game in which only answered sessions count -/
noncomputable section
namespace Nilas.Count
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps Nilas.Leak
open scoped ENNReal

/-- The slots that count are those of the run's passed Answers. -/
structure Counts {IK : Type} {b : ℕ} (r : Run IK b) (slots : ℕ → ℕ) (ss : ℕ → Option Session) (D : Finset ℕ) : Prop where
  opened : ∀ k ∈ D, k < r.count ∧ ss k ≠ none
  live : ∀ n e, r.nonces n = some e → e.bound ≠ none → slots n ∉ D
  card : #D = r.answered
  ledger : ∀ j, ∑ i ∈ D, ((ss i).elim worst fun e => charge e.c j) ≤ r.ledger j
  few : ∀ mu, #{k ∈ D | ∃ e ∈ ss k, e.mu = mu} ≤ tried r mu
theorem tried_wipe {IK : Type} {b : ℕ} (r : Run IK b) (mu) : tried (wipe r) mu = tried r mu := by
  simp only [tried, wipe, List.countP_map]; rfl
theorem Counts.of_wipe {IK : Type} {b : ℕ} {r r' : Run IK b} {slots ss D} (w : wipe r' = wipe r) (h : Counts r slots ss D) :
    Counts r' slots ss D := by
  refine ⟨fun k hk => (congrArg Run.count w :) ▸ h.opened k hk, fun n e he hb => ?_, h.card.trans (congrArg Run.answered w :).symm,
    fun j => (h.ledger j).trans_eq (congrFun (congrArg Run.ledger w :) j).symm,
    fun mu => (h.few mu).trans_eq (by rw [← tried_wipe r, ← w, tried_wipe])⟩
  obtain ⟨y, op, k⟩ := wipe_some (x := r.nonces n) (e := e) ((congrFun (congrArg Run.nonces w) n).symm.trans (congrArg (Option.map wipeNonce) he))
  exact h.live n _ k hb
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d d' : Desk P I} {st : ShortLived.State (signer P)} {D : Finset ℕ} {ss ss' : ℕ → Option Session}
def Kept (u : ℕ) (d : Desk P I) (ss : ℕ → Option Session) (D : Finset ℕ) : Prop :=
  (d.g.runs u = none → D = ∅) ∧ ∀ r, d.g.runs u = some r → Counts r d.slots ss D
theorem Kept.keeps (h : Kept u d ss D) (k : DeskKeeps u d d') (l : ∀ k e, ss k = some e → ss' k = some e) : Kept u d' ss' D := by
  unfold DeskKeeps at k
  rcases e : d.g.runs u with _ | r <;> rcases e' : d'.g.runs u with _ | r' <;> rw [e, e'] at k
  · exact ⟨fun _ => h.1 e, fun _ c => by rw [e'] at c; cases c⟩
  · obtain rfl := h.1 e
    refine ⟨fun _ => rfl, fun q c => ?_⟩
    obtain rfl := Option.some.inj (e'.symm.trans c)
    exact ⟨fun _ m => absurd m (notMem_empty _), fun _ _ _ _ => notMem_empty _, k.1.symm, fun _ => Nat.zero_le _,
      fun _ => Nat.zero_le _⟩
  · exact k.elim
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  have a := h.2 r e
  have same (i) (m : i ∈ D) : ss' i = ss i := by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (a.opened i m).2
    rw [hx, l i x hx]
  refine ⟨fun c => (by rw [e'] at c; cases c), fun q c => ?_⟩
  obtain rfl := Option.some.inj (e'.symm.trans c)
  refine ⟨fun i m => ⟨(a.opened i m).1.trans_le k1, same i m ▸ (a.opened i m).2⟩, fun n x hx hb m => ?_, a.card.trans k2.symm,
    fun j => ?_, fun mu => ?_⟩
  · rcases k5 n x hx hb with ⟨y, hy, hb', e⟩ | e
    · exact a.live n y hy hb' (e ▸ m)
    · exact lt_irrefl _ (a.opened _ (e ▸ m)).1
  · rw [k3, sum_congr rfl fun i m => by rw [same i m]]; exact a.ledger j
  · rw [filter_congr fun i m => by rw [same i m], tried, k4]; exact a.few mu

def MatchedN {ρ : Type} (g : Table P I) (u : ℕ) (a : Rho × Mat) (y : (ρ × Held P I) × VBox P U) (y' : (ρ × Desk P I) × CoreN P) :
    Prop := Matched g u a y (y'.1, y'.2.1) ∧ Kept u y'.1.2 y'.2.1.2.sessions y'.2.2
theorem quiet_generic (a) (x : Move P I) (d : Desk P I) : (generic P I a x d).Calls (asksAnswer P I) 0 := by
  rw [generic_eq]
  refine Prog.Calls.map (quiet_via (fun y => (calls_answerG (kH := 0) (kP := 0) (kM := 1)
    ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => Bool.toNat_le _⟩ d y).mono ?_) _)
  split_ifs <;> rfl
/-- An Answer of run `u` asks for a response only if the game's own code passed. -/
theorem answer_right {a n ops z} (gen : ∀ t, right' g (generic P I a (.answer u n ops) d) t = .pure ((z, d'), t)) :
    ∃ y, right' g (coreHost P I U u a (.answer u n ops) d) (a, st) = .pure ((y, d'), a, st) ∧
      rightN g (coreHost P I U u a (.answer u n ops) d) ((a, st), D) = .pure ((y, d'), (a, st),
        if z.isOk then Answered.counted (signer P) (.answer (d.slots n)) st.sessions D else D) := by
  simp only [coreHost]
  rw [Plan.right_bind, rightN_bind, rightN_quiet g (quiet_generic ..), gen, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
  cases z with
  | error e => exact ⟨_, rfl, rfl⟩
  | ok z =>
    obtain ⟨w, e⟩ := Answered.late_answer (S := signer P) a (d.slots n) st
    have e' : right' g (core P I (.answer (d.slots n))) (a, st) = .pure (w, a, st) := by
      rw [right_core, coreStep, e]; rfl
    dsimp only
    rw [if_neg (not_not.2 rfl), Plan.right_bind, rightN_bind, rightN_core, e', PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
    exact ⟨_, rfl, rfl⟩
/-- Under Nilas's rule only the answered slot comes to count. -/
theorem counted_rule {r : Run I.PK P.b} {slots k e} (a : Counts r slots ss D) (light : ∀ k e, ss k = some e → Light e.c)
    (hk : k < r.count) (out : k ∉ D) (he : ss k = some e)
    (rule : ∀ j, r.ledger j + worst * (r.count - r.answered - 1) + charge e.c j ≤ P.B * 2 ^ 32) :
    Answered.counted (signer P) (.answer k) ss D = insert k D := by
  have sub : D ⊆ range r.count := fun i m => mem_range.2 (a.opened i m).1
  rw [Answered.counted, if_neg (by rw [he]; exact Option.some_ne_none _)]
  refine congrArg _ (union_eq_left.2 fun i m => ?_)
  obtain ⟨lt, ne⟩ := mem_filter.1 m
  by_contra c
  refine ne (iff_of_true (fun j => load_of_rule light sub hk out he (a.ledger j) (by rw [a.card]; exact rule j)) fun j => ?_)
  have ik : k ≠ i := (mem_range.1 lt).ne'
  refine load_of_rule (ledger := r.ledger) (fun l x hx => ?_) sub hk out ((update_of_ne ik ..).trans he) ?_
    (by rw [a.card]; exact rule j)
  · by_cases q : l = i
    · subst q; rw [update_self] at hx; cases hx
    · exact light l x ((update_of_ne q ..).symm.trans hx)
  · exact (sum_congr rfl fun l m => by rw [update_of_ne fun q : l = i => c (q ▸ m)]).trans_le (a.ledger j)
theorem follows_answerN (h : Match g (Exposed s.2) u s c d st) (K : Kept u d st.sessions D) (n ops) :
    Tracks (MatchedN g u s.1.1) (Lost u) (left g u (boxHost P I U (.answer u n ops) s) c)
      (rightN g (coreHost P I U u s.1.1 (.answer u n ops) d) ((s.1.1, st), D)) := by
  have base := follows_answer h u n ops
  by_cases off : ∀ r, s.2.runs u = some r → r.p ∈ s.2.corrupt
  · obtain ⟨y, e, e'⟩ := answer_right (U := U) (g := g) (u := u) (d := d) (d' := d) (st := st) (D := D) (a := s.1.1) (n := n)
      (ops := ops) (z := .error .state) fun t => by
        rw [right_generic, host, onRun_off (h.off off)]; exact PMF.pure_map ..
    rw [e] at base
    rw [e']
    exact (PMF.pure_map (fun y : _ × CoreState P => (y.1, y.2, D)) _).subst (tracks_lift base _ fun _ _ _ y' hy m =>
      ⟨m, by rw [(PMF.mem_support_pure_iff ..).1 hy]; exact K⟩)
  obtain ⟨r, hr, hp⟩ : ∃ r, s.2.runs u = some r ∧ r.p ∉ s.2.corrupt := by simpa using off
  obtain ⟨r', hr', w⟩ := h.pair hr
  have wp : r'.p = r.p := (congrArg Run.p w :)
  obtain ⟨L, el, cl⟩ := left_eval g u (noDraw_answer (a := s.1.1) n ops r) c
  obtain ⟨same, wq⟩ := both (o := seen g c.cells) (m := id) (answer_wipe (a := s.1.1) n ops) w
  obtain ⟨y, e, e'⟩ := answer_right (U := U) (g := g) (u := u) (d := d) (st := st) (D := D) (a := s.1.1) (n := n) (ops := ops)
    (d' := { d with g := { d.g with runs := update d.g.runs u (some (eval (seen g c.cells) (answer P s.1.1 n ops r')).2) } })
    (z := (eval (seen g c.cells) (answer P s.1.1 n ops r')).1) fun t => by
      rw [right_generic, host, via_onRun hr' (by rw [h.same.2.1, wp]; exact hp), fixed_map, h.cells,
        fixed_eval _ (noDraw_answer n ops r'), PMF.pure_map, PMF.pure_map]
  rw [e] at base
  rw [e']
  refine (PMF.pure_map (fun y : _ × CoreState P => (y.1, y.2, if (eval (seen g c.cells) (answer P s.1.1 n ops r')).1.isOk then
    Answered.counted (signer P) (.answer (d.slots n)) st.sessions D else D)) _).subst
    (tracks_lift base _ fun z hz nl y' hy m => ⟨m, ?_⟩)
  rw [(PMF.mem_support_pure_iff ..).1 hy]
  have l : ¬ L := fun l => nl (.inl (by
    simp only [boxHost] at hz
    rw [plain, Plan.step, host, via_onRun hr hp, Functor.map_map, Hop.via_map, left_map, el, PMF.pure_map,
      PMF.mem_support_pure_iff] at hz
    rw [hz]; exact l))
  refine ⟨fun c => by simp at c, fun q hq => ?_⟩
  obtain rfl := put_some hq
  refine Counts.of_wipe wq ?_
  have a : Counts r d.slots st.sessions D := (K.2 r' hr').of_wipe w.symm
  have used {α : Type} {f : ℕ → Option α} {k e} (c : update f n none k = some e) : k ≠ n ∧ f k = some e := by
    by_cases ne : k = n
    · subst ne; rw [update_self] at c; cases c
    · exact ⟨ne, (update_of_ne ne ..).symm.trans c⟩
  obtain ⟨D', msgs, lv⟩ := h.live r hr
  rcases eval_answer (a := s.1.1) (seen g c.cells) n ops r with ⟨e, he⟩ | ⟨o, y, op, cm, β, ho, hn, len, ⟨e, he⟩ | ⟨hd, rule, he⟩⟩
  · rw [he] at same ⊢
    rw [refused same]; exact a
  · rw [he] at same ⊢
    rw [refused same]
    exact ⟨a.opened, fun k e c => a.live k e (used c).2, a.card, a.ledger,
      fun mu => (a.few mu).trans (List.sublist_cons_self ..).countP_le⟩
  obtain ⟨-, o', ho', -, bound⟩ := lv.nonces n _ hn
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨a1, a2, -, a4, pd, a5, a6⟩ := bound β rfl
  obtain ⟨sl, rise, -, mem⟩ := ((h.good u r hr).2.2.2 o ho).1
  have clean (x) (m : x ∈ o.S.zip ops) := (cl l).2 _ (asked_answer ho hn (congrArg Prod.fst he) m)
  have key := turned_at (val := fun j op => cellAt g c.cells (.nonce o.kid j, op)) (pad := fun j => padNow g d (.nonce o.kid j))
    (own := pd) β.g rise mem (len.trans sl.symm) hd (fun x m ne => pad_clean h hr ne (clean x m)) fun op k =>
      let ⟨e, m⟩ := own_digest mem k hd a1; (clean _ m pd (by rw [show (cellAt g c.cells (.nonce o.kid r.i, op)).1 = cm from e]; exact a5)).symm
  have ch : chAt (seen g c.cells) β.mu (steered P.R s.1.1.2 (dec (β.sum - turned β.g
      (((o.S.zip ops).map fun x => seen g c.cells (.nonce o.kid x.1 x.2)).map (·.2))))) = chOf g d s.1.1.2 o (r.place o.S) β pd := by
    rw [chOf, sub_sub, ch_bare]
    exact congrArg (fun z => chAt (bare g) β.mu (steered P.R s.1.1.2 (dec (β.sum - z)))) key
  simp only [ch] at rule he
  generalize chOf g d s.1.1.2 o (r.place o.S) β pd = ch' at rule he a6
  have a3 : d.slots n ∉ D := a.live n _ hn (Option.some_ne_none _)
  have ok : (eval (seen g c.cells) (answer P s.1.1 n ops r')).1.isOk = true := by
    rw [he] at same
    cases e : (eval (seen g c.cells) (answer P s.1.1 n ops r')).1 with
    | error e' => rw [e] at same; cases same
    | ok z => rfl
  dsimp only
  rw [if_pos ok, counted_rule a lv.light a2 a3 a6 rule, he]
  refine ⟨fun k m => (mem_insert.1 m).elim (fun q => q ▸ ⟨a2, by rw [a6]; exact Option.some_ne_none _⟩) (a.opened k),
    fun k e c hb m => (mem_insert.1 m).elim (fun q => (used c).1 ?_) (a.live k e (used c).2 hb),
    by rw [card_insert_of_notMem a3, a.card], fun j => ?_, fun mu => ?_⟩
  · exact lv.slots k n e _ (used c).2 hb hn (Option.some_ne_none _) q
  · rw [sum_insert a3, a6, Option.elim_some, add_comm]
    exact add_le_add (a.ledger j) le_rfl
  · rw [filter_insert, tried, List.countP_cons]
    split_ifs with q q'
    · exact (card_insert_le ..).trans (add_le_add (a.few mu) le_rfl)
    · obtain ⟨x, hx, rfl⟩ := q
      obtain rfl := Option.some.inj (a6.symm.trans hx)
      exact absurd (by simp) q'
    · exact (a.few mu).trans (Nat.le_succ _)
    · exact a.few mu
theorem follows_stepN (hD : DeskEffects) (h : Match g (Exposed s.2) u s c d st) (K : Kept u d st.sessions D) (nd : ¬ Dead u s.2)
    (x : Move P I) : Tracks (MatchedN g u s.1.1) (Lost u) (left g u (boxHost P I U x s) c)
      (rightN g (coreHost P I U u s.1.1 x d) ((s.1.1, st), D)) := by
  by_cases hx : ∃ n ops, x = .answer u n ops
  · obtain ⟨n, ops, rfl⟩ := hx
    exact follows_answerN h K n ops
  obtain ⟨k, q⟩ := hD P I U u s.1.1 x d (fun n ops e => hx ⟨n, ops, e⟩) fun r' hr' => by
    cases hr : s.2.runs u with
    | none => rw [h.none hr] at hr'; cases hr'
    | some r => exact h.same.2.2.1 ▸ (h.good u r hr).1
  rw [rightN_quiet g q]
  exact tracks_lift (follows_step h nd x) _ fun _ _ _ y' hy m =>
    ⟨m, K.keeps (right_leaves g k _ y' hy) (right_keeps g _ (s.1.1, st) y' hy)⟩
end Nilas.Count
