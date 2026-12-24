import Pingo.Powers.Proof.Laws
/-! From the real engine to the middle game, step by step: pads and blinds are drawn given the messages so far. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open Engine.Proof (mean_on_split on_congr on_const on_passes)
variable {G : Setting} {P : G.Label → G.Group → Prop}
variable {s : Mid G} {hid : G.Table} {i : G.Party} {ν : G.Nonce} {h : Entry G}

/-- The state of the real world with the hidden blinds and pads of `u`. -/
def realOf (P : G.Label → G.Group → Prop) (hid : G.Table) (s : Mid G) (u : G.Table) : G.Real × Tb G :=
  (⟨links P hid u, s.known, s.runs⟩, s.tab)

/-- The states of the real world behind a state of the middle game. -/
def behind (P : G.Label → G.Group → Prop) (hid : G.Table) (s : Mid G) : PMF (G.Real × Tb G) :=
  (post P hid s).map (realOf P hid s)

/-- After a send, the log matches the streams exactly if it did before and the real message is the one sent. -/
theorem matches_after (hs : Inv s) (hr : Ready s i ν h) {ρ : Rules G} {o : G.Out × G.Log}
    (ho : o ∈ (ρ.send s.table s.log h.L h.j h.v).support) (t : G.Table) :
    Matches (s.after i ν h o.2) t ↔ Matches s t ∧ send h.L h.j h.v t = o.1 := by
  obtain ⟨f1, f2, -⟩ := hr.fresh hs
  have le := hr.chain.len_le
  have shape : (h.v.len < 31 ∧ ∃ m, o.1 = .round m ∧ o.2.sent = (s.log.note h.v h.j m).sent ∧ o.2.told = s.log.told) ∨
      (¬ h.v.len < 31 ∧ ∃ m, o.1 = .verdict m ∧ o.2 = s.log.tell h.v h.j m) := by
    rcases mem_send ho with ⟨h1, h2, τ, -, rfl⟩ | ⟨h1, h2, u, rfl⟩ | ⟨h1, u, rfl⟩
    · exact .inl ⟨h1, _, by rw [Log.round, if_pos h2]; exact ⟨rfl, rfl, rfl⟩⟩
    · exact .inl ⟨h1, _, by rw [Log.round, if_neg h2]; exact ⟨rfl, rfl, rfl⟩⟩
    · exact .inr ⟨h1, _, rfl, rfl⟩
  have sent : ∀ r g j, (s.log.sent r g j).isSome → o.2.sent r g j = s.log.sent r g j := fun r g j k => by
    rcases shape with ⟨-, m, -, e, -⟩ | ⟨-, m, -, e⟩ <;> rw [e]
    · exact if_neg (by rintro ⟨rfl, rfl, rfl⟩; simp [f1] at k)
    · rfl
  have told : ∀ g j, (s.log.told g j).isSome → o.2.told g j = s.log.told g j := fun g j k => by
    rcases shape with ⟨-, m, -, -, e⟩ | ⟨-, m, -, e⟩ <;> rw [e]
    exact if_neg (by rintro ⟨rfl, rfl⟩; simp [f2] at k)
  have s1 : ∀ i' ν' h', s.hist i' ν' = some h' → ∀ r ≤ h'.v.len, r < 31 →
      o.2.sent (r + 1) (h'.v.digest r) h'.j = s.log.sent (r + 1) (h'.v.digest r) h'.j := fun i' ν' h' hh r a b =>
    sent _ _ _ ((hs.sent _ _ _).2 ⟨i', ν', h', hh, rfl, by omega, by omega, b, rfl⟩)
  have s2 : ∀ i' ν' h', s.hist i' ν' = some h' → h'.v.len = 31 → o.2.told h'.v.now h'.j = s.log.told h'.v.now h'.j :=
    fun i' ν' h' hh a => told _ _ ((hs.told _ _).2 ⟨i', ν', h', hh, rfl, a, rfl⟩)
  have new : ((h.v.len < 31 → o.2.sent (h.v.len + 1) h.v.now h.j = some (message h.L h.v t h.j)) ∧
      (h.v.len = 31 → o.2.told h.v.now h.j = some fun w => if w = h.j then 0 else toward h.L h.v t w h.j)) ↔
      send h.L h.j h.v t = o.1 := by
    rcases shape with ⟨a, m, b, e, -⟩ | ⟨a, m, b, e⟩ <;> rw [b, e, send]
    · simp [a, a.ne, Log.note, eq_comm]
    · simp [show h.v.len = 31 by omega, Log.tell, eq_comm]
  constructor
  · intro k
    have own := k i ν h (hist_self s _)
    refine ⟨fun i' ν' h' hh => ?_, new.1 ⟨fun a => by have := own.1 _ le_rfl a; rwa [cut_self] at this, own.2⟩⟩
    by_cases e : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := e
      rcases hr.next with ⟨-, z, -⟩ | ⟨r0, z1, -, z⟩
      · rw [z] at hh; cases hh
      · obtain rfl := Option.some.inj (z.symm.trans hh)
        have l0 : (cut h.v r0).len = r0 := cut_len (by omega)
        refine ⟨fun r a b => ?_, fun a => by simp only [l0] at a; omega⟩
        rw [← s1 _ _ _ hh r a b]
        simp only [l0] at a
        simp only [digest_cut a, cut_cut a]
        exact own.1 r (by omega) b
    · have := k i' ν' h' (by rwa [hist_ne _ _ e])
      exact ⟨fun r a b => (s1 _ _ _ hh r a b).symm.trans (this.1 r a b), fun a => (s2 _ _ _ hh a).symm.trans (this.2 a)⟩
  · rintro ⟨k, e'⟩ i' ν' h' hh
    by_cases e : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := e
      obtain rfl := Option.some.inj ((hist_self s _).symm.trans hh)
      refine ⟨fun r a b => ?_, (new.2 e').2⟩
      rcases a.eq_or_lt with rfl | a
      · rw [cut_self]; exact (new.2 e').1 b
      · rcases hr.next with ⟨-, -, z⟩ | ⟨r0, z1, -, z⟩
        · omega
        · have l0 : r ≤ (cut h.v r0).len := by rw [cut_len (by omega)]; omega
          have := (s1 _ _ _ z r l0 b).trans ((k _ _ _ z).1 r l0 b)
          simp only [digest_cut (show r ≤ r0 by omega), cut_cut (show r ≤ r0 by omega)] at this
          exact this
    · rw [hist_ne _ _ e] at hh
      exact ⟨fun r a b => (s1 _ _ _ hh r a b).trans ((k _ _ _ hh).1 r a b), fun a => (s2 _ _ _ hh a).trans ((k _ _ _ hh).2 a)⟩

/-- No call was lucky, no early name is complete, and the state is sound. -/
def Calm (P : G.Label → G.Group → Prop) (hid : G.Table) (s : Mid G) : Prop := Alert s hid ∧ Sound P hid.secrets s

theorem send_law (ok : G.Ok) (hs : Inv s) (ht : Truths s hid) (hr : Ready s i ν h)
    (hm : ∃ u, Matches s (tb P hid s u)) {o : G.Out × G.Log}
    (ho : o ∈ ((midRules hid).send s.table s.log h.L h.j h.v).support) (ha : Calm P hid (s.after i ν h o.2)) :
    (post P hid s).map (fun u => send h.L h.j h.v (tb P hid s u)) =
      ((midRules hid).send s.table s.log h.L h.j h.v).map Prod.fst := by
  have so := ha.2 i ν h (hist_self s _)
  have nf : ¬ Flawed P h.L h.j h.v := by have := so.1 _ le_rfl; rwa [cut_self] at this
  unfold send Rules.send
  split_ifs with lt k
  · rw [post, on_const hm _ fun u a => congrArg Out.round (round_done ok hs hr lt k a)]
    simp only [midRules, PMF.pure_map, Log.round, if_pos k]
  · have := congrArg (PMF.map Out.round) (round_fresh hs hr hm lt nf k)
    simp only [PMF.map_comp] at this ⊢
    refine this.trans ?_
    congr 1; funext u; simp only [comp, Log.round, if_neg k]
  · rw [verdict_law ok hs ht hr hm lt nf fun a => ⟨?_, ?_⟩, PMF.map_comp]; rfl
    · obtain ⟨list, hp⟩ := hr.chain.parse
      exact ha.1.1 _ _ _ hr.chain fun e => ha.1.2 _ _ _ hp e (hr.started hs a _)
    · rcases send_log ho with ⟨b, -⟩ | ⟨b, -⟩ | ⟨-, m, e⟩
      · exact absurd b lt
      · exact absurd b lt
      · rw [Mid.Rest, if_neg lt] at a
        have := so.2 (le_antisymm hr.chain.len_le (not_lt.1 lt)) fun l hl => by
          simp only [Mid.after, e, Log.tell]
          by_cases k : l = h.j
          · simp [k]
          · simpa [k] using a l hl k
        simp only [Mid.after, e] at this
        exact this

/-- The part of a step from a send on. -/
theorem send_step (ok : G.Ok) (hs : Inv s) (ht : Truths s hid) (hm : ∃ u, Matches s (tb P hid s u))
    {T : Tb G} (e : ∀ z a, s.tab z = some a → T z = some a) (hr : Ready (s.at T) i ν h)
    (u : G.Out → G.Real × Tb G → ℝ≥0∞) (hu : ∀ a t, u a t ≤ 1) :
    mean (post P hid s) (fun y => u (send h.L h.j h.v (tb P hid s y))
        (⟨links P hid y, s.known, s.runs.set i ν (.live h.L h.j h.v)⟩, T)) ≤
      mean ((s.at T).sends (midRules hid) i ν h)
        fun r => if Clean r.2.tab ∧ Calm P hid r.2 then mean (behind P hid r.2) (u r.1) else 1 := by
  by_cases k : Clean T ∧ ∃ o ∈ ((midRules hid).send s.table s.log h.L h.j h.v).support, Calm P hid ((s.at T).after i ν h o.2)
  · obtain ⟨cl, o, ho, ca⟩ := k
    have hs' := hs.at e cl
    refine (mean_on_split hm (fun y => send h.L h.j h.v (tb P hid s y)) fun a y =>
      u a (⟨links P hid y, s.known, s.runs.set i ν (.live h.L h.j h.v)⟩, T)).le.trans ?_
    have law := send_law ok hs' ht hr hm ho ca
    rw [show (given (unif G.Table) fun u => Matches s (tb P hid s u)).map (fun y => send h.L h.j h.v (tb P hid s y)) = _ from law,
      Mid.sends, mean_map, mean_map]
    refine mean_mono _ fun b hb => ?_
    split_ifs
    · rw [behind, mean_map, post, on_congr fun y => matches_after hs' hr hb _]
      rfl
    · exact mean_le_one _ fun _ => hu _ _
  · refine (mean_le_one _ fun _ => hu _ _).trans (le_mean _ fun o ho => ?_)
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    rw [if_neg fun a => k ⟨a.1, b, hb, a.2⟩]

theorem table_eq (hk : s.known.isSome) (u : G.Table) : (realOf P hid s u).1.table = tb P hid s u := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk
  simp only [realOf, Real.table, tb, Mid.table, e, Option.getD_some]

theorem secrets_tb (u : G.Table) : Table.secrets (tb P hid s u) = mix hid.secrets s.table.secrets := by
  funext x A; simp [Table.secrets, mix, links, redraw, IsLink]

theorem tab_eq (u : G.Table) : (realOf P hid s u).2 = s.tab := rfl

theorem le_if {P : Prop} {_ : Decidable P} {a b : ℝ≥0∞} (h : a ≤ 1) (e : a = b) : a ≤ if P then b else 1 := by split_ifs; exact e.le; exact h

theorem simulate (ok : G.Ok) {hid : G.Table} {s : Mid G} (hs : Inv s) (ht : Truths s hid)
    (ha : Calm P hid s) (hm : ∃ u, Matches s (tb P hid s u)) (c : G.Call)
    (u : Call.Ans G c → G.Real × Tb G → ℝ≥0∞) (hu : ∀ a t, u a t ≤ 1) :
    mean (behind P hid s) (fun t => mean (G.real.answer c t) fun r => u r.1 r.2) ≤
      mean (gen (midRules hid) c s)
        (fun r => if Clean r.2.tab ∧ Calm P hid r.2 then mean (behind P hid r.2) (u r.1) else 1) + hit c s := by
  have real : ∀ t : G.Real × Tb G, mean (G.real.answer c t) (fun r => u r.1 r.2) =
      mean (lawWith (ro (Hash.law G)) (engine c t.1) t.2) fun r => u r.1.1 (r.1.2, r.2) := fun t => mean_map _ _ _
  have one : ∀ a (f : G.Table → G.Real × Tb G), mean (post P hid s) (fun y => u a (f y)) ≤ 1 := fun a f =>
    mean_le_one _ fun _ => hu _ _
  have same : ∀ a, mean (post P hid s) (fun y => u a (realOf P hid s y)) ≤
      if Clean s.tab ∧ Calm P hid s then mean (behind P hid s) (u a) else 1 := fun a => le_if (one _ _) (mean_map _ _ _).symm
  rw [behind, mean_map]
  simp only [real]
  cases c with
  | hash z =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen, mean_lawWith_map, lawWith_call, mean_map, tab_eq]
    rw [mean_comm]
    exact mean_mono _ fun r _ => le_if (one _ _) (mean_map (post P hid s) (realOf P hid (s.at r.2)) _).symm
  | fix k =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen, mean_lawWith_pure, mean_pure]
    cases e : s.known with
    | some k' => simpa only [realOf, e, Option.getD_some, Option.isSome_some, if_true] using same ()
    | none =>
      have none : ∀ i ν h, s.hist i ν ≠ some h := fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this
      refine le_if (one _ _) ?_
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, behind, mean_map, realOf, e, Option.getD_none, post]
      refine congrArg (mean · _) (on_congr fun y => iff_of_true ?_ ?_) <;> exact fun _ _ _ hh => absurd hh (none _ _ _)
  | draw i =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen, mean_lawWith_map]
    by_cases k : i ∉ G.corrupt ∧ s.known.isSome
    · have : ∀ y, (realOf P hid s y).1.runs.draw (Q := G.Hash) (R := Hash.Ans G) (realOf P hid s y).1.known.isSome i =
          (fun ν => (some ν, if s.runs i ν = .unused then s.runs.set i ν .drawn else s.runs)) <$> sample (unif G.Nonce) :=
        fun _ => if_pos k
      simp only [this, if_pos k, mean_lawWith_map, mean_lawWith_sample, mean_map]
      rw [mean_comm]
      exact mean_mono _ fun ν _ => le_if (one _ _) (mean_map (post P hid s) _ _).symm
    · have : ∀ y, (realOf P hid s y).1.runs.draw (Q := G.Hash) (R := Hash.Ans G) (realOf P hid s y).1.known.isSome i =
          pure (none, s.runs) := fun _ => if_neg k
      simp only [this, if_neg k, mean_lawWith_pure, mean_pure]
      exact same none
  | start i ν x =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen]
    by_cases k : s.runs i ν = .drawn
    · simp only [show ∀ y, (realOf P hid s y).1.runs i ν = .drawn from fun _ => k, k, if_true]
      cases e : opens i ν x with
      | none =>
        simp only [mean_lawWith_pure, mean_pure]
        exact le_if (one _ _) (mean_map (post P hid s) (realOf P hid (s.stop i ν)) _).symm
      | some y =>
        obtain ⟨L, j⟩ := y
        simp only [mean_lawWith_call_seq, mean_lawWith_pure, mean_bind, mean_map, table_eq (hs.drawn _ _ k).2, tab_eq]
        rw [mean_comm]
        exact mean_mono _ fun r hr => send_step ok hs ht hm (ro_extends hr) (ready_start hs k e hr)
          (fun a => u (some (r.1, a))) fun _ _ => hu _ _
    · simpa only [show ∀ y, (realOf P hid s y).1.runs i ν = s.runs i ν from fun _ => rfl, if_neg k, mean_lawWith_pure, mean_pure]
        using same none
  | reply i ν e =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen, show ∀ y, (realOf P hid s y).1.runs i ν = s.runs i ν from fun _ => rfl]
    cases k : s.runs i ν with
    | live L j v =>
      obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ k
      simp only [hx]
      split_ifs with lt
      · simp only [mean_lawWith_seq, mean_bind, tab_eq]
        rw [mean_comm]
        refine mean_mono _ fun r hr => ?_
        cases e' : r.1 with
        | none =>
          simp only [mean_lawWith_pure, mean_pure]
          exact le_if (one _ _) (mean_map (post P hid s) (realOf P hid ((s.at r.2).stop i ν)) _).symm
        | some v' =>
          simp only [mean_lawWith_pure, table_eq (hs.entry _ _ _ hx).2.1]
          exact send_step ok hs ht hm (advance_extends hr) (ready_reply hs k hx lt hr e') u hu
      · simpa only [mean_lawWith_pure, mean_pure] using same .stop
    | _ => simpa only [mean_lawWith_pure, mean_pure] using same .stop
  | verdict i ν y =>
    simp only [engine, gen, hit, show ∀ y, (realOf P hid s y).1.runs i ν = s.runs i ν from fun _ => rfl]
    cases k : s.runs i ν with
    | live L j v =>
      obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ k
      have c := (hs.entry _ _ _ hx).2.2.2.1
      by_cases lt : v.len < 31
      · simpa only [if_pos lt, mean_lawWith_pure, mean_pure, add_zero] using same ()
      have e : v.len = 31 := le_antisymm c.len_le (not_lt.1 lt)
      simp only [if_neg lt, mean_lawWith_pure, table_eq (hs.entry _ _ _ hx).2.1]
      by_cases may : Others L j (s.log.told v.now) ∧ s.log.Agrees v
      · refine le_trans ?_ le_self_add
        have z := (delta_cases hs ht c e (hs.complete hx e may.1).2.2.1).1 may.2
        have own : ∀ w ∈ (post P hid s).support, y + toward L v (tb P hid s w) j j = 0 ↔ s.log.Passes s.table L j v y :=
          fun w hw => by
            rw [own_value ok hs c (hs.honest hx) may.1 (on_passes hm hw) (.inr rfl) z, add_eq_zero_iff_eq_neg, neg_sub]
            simp [Log.Passes, may]
        have out : ∀ w, powers L v.seen (points L j (tb P hid s w) v.pid) =
            ((s.shown v.pid).getD ⟨L, v, truePts L v (mix hid s.table)⟩).pts j := fun w => by
          rw [points_tb]
          obtain ⟨b, hb⟩ := hs.first_pass hx e may.1 (truePts L v (mix hid s.table))
          cases k : s.shown v.pid with
          | none => rfl
          | some z => rw [k, Option.getD_some] at hb; rw [Option.getD_some, ht.2 _ _ k, hb]; rfl
        split_ifs with p <;> rw [mean_pure] <;> refine le_if (one _ _) ?_
        · exact (mean_congr _ fun w hw => by rw [if_pos ((own w hw).2 p), out]; rfl).trans
            (mean_map (post P hid s) (realOf P hid (s.pass i ν L j v _)) _).symm
        · exact (mean_congr _ fun w hw => by rw [if_neg fun a => p ((own w hw).1 a)]; rfl).trans
            (mean_map (post P hid s) (realOf P hid (s.stop i ν)) _).symm
      · rw [if_neg fun p : s.log.Passes s.table L j v y => may ⟨p.1, p.2.1⟩, mean_pure]
        refine (mean_le_add_bad _ (B := fun w => y + toward L v (tb P hid s w) j j = 0)
          (g' := fun w => u () (realOf P hid (s.stop i ν) w)) (fun _ => hu _ _) fun w _ a => by rw [if_neg a]; rfl).trans ?_
        refine add_le_add (le_if (one _ _) (mean_map (post P hid s) (realOf P hid (s.stop i ν)) _).symm) ?_
        have := congrArg (mean · fun a => ind (a = -y)) (test_law ok hs ht ha.1 ha.2 hx hm e may)
        simp only [mean_map] at this
        rw [mean_ind_eq (unif G.F), unif_apply] at this
        simp only [add_eq_zero_iff_neg_eq, eq_comm (a := -y), this, one_div, le_refl]
    | _ => simpa only [mean_lawWith_pure, mean_pure, add_zero] using same ()
  | result i ν =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen, mean_lawWith_pure, mean_pure]
    exact same (s.runs i ν).output
  | pieces A pid =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen, mean_lawWith_pure, mean_pure]
    refine le_trans (le_of_eq (mean_congr _ fun w _ => ?_)) (same _)
    congr 1
    by_cases p : s.runs.Passed pid
    · obtain ⟨i, ν, o, k⟩ := id p
      obtain ⟨h, hh, -⟩ := hs.passed _ _ _ _ k
      rw [if_pos p, if_pos (by exact p), table_eq (hs.entry _ _ _ hh).2.1, secrets_tb]
      rfl
    · rw [if_neg p, if_neg (by exact p)]
  | plain A x =>
    refine le_trans ?_ le_self_add
    simp only [engine, gen, readPlain, mean_lawWith_map, lawWith_call, mean_map, tab_eq]
    rw [mean_comm]
    refine mean_mono _ fun r _ => le_if (mean_le_one _ fun _ => hu _ _) (Eq.trans (mean_congr _ fun w _ => ?_)
      (mean_map (post P hid s) (realOf P hid (s.at r.2)) _).symm)
    congr 1
    by_cases p : s.known.isSome ∧ G.parse x = none
    · rw [if_pos p, if_pos (by exact p), table_eq p.1, secrets_tb]
      rfl
    · rw [if_neg p, if_neg (by exact p)]

theorem matches_step (ok : G.Ok) {hid : G.Table} {s : Mid G} (hs : Inv s) (ht : Truths s hid)
    (hm : ∃ u, Matches s (tb P hid s u)) {c : G.Call} {o : Call.Ans G c × Mid G}
    (ho : o ∈ (gen (midRules hid) c s).support) (hc : Clean o.2.tab) (ha' : Calm P hid o.2) :
    ∃ u, Matches o.2 (tb P hid o.2 u) := by
  have := hs.shape ho
  generalize o.2 = s' at this hc ha'
  cases this with
  | fix k e =>
    exact ⟨hid, fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this⟩
  | send T i ν h o e a b =>
    have hs' := hs.at e hc
    have : o.1 ∈ ((post P hid (s.at T)).map fun u => send h.L h.j h.v (tb P hid (s.at T) u)).support := by
      rw [send_law ok hs' ht a hm b ha']
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, b, rfl⟩
    obtain ⟨u, hu, e'⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    exact ⟨u, (matches_after hs' a b _).2 ⟨on_passes (K := fun u => Matches (s.at T) (tb P hid (s.at T) u)) hm hu, e'⟩⟩
  | _ => exact hm

end Pingo.Powers.Proof
