import Potluck.Static.Algebra
/-! Hop 2: the relation between the two games, and what the PRF calls do. -/
namespace Faest.Static.Out
open Prog hiding pure bind
open Group (Sid Coins Request lazily)
open Thr (ex val ex_bind ex_pure)
open Run LinAlg
open Thr.Hid (get_ofFn vext)
set_option linter.unusedSectionVars false
variable {G : Group} [GF.IsField G.C.P.lam] (E : Setup G) (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P) (lbl : G.C.Mu)

def key (r : Request G) (ij : G.Party × G.Party) : KeyName G × MaskInput G := ((E.pairLabel r.sid, [ij.1, ij.2]), lbl, r, ij)

theorem key_eq {r r' a b} : key E lbl r a = key E lbl r' b ↔ r = r' ∧ a = b :=
  ⟨fun h => ⟨congrArg (·.2.2.1) h, congrArg (·.2.2.2) h⟩, fun h => by rw [h.1, h.2]⟩

abbrev Edges (G : Group) := List ((KeyName G × MaskInput G) × G.Word)
abbrev Parts (G : Group) := List ((Request G × G.Party) × G.Word)
def edge (M : Edges G) (r : Request G) (ij : G.Party × G.Party) : G.Word := (M.lookup (key E lbl r ij)).getD G.zeros
def keysOf (r : Request G) (i : G.Party) := (E.peers r.Q i).map fun j => key E lbl r (G.pair i j)

theorem X_masks (r i) (l : List G.Party) (T : Outputs G) (F) :
    X (S := PrfSig G) H idealPrf (mapList (fun j => pairMask E lbl r (G.pair i j)) l) T F =
      many (l.map fun j => key E lbl r (G.pair i j)) T.2 fun ms M => F ms (T.1, M) := by
  induction l generalizing T F with
  | nil => rfl
  | cons j l ih =>
    simp only [mapList, X_bind, X_pure, ih, List.map_cons, many]
    rw [pairMask, ask, X_query]
    simp only [idealPrf, bind_eq, pure_eq, ex_bind, ex_pure, ex_lazily H ((Thr.samples_random _).vec _), X_pure]
    rfl

theorem X_expand (sid) (l : List G.Party) (hl : l.Nodup) (given : CV G) (T : Outputs G)
    (hT : ∀ e ∈ T.1, e.1.2.2.1 = sid → e.1.2.2.2 ∉ l) (F) :
    X (S := PrfSig G) H idealPrf (expandAll E lbl sid l given) T F = avg fun f : G.Party → Coins G =>
      F (Vector.ofFn fun i => if i ∈ l then f i else given[i])
        ((l.map fun i => (((E.seedLabel sid, [i]), lbl, sid, i), f i)).reverse ++ T.1, T.2) := by
  induction l generalizing given T with
  | nil =>
    refine (avg_const (α := G.Party → Coins G) _).symm.trans (avg_congr fun f => ?_)
    rw [show (Vector.ofFn fun i => if i ∈ [] then f i else given[i]) = given from vext fun i => by rw [get_ofFn]; rfl]
    rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have fresh : T.1.lookup ((E.seedLabel sid, [i]), lbl, sid, i) = none :=
      List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun h => hT e he (by rw [← h]) (by rw [← h]; exact List.mem_cons_self)
    rw [expandAll, X_query, avg_upd i, avg_comm]
    simp only [idealPrf, bind_eq, pure_eq, ex_bind, ex_pure, ex_lazily H Thr.samples_coins, once, fresh]
    refine avg_congr fun c => (ih hl.2 _ _ fun e he hs => ?_).trans (avg_congr fun f => ?_)
    · rcases List.mem_cons.1 he with rfl | he
      · exact hl.1
      · exact fun m => hT e he hs (List.mem_cons_of_mem _ m)
    refine congr (congrArg F (congrArg Vector.ofFn (funext fun j => ?_))) ?_
    · by_cases h : j = i
      · subst h; simp [hl.1, upd_same]
      · simp [h, upd_ne _ _ h, Ne.symm (Fin.val_ne_of_ne h)]
    · rw [List.map_cons, List.reverse_cons, List.append_assoc, upd_same,
        List.map_congr_left (l := l) (g := fun j => (((E.seedLabel sid, [j]), lbl, sid, j), upd f i c j)) fun j hj => by
          rw [upd_ne _ _ fun e : j = i => hl.1 (e ▸ hj)]]
      rfl

theorem X_expand' (sid : Sid G) (hl : sid.signers.Nodup) (given : CV G) (T : Outputs G) (hT : ∀ e ∈ T.1, e.1.2.2.1 ≠ sid) :
    ∃ tb : CV G → List ((KeyName G × CoinsInput G) × Coins G), (∀ f, ∀ e ∈ tb f, e ∈ T.1 ∨ e.1.2.2.1 = sid) ∧ ∀ F,
      X (S := PrfSig G) H idealPrf (expandAll E lbl sid (sid.signers.filter (· ∉ E.corrupt)) given) T F =
        avg fun f => F (E.merge sid f given) (tb f, T.2) := by
  refine ⟨fun f => ((sid.signers.filter (· ∉ E.corrupt)).map fun i => (((E.seedLabel sid, [i]), lbl, sid, i), f[i])).reverse ++ T.1,
    fun f e he => ?_, fun F => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he); exact .inr rfl
    · exact .inl he
  · rw [X_expand E H lbl sid _ (hl.filter _) given T fun e he h => absurd h (hT e he), ← Reg.vecToFun]
    simp only [Setup.merge, List.mem_filter, decide_eq_true_eq]

theorem mem_peers {Q i j} : j ∈ E.peers Q i ↔ j ∈ G.members Q ∧ j ∉ E.corrupt ∧ j ≠ i := by simp [Setup.peers]

/-- The real coins `c`, the dummy pads `d` and the MAC keys `o` of one session. -/
def Fit (sid : Sid G) (pre : G.C.Presig) (c d o : CV G) : Prop := ∀ i : G.Party, i ∈ sid.signers → i ∉ E.corrupt →
  c[i].s = G.addMul d[i].s (G.vanishing E.corrupt i) (G.ticket pre.a o) ∧
  c[i].pad = G.addMul d[i].pad (G.vanishing E.corrupt i) ((E.code sid).encode (G.nodesOf pre)) ∧ G.mac c[i] = G.mac o[i]

/-- The parts explain the masks that have been sampled. `tk` relates a request to its ticket. -/
structure Net (tk : Request G → G.Word → Prop) (votes : List G.Vote) (M : Edges G) (P : Parts G) : Prop where
  parts : ∀ r i w, P.lookup (r, i) = some w → (∃ v ∈ votes, v.req = r ∧ v.party = i) ∧
    (∀ x ∈ keysOf E lbl r i, (M.lookup x).isSome) ∧ ∃ x, tk r x ∧ w = part E r.Q (edge E lbl M r) x i
  edges : ∀ r i j, (M.lookup (key E lbl r (G.pair i j))).isSome → (P.lookup (r, i)).isSome ∨ (P.lookup (r, j)).isSome

variable {E lbl} in
theorem part_keep {xs} {M M' : Edges G} (g : Grow xs M M') {r i} (h : ∀ x ∈ keysOf E lbl r i, (M.lookup x).isSome) (x) :
    part E r.Q (edge E lbl M' r) x i = part E r.Q (edge E lbl M r) x i := by
  unfold part
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  unfold edge; rw [g.keep _ (h _ (List.mem_map.2 ⟨j, hj, rfl⟩))]

variable {E lbl} in
theorem Net.step {tk votes M M' P} {P' : Parts G} (h : Net E lbl tk votes M P) {r i x} (msg) (hx : tk r x)
    (g : Grow (keysOf E lbl r i) M M')
    (hP : ∀ y, P'.lookup y = if y = (r, i) then some (part E r.Q (edge E lbl M' r) x i) else P.lookup y) :
    Net E lbl tk (⟨r, i, msg⟩ :: votes) M' P' := by
  refine ⟨fun r' j w e => ?_, fun r' a b e => ?_⟩
  · rw [hP] at e
    split at e
    · next q =>
      cases q
      exact ⟨⟨_, List.mem_cons_self, rfl, rfl⟩, fun y hy => (g.dom y).2 (.inr hy), x, hx, (Option.some.inj e).symm⟩
    · obtain ⟨⟨v, hv, e⟩, d, y, hy, w⟩ := h.parts _ _ _ e
      exact ⟨⟨v, List.mem_cons_of_mem _ hv, e⟩, fun y hy => (g.dom y).2 (.inl (d y hy)), y, hy, w.trans (part_keep g d y).symm⟩
  · have up (y) (hy : (P.lookup y).isSome) : (P'.lookup y).isSome := by rw [hP]; split; rfl; exact hy
    have me : (P'.lookup (r, i)).isSome := by rw [hP, ite_eq_left rfl]; rfl
    rcases (g.dom _).1 e with e | e
    · exact (h.edges _ _ _ e).imp (up _) (up _)
    · obtain ⟨j, -, e⟩ := List.mem_map.1 e
      obtain ⟨rfl, e'⟩ := (key_eq E lbl).1 e
      rcases pair_eq.1 e' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl me
      · exact .inr me

def Ticket (c : Thr.Base G) (r : Request G) (w : G.Word) : Prop :=
  ∃ e, c.sessions.lookup r.sid = some e ∧ w = G.eval (G.ticket e.1.a e.2) r.mu

def Backed (votes : List G.Vote) (e : Sid G × Bits × G.C.Mu) : Prop :=
  val H (G.C.digest pk e.2.1) = e.2.2 ∧ ∃ r ∈ G.complete E.corrupt votes, r.sid = e.1 ∧ r.mu = e.2.2

structure Rel (s : State G) (T : Outputs G) (o : Outer G) (c : Thr.Core G) : Prop where
  checks : s.checks = o.passed.map fun b => if b then some k else none
  votes : s.votes = o.votes
  signed : s.signed = c.base.signed
  sessions : ∀ sid, (s.sessions.lookup sid = none ∧ o.sessions.lookup sid = none ∧ c.base.sessions.lookup sid = none) ∨
    ∃ pre x y z, s.sessions.lookup sid = some (pre, x) ∧ o.sessions.lookup sid = some y ∧
      c.base.sessions.lookup sid = some (pre, z) ∧ Fit E sid pre x y z
  table : ∀ e ∈ T.1, (s.sessions.lookup e.1.2.2.1).isSome
  net : Net E lbl (Ticket c.base) o.votes T.2 o.parts
  released : ∀ e ∈ c.released, Backed E H pk o.votes e

theorem mem_complete {c} {votes : List G.Vote} {r} : r ∈ G.complete c votes ↔
    (∃ v ∈ votes, v.req = r) ∧ ∀ i ∈ G.members r.Q, i ∈ c ∨ ∃ v ∈ votes, v.req = r ∧ v.party = i := by
  simp [Group.complete]

variable {E H pk} in
theorem Backed.cons {votes e} (h : Backed E H pk votes e) (v) : Backed E H pk (v :: votes) e := by
  obtain ⟨d, r, hr, e⟩ := h
  rw [mem_complete] at hr
  exact ⟨d, r, mem_complete.2 ⟨hr.1.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩,
    fun i hi => (hr.2 i hi).imp id (·.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)⟩, e⟩

/-- The masked share of the ticket is distributed as the simulator's part. -/
theorem part_le {z} (hz : Thr.Hid.Van E.corrupt z) (ht : 0 < G.t) (hn : G.n < 2 ^ G.C.P.lam) {c : Thr.Core G} {votes M P}
    (h : Net E lbl (Ticket c.base) votes M P) {r : Request G} {i msg e} (he : c.base.sessions.lookup r.sid = some e)
    (hQ : G.t ≤ (G.members r.Q).length) (hi : i ∈ G.members r.Q) (hh : i ∉ E.corrupt) (hm : val H (G.C.digest pk msg) = r.mu)
    (F : G.Word → Edges G → Rat) (F' : G.Word × Parts G → Thr.Core G → Rat)
    (hF : ∀ w M' P' rel, Net E lbl (Ticket c.base) (⟨r, i, msg⟩ :: votes) M' P' →
      (∀ x ∈ rel, x ∈ c.released ∨ Backed E H pk (⟨r, i, msg⟩ :: votes) x) → F w M' ≤ F' (w, P') ⟨c.base, rel⟩) :
    many (keysOf E lbl r i) M (fun ms => F (ms.foldr G.plus (own E r.Q i (G.eval (G.ticket e.1.a e.2) r.mu)))) ≤
      X (S := TicketApi G) H (office E k pk) (lazily (newPart E P r i msg) (r, i) P) c F' := by
  have hx : Ticket c.base r (G.eval (G.ticket e.1.a e.2) r.mu) := ⟨e, he, rfl⟩
  have uniq {y} (hy : Ticket c.base r y) : y = G.eval (G.ticket e.1.a e.2) r.mu := by
    obtain ⟨e', h, rfl⟩ := hy; rw [Option.some.inj (he.symm.trans h)]
  have off : office E k pk (.ticket r.sid msg r.mu) c =
      .pure (G.eval (G.ticket e.1.a e.2) r.mu, ⟨c.base, (r.sid, msg, r.mu) :: c.released⟩) := by simp only [office, he]; rfl
  generalize G.eval (G.ticket e.1.a e.2) r.mu = x at hx uniq off
  have bound (g : G.Word → Rat) (hg : ∀ M', Grow (keysOf E lbl r i) M M' →
      F (part E r.Q (edge E lbl M' r) x i) M' ≤ g (part E r.Q (edge E lbl M' r) x i)) :
      many (keysOf E lbl r i) M (fun ms => F (ms.foldr G.plus (own E r.Q i x))) ≤
        many (keysOf E lbl r i) M fun ms _ => g (ms.foldr G.plus (own E r.Q i x)) :=
    many_mono G.zeros _ _ fun M' gr => by rw [keysOf, List.map_map]; exact hg M' gr
  have old {j w M'} (e : P.lookup (r, j) = some w) (g : Grow (keysOf E lbl r i) M M') : part E r.Q (edge E lbl M' r) x j = w := by
    obtain ⟨-, d, y, hy, rfl⟩ := h.parts _ _ _ e
    rw [uniq hy, part_keep g d]
  unfold lazily
  cases hl : P.lookup (r, i) with
  | some w =>
    refine Rat.le_trans (bound (fun _ => F' (w, P) c) fun M' g => ?_) (by rw [many_const]; exact Rat.le_refl)
    rw [old hl g]
    exact hF w M' P c.released (h.step msg hx g fun y => by rw [old hl g]; split; rwa [‹y = _›]; rfl) fun _ => .inl
  | none =>
    simp only [bind_eq, pure_eq, X_bind, X_pure, newPart]
    split
    · next all =>
      have all (j) (hj : j ∈ E.peers r.Q i) := Option.isSome_iff_exists.1 (List.all_eq_true.1 all j hj)
      rw [X_query, off, ex_pure, X_pure]
      generalize hw : List.foldr G.plus _ (List.map _ (E.peers r.Q i)) = w
      refine Rat.le_trans (bound (fun _ => F' (w, ((r, i), w) :: P) ⟨c.base, (r.sid, msg, r.mu) :: c.released⟩) fun M' g => ?_)
        (by rw [many_const]; exact Rat.le_refl)
      have eq : part E r.Q (edge E lbl M' r) x i = w := by
        rw [last_part E hz ht hn hQ hi hh, ← hw]
        refine congrArg _ (List.map_congr_left fun j hj => ?_)
        obtain ⟨u, e⟩ := all j hj
        rw [old e g, e]; rfl
      rw [eq]
      refine hF _ _ _ _ (h.step msg hx g fun y => by rw [eq, lookup_cons]) fun y hy => ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · refine .inr ⟨hm, r, mem_complete.2 ⟨⟨_, List.mem_cons_self, rfl⟩, fun j hj => Classical.or_iff_not_imp_left.2 fun hc => ?_⟩, rfl, rfl⟩
        by_cases e : j = i
        · exact ⟨_, List.mem_cons_self, rfl, e.symm⟩
        · obtain ⟨u, e⟩ := all j ((mem_peers E).2 ⟨hj, hc, e⟩)
          exact (h.parts _ _ _ e).1.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · exact .inl hy
    · next all =>
      obtain ⟨j, hj, e⟩ := List.all_eq_false.1 (Bool.eq_false_iff.2 all)
      rw [X_samples _ _ ((Thr.samples_random _).vec _), ← many_fresh reg_left reg_right (own E r.Q i x) (keysOf E lbl r i) ?_ M ?_]
      · exact bound (fun w => F' (w, ((r, i), w) :: P) c) fun M' g =>
          hF _ _ _ c.released (h.step msg hx g fun y => lookup_cons ..) fun _ => .inl
      · refine nodup_map_of_inj ((members_nodup _).filter _) fun a b e => ?_
        rcases pair_eq.1 ((key_eq E lbl).1 e).2 with e | e
        · exact e.2
        · exact e.2.trans e.1
      · refine ⟨_, List.mem_map.2 ⟨j, hj, rfl⟩, Option.not_isSome_iff_eq_none.1 fun s => ?_⟩
        exact (h.edges _ _ _ s).elim (by rw [hl]; nofun) e

end Faest.Static.Out
