import Selection.Proof.Threshold.OuterAlg
/-! The relation between the two games of the outer hop, and what the calls of the PRF do. -/
namespace Selection.Thr.Out
open Faest
open Faest.Prog hiding pure bind
open Faest.Thr (samples_random)
open Faest.Group (lazily)
open Protocol
variable {G : Protocol} (F : G.S.Functions) (pk : G.S.PK) (w : G.S.Key)

def key (r : G.Request) (ij : G.Party × G.Party) : KeyName G × G.MaskInput := (.pair ij, pk, r)

theorem key_eq {r r' a b} : key pk r a = key pk r' b ↔ r = r' ∧ a = b :=
  ⟨fun h => ⟨congrArg (·.2.2) h, KeyName.pair.inj (congrArg (·.1) h)⟩, fun h => by rw [h.1, h.2]⟩

abbrev Edges (G : Protocol) := List ((KeyName G × G.MaskInput) × G.Word)
abbrev Parts (G : Protocol) := List ((G.Request × G.Party) × G.Word)
def edge (M : Edges G) (r : G.Request) (ij : G.Party × G.Party) : G.Word := (M.lookup (key pk r ij)).getD zeros
def keysOf (r : G.Request) (i : G.Party) := (G.peers r.2.1 i).map fun j => key pk r (G.pair i j)

theorem X_masks (sid Q Y i) (l : List G.Party) (T : G.Outputs) (U) :
    X (S := G.PrfSig) F G.idealPrf
      (mapList (β := G.Word) (fun j => ask (S := G.PrfSig) (.mask (.pair (G.pair i j)) (pk, sid, Q, Y))) l) T U =
      many (l.map fun j => key pk (sid, Q, Y) (G.pair i j)) T.2 fun ms M => U ms (T.1, M) := by
  induction l generalizing T U with
  | nil => rfl
  | cons j l ih =>
    simp only [mapList, X_bind, X_pure, ih, List.map_cons, many]
    rw [ask, X_query]
    simp only [idealPrf, bind_eq, pure_eq, ex_bind, ex_pure, ex_lazily F ((samples_random _).vec _), X_pure]
    rfl

theorem X_expand (sid) (l : List G.Party) (hl : l.Nodup) (given : CV G) (T : G.Outputs)
    (hT : ∀ e ∈ T.1, e.1.2.2.1 = sid → e.1.2.2.2 ∉ l) (U) :
    X (S := G.PrfSig) F G.idealPrf (G.expandAll pk sid l given) T U = avg fun f : G.Party → Coins G =>
      U (Vector.ofFn fun i => if i ∈ l then f i else given[i])
        ((l.map fun i => ((.seed sid i, pk, sid, i), f i)).reverse ++ T.1, T.2) := by
  induction l generalizing given T with
  | nil =>
    refine (avg_const (α := G.Party → Coins G) _).symm.trans (avg_congr fun f => ?_)
    rw [show (Vector.ofFn fun i => if i ∈ [] then f i else given[i]) = given from vext fun i => by rw [get_ofFn]; rfl]
    rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have fresh : T.1.lookup (.seed sid i, pk, sid, i) = none :=
      List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun h => hT e he (by rw [← h]) (by rw [← h]; exact List.mem_cons_self)
    rw [expandAll, X_query, avg_upd i, avg_comm]
    simp only [idealPrf, bind_eq, pure_eq, ex_bind, ex_pure, ex_lazily F samples_coins, once, fresh]
    refine avg_congr fun c => (ih hl.2 _ _ fun e he hs => ?_).trans (avg_congr fun f => ?_)
    · rcases List.mem_cons.1 he with rfl | he
      · exact hl.1
      · exact fun m => hT e he hs (List.mem_cons_of_mem _ m)
    refine congr (congrArg U (congrArg Vector.ofFn (funext fun j => ?_))) ?_
    · by_cases h : j = i
      · subst h; simp [hl.1, upd_same]
      · simp [h, upd_ne _ _ h, Ne.symm (Fin.val_ne_of_ne h)]
    · rw [List.map_cons, List.reverse_cons, List.append_assoc, upd_same,
        List.map_congr_left (l := l) (g := fun j => ((KeyName.seed sid j, pk, sid, j), upd f i c j)) fun j hj => by
          rw [upd_ne _ _ fun e : j = i => hl.1 (e ▸ hj)]]
      rfl

theorem X_expand' (sid : Sid G) (hl : sid.signers.Nodup) (given : CV G) (T : G.Outputs) (hT : ∀ e ∈ T.1, e.1.2.2.1 ≠ sid) :
    ∃ tb : CV G → List ((KeyName G × G.CoinsInput) × Coins G), (∀ f, ∀ e ∈ tb f, e ∈ T.1 ∨ e.1.2.2.1 = sid) ∧ ∀ U,
      X (S := G.PrfSig) F G.idealPrf (G.expandAll pk sid (sid.signers.filter (· ∉ G.corrupt)) given) T U =
        avg fun f => U (G.merge sid f given) (tb f, T.2) := by
  refine ⟨fun f => ((sid.signers.filter (· ∉ G.corrupt)).map fun i => ((.seed sid i, pk, sid, i), f[i])).reverse ++ T.1,
    fun f e he => ?_, fun U => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he); exact .inr rfl
    · exact .inl he
  · rw [X_expand F pk sid _ (hl.filter _) given T fun e he h => absurd h (hT e he), ← Reg.vecToFun]
    simp only [merge, List.mem_filter, decide_eq_true_eq]

/-- The real coins `c`, the dummy pads `d` and the MAC keys `o` of one session. -/
def Fit (sid : Sid G) (pre : G.S.Presig) (c d o : CV G) : Prop := ∀ i : G.Party, i ∈ sid.signers → i ∉ G.corrupt →
  c[i].s = addMul d[i].s (G.vanishing i) (G.ticket pre.2.1 o) ∧
  c[i].p = addMul d[i].p (G.vanishing i) pre.2.2 ∧ G.mac c[i] = G.mac o[i]

def req (v : Vote G) : G.Request := (v.sid, v.Q, v.digest)
def Voted (votes : List (Vote G)) (r : G.Request) (i : G.Party) : Prop := ∃ v ∈ votes, req v = r ∧ v.party = i

theorem Voted.cons {votes : List (Vote G)} {r i} (h : Voted votes r i) (v) : Voted (v :: votes) r i :=
  h.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- The parts explain the masks that have been sampled. `tk` relates a request to its ticket. -/
structure Net (tk : G.Request → G.Word → Prop) (votes : List (Vote G)) (M : Edges G) (P : Parts G) : Prop where
  parts : ∀ r i u, P.lookup (r, i) = some u → Voted votes r i ∧
    (∀ x ∈ keysOf pk r i, (M.lookup x).isSome) ∧ ∃ x, tk r x ∧ u = part r.2.1 (edge pk M r) x i
  edges : ∀ r i j, (M.lookup (key pk r (G.pair i j))).isSome → (P.lookup (r, i)).isSome ∨ (P.lookup (r, j)).isSome

variable {pk} in
theorem part_keep {xs} {M M' : Edges G} (g : Grow xs M M') {r i} (h : ∀ x ∈ keysOf pk r i, (M.lookup x).isSome) (x) :
    part r.2.1 (edge pk M' r) x i = part r.2.1 (edge pk M r) x i := by
  unfold part
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  unfold edge; rw [g.keep _ (h _ (List.mem_map.2 ⟨j, hj, rfl⟩))]

variable {pk} in
theorem Net.step {tk votes M M' P} {P' : Parts G} (h : Net pk tk votes M P) {v : Vote G} {x} (hx : tk (req v) x)
    (g : Grow (keysOf pk (req v) v.party) M M')
    (hP : ∀ y, P'.lookup y = if y = (req v, v.party) then some (part v.Q (edge pk M' (req v)) x v.party) else P.lookup y) :
    Net pk tk (v :: votes) M' P' := by
  refine ⟨fun r' j u e => ?_, fun r' a b e => ?_⟩
  · rw [hP] at e
    split at e
    · next q =>
      cases q
      exact ⟨⟨_, List.mem_cons_self, rfl, rfl⟩, fun y hy => (g.dom y).2 (.inr hy), x, hx, (Option.some.inj e).symm⟩
    · obtain ⟨hv, d, y, hy, u⟩ := h.parts _ _ _ e
      exact ⟨hv.cons _, fun y hy => (g.dom y).2 (.inl (d y hy)), y, hy, u.trans (part_keep g d y).symm⟩
  · have up (y) (hy : (P.lookup y).isSome) : (P'.lookup y).isSome := by rw [hP]; split; rfl; exact hy
    have me : (P'.lookup (req v, v.party)).isSome := by rw [hP, ite_eq_left rfl]; rfl
    rcases (g.dom _).1 e with e | e
    · exact (h.edges _ _ _ e).imp (up _) (up _)
    · obtain ⟨j, -, e⟩ := List.mem_map.1 e
      obtain ⟨rfl, e'⟩ := (key_eq pk).1 e
      rcases pair_eq.1 e' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl me
      · exact .inr me

def TicketOf (ss : List (Sid G × G.S.Presig × CV G)) (r : G.Request) (u : G.Word) : Prop :=
  ∃ e, ss.lookup r.1 = some e ∧ u = G.eval (G.ticket e.1.2.1 e.2) r.2.2

/-- A ticket is released only when all honest members of a quorum have answered for its digest. -/
def Backed (votes : List (Vote G)) (e : Sid G × Bits × G.Digest) : Prop :=
  ∃ v ∈ votes, v.sid = e.1 ∧ v.msg = e.2.1 ∧ v.digest = e.2.2 ∧ ∀ i ∈ G.members v.Q, i ∉ G.corrupt → Voted votes (req v) i

theorem Backed.cons {votes : List (Vote G)} {e} (h : Backed votes e) (v) : Backed (v :: votes) e := by
  obtain ⟨u, hu, a, b, c, d⟩ := h
  exact ⟨u, List.mem_cons_of_mem _ hu, a, b, c, fun i hi hc => (d i hi hc).cons _⟩

structure Rel (s : State G) (T : G.Outputs) (o : Outer G) (c : Office G) : Prop where
  owned : s.owned = c.owned
  ownedHashed : ∀ m ∈ s.owned, m ∈ s.hashed
  sessions : ∀ sid, (s.sessions.lookup sid = none ∧ o.sessions.lookup sid = none ∧ c.sessions.lookup sid = none) ∨
    ∃ pre x y z, s.sessions.lookup sid = some (pre, x) ∧ o.sessions.lookup sid = some y ∧
      c.sessions.lookup sid = some (pre, z) ∧ Fit sid pre x y z
  table : ∀ e ∈ T.1, (s.sessions.lookup e.1.2.2.1).isSome
  net : Net pk (TicketOf c.sessions) s.votes T.2 o.parts
  released : ∀ e ∈ c.released, Backed s.votes e
  valid : ∀ v ∈ s.votes, v.msg ∈ s.hashed ∧ v.digest = digestOf F pk v.msg
  log : ∀ e ∈ c.log, e.1 ∈ s.hashed ∧ e.2 = digestOf F pk e.1

/-- The masked share of the ticket is distributed as the simulator's part. -/
theorem part_le (hG : G.Valid) {z : Fin (G.t - 1) → G.K} (hz : Van z) (ht : 0 < G.t) {c : Office G} {votes M P}
    (h : Net pk (TicketOf c.sessions) votes M P) {v : Vote G} {e} (he : c.sessions.lookup v.sid = some e)
    (hQ : G.t ≤ (G.members v.Q).length) (hi : v.party ∈ G.members v.Q) (hh : v.party ∉ G.corrupt)
    (U : G.Word → Edges G → Rat) (U' : G.Word × Parts G → Office G → Rat)
    (hU : ∀ u M' P' rel lg, Net pk (TicketOf c.sessions) (v :: votes) M' P' →
      (∀ x ∈ rel, x ∈ c.released ∨ Backed (v :: votes) x) → (∀ x ∈ lg, x ∈ c.log ∨ x = (v.msg, v.digest)) →
      U u M' ≤ U' (u, P') { c with released := rel, log := lg }) :
    many (keysOf pk (req v) v.party) M (fun ms => U (ms.foldr plus (own v.Q v.party (G.eval (G.ticket e.1.2.1 e.2) v.digest)))) ≤
      X (S := G.TicketApi) F (office pk w) (lazily (G.newPart P (req v) v.party v.msg) (req v, v.party) P) c U' := by
  classical
  have hx : TicketOf c.sessions (req v) (G.eval (G.ticket e.1.2.1 e.2) v.digest) := ⟨e, he, rfl⟩
  have uniq {y} (hy : TicketOf c.sessions (req v) y) : y = G.eval (G.ticket e.1.2.1 e.2) v.digest := by
    obtain ⟨e', h, rfl⟩ := hy; rw [Option.some.inj (he.symm.trans h)]; rfl
  have off : office pk w (.ticket (req v).1 v.msg (req v).2.2) c = .pure (G.eval (G.ticket e.1.2.1 e.2) v.digest,
      { c with released := (v.sid, v.msg, v.digest) :: c.released, log := (v.msg, v.digest) :: c.log }) := by
    simp only [office, req, he]; rfl
  generalize G.eval (G.ticket e.1.2.1 e.2) v.digest = x at hx uniq off
  have bound (g : G.Word → Rat) (hg : ∀ M', Grow (keysOf pk (req v) v.party) M M' →
      U (part v.Q (edge pk M' (req v)) x v.party) M' ≤ g (part v.Q (edge pk M' (req v)) x v.party)) :
      many (keysOf pk (req v) v.party) M (fun ms => U (ms.foldr plus (own v.Q v.party x))) ≤
        many (keysOf pk (req v) v.party) M fun ms _ => g (ms.foldr plus (own v.Q v.party x)) :=
    many_mono zeros _ _ fun M' gr => by rw [keysOf, List.map_map]; exact hg M' gr
  have old {j u M'} (e : P.lookup (req v, j) = some u) (g : Grow (keysOf pk (req v) v.party) M M') :
      part v.Q (edge pk M' (req v)) x j = u := by
    obtain ⟨-, d, y, hy, rfl⟩ := h.parts _ _ _ e
    rw [uniq hy]; exact part_keep g d x
  unfold lazily
  cases hl : P.lookup (req v, v.party) with
  | some u =>
    refine Rat.le_trans (bound (fun _ => U' (u, P) c) fun M' g => ?_) (by rw [many_const]; exact Rat.le_refl)
    rw [old hl g]
    exact hU u M' P c.released c.log (h.step hx g fun y => by rw [old hl g]; split; rwa [‹y = _›]; rfl) (fun _ => .inl)
      fun _ => .inl
  | none =>
    simp only [bind_eq, pure_eq, X_bind, X_pure, newPart]
    split
    · next all =>
      have all (j) (hj : j ∈ G.peers v.Q v.party) := Option.isSome_iff_exists.1 (List.all_eq_true.1 all j hj)
      rw [X_query, off, ex_pure, X_pure]
      generalize hw : List.foldr plus _ (List.map _ (G.peers (req v).2.1 v.party)) = u
      refine Rat.le_trans (bound (fun _ => U' (u, ((req v, v.party), u) :: P)
        { c with released := (v.sid, v.msg, v.digest) :: c.released, log := (v.msg, v.digest) :: c.log }) fun M' g => ?_)
        (by rw [many_const]; exact Rat.le_refl)
      have eq : part v.Q (edge pk M' (req v)) x v.party = u := by
        rw [last_part hG hz ht hQ hi hh, ← hw]
        refine congrArg _ (List.map_congr_left fun j hj => ?_)
        obtain ⟨u, e⟩ := all j hj
        rw [old e g, e]; rfl
      rw [eq]
      refine hU _ _ _ _ _ (h.step hx g fun y => by rw [eq, lookup_cons]) (fun y hy => ?_) fun y hy => (List.mem_cons.1 hy).symm
      rcases List.mem_cons.1 hy with rfl | hy
      · refine .inr ⟨v, List.mem_cons_self, rfl, rfl, rfl, fun j hj hc => ?_⟩
        by_cases e : j = v.party
        · exact ⟨_, List.mem_cons_self, rfl, e.symm⟩
        · obtain ⟨u, e⟩ := all j (mem_peers.2 ⟨hj, hc, e⟩)
          exact (h.parts _ _ _ e).1.cons _
      · exact .inl hy
    · next all =>
      obtain ⟨j, hj, e⟩ := List.all_eq_false.1 (Bool.eq_false_iff.2 all)
      rw [X_samples _ _ ((samples_random _).vec _),
        ← many_fresh reg_left reg_right (own v.Q v.party x) (keysOf pk (req v) v.party) ?_ M ?_]
      · exact bound (fun u => U' (u, ((req v, v.party), u) :: P) c) fun M' g =>
          hU _ _ _ c.released c.log (h.step hx g fun y => lookup_cons ..) (fun _ => .inl) fun _ => .inl
      · refine nodup_map_of_inj ((members_nodup _).filter _) fun a b e => ?_
        rcases pair_eq.1 ((key_eq pk).1 e).2 with e | e
        · exact e.2
        · exact e.2.trans e.1
      · refine ⟨_, List.mem_map.2 ⟨j, hj, rfl⟩, Option.not_isSome_iff_eq_none.1 fun s => ?_⟩
        exact (h.edges _ _ _ s).elim (by rw [hl]; nofun) e

end Selection.Thr.Out
