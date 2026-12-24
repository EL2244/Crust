import MoulinMajority.Sealed.Identify.Proof.BatchPlan
import MoulinMajority.Sealed.Identify.Proof.OpensTop
/-! # A batch that stands on the machines sits in the game, with the same values -/
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V} {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G} {H H' : Hist G}

theorem batch_suffix (ad : Admits x.i (mine recs x.i) t) (u : H' <:+ H) (s : Sent D g K recs t x H) (h : ((batchAt D g K recs t x H').2.phases 0).isSome) :
    (batchAt D g K recs t x H).2.batch = (batchAt D g K recs t x H').2.batch := by
  induction H with
  | nil => cases List.suffix_nil.1 u; rfl
  | cons e H ih =>
    rcases List.suffix_cons_iff.1 u with rfl | u
    · rfl
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨c', hc', -⟩ := own_suffix ad u (s.tail ad) hc
    exact (batch_stays ad (s.tail ad) s.plain' (by rw [hc']; rfl)).trans (ih u (s.tail ad))
/-- The load goes on from the transcript of the batch. -/
theorem load_after {c} (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H ∨ ready (batchAt D g K recs t x H).2 ∧ H.length = lockAt t + 2)
    (h : (batchAt D g K recs t x H).2.phases 0 = some c) : ∃ a ∈ (batchAt D g K recs t x H).2.batch, lockAt t ≤ H.length ∧
    a.transcript = ⟨t, (H.map Prod.fst).drop (H.length - lockAt t) ++ [({} : Broadcast G)]⟩ ∧ c.transcript.task = t.afterCommit ∧
    ∃ l, c.transcript.past = l ++ a.transcript.afterCommit.past := by
  obtain ⟨len, a, ba, ta, -⟩ := (came (D := D) (g := g) (K := K) ad H).2 c h
  have e : c.transcript = script t (H.map Prod.fst) := by
    rcases s with s | ⟨s, l⟩
    · rcases s.cases ad with u | ⟨-, -, -, c', _, _, p, tr, -⟩
      · rw [u.2.1] at h; cases h
      · cases p.symm.trans h; exact tr
    · obtain ⟨-, -, -, c', _, p, tr, -⟩ := ready_cases ad s
      cases p.symm.trans h
      rw [tr, l, Nat.sub_self, List.drop_zero]
  refine ⟨a, ba, len, ta, ?_, (H.map Prod.fst).take (H.length - lockAt t), ?_⟩
  · rw [e]; exact (script_late (by simpa using len)).1
  · rw [e, script, List.length_map, if_neg (not_lt.2 len), ta]
namespace Both
variable {w : Both D} {m : ℕ} {j : Party G} {v : Dig}
/-- The two runs of the game for a party that stood after the commit point. -/
theorem Inv.sat (h : w.Inv m) (A : Apart w.s.seen) {g c} (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (hj : j ∈ t.signers) (at' : w.At j t x v H)
    (kn : w.Known t x) (st : w.Sent t x H) (lk : lockAt t ≤ H.length) (wh : w.B.Whole .view v (taggers t (H.length + 1))) (hc : (w.A t x H).2.phases 0 = some c) :
    ∃ root no, w.B.roots.lookup x.rid = some (t, root) ∧ Stayed w.z.1 (firstReply root x.rid) no (w.A t x H).2.batch ∧
      ∃ a ∈ (w.A t x H).2.batch, ∃ b ∈ w.z.2.runs, b.party = j ∧ b.own.2 = c.own ∧ b.transcript.task = t.afterCommit ∧
        (Core.rooted (firstReply root x.rid) a.transcript).afterCommit.past <:+ b.transcript.past := by
  have ne : H ≠ [] := fun z => by rw [z] at lk; unfold lockAt at lk; split_ifs at lk <;> simp at lk
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 kn.1)
  rw [at'.1] at hp
  obtain ⟨t₀, root, x₀, v₀, H₀, rt, -, a₀, e₀, -, rest⟩ := h.runs.base _ _ _ hp
  obtain rfl : t₀ = t := (a₀.2.2.2.rid A at'.2.2.2 e₀).1
  have nf : w.B.failed.lookup (x.rid, j) = none := by
    rcases f : w.B.failed.lookup (x.rid, j) with _ | κ
    · rfl
    obtain ⟨-, t', nonces, s₁, -, -, -, wf⟩ := h.records.failed _ _ _ f
    obtain ⟨n', -, s₂, -⟩ := at'.2.2.2.named
    cases A.eq s₁ s₂
    have sub : t₀.signers ⊆ t₀.parties := by simpa [taggers] using signers_taggers (t := t₀) (d := 0)
    have := h.early A hg ln at' ne wh (wf g (mem_sdiff.2 ⟨sub (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩))
    omega
  obtain ⟨op, st₀, top, last⟩ := rest nf
  obtain ⟨sf, rfl⟩ := top v t₀ x H at' rfl ne (signers_taggers hj) wh
  have ad := a₀.admits
  obtain ⟨c₀, hc₀, ec₀⟩ := own_suffix ad sf st₀ hc
  have b₀ := batch_suffix ad sf st₀ (by rw [show (batchAt D w.g w.K w.S.recs t₀ x H).2.phases 0 = _ from hc]; rfl)
  have run {H₁ c₁ spent} (u : (w.A t₀ x H₁).2.phases 0 = some c₁) (s : w.Sent t₀ x H₁ ∨ ready (w.A t₀ x H₁).2 ∧ H₁.length = lockAt t₀ + 2)
      (eb : (w.A t₀ x H₁).2.batch = (w.A t₀ x H).2.batch) (eo : c₁.own = c.own) (mi : Twin w.z (firstReply root x.rid) spent p (w.A t₀ x H₁).2) :
      Stayed w.z.1 (firstReply root x.rid) p.no (w.A t₀ x H).2.batch ∧ ∃ a ∈ (w.A t₀ x H).2.batch, ∃ b ∈ w.z.2.runs, b.party = j ∧ b.own.2 = c.own ∧
        b.transcript.task = t₀.afterCommit ∧ (Core.rooted (firstReply root x.rid) a.transcript).afterCommit.past <:+ b.transcript.past := by
    refine ⟨eb ▸ mi.2 (by rw [u]; rfl), ?_⟩
    replace mi := mi.1; unfold Mirror at mi; rw [u] at mi
    obtain ⟨_, -, a', m', lt⟩ := mi
    obtain ⟨a, ba, -, ta, tk, l, pa⟩ := load_after ad s u
    have rt' : Sessions.Rooted a.transcript.past := ⟨_, by rw [ta]⟩
    obtain ⟨ua, ⟨q, eq⟩, -⟩ := rooted_after (r₁ := firstReply root x.rid) rt'
    refine ⟨a, eb ▸ ba, a', List.mem_of_getElem? m', lt.seat.trans (((owned_at (D := D) (g := w.g) (K := w.K) (H := H₁) ad).2.1 _ _ u).trans a₀.1),
      lt.own.trans eo, (congrArg (·.task) lt.dg).trans tk, ?_⟩
    rw [← ua, lt.dg]
    show _ <:+ c₁.transcript.past.dropLast ++ _
    simp only [Core.rooted, pa, eq, ← List.append_assoc, List.dropLast_concat]
    exact ⟨l, (List.append_assoc ..).symm⟩
  refine ⟨root, p.no, rt, ?_⟩
  split_ifs at last
  · obtain ⟨r, list, th, -, rd, -, mi, -⟩ := last
    obtain ⟨c₁, hc₁, ec₁⟩ := own_cons (e := (r, 0)) ad st₀ (ready_plain rd) hc₀
    exact run hc₁ (.inr ⟨rd, (ready_stage ad st₀ rd).1⟩) ((batch_stays (e := (r, 0)) ad st₀ (ready_plain rd) (by rw [hc₀]; rfl)).trans b₀) (ec₁.trans ec₀) mi
  · exact run hc₀ (.inl st₀) b₀ ec₀ last.2
/-- What a live process after the commit point holds, by its history. -/
theorem Inv.held (h : w.Inv m) (hj : j ∉ G.corrupt) {p a b} (e : (w.S.desk j).procs p = some a) (live : a.live) (hb : a.memory.phases 0 = some b) :
    a.depth ≠ 0 ∧ ∃ H, w.At j a.t (a.sown j) a.th H ∧ w.Known a.t (a.sown j) ∧ a.past = H.map (·.1) ∧ a.memory.batch = (w.A a.t (a.sown j) H).2.batch ∧
      (w.Sent a.t (a.sown j) H ∧ lockAt a.t ≤ H.length ∧ w.B.Gave .view a.th j ∧ (w.A a.t (a.sown j) H).2.phases 0 = some b ∨
        H.length = lockAt a.t + 2 ∧ ∃ e H' v c, H = e :: H' ∧ Before w.s.seen v a.th ∧ w.At j a.t (a.sown j) v H' ∧ w.Sent a.t (a.sown j) H' ∧
          w.B.Whole .view v (taggers a.t (H'.length + 1)) ∧ (w.A a.t (a.sown j) H').2.phases 0 = some c ∧ c.own = b.own ∧
          (w.A a.t (a.sown j) H).2.batch = (w.A a.t (a.sown j) H').2.batch) := by
  obtain ⟨u, -⟩ | ⟨a₁, a', u, -, -, ad, -, ok⟩ := h.procs j hj p
  · rw [u] at e; cases e
  cases u.symm.trans e
  obtain ok | ⟨H, at', ps, kn, pa, -, ok⟩ := ok (.inl live)
  · rw [ok] at hb; cases hb
  have ad' := at'.admits
  rcases ok with ⟨em, st, -, -, gv, -⟩ | ⟨sg, rd, eb, b₀, spent, e₀, e₁, -⟩
  · have sg := st.stage ad'
    have lk : lockAt a.t < H.length + 1 := sg.1.1 (by rw [← em, hb]; rfl)
    have ne : H ≠ [] := fun z => by rw [z] at lk; unfold lockAt at lk; split_ifs at lk <;> simp at lk
    refine ⟨?_, H, at', kn, pa, by rw [em], .inl ⟨st, by omega, gv ne, em ▸ hb⟩⟩
    rw [Proc.depth, if_pos (by rw [em]; exact sg.2.2.2.2.1)]; omega
  · have rc := ready_cases ad' rd
    rcases H with _ | ⟨e, H⟩
    · have := rc.1; simp at this
    obtain ⟨-, q, st, op⟩ := ps e H rfl
    obtain ⟨v, av, bf⟩ := at'.tail
    have rs := ready_stage ad' st rd
    have lk : lockAt a.t < H.length + 1 := by omega
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((st.stage ad').1.2 lk)
    obtain ⟨c', hc', ec⟩ := own_cons ad' st q hc
    cases e₀.symm.trans hc'
    cases e₁.symm.trans hb
    refine ⟨?_, _, at', kn, pa, eb, .inr ⟨rs.1, e, H, v, c, rfl, bf, av, st, (op v bf).1.resolve_left fun z => ?_, hc, ec.symm,
      batch_stays ad' st q (by rw [hc]; rfl)⟩⟩
    · rw [Proc.depth, if_pos (by rw [eb]; exact rc.2.1)]; omega
    · rw [z] at rs; have := rs.1; simp at this
end Both
end MoulinMajority.Sealed.Core
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types mine)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Core.Both D} {m : ℕ} {t : Task G} {c : Party G → ℕ}
theorem _root_.MoulinMajority.Sealed.Core.Both.Inv.seats (hG : G.Ok) (h : w.Inv m) (A : Core.Apart w.s.seen) (st : Stands w.S.log.pub.1 w.S.desk t c) (bud : Budget w.S.log)
    (mk : Marked w.S.log w.S.desk) : Seats' w t c := by
  obtain ⟨⟨S, key, k, ht, -⟩, ok, rid, th, all⟩ := st
  have bt : Sessions.Batched t := ⟨_, _, _, ht⟩
  obtain ⟨S', k', ta⟩ : ∃ S' k', t.afterCommit = .batch S' key k' ∧ S' = t.signers := by
    subst ht; obtain ⟨K, _ | k, s⟩ := k
    exacts [⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩]
  obtain ⟨ta, rfl⟩ := ta
  obtain ⟨i, mi, hi⟩ := MoulinMajority.Threshold.exists_honest hG (t := .batch t.signers key k') (ta ▸ ok.after hG)
  have hi : i ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mi, hi⟩
  have one (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ a b H, (w.S.desk j).procs (c j) = some a ∧ a.memory.phases 0 = some b ∧ a.t = t ∧ a.rid = rid ∧ a.depth ≠ 0 ∧
      w.At j t (a.sown j) th H ∧ w.Known t (a.sown j) ∧ a.past = H.map (·.1) ∧ a.memory.batch = (w.A t (a.sown j) H).2.batch ∧
      (w.Sent t (a.sown j) H ∧ Core.lockAt t ≤ H.length ∧ w.B.Gave .view th j ∧ (w.A t (a.sown j) H).2.phases 0 = some b ∨
        H.length = Core.lockAt t + 2 ∧ ∃ e H' v c, H = e :: H' ∧ Core.Before w.s.seen v th ∧ w.At j t (a.sown j) v H' ∧ w.Sent t (a.sown j) H' ∧
          w.B.Whole .view v (taggers t (H'.length + 1)) ∧ (w.A t (a.sown j) H').2.phases 0 = some c ∧ c.own = b.own ∧
          (w.A t (a.sown j) H).2.batch = (w.A t (a.sown j) H').2.batch) := by
    obtain ⟨a, ha, lv, rfl, e₂, rfl, hb⟩ := all j hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨d, H, r⟩ := h.held (mem_sdiff.1 hj).2 ha lv hb
    exact ⟨a, b, H, ha, hb, rfl, e₂, d, r⟩
  obtain ⟨ai, bi, Hi, ma, -, e₁, e₂, dp, ati, -, -, -, ci⟩ := one i hi
  obtain ⟨_, _, _, _, _, ev⟩ := mk i _ ai ma dp
  obtain ⟨g, mg, ng, ln⟩ := bud _ _ _ _ _ _ _ _ ev
  rw [e₁] at mg; rw [e₂] at ln
  have hg : g ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mg, fun c => ng (h.static.log ▸ (h.static.bad g).2 c)⟩
  have same {j x H} (a : w.At j t x th H) : H.map Prod.fst = Hi.map Prod.fst := (a.2.2.2.across A ati.2.2.2).2.2.2
  have len {j x H} (a : w.At j t x th H) : H.length = Hi.length := by simpa using congrArg List.length (same a)
  set P := Hi.map Prod.fst with hP
  let d₀ : Transcript G := ⟨t, P.drop (P.length - Core.lockAt t) ++ [({} : Broadcast G)]⟩
  have fin (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ root, w.B.roots.lookup rid = some (t, root) ∧ ∃ a ∈ (w.S.desk j).procs (c j), a.rid = rid ∧ a.past = P ∧
      Core.lockAt t ≤ P.length ∧ ∃ b ∈ a.memory.batch, b.transcript = d₀ ∧ ∃ e ∈ a.memory.phases 0,
      (∃ a' ∈ w.z.1.runs, a'.party = j ∧ a'.transcript = Core.rooted (Core.firstReply root rid) d₀ ∧ a'.result.isSome ∧ w.z.1.own a' = b.own) ∧
      ∃ r ∈ w.z.2.runs, r.party = j ∧ r.own.2 = e.own ∧ r.transcript.task = t.afterCommit ∧ (Core.rooted (Core.firstReply root rid) d₀).afterCommit.past <:+ r.transcript.past := by
    obtain ⟨a, b, H, ha, hb, -, er, -, at', kn, pa, eb, cs⟩ := one j hj
    obtain ⟨H', v, e, av, sv, lk, wh, he, eo, eb', cut⟩ : ∃ H' v e, w.At j t (a.sown j) v H' ∧ w.Sent t (a.sown j) H' ∧ Core.lockAt t ≤ H'.length ∧
        w.B.Whole .view v (taggers t (H'.length + 1)) ∧ (w.A t (a.sown j) H').2.phases 0 = some e ∧ e.own = b.own ∧
        (w.A t (a.sown j) H).2.batch = (w.A t (a.sown j) H').2.batch ∧
        (H'.map Prod.fst).drop (H'.length - Core.lockAt t) = (H.map Prod.fst).drop (H.length - Core.lockAt t) ∧ H'.length ≤ H.length := by
      rcases cs with ⟨s, l, -, hc⟩ | ⟨l, e, H', v, e', rfl, -, av, sv, wh, he, eo, eb'⟩
      · refine ⟨H, th, b, at', s, l, fun k hk => ?_, hc, rfl, rfl, rfl, le_rfl⟩
        rw [Core.Both.late_taggers bt l] at hk
        obtain ⟨_, _, H₁, -, -, -, -, -, a₁, -, -, -, ⟨-, -, gv, -⟩ | ⟨l₁, -⟩⟩ := one k hk
        · exact gv
        · have := len a₁; have := len at'; have := s.short at'.admits; omega
      · rw [List.length_cons] at l
        exact ⟨H', v, e', av, sv, by omega, wh, he, eo, eb', by
          rw [List.length_cons, Nat.succ_sub (by omega), List.map_cons, List.drop_succ_cons], Nat.le_succ _⟩
    obtain ⟨root, no, rt, sty, b₁, hb₁, r, mr, pr, or, tr, sf⟩ := h.sat A hg (by rw [show (a.sown j).rid = rid from er]; exact ln) (mem_sdiff.1 hj).1 av kn sv lk wh he
    rw [show (a.sown j).rid = rid from er] at rt sty sf
    obtain ⟨b₂, hb₂, -, tb, -⟩ := Core.load_after av.admits (.inl sv) he
    cases hb₁.symm.trans hb₂
    have td : b₁.transcript = d₀ := by rw [tb, cut.1, same at', len at']; simp only [d₀, hP, List.length_map]
    obtain ⟨a', ma', pa', ta', ra', oa', -⟩ := sty b₁ hb₁
    rw [td] at ta' sf
    refine ⟨root, rt, a, ha, er, pa.trans (same at'), by rw [hP, List.length_map, ← len at']; exact lk.trans cut.2, b₁, (eb.trans eb').trans hb₁, td, b, hb,
      ⟨a', List.mem_of_getElem? ma', pa'.trans (((Core.owned_at (D := D) (g := w.g) (K := w.K) (H := H') av.admits).1 b₁ hb₁).trans av.1), ta', ra', oa'⟩,
      r, mr, pr, or.trans eo, tr, sf⟩
  obtain ⟨root, rt, -, -, -, -, lk, -⟩ := fin i hi
  have two : (Core.rooted (Core.firstReply root rid) d₀).reply 2 = P.getLastD {} := by
    have big : 16 ≤ Core.lockAt t := by unfold Core.lockAt; split <;> omega
    obtain ⟨L, r, e⟩ := (List.eq_nil_or_concat' P).resolve_left fun z => by rw [z] at lk; simp at lk; omega
    have : P.length - Core.lockAt t ≤ L.length := by rw [e]; simp; omega
    simp only [Core.rooted, d₀, Transcript.reply, List.dropLast_concat]
    rw [e] at this ⊢
    rw [List.drop_append_of_le_length this]; simp
  refine ⟨Core.rooted (Core.firstReply root rid) d₀, fun j => (early' w.S.desk c j).elim ⟨0, 0, 0⟩ (·.own),
    fun j => (((w.S.desk j).procs (c j)).bind (·.memory.phases 0)).elim 0 (·.own), root, rid, rfl, rt, by simp [Core.rooted], ⟨⟨S, key, k, ht⟩, ok, fun j hj => ?_⟩, fun j hj => ?_⟩
  all_goals
    obtain ⟨root', rt', a, ha, er, pa, -, b, hb, tb, e, he, ⟨a', m₁, p₁, t₁, r₁, o₁⟩, r, m₂, p₂, o₂, t₂, sf⟩ := fin j hj
    cases rt.symm.trans rt'
    have u₁ : early' w.S.desk c j = some b := by rw [early', Option.mem_def.1 ha]; exact hb
    have u₂ : ((w.S.desk j).procs (c j)).bind (·.memory.phases 0) = some e := by rw [Option.mem_def.1 ha]; exact he
  · exact ⟨⟨a', m₁, p₁, t₁, r₁, by simp only [u₁]; exact o₁⟩, r, m₂, p₂, by simp only [u₂]; exact o₂, t₂.trans (Transcript.after_t (Core.rooted (Core.firstReply root rid) d₀)).symm, sf⟩
  · exact ⟨a, ha, er, b, hb, by simp only [u₁]; rfl, by rw [tb], by rw [two, pa], e, he, by simp only [u₂]; rfl⟩
theorem told_root (j : Party G) (b : Transcript G) (r : Broadcast G) (κ) :
    (b.task.plan.party b.task j).after (Core.rooted r b).gots = .done κ ↔ (b.task.plan.party b.task j).after b.gots = .done κ := by
  obtain ⟨t, past⟩ := b
  obtain rfl | ⟨L, r₀, rfl⟩ := List.eq_nil_or_concat' past
  · refine iff_of_false ?_ nofun
    show PartySteps.after (if t.slots ≠ 0 then _ else _) [] ≠ _
    split_ifs <;> nofun
  · simp only [Core.rooted, Transcript.gots, List.dropLast_concat, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    rfl
theorem pair_root (b : Transcript G) (r : Broadcast G) (τ) : Correct.roundingPair (Core.rooted r b) τ = Correct.roundingPair b τ := by
  obtain ⟨t, past⟩ := b
  obtain rfl | ⟨L, r₀, rfl⟩ := List.eq_nil_or_concat' past <;> simp [Correct.roundingPair, Core.rooted, Transcript.reply]
/-- The values on the machines are those in the game. -/
theorem Seats'.values (hG : G.Ok) (u : Seats' w t c) : ∃ d h o root rid, d.task = t ∧ w.B.roots.lookup rid = some (t, root) ∧
    d.past.getLast? = some (Core.firstReply root rid) ∧ SitsAt w.z d h o ∧
    (∀ j ∈ t.signers \ G.corrupt, ∀ a ∈ (w.S.desk j).procs (c j), a.rid = rid ∧ d.reply 2 = a.past.getLastD {}) ∧
    toldAt w.S.desk t c = toldOf d ∧ whole w.S.desk t c = secretOf t.signers t.f o ∧ (Rounds t → ∀ τ, truePart w.S.desk t c τ = partOf d h τ ∧
      (overRounders w.S.desk t c τ fun _ o p => o.dither p) = ∑ i ∈ t.rounders, (h i).dither (Correct.roundingPair d τ)) := by
  obtain ⟨d, h, o, root, rid, rfl, rt, la, sits, all⟩ := u
  have tk {b : Sessions.Batch G} (e : d = Core.rooted (Core.firstReply root rid) b.transcript) : b.transcript.task = d.task := by rw [e]; rfl
  have told : toldAt w.S.desk d.task c = toldOf d := by
    rw [toldAt, toldOf]
    rcases e : (honest d.task.signers).head? with _ | j
    · rfl
    obtain ⟨a, ha, -, b, hb, -, e', -⟩ := all j ((mem_sort _).1 (List.mem_of_mem_head? e))
    have u₁ : early' w.S.desk c j = some b := by rw [early', Option.mem_def.1 ha]; exact hb
    simp only [Option.bind_some, u₁]
    have := told_root j b.transcript (Core.firstReply root rid)
    rw [← e', tk e'] at this
    rcases u : (d.task.plan.party d.task j).after b.transcript.gots with κ | _ | _ | _
    · rw [(this κ).2 u]
    all_goals
      rcases u' : (d.task.plan.party d.task j).after d.gots with κ | _ | _ | _
      · cases u.symm.trans ((this κ).1 u')
      all_goals rfl
  refine ⟨d, h, o, root, rid, rfl, rt, la, sits, fun j hj a ha => ?_, told, funext fun x => total_congr fun j hj => ?_, fun rd τ => ?_⟩
  · obtain ⟨a', ha', er, _, -, -, -, two, -⟩ := all j hj
    cases ha.symm.trans ha'; exact ⟨er, two⟩
  · obtain ⟨a, ha, -, _, -, -, -, -, e, he, eo⟩ := all j hj
    rw [Option.mem_def.1 ha, Option.bind_some, Option.mem_def.1 he, ← eo]; rfl
  have sums {β : Type} [AddCommMonoid β] (f : Party G → PartyState G → ℕ → β) :
      overRounders w.S.desk d.task c τ f = ∑ i ∈ d.task.rounders, f i (h i) (Correct.roundingPair d τ) := sum_congr rfl fun i hi => by
    obtain ⟨S, key, K, ht⟩ := sits.1
    obtain ⟨a, ha, -, b, hb, eo, e', -⟩ := all i (mem_sdiff.2 ⟨Find.rounders_keepers hG sits.2.1 (by rw [ht]; rfl) hi, disjoint_left.1 rd hi⟩)
    have u₁ : early' w.S.desk c i = some b := by rw [early', Option.mem_def.1 ha]; exact hb
    rw [u₁, Option.elim_some, eo, ← pair_root b.transcript (Core.firstReply root rid), ← e']
  have got : shownBy d.task (toldOf d) (fun j => (early' w.S.desk c j).elim 0 (·.own.received true j)) τ = shownBy d.task (toldOf d) (fun j => (h j).received true j) τ :=
    shownBy_congr fun j hj => by
      obtain ⟨a, ha, -, b, hb, eo, -⟩ := all j hj
      rw [show early' w.S.desk c j = some b by rw [early', Option.mem_def.1 ha]; exact hb, Option.elim_some, eo]
  exact ⟨by simp only [truePart, partOf, told, sums, got], sums _⟩
def offProgram : α → Seats D → X Bool := fun _ s => pure (decide (((∃ t c, Stands s.log.pub.1 s.desk t c ∧ ¬ Follows s.desk t c) ∧ Budget s.log) ∧ Marked s.log s.desk))
theorem astray_of (hG : G.Ok) (h : w.Inv m) (A : Core.Apart w.s.seen) (st : Stands w.S.log.pub.1 w.S.desk t c) (no : ¬ Follows w.S.desk t c) (bud : Budget w.S.log)
    (mk : Marked w.S.log w.S.desk) : astray w.z := by
  obtain ⟨d, o, p, root, rid, rfl, -, -, sits, -, told, val, part⟩ := (h.seats hG A st bud mk).values hG
  refine ⟨d, o, p, sits, fun f => no ⟨by rw [told, val]; exact f.1, fun rd τ hτ => ?_⟩⟩
  have := f.2 rd τ (told ▸ hτ)
  rw [← val, ← (part rd τ).1, ← (part rd τ).2] at this
  exact this
theorem batchTrue_of (below : FollowsBelow) : BatchTrue := by
  intro G V α D A n₀ M₀ S₀ M v hG room grows hv hM e
  have k : EndsOn ((model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => let q (i : Party G) := (g.state i).2
      pure ((∃ t c, Stands g.log.pub.1 q t c ∧ ¬ Follows q t c) ∧ Budget g.log)) A) offProgram (fun _ _ _ => ()) (fun _ z => pure (decide (astray z))) A :=
    ⟨(marked_le (fun g => (∃ t c, Stands g.log.pub.1 (fun i => (g.state i).2) t c ∧ ¬ Follows (fun i => (g.state i).2) t c) ∧ Budget g.log) A).trans
        (opens_by (fin := offProgram) _ (fun g a c s e st => by
        have : s.desk = fun i => (c.state i).2 := funext fun i => (st i).2.symm
        exact pure_le (b := ((∃ t c, Stands s.log.pub.1 s.desk t c ∧ ¬ Follows s.desk t c) ∧ Budget s.log) ∧ Marked s.log s.desk) fun u => by rw [this, ← e]; exact u) A),
      guarded_by _ A,
      Core.books_wide (fin := offProgram) (pick := fun _ _ _ => ()) (ver := fun _ z => pure (decide (astray z))) (fun o f s b => PMF.pure_apply_of_ne _ _ (by simp [b]))
        (fun o a w m J ap _ => pure_le (a := ((∃ t c, Stands w.S.log.pub.1 w.S.desk t c ∧ ¬ Follows w.S.desk t c) ∧ Budget w.S.log) ∧ Marked w.S.log w.S.desk)
          fun ⟨⟨⟨_, _, st, no⟩, bud⟩, mark⟩ => astray_of hG J ap st no bud mark)
        Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM, Naming.names_on G _, game_on _ _ A⟩
  exact near_up (near_on (eight Core.toBooks) hG room ⟨grows.1, grows.2.1, fun n n' μ l p => (grows.2.2 n n' μ l p).1⟩
    (grows.2.2 _ _ _ le_rfl (by positivity)).2 hv hM k) le_rfl (add_le_add (below G _ _ hG) le_rfl)
end MoulinMajority.Sealed.Identify
