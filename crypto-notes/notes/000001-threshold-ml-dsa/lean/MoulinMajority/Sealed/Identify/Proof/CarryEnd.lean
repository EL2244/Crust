import MoulinMajority.Sealed.Identify.Proof.CarryMark
import MoulinMajority.Sealed.Proof.CoreEnter
/-! # Processes on one hash after the commit point have runs of the game on one transcript -/
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V} {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G} {H H' : Hist G}

/-- A reply after the commit point keeps the points. -/
theorem own_cons {e c} (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) (q : e.1.request.1 = []) (h : (batchAt D g K recs t x H).2.phases 0 = some c) :
    ∃ c', (batchAt D g K recs t x (e :: H)).2.phases 0 = some c' ∧ c'.own = c.own := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (s.stage ad).2.2.2.2.1
  rw [batch_cons q, calm, eval_reply, ha]
  simp only [q, ne_eq, not_true_eq_false, if_false, h, eval_after]
  split
  · exact ⟨c, h, rfl⟩
  · exact ⟨tookLate c e.1, by simp only [update_self], rfl⟩
  · refine ⟨_, by simp only [update_self]; rfl, ?_⟩
    generalize Hop.eval _ _ = p
    cases p <;> rfl
theorem own_suffix {c} (ad : Admits x.i (mine recs x.i) t) (u : H' <:+ H) (s : Sent D g K recs t x H) (h : (batchAt D g K recs t x H').2.phases 0 = some c) :
    ∃ c', (batchAt D g K recs t x H).2.phases 0 = some c' ∧ c'.own = c.own := by
  induction H with
  | nil => cases List.suffix_nil.1 u; exact ⟨c, h, rfl⟩
  | cons e H ih =>
    rcases List.suffix_cons_iff.1 u with rfl | u
    · exact ⟨c, h, rfl⟩
    obtain ⟨c₁, h₁, e₁⟩ := ih u (s.tail ad)
    obtain ⟨c₂, h₂, e₂⟩ := own_cons ad (s.tail ad) s.plain' h₁
    exact ⟨c₂, h₂, e₂.trans e₁⟩
theorem ready_plain {e} (h : ready (batchAt D g K recs t x (e :: H)).2) : e.1.request.1 = [] := by_contra fun q => by
  rw [batchAt, if_pos q] at h; cases h

namespace Both
variable {w : Both D} {m : ℕ} {j : Party G} {rid th v : Dig}
/-- Party j sent a message after the commit point on the hash v, on which all honest signers have sent, and it holds the points o. -/
def Stood (w : Both D) (j : Party G) (t : Task G) (rid v : Dig) (o : OutputShares) : Prop := ∃ x H c, w.At j t x v H ∧ x.rid = rid ∧ w.Known t x ∧ w.Sent t x H ∧
  lockAt t ≤ H.length ∧ w.B.Whole .view v (taggers t (H.length + 1)) ∧ (w.A t x H).2.phases 0 = some c ∧ c.own = o
theorem late_taggers {n} (b : Batched t) (h : lockAt t ≤ n) : taggers t (n + 1) = t.signers := by
  obtain ⟨S, key, ⟨K, k, s⟩, rfl⟩ := b
  unfold taggers; split_ifs with u
  · rfl
  · cases k with
    | zero => rfl
    | succ k => simp [lockAt, Task.slots] at h; omega
/-- What a live process after the commit point gives: it waits in the load on its hash, or it is ready and stood on the hash before. -/
theorem Inv.late (h : w.Inv m) (hj : j ∉ G.corrupt) {p a b} (e : (w.S.desk j).procs p = some a) (live : a.live) (hb : a.memory.phases 0 = some b) :
    a.depth ≠ 0 ∧ ∃ H, w.At j a.t (a.sown j) a.th H ∧ w.Known a.t (a.sown j) ∧
      (w.Sent a.t (a.sown j) H ∧ lockAt a.t ≤ H.length ∧ w.B.Gave .view a.th j ∧ (w.A a.t (a.sown j) H).2.phases 0 = some b ∨
        H.length = lockAt a.t + 2 ∧ ∃ v, Before w.s.seen v a.th ∧ w.Stood j a.t a.rid v b.own) := by
  obtain ⟨u, -⟩ | ⟨a₁, a', u, -, -, ad, -, ok⟩ := h.procs j hj p
  · rw [u] at e; cases e
  cases u.symm.trans e
  obtain ok | ⟨H, at', ps, kn, -, -, ok⟩ := ok (.inl live)
  · rw [ok] at hb; cases hb
  have ad' := at'.admits
  rcases ok with ⟨em, st, -, -, gv, -⟩ | ⟨sg, rd, eb, b₀, spent, e₀, e₁, -⟩
  · have sg := st.stage ad'
    have lk : lockAt a.t < H.length + 1 := sg.1.1 (by rw [← em, hb]; rfl)
    have ne : H ≠ [] := fun z => by rw [z] at lk; unfold lockAt at lk; split_ifs at lk <;> simp at lk
    refine ⟨?_, H, at', kn, .inl ⟨st, by omega, gv ne, em ▸ hb⟩⟩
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
    refine ⟨?_, _, at', kn, .inr ⟨rs.1, v, bf, _, H, c, av, rfl, kn, st, by omega, (op v bf).1.resolve_left fun z => ?_, hc, ec.symm⟩⟩
    · rw [Proc.depth, if_pos (by rw [eb]; exact rc.2.1)]; omega
    · rw [z] at rs; have := rs.1; simp at this
/-- The run of the game for such a party. -/
theorem Inv.stood (h : w.Inv m) (A : Apart w.s.seen) {g o} (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g rid) (hj : j ∈ t.signers) (s : w.Stood j t rid v o) :
    ∃ p root x v₀ H, w.B.base.lookup (rid, j) = some p ∧ w.B.roots.lookup rid = some (t, root) ∧ w.At j t x v₀ H ∧ x.rid = rid ∧ w.Sent t x H ∧ lockAt t ≤ H.length ∧
      w.B.Whole .view v₀ (taggers t (H.length + 1)) ∧ (∀ v' x' H', w.At j t x' v' H' → x'.rid = rid → H' ≠ [] → j ∈ taggers t (H'.length + 1) →
        w.B.Whole .view v' (taggers t (H'.length + 1)) → H' <:+ H ∧ x' = x) ∧
      if p.ready then ∃ r list th v₁ ts msg c, (.inl (.view v₀ r list), th) ∈ w.s.seen ∧ ready (w.A t x ((r, 0) :: H)).2 ∧
          (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid = rid → th' = th) ∧ w.Begun v₁ j ∧
          (.inl (.opening th ts msg), v₁) ∈ w.s.seen ∧ (w.A t x ((r, 0) :: H)).2.phases 0 = some c ∧
          ∃ a' ∈ w.z.2.runs, a'.party = j ∧ a'.transcript = rooted (firstReply root rid) c.transcript ∧ a'.own.2 = o
      else (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid ≠ rid) ∧ ∃ c, (w.A t x H).2.phases 0 = some c ∧
          ∃ a' ∈ w.z.2.runs, a'.party = j ∧ a'.transcript = rooted (firstReply root rid) c.transcript ∧ a'.own.2 = o := by
  obtain ⟨x, H, c, at', rfl, kn, st, lk, wh, hc, rfl⟩ := s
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
  have l₀ := sf.length_le
  have seat {H c} (u : (w.A t₀ x H).2.phases 0 = some c) : c.party = j := ((owned_at (D := D) (g := w.g) (K := w.K) (H := H) ad).2.1 _ _ u).trans a₀.1
  have run {H c spent} (u : (w.A t₀ x H).2.phases 0 = some c) (mi : Twin w.z (firstReply root x.rid) spent p (w.A t₀ x H).2) :
      ∃ a' ∈ w.z.2.runs, a'.party = j ∧ a'.transcript = rooted (firstReply root x.rid) c.transcript ∧ a'.own.2 = c.own := by
    replace mi := mi.1; unfold Mirror at mi; rw [u] at mi
    obtain ⟨_, -, a', m', lt⟩ := mi
    exact ⟨a', List.mem_of_getElem? m', lt.seat.trans (show c.party = j from seat u), lt.dg, lt.own⟩
  refine ⟨p, root, x, v₀, H₀, hp, rt, a₀, rfl, st₀, by omega, op.resolve_left fun z => ne (List.suffix_nil.1 (z ▸ sf)), fun v' x' H' => top v' t₀ x' H', ?_⟩
  split_ifs at last ⊢
  · obtain ⟨r, list, th, s₁, rd, un, mi, v₁, ts, msg, bg, s₂⟩ := last
    obtain ⟨c₁, hc₁, ec₁⟩ := own_cons (e := (r, 0)) ad st₀ (ready_plain rd) hc₀
    exact ⟨r, list, th, v₁, ts, msg, c₁, s₁, rd, un, bg, s₂, hc₁, (ec₁.trans ec₀) ▸ run hc₁ mi⟩
  · exact ⟨last.1, c₀, hc₀, ec₀ ▸ run hc₀ last.2⟩
/-- The runs of two such parties stand on one transcript. -/
theorem Inv.runs_at (h : w.Inv m) (A : Apart w.s.seen) {g} {o : Party G → OutputShares} (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g rid)
    (s : ∀ j ∈ t.signers \ G.corrupt, w.Stood j t rid v (o j)) : ∃ d : Transcript G, d.task = t.afterCommit ∧
      ∀ j ∈ t.signers \ G.corrupt, ∃ a ∈ w.z.2.runs, a.party = j ∧ a.transcript = d ∧ a.own.2 = o j := by
  obtain ⟨p, root, x, v₀, H, hp, rt, a₀, e₀, st, lk, wh, top, last⟩ := h.stood A hg ln (mem_sdiff.1 hg).1 (s g hg)
  have bt : Batched t := (admits_iff.1 a₀.admits).2.1
  have ne {H : Hist G} (u : lockAt t ≤ H.length) : H ≠ [] := fun z => by rw [z] at u; unfold lockAt at u; split_ifs at u <;> simp at u
  have other (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ p' x' H', w.B.base.lookup (rid, j) = some p' ∧ w.At j t x' v₀ H' ∧ x'.rid = rid ∧ w.Sent t x' H' ∧
      H'.map Prod.fst = H.map Prod.fst ∧ if p'.ready then ∃ r list th v₁ ts msg c, (.inl (.view v₀ r list), th) ∈ w.s.seen ∧ ready (w.A t x' ((r, 0) :: H')).2 ∧
          (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid = rid → th' = th) ∧ w.Begun v₁ j ∧
          (.inl (.opening th ts msg), v₁) ∈ w.s.seen ∧ (w.A t x' ((r, 0) :: H')).2.phases 0 = some c ∧
          ∃ a' ∈ w.z.2.runs, a'.party = j ∧ a'.transcript = rooted (firstReply root rid) c.transcript ∧ a'.own.2 = o j
      else (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid ≠ rid) ∧ ∃ c, (w.A t x' H').2.phases 0 = some c ∧
          ∃ a' ∈ w.z.2.runs, a'.party = j ∧ a'.transcript = rooted (firstReply root rid) c.transcript ∧ a'.own.2 = o j := by
    obtain ⟨p', root', x', v', H', hp', rt', a', e', st', lk', wh', top', last'⟩ := h.stood A hg ln (mem_sdiff.1 hj).1 (s j hj)
    cases rt.symm.trans rt'
    have across {i k x₁ x₂ v₁ H₁ H₂} (hk : k ∈ t.signers \ G.corrupt) (a₁ : w.At i t x₁ v₁ H₁) (r₁ : x₁.rid = rid) (l₁ : lockAt t ≤ H₁.length)
        (w₁ : w.B.Whole .view v₁ (taggers t (H₁.length + 1))) (top₂ : ∀ v' x' H', w.At k t x' v' H' → x'.rid = rid → H' ≠ [] → k ∈ taggers t (H'.length + 1) →
          w.B.Whole .view v' (taggers t (H'.length + 1)) → H' <:+ H₂ ∧ x' = x₂) : H₁.length ≤ H₂.length := by
      have mk := signers_taggers (d := H₁.length + 1) (mem_sdiff.1 hk).1
      obtain ⟨y, L, ay, ry, ly, -⟩ := h.gave_at A a₁ (w₁ k (mem_sdiff.2 ⟨mk, (mem_sdiff.1 hk).2⟩))
      exact ly ▸ (top₂ _ y L ay (ry.trans r₁) (ne (ly ▸ l₁)) (ly ▸ mk) (ly ▸ w₁)).1.length_le
    have len : H'.length = H.length := le_antisymm (across hg a' e' lk' wh' top) (across hj a₀ e₀ lk wh top')
    obtain rfl : v' = v₀ := h.chain A hg (e₀ ▸ ln) a₀ a' (e'.trans e₀.symm) len (ne lk) wh wh'
    exact ⟨p', x', H', hp', a', e', st', (a'.2.2.2.across A a₀.2.2.2).2.2.2, last'⟩
  /- A phase that has begun at one honest signer has begun at all, on one last hash of the batch. -/
  have share {j k th ts msg v₁} (hk : k ∈ t.signers \ G.corrupt) {r list x₁ H₁} (a₁ : w.At j t x₁ v₀ H₁) (r₁ : x₁.rid = rid) (bg : w.Begun v₁ j)
      (s₁ : (.inl (.view v₀ r list), th) ∈ w.s.seen) (s₂ : (.inl (.opening th ts msg), v₁) ∈ w.s.seen) :
      ∃ t' x' H' a ts' m', w.Began k v₁ t' x' th H' a ts' m' ∧ w.Begun v₁ k ∧ x'.rid = rid := by
    have back {i t' x' th' H' a ts' m'} (b : w.Began i v₁ t' x' th' H' a ts' m') : th' = th ∧ t' = t ∧ x'.rid = rid := by
      cases A.eq b.2.2.2.2.2.2 s₂
      rcases H' with _ | ⟨e, H'⟩
      · have := (ready_cases b.1.admits b.2.2.2.2.2.1).1; simp at this
      obtain ⟨u, au, bu⟩ := b.1.tail
      cases Before.unique A bu ⟨_, _, s₁⟩
      have := au.2.2.2.across A a₁.2.2.2
      exact ⟨rfl, this.1, this.2.1.trans r₁⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 bg
    obtain ⟨t₁, _, _, _, _, _, _, _, b₁, -, all, -⟩ := h.phases.begun _ _ _ hn
    obtain ⟨-, rfl, -⟩ := back b₁
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 (all k hk).1
    obtain ⟨t₂, x₂, th₂, H₂, a₂, ts₂, m₂, _, b₂, -⟩ := h.phases.begun _ _ _ hn'
    obtain ⟨rfl, -, r₂⟩ := back b₂
    exact ⟨_, _, _, _, _, _, b₂, (all k hk).1, r₂⟩
  split_ifs at last
  · obtain ⟨r, list, th, v₁, ts, msg, c, s₁, rd, -, bg, s₂, hc, -⟩ := last
    obtain ⟨-, -, -, -, -, _, _, S, key, k, hc', -, -, -, tk, tk', -⟩ := ready_stage (e := (r, 0)) a₀.admits st rd
    cases hc.symm.trans hc'
    refine ⟨rooted (firstReply root rid) c.transcript, tk.trans tk'.symm, fun j hj => ?_⟩
    obtain ⟨p', x', H', -, a', e', st', same, last'⟩ := other j hj
    obtain ⟨_, _, _, _, _, _, b, bg', r'⟩ := share hj a₀ e₀ bg s₁ s₂
    split_ifs at last'
    swap; · exact (last'.1 _ _ _ _ _ _ _ _ b bg' r').elim
    obtain ⟨r₂, list₂, th₂, _, _, _, c₂, s₃, rd₂, un, -, -, hc₂, run⟩ := last'
    cases un _ _ _ _ _ _ _ _ b bg' r'
    cases A.eq s₁ s₃
    have := script_eq (H := (r, 0) :: H) (H' := (r, 0) :: H') a₀.admits a'.admits (by simp [same]) (.inr rd) (.inr rd₂)
    simp only [scriptOf, hc, hc₂, Option.some.injEq] at this
    exact this ▸ run
  · obtain ⟨nb, c, hc, -⟩ := last
    obtain ⟨u, -⟩ | ⟨-, -, -, c', _, _, hc', sc, -⟩ := st.cases a₀.admits
    · omega
    cases hc.symm.trans hc'
    refine ⟨rooted (firstReply root rid) c.transcript, by rw [rooted, sc]; exact (script_late (by simpa using lk)).1, fun j hj => ?_⟩
    obtain ⟨p', x', H', -, a', e', st', same, last'⟩ := other j hj
    split_ifs at last'
    · obtain ⟨r₂, list₂, th₂, _, _, _, c₂, s₃, -, -, bg, s₄, -⟩ := last'
      obtain ⟨_, _, _, _, _, _, b, bg', r'⟩ := share hg a' e' bg s₃ s₄
      exact (nb _ _ _ _ _ _ _ _ b bg' r').elim
    obtain ⟨-, c₂, hc₂, run⟩ := last'
    have := script_eq a₀.admits a'.admits same (.inl st) (.inl st')
    simp only [scriptOf, hc, hc₂, Option.some.injEq] at this
    exact this ▸ run
/-- The event on the machines gives the event in the game. -/
theorem Inv.unlined (hG : G.Ok) (h : w.Inv m) (A : Apart w.s.seen) (u : Identify.Unlined w.S.log.pub.1 w.S.desk) (bud : Budget w.S.log)
    (mk : Identify.Marked w.S.log w.S.desk) : ∃ key ∈ w.B.log.pub.1, Identify.UnlinedAt key w.z.2 := by
  obtain ⟨S, key, k, rid, th, b, mem, ok, all, off⟩ := u
  set t : Task G := .batch S key k with ht
  have bt : Batched t := ⟨_, _, _, rfl⟩
  have late (j) (hj : j ∈ t.signers \ G.corrupt) : (∃ p, ∃ a ∈ (w.S.desk j).procs p, a.depth ≠ 0 ∧ a.t = t ∧ a.rid = rid) ∧ ∃ x H, w.At j t x th H ∧ x.rid = rid ∧ w.Known t x ∧
      (w.Sent t x H ∧ lockAt t ≤ H.length ∧ w.B.Gave .view th j ∧ (w.A t x H).2.phases 0 = some (b j) ∨
        H.length = lockAt t + 2 ∧ ∃ v, Before w.s.seen v th ∧ w.Stood j t rid v (b j).own) := by
    obtain ⟨p, a, e, lv, e₁, e₂, e₃, hb⟩ := all j hj
    obtain ⟨d, H, r⟩ := h.late (mem_sdiff.1 hj).2 e lv hb
    rw [e₁, e₂, e₃] at r
    exact ⟨⟨p, a, e, d, e₁, e₂⟩, a.sown j, H, r.1, e₂, r.2⟩
  obtain ⟨S', k', ta⟩ : ∃ S' k', t.afterCommit = .batch S' key k' ∧ S' = t.signers := by
    obtain ⟨K, _ | k, s⟩ := k
    exacts [⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩]
  obtain ⟨ta, rfl⟩ := ta
  obtain ⟨i, mi, hi⟩ := MoulinMajority.Threshold.exists_honest hG (t := .batch t.signers key k') (ta ▸ ok.after hG)
  have hi : i ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mi, hi⟩
  obtain ⟨⟨p, a, ma, d, e₁, e₂⟩, xi, Hi, ai, -, -, ci⟩ := late i hi
  obtain ⟨_, _, _, _, _, ev⟩ := mk i p a ma d
  obtain ⟨g, mg, ng, ln⟩ := bud _ _ _ _ _ _ _ _ ev
  rw [e₁] at mg; rw [e₂] at ln
  have hg : g ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mg, fun c => ng (h.static.log ▸ (h.static.bad g).2 c)⟩
  have len (j) (hj : j ∈ t.signers \ G.corrupt) {x H} (a : w.At j t x th H) : H.length = Hi.length := by
    simpa using congrArg List.length (a.2.2.2.across A ai.2.2.2).2.2.2
  obtain ⟨v, st⟩ : ∃ v, ∀ j ∈ t.signers \ G.corrupt, w.Stood j t rid v (b j).own := by
    rcases ci with ⟨si, li, -⟩ | ⟨li, v, bv, -⟩
    · have sh := si.short ai.admits
      have one (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ x H, w.At j t x th H ∧ x.rid = rid ∧ w.Known t x ∧
          w.Sent t x H ∧ lockAt t ≤ H.length ∧ w.B.Gave .view th j ∧ (w.A t x H).2.phases 0 = some (b j) := by
        obtain ⟨-, x, H, a, r, kn, c | c⟩ := late j hj
        · exact ⟨x, H, a, r, kn, c⟩
        · have := len j hj a; omega
      refine ⟨th, fun j hj => ?_⟩
      obtain ⟨x, H, a, r, kn, s, l, -, hc⟩ := one j hj
      refine ⟨x, H, _, a, r, kn, s, l, fun k hk => ?_, hc, rfl⟩
      rw [late_taggers bt l] at hk
      obtain ⟨_, _, -, -, -, -, -, gv, -⟩ := one k hk
      exact gv
    · refine ⟨v, fun j hj => ?_⟩
      obtain ⟨-, x, H, a, -, -, c | ⟨-, v', bv', s⟩⟩ := late j hj
      · have := len j hj a; have := c.1.short a.admits; omega
      · exact Before.unique A bv' bv ▸ s
  obtain ⟨d, td, runs⟩ := h.runs_at A hg ln st
  have : Nonempty (OnlineRun G) := ⟨(runs g hg).choose⟩
  choose! r mr pr tr or using runs
  refine ⟨key, h.static.log ▸ mem, t.signers, k', d, r, td.trans ta, td ▸ ok.after hG, fun j hj => ⟨mr j hj, pr j hj, tr j hj⟩, fun ⟨c, hc⟩ => off ⟨c, fun j hj => ?_⟩⟩
  have hj' : j ∈ t.signers \ G.corrupt := by rwa [ta] at hj
  show update (b j).own .pad 0 = _
  rw [← or j hj', ← td]; exact hc j (td ▸ hj)
end Both
end MoulinMajority.Sealed.Core
