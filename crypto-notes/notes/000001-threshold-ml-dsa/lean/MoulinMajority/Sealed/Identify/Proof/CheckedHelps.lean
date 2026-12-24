import MoulinMajority.Sealed.Identify.Proof.CheckedPlan
import MoulinMajority.Sealed.Identify.Proof.BatchSeats
/-! # The runs of the game hold what the helpers of a packed batch hold -/
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V} {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G} {H H' : Hist G}

theorem receives_late {n} (h : 10 ≤ n) (old new) : t.receives n old new = old := by
  unfold Task.receives
  split_ifs with h0 h1
  · omega
  · rfl
  funext b j y
  have a := Packed.place_high (t := t) (b := b) (n := n + 1) (by omega)
  have c := Packed.place_high (t := t) (b := b) (n := n + 2) (by omega)
  exact if_neg (by omega)
/-- What a helper holds is fixed after ten replies. -/
theorem own_late {e} (ad : Admits x.i (mine recs x.i) t) (ns : x.i ∉ t.signers) (s : Sent D g K recs t x (e :: H)) (len : 9 ≤ H.length) :
    (batchAt D g K recs t x (e :: H)).2.batch.map (·.own) = (batchAt D g K recs t x H).2.batch.map (·.own) := by
  obtain ⟨-, p, a, s₀, k, ba, tr, w, hd, -⟩ := ((s.tail ad).cases ad).resolve_right fun u => ns u.2.1
  have now := ((s.cases ad).resolve_right fun u => ns u.2.1).2.1
  obtain ⟨b, sb⟩ := s
  have q := Sent.plain' ⟨b, sb⟩
  rw [batch_cons q, calm, eval_reply, ba] at sb now ⊢
  simp only [q, ne_eq, not_true_eq_false, if_false, p, if_true, eval_before] at sb now ⊢
  have fix : (tookEarly x.i (coinsAt g t x H e.1) a e.1 e.2).own = a.own := by
    have l : a.transcript.past.length = H.length + 1 := by rw [tr]; simp
    simp only [tookEarly, receives_late (show 10 ≤ a.transcript.past.length by omega)]
    rw [if_neg fun u => by omega]
  generalize Sessions.took a e.1 e.2 _ = y at sb now ⊢
  rcases y with _ | y | y
  · cases sb
  · rfl
  cases y with
  | done y =>
    simp only [onEarly, commitP] at sb now
    split at now
    · simp at now
    · rename_i u
      split at sb
      · rename_i u'; exact (u _ _ _ u').elim
      · cases sb
  | send s k => exact congrArg some fix
  | fail => cases sb
  | ask y k => exact y.elim
theorem own_later (ad : Admits x.i (mine recs x.i) t) (ns : x.i ∉ t.signers) (u : H' <:+ H) (s : Sent D g K recs t x H) (len : 9 ≤ H'.length) :
    (batchAt D g K recs t x H).2.batch.map (·.own) = (batchAt D g K recs t x H').2.batch.map (·.own) := by
  induction H with
  | nil => cases List.suffix_nil.1 u; rfl
  | cons e H ih =>
    rcases List.suffix_cons_iff.1 u with rfl | u
    · rfl
    exact (own_late ad ns s (len.trans u.length_le)).trans (ih u (s.tail ad))
namespace Both
variable {w : Both D} {m : ℕ} {j : Party G}
/-- The game's run of a helper that has sent the echo that commits, in a session that has not failed. -/
theorem Inv.helper (h : w.Inv m) (hj : j ∉ G.corrupt) {p b root} (e : (w.S.desk j).procs p = some b) (ns : j ∉ b.t.signers) (cm : commits b.memory)
    (nf : w.B.failed.lookup (b.rid, j) = none) (rt : w.B.roots.lookup b.rid = some (b.t, root)) :
    ∃ e ∈ b.memory.batch, ∃ a ∈ w.z.1.runs, a.party = j ∧ a.transcript.sid = some (sidOf b.t root b.rid) ∧ w.z.1.own a = e.own := by
  obtain ⟨u, -⟩ | ⟨a₁, a', u, -, -, ad, -, ok⟩ := h.procs j hj p
  · rw [u] at e; cases e
  cases u.symm.trans e
  obtain ok | ⟨H, at', ps, kn, -, -, ⟨em, st, -⟩ | ⟨sg, -⟩⟩ := ok (.inr ⟨ns, cm⟩)
  · rw [ok] at cm; cases cm
  swap; · exact (ns sg).elim
  have ad' := at'.admits
  have len : H.length + 1 = lockAt b.t := (st.stage ad').2.1.1 (em ▸ cm)
  have big : 16 ≤ lockAt b.t := by unfold lockAt; split <;> omega
  obtain _ | ⟨y, H⟩ := H
  · simp at len; omega
  rw [List.length_cons] at len
  obtain ⟨mem, -, st', op⟩ := ps y H rfl
  obtain ⟨v, av, bf⟩ := at'.tail
  have ne : H ≠ [] := fun z => by rw [z] at len; simp at len; omega
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 kn.1)
  obtain ⟨t₀, root', x₀, v₀, H₀, rt', -, a₀, e₀, -, rest⟩ := h.runs.base _ _ _ hq
  cases rt.symm.trans rt'
  obtain ⟨-, st₀, top, last⟩ := rest nf
  obtain ⟨sf, rfl⟩ := top v b.t (b.sown j) H av rfl ne mem ((op v bf).1.resolve_left ne)
  have early := (st₀.cases ad').resolve_right fun u => ns u.2.1
  split_ifs at last
  · obtain ⟨r, list, th, -, rd, -⟩ := last
    have := (ready_stage ad' st₀ rd).1
    have := early.1
    omega
  obtain ⟨-, p₀, c, _, _, bc, tc, -⟩ := early
  have mi := last.2.1
  unfold Mirror at mi
  rw [show (w.A b.t (b.sown j) H₀).2.phases 0 = none from p₀, show (w.A b.t (b.sown j) H₀).2.batch = some c from bc] at mi
  obtain ⟨-, a, ma, pa, ta, -, -, oa, -⟩ := mi
  have o₁ := own_later ad' ns sf st₀ (by omega)
  have o₂ := own_late ad' ns st (by omega)
  rw [bc, ← o₂] at o₁
  obtain ⟨d, hd, ed⟩ := Option.map_eq_some_iff.1 o₁.symm
  refine ⟨d, by rw [em]; exact hd, a, List.mem_of_getElem? ma, pa.trans ((owned_at (D := D) (g := w.g) (K := w.K) (H := H₀) ad').1 c bc), ?_, oa.trans ed.symm⟩
  rw [ta, rooted_sid, tc]; rfl
end Both
end MoulinMajority.Sealed.Core
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types mine)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V} {w : Core.Both D} {m : ℕ} {t : Task G} {c : Party G → ℕ}
/-- A batch that stands has not failed. -/
theorem _root_.MoulinMajority.Sealed.Core.Both.Inv.unfailed (hG : G.Ok) (h : w.Inv m) (A : Core.Apart w.s.seen) (st : Stands w.S.log.pub.1 w.S.desk t c) (bud : Budget w.S.log)
    (mk : Marked w.S.log w.S.desk) : ∃ i ∈ t.signers \ G.corrupt, ∃ a ∈ (w.S.desk i).procs (c i), ∀ j, w.B.failed.lookup (a.rid, j) = none := by
  obtain ⟨⟨S, key, k, ht, -⟩, ok, rid, th, all⟩ := st
  have bt : Sessions.Batched t := ⟨_, _, _, ht⟩
  obtain ⟨i, hi⟩ := honest_nonempty hG (ok.after hG)
  rw [Task.after_old] at hi
  have one (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ a H, (w.S.desk j).procs (c j) = some a ∧ a.t = t ∧ a.rid = rid ∧ a.depth ≠ 0 ∧ w.At j t (a.sown j) th H ∧
      (w.Sent t (a.sown j) H ∧ Core.lockAt t ≤ H.length ∧ w.B.Gave .view th j ∨
        H.length = Core.lockAt t + 2 ∧ ∃ e H' v, H = e :: H' ∧ w.At j t (a.sown j) v H' ∧ w.B.Whole .view v (taggers t (H'.length + 1))) := by
    obtain ⟨a, ha, lv, rfl, e₂, rfl, hb⟩ := all j hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨d, H, at', -, -, -, r⟩ := h.held (mem_sdiff.1 hj).2 ha lv hb
    exact ⟨a, H, ha, rfl, e₂, d, at', r.imp (fun u => ⟨u.1, u.2.1, u.2.2.1⟩) fun ⟨l, e, H', v, _, u, _, av, _, wh, _⟩ => ⟨l, e, H', v, u, av, wh⟩⟩
  obtain ⟨a, H, ma, e₁, e₂, dp, at', cs⟩ := one i hi
  obtain ⟨_, _, _, _, _, ev⟩ := mk i _ a ma dp
  obtain ⟨g, mg, ng, ln⟩ := bud _ _ _ _ _ _ _ _ ev
  rw [e₁] at mg
  have hg : g ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mg, fun c => ng (h.static.log ▸ (h.static.bad g).2 c)⟩
  have big : 16 ≤ Core.lockAt t := by unfold Core.lockAt; split <;> omega
  obtain ⟨H', v, av, lk, wh⟩ : ∃ H' v, w.At i t (a.sown i) v H' ∧ Core.lockAt t ≤ H'.length ∧ w.B.Whole .view v (taggers t (H'.length + 1)) := by
    rcases cs with ⟨s, l, -⟩ | ⟨l, e, H', v, rfl, av, wh⟩
    · refine ⟨H, th, at', l, fun k hk => ?_⟩
      rw [Core.Both.late_taggers bt l] at hk
      obtain ⟨_, H₁, -, -, -, -, a₁, ⟨-, -, gv⟩ | ⟨l₁, -⟩⟩ := one k hk
      · exact gv
      · have : H₁.length = H.length := by simpa using congrArg List.length (a₁.2.2.2.across A at'.2.2.2).2.2.2
        have := s.short at'.admits; omega
    · rw [List.length_cons] at l
      exact ⟨H', v, av, by omega, wh⟩
  refine ⟨i, hi, a, ma, fun j => ?_⟩
  rcases f : w.B.failed.lookup (a.rid, j) with _ | κ
  · rfl
  obtain ⟨-, t', nonces, s₁, -, -, -, wf⟩ := h.records.failed _ _ _ f
  obtain ⟨n', -, s₂, -⟩ := av.2.2.2.named
  cases A.eq s₁ s₂
  have sub : t.signers ⊆ t.parties := by simpa [taggers] using Core.Both.signers_taggers (t := t) (d := 0)
  have := h.early (x := a.sown i) A hg ln av (fun z => by rw [z] at lk; simp at lk; omega) wh (wf g (mem_sdiff.2 ⟨sub mg, (mem_sdiff.1 hg).2⟩))
  omega
theorem _root_.MoulinMajority.Sealed.Core.Both.Inv.helps (hG : G.Ok) (h : w.Inv m) (A : Core.Apart w.s.seen) (st : Stands w.S.log.pub.1 w.S.desk t c) (hp : Helped w.S.desk t c)
    (bud : Budget w.S.log) (mk : Marked w.S.log w.S.desk) : Helps w t c := fun j hj b hb root rt => by
  obtain ⟨i, hi, a, ha, nf⟩ := h.unfailed hG A st bud mk
  obtain ⟨b', hb', rfl, cm, same⟩ := hp j hj
  cases hb.symm.trans hb'
  exact h.helper (mem_sdiff.1 hj).2 hb (mem_sdiff.1 (mem_sdiff.1 hj).1).2 cm (same i hi a ha ▸ nf j) rt
end MoulinMajority.Sealed.Identify
