import MoulinMajority.Sealed.Identify.Proof.OpensSix
import MoulinMajority.Sealed.Proof.CoreOnlineAhead
/-! # The entries that an honest signer reads in an online phase are those that the honest signers sent -/
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V} {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G} {H : Hist G}

theorem next_own {H O Q β : Type} {R : Q → Type} (a : Run G H O Q R β) (own : O) (p) : (Sessions.next a own p).own = a.own := by cases p <;> rfl
/-- After the commit point the points of the key are the stored share. -/
theorem own_key (ad : Admits x.i (mine recs x.i) t) :
    ∀ c ∈ (batchAt D g K recs t x H).2.phases 0, c.own .key = (share (mine recs x.i) t.afterCommit x.i).getD 0 := by
  induction H with
  | nil =>
    intro c hc
    have := ((sent_nil (D := D) (g := g) (K := K) ad).stage ad).1.1 (by rw [hc]; rfl)
    unfold lockAt at this; split_ifs at this <;> simp at this
  | cons e H ih =>
    by_cases q : e.1.request.1 = []
    swap; · rw [show batchAt D g K recs t x (e :: H) = _ from if_pos q]; nofun
    have tk := batch_task (D := D) (g := g) (K := K) (H := H) ad
    rw [batch_cons q, calm, eval_reply]
    generalize batchAt D g K recs t x H = y at ih tk
    rcases ba : y.2.batch with _ | a
    · exact ih
    simp only [q, ne_eq, not_true_eq_false, if_false]
    rcases p : y.2.phases 0 with _ | b
    · simp only [if_true, eval_before]
      split
      · exact ih
      · exact ih
      · rename_i z _
        cases z with
        | done κ =>
          simp only [onEarly, commitP]
          split
          · intro c hc
            simp only [update_self, Option.mem_def, Option.some.injEq] at hc
            rw [← hc, sendP, next_own, entered]
            simp only [update_self, Transcript.after_t, tookEarly, tk a ba]
          · exact ih
        | _ => exact ih
    · simp only [eval_after]
      split
      · exact ih
      · intro c hc
        simp only [update_self, Option.mem_def, Option.some.injEq] at hc
        rw [← hc]; exact ih b p
      · intro c hc
        simp only [update_self, Option.mem_def, Option.some.injEq] at hc
        rw [← hc, sendP, next_own]; exact ih b p
theorem share_stored {S key k i} (ad : Admits i (mine recs i) t) (e : t.afterCommit = .batch S key k) (hi : i ∈ t.signers) :
    (i, key, (share (mine recs i) t.afterCommit i).getD 0) ∈ recs := by
  obtain ⟨y, my, u⟩ := List.mem_map.1 (kept_of ad e)
  have mi : i ∈ (Task.batch S key k : Task G).parties := by rw [← e, Task.after_old]; exact hi
  rw [e, share, State.share, if_pos mi]
  dsimp only
  generalize f : List.find? _ (mine recs i) = q
  rcases q with _ | z
  · obtain ⟨u₁, u₂⟩ := Prod.mk.inj u
    exact (List.find?_eq_none.1 f y (List.mem_map.2 ⟨y, my, if_pos u₁⟩) (by simp [u₁, u₂])).elim
  · have a := List.find?_some f
    obtain ⟨z', mz, e'⟩ := List.mem_map.1 (List.mem_of_find?_eq_some f)
    simp only [decide_eq_true_eq] at a
    split_ifs at e' with c
    · obtain ⟨rfl, rfl⟩ := a; subst e'; exact mz
    · subst e'; exact (c a.1).elim
theorem Said.length {o i a ts msg X} (ld : Loaded t i a) (h : Said (phaseAt o t a ts msg X)) : (phaseAt o t a ts msg X).2.log.length = X.length + 1 := by
  induction X with
  | nil => obtain ⟨s, k, -, -, -, -, e⟩ := phase_zero (o := o) (ts := ts) (msg := msg) ld; rw [e]; rfl
  | cons e X ih =>
    obtain ⟨s, k, w, hd, -⟩ := (h.tail ld).form ld
    obtain ⟨L, hl⟩ : ∃ L, (phaseAt o t a ts msg X).2.log = (s, s.body a.own) :: L := List.head?_eq_some_iff.1 hd
    obtain ⟨-, s', k', -, -, l, -⟩ := h.next w hl (phase_form ld X).2.1
    rw [l, ← hl, List.length_cons, ih (h.tail ld), List.length_cons]

namespace Both
variable {w : Both D} {m : ℕ} {j k : Party G} {v₀ th : Dig} {ts : List ℕ} {msg : Bytes}
/-- A live process whose phase waits after six messages. -/
theorem Inv.ran (h : w.Inv m) (hj : j ∉ G.corrupt) {p a n e} (ha : (w.S.desk j).procs p = some a) (live : a.live)
    (he : a.memory.phases (n + 1) = some e) (wt : e.wait.isSome) (len : e.log.length = 6) : ∃ H b ts msg e₁ e₂ e₃ e₄ e₅,
    w.Began j (a.phase n).1 a.t (a.sown j) a.th H b ts msg ∧ w.Begun (a.phase n).1 j ∧ [e₅, e₄, e₃, e₂, e₁] <:+ w.fedX ((a.phase n).1, j) ∧
      Core.Said (w.P a.t b ts msg [e₅, e₄, e₃, e₂, e₁]) ∧ e = (w.P a.t b ts msg [e₅, e₄, e₃, e₂, e₁]).2 ∧
      a.memory.batch = (w.A a.t (a.sown j) H).2.batch := by
  obtain ⟨u, -⟩ | ⟨a₁, a', u, -, -, ad, -, ok⟩ := h.procs j hj p
  · rw [u] at ha; cases ha
  cases u.symm.trans ha
  obtain ok | ⟨H, at', ps, kn, -, -, ok⟩ := ok (.inl live)
  · rw [ok] at he; cases he
  rcases ok with ⟨em, st, -⟩ | ⟨sg, rd, e₁, b, -, e₀, -, ph⟩
  · rw [em, (st.stage at'.admit).2.2.2.2.2.1] at he; cases he
  obtain z | ⟨c, ts, msg, hc, op, -, ⟨z, -⟩ | ⟨X, y, ec, sent, -, -, fed⟩⟩ := ph n
  · rw [z] at he; cases he
  · cases hc.symm.trans he; rw [z] at wt; cases wt
  cases hc.symm.trans he
  have bg : w.Began j (a.phase n).1 a.t (a.sown j) a.th H b ts msg := ⟨at', ps, sg, kn, e₀, rd, op⟩
  have l := Said.length bg.shape.1 ⟨y, sent⟩
  rw [← ec, len] at l
  obtain _ | ⟨e₅, _ | ⟨e₄, _ | ⟨e₃, _ | ⟨e₂, _ | ⟨e₁', _ | ⟨_, _⟩⟩⟩⟩⟩⟩ := X <;> simp only [List.length_cons, List.length_nil] at l <;> try omega
  exact ⟨H, b, ts, msg, e₁', e₂, e₃, e₄, e₅, bg, (fed nofun).1, (fed nofun).2, ⟨y, sent⟩, ec, e₁⟩
/-- An entry of an honest signer k that j took is the one that k sent at the same depth. -/
theorem Inv.heard (h : w.Inv m) (A : Apart w.s.seen) {x' H' b b' e X Y y} (bj : w.Began j v₀ t x th H b ts msg) (bn : w.Begun v₀ j)
    (sf : e :: X <:+ w.fedX (v₀, j)) (ne : X ≠ []) (hk : k ∈ t.signers \ G.corrupt) (bk : w.Began k v₀ t x' th H' b' ts msg)
    (sk : Y <:+ w.fedX (v₀, k)) (len : Y.length = X.length) (sent : (w.P t b' ts msg Y).1.1 = .sent y) : e k = y.entry j := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 bn
  obtain ⟨t₁, x₁, th₁, H₁, a₁, ts₁, m₁, root, b₁, -, -, -, all⟩ := h.phases.begun _ _ _ hn
  obtain ⟨rfl, rfl, rfl, rfl, -, -, same⟩ := bj.same A b₁
  obtain ⟨rfl, rfl, rfl⟩ := same rfl
  obtain ⟨v, _, ld, -, -, -, last⟩ := all X ((List.suffix_cons e X).trans sf)
  obtain ⟨y', sp, ey⟩ := (last e sf).2.2 ne k hk
  rcases h.tags.true v k y' sp with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Z, b₀, -, ld', sent', fed⟩
  · exact (Led.ne_tied A bj.2.2.2.2.2.2 ld a₀.2.2.2).elim
  obtain ⟨rfl, -, -, -, cm⟩ := Led.unique A bj.2.2.2.2.2.2 b₀.2.2.2.2.2.2 ld ld'
  obtain ⟨rfl, rfl, rfl, rfl, -, -, same⟩ := bk.same A b₀
  obtain ⟨rfl, rfl, rfl⟩ := same rfl
  have lz : Z.length = X.length := by simpa only [commons_length] using (congrArg List.length cm).symm
  have sz := (fed fun z => ne (List.length_eq_zero_iff.1 (by rw [← lz, z]; rfl))).2
  obtain rfl : Z = Y := (List.suffix_of_suffix_length_le sz sk (by omega)).eq_of_length (by omega)
  rw [ey, Response.sent.inj (sent'.symm.trans sent)]
end Both
end MoulinMajority.Sealed.Core
