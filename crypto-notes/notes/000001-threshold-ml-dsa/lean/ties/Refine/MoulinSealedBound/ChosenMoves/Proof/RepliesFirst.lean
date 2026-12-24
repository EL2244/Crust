import Refine.MoulinSealedBound.ChosenMoves.Proof.RepliesMore
import Refine.MoulinSealedBound.Proof.RepliesFirst
/-! # Key generation: the start and the first reply -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here afterFirst keyIn Sound RoundOk)
open Refine.Moulin.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Moulin.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinMajority.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinMajority.ByteBlame.Road.Sight (Alike)
open MoulinMajority.Sessions (Memory Mac)
open Refine.MoulinSealedBound.Keys (renum Rests keying_renum follows_next done_at rounding_key tests_key bytes_key knows_key early_key late_key tidy_keep Fit xor_bytes first_fields first_own first_common pointsOf)
open Refine.MoulinSealedBound.Keys.Machine (key_later sending_facts)
open MoulinMajority.Sealed.Core (sendP tookLate)
variable {G : Setup} {α : Type}
open Moulin.Engine (nth)
open Refine.Moulin (partyList greeted)
open MoulinMajority.ByteBlame.Road.Sight (KeysAlike)
/-- The ciphertexts that a first reply hands over. -/
def handedIn (x : MoulinMajority.Cut G) (j : Party G) : Ct := (x.ps.find? (·.1.2 = j)).elim 0 fun z => block 1568 z.2 0
section
variable {M : Machine G} {H : Here G} {ρ c p} {x : MoulinMajority.Cut G} (ht : H.l.task = .keygen ρ) (n0 : H.l.n = 0) (z : H.l.attempts = 0)
include ht n0 z
theorem first_uncut (hx : H.l.cut c p = none) : M.W.nonces H.l.task c = none ∨ M.W.cts H.l.task H.l.party p = none := by
  refine (cut_none hx).imp (fun h => ?_) fun h => ?_
  · show (Sealed.OnBytes.commonCut H.l.task [.nonces] c).map _ = _
    rw [first_common ht n0 z, h]; rfl
  · show (Sealed.OnBytes.ownCut (Sealed.OnBytes.linkAt H.l.task 0 H.l.party) p).map _ = _
    rw [first_own ht n0 z, h]; rfl
theorem first_cut (ok : RoundOk H.l) (hx : H.l.cut c p = some x) :
    M.W.nonces H.l.task c = some (fun j => block 64 (x.bytes j) 0) ∧ M.W.cts H.l.task H.l.party p = some (handedIn x) ∧
    (∀ j ∈ H.l.task.parties, List.ofFn (block 64 (x.bytes j) 0) = x.bytes j ∧ x.listed j = some (.nonces, x.bytes j)) ∧
    ∀ j ∈ H.l.task.parties, j ≠ H.l.party → H.l.party ∈ H.l.task.parties → ∀ f : Party G → Bytes → Bytes,
      (x.ps.map fun y => (y.1.2, f y.1.2 y.2)).lookup j = some (f j (List.ofFn (handedIn x j))) := by
  have F := first_fields ht n0 z
  have m : MoulinMajority.Field.nonces ∈ H.l.fields := by simp [F]
  have s : (MoulinMajority.Field.nonces (G := G)).senders H.l.task = H.l.task.partyList := by rw [ht]; simp [Field.senders, Task.receiverList, Task.receivers]
  refine ⟨?_, ?_, fun j hj => ?_, fun j hj ne hi f => ?_⟩
  · show (Sealed.OnBytes.commonCut H.l.task [.nonces] c).map _ = _
    rw [first_common ht n0 z, (cut_parts hx).1]; rfl
  · show (Sealed.OnBytes.ownCut (Sealed.OnBytes.linkAt H.l.task 0 H.l.party) p).map _ = _
    rw [first_own ht n0 z, (cut_parts hx).2]; rfl
  · have js : j ∈ (MoulinMajority.Field.nonces (G := G)).senders H.l.task := s ▸ Refine.Moulin.mem_olds.2 hj
    exact ⟨ofFn_block (by simpa [Form.size] using (Refine.Moulin.bytes_fit ok hx m rfl js).length), Refine.Moulin.listed_eq ok hx m rfl js⟩
  · have mf : MoulinMajority.Field.ciphertexts H.l.task.partyList H.l.task.partyList ∈ H.l.fields := by simp [F]
    have sj : j ∈ (MoulinMajority.Field.ciphertexts H.l.task.partyList H.l.task.partyList).sources H.l.task H.l.party := by
      simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter]
      exact ⟨Refine.Moulin.mem_olds.2 hj, decide_eq_true ((List.mem_erase_of_ne ne.symm).2 (Refine.Moulin.mem_olds.2 hi))⟩
    have fd := Refine.Moulin.find_piece ok hx mf sj (p := fun y => decide (y.1.2 = j)) (fun f' hf' u k hk y => by
      rw [F] at hf'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl
      · simp [Field.sources, Field.targets] at hk
      · exact (u rfl).elim) fun _ _ => rfl
    have ln := (Refine.Moulin.piece_fits ok hx mf sj).length
    rw [handedIn, fd, Option.elim_some, ofFn_block (by simpa [Field.pieceAt, Field.piece, Form.size] using ln)]
    have gen : ∀ l : List ((MoulinMajority.Field G × Party G) × Bytes), (l.map fun y => (y.1.2, f y.1.2 y.2)).lookup j = (l.find? fun y => decide (y.1.2 = j)).map fun y => f y.1.2 y.2 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases e : a.1.2 = j
        · simp [e]
        · rw [List.map_cons, List.lookup_cons, beq_false_of_ne (Ne.symm e), List.find?_cons, decide_eq_false e]; exact ih
    rw [gen, fd]; rfl
end
namespace Machine
variable {M : Machine G} {b : Wallet G} {a : Held G} {H : Here G}
theorem lookup_once (o : Once b) {y k} (m : (y, k) ∈ b.made) : b.made.lookup y = some k := by
  have gen : ∀ l : List ((Party G × Ct) × Sealed.OnBytes.ChosenMoves.Short), (y, k) ∈ l → (∀ u ∈ l, u.1 = y → u.2 = k) → l.lookup y = some k := by
    intro l
    induction l with
    | nil => nofun
    | cons u l ih =>
      intro m h
      obtain ⟨u₁, u₂⟩ := u
      by_cases e : y = u₁
      · subst e; rw [List.lookup_cons, beq_self_eq_true]; exact congrArg some (h (y, u₂) (by simp) rfl)
      · rw [List.lookup_cons, beq_false_of_ne e]
        exact ih ((List.mem_cons.1 m).resolve_left fun v => e (congrArg Prod.fst v)) fun u v => h u (by simp [v])
  exact gen _ m fun u v e => o.1 u v _ m e
/-- The names after the first reply. -/
def ringAfter (M : Machine G) (a : Held G) (cts : Party G → Ct) : Ring G := let x : Sealed.OnBytes.ChosenMoves.Made := ⟨(a.proc.parts.getD 3 []).drop 2, 0, a.proc.t.committee, target a.proc.t⟩
  { a.ring with of := fun j => let z := M.W.sealed (listing a.proc.t a.about j) j (a.sent j); let n : Sealed.OnBytes.ChosenMoves.Made := { x with own := z.2 }
                               if j ∈ mates M.i a.proc.t then some (if M.i < j then (n, z.1, cts j) else (n, cts j, z.1)) else a.ring j }
def greeted' (M : Machine G) (a : Held G) (cts : Party G → Ct) (rid th : Dig) : Held G :=
  { a with proc := { a.proc with rid := rid, first := th, th := th }, ring := M.ringAfter a cts }
theorem eval_dealt (u t) : Hop.eval (M.answers b a u) (dealt M.i t) =
    let z := sendP (fun _ _ => 0) (Sealed.Core.begun (M.flows b a.ring a.proc.rid) t M.i) (afterFirst t M.i); (z.1, { batch := some z.2 }) := by
  simp only [dealt, Hop.eval_bind, Hop.eval_each, Hop.eval_call, Hop.eval_pure, Sealed.Core.eval_send, Sealed.Core.answers]; rfl
theorem greet_changed {u cts} {list : Listing G} {own} (hn : u M.i ≠ a.proc.nonce) : Drops a (Hop.eval (M.asks b) (a.greet M.i M.W u cts list own)) := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.greet
  dsimp only
  rw [Hop.eval_bind, if_pos (.inr hn)]
  exact drops_self
theorem eval_greet (hS : M.Ok) (hz : M.Listed a.about.1 M.home) (pl : a.ring.new = ∅) {ρ} (ht : a.proc.t = .keygen ρ) {u cts} {list : Listing G} {own} (h : list M.i = (M.beneath b a).point (.hash (.part own))) (hn : u M.i = a.proc.nonce) :
    Hop.eval (M.asks b) (a.greet M.i M.W u cts list own) =
    let F := M.beneath b a; let rid := F.point (.hash (.rid a.proc.parts (((everyone a.proc.t).sort (· ≤ ·)).map u)))
    let th := F.point (.hash (.view rid list.common list.row)); let c := M.greeted' a cts rid th
    let z := sendP (fun _ _ => 0) (Sealed.Core.begun (M.flows b c.ring rid) a.proc.t M.i) (afterFirst a.proc.t M.i)
    some (match z.1.1 with | .sent m => .deal m [] [] | _ => .nothing, { c with proc.memory := { batch := some z.2 } }, none) := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.greet
  dsimp only
  rw [Hop.eval_bind, if_neg fun c => c.elim (· ((h.trans (point_spot hS hz _ _ _ (.hash _) trivial)).trans ((further G M b).1 ⟨Sealed.OnBytes.only (mates M.i a.proc.t) cts, M.i, a.proc.t, own⟩).symm)) (· hn), Hop.eval_bind,
    eval_old hS hz pl [] [] (fair_want (by rfl)), Hop.eval_bind, eval_old hS hz pl [] [] (fair_want (by rfl)), Hop.eval_bind, show contextOf a.proc.t a.proc.parts = pure ((a.proc.parts.getD 3 []).drop 2) by rw [ht]; rfl, Hop.eval_pure, Hop.eval_bind, eval_needs hS (by exact hz) (by exact pl), eval_dealt,
    placed_key ht]
  rfl
theorem flows_eq (hS : M.Ok) {z} (hz : M.Listed z M.home) {κ : Ring G} (pl : κ.new = ∅) (rid j) : M.flows b κ rid j = let F := M.under b z κ [] []
    (update (F.streamsOf rid j).1 .online (M.more b.tops (.pad (M.keyAt b j (κ j)) rid (marks (κ j) ∅ M.i j))),
      update (F.streamsOf rid j).2 .online (M.more b.tops (.pad (M.keyAt b j (κ j)) rid (marks (κ j) ∅ j M.i)))) := by
  unfold flows Fixed.streamsOf
  rw [(further G M b).2.1, (further G M b).2.1, pl]
  dsimp only
  rw [point_spot hS hz _ _ _ (.streams ..) trivial, point_spot hS hz _ _ _ (.streams ..) trivial, run_spot hS hz pl, nums_plain (κ j), nums_plain (κ j)]
  rfl
theorem alike_flows (hS : M.Ok) {z} (hz : M.Listed z M.home) {t : MoulinMajority.Task G} {κ : Ring G} (pl : κ.new = ∅) {rid y} (h : KeysAlike t M.i ((M.under b z κ [] []).streamsOf rid) y) : KeysAlike t M.i (M.flows b κ rid) y := fun j m => by
  obtain ⟨u, v⟩ := h j m
  rw [flows_eq hS hz pl]
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> dsimp only
  · simpa only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne] using u p
  · simpa only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne] using v p
/-- The key toward j after the first reply. -/
theorem key_after (hG : G.Ok) (k : M.Keeps b) (o : Once b) (ht : a.proc.t = .keygen M.home) (hi : M.In M.i) {j} (hj : M.In j) (ne : j ≠ M.i) {cts : Party G → Ct}
    (tk : H.l.task = a.proc.t) (pt : H.l.party = M.i) (ps : H.l.parts = making (G := G) M.home (M.cx a.about.1))
    (pr : a.proc.parts = making (G := G) M.home (M.cx a.about.1)) (kn : M.Knows b a.about.1 M.home) (s : M.Made b a.about.1 j (a.sent j) (H.sent j)) :
    H.pairKeyAt M.X (M.seeds M.i) j (List.ofFn (cts j)) = List.ofFn (M.keyAt b j (M.ringAfter a cts j)) := by
  have new : H.l.task.receivers = ∅ := by rw [tk, ht]; rfl
  have mt : j ∈ mates M.i a.proc.t := by rw [ht]; exact mem_erase.2 ⟨ne, hj⟩
  have e₂ : M.secret b M.i (cts j) = M.X.K.dec (M.X.K.gen (M.seeds M.i)).2 (List.ofFn (cts j)) := by rw [secret, if_pos rfl, k.1]; rfl
  have lt : G.point M.i < G.point j ↔ M.i < j := (hG.2 M.home).1.lt_iff_lt hi hj
  have key (u v : Ct) (e : Handle.from (G := G) (⟨[], 0, 0, 0⟩, u, v) M.i j = (M.W.sealed a.about.1 j (a.sent j)).1) (e' : Handle.from (G := G) (⟨[], 0, 0, 0⟩, u, v) j M.i = cts j) :
      M.keyAt b j (some (⟨(M.cx a.about.1).drop 2, (M.W.sealed a.about.1 j (a.sent j)).2, M.home, M.home⟩, u, v)) =
        fun n => M.more b.tops (.half (H.sent j).2 M.i j (⟨(M.cx a.about.1).drop 2, 0, M.home, M.home⟩, u, v)) n ^^^
          M.more b.tops (.half (M.secret b M.i (cts j)) j M.i (⟨(M.cx a.about.1).drop 2, 0, M.home, M.home⟩, u, v)) n := by
    have s2 := s.2
    rw [keyAt, ← e']
    split_ifs at s2 ⊢ with c
    · rw [← s2]; rfl
    · have z : M.W.sealed a.about.1 j (a.sent j) = (a.sent j, 0) := if_neg c
      have e₁ : M.secret b j (a.sent j) = (H.sent j).2 := by rw [secret, if_neg ne, lookup_once o s2]; rfl
      rw [z] at e ⊢
      rw [← e₁, ← show _ = a.sent j from e]; rfl
  have e₃ : M.ringAfter a cts j = let z := M.W.sealed a.about.1 j (a.sent j); let n : Sealed.OnBytes.ChosenMoves.Made := ⟨(M.cx a.about.1).drop 2, z.2, M.home, M.home⟩
      some (if M.i < j then (n, z.1, cts j) else (n, cts j, z.1)) := by
    simp only [ringAfter, if_pos mt, listing_key ht]; rw [ht, pr]; rfl
  rw [e₃]; dsimp only
  rw [Here.pairKeyAt, if_pos new, ps, pt, number_plain new, number_plain new, part_plain new, part_plain new, ← s.1]
  by_cases c : M.i < j
  · rw [if_pos c, if_pos (lt.2 c), key _ _ (if_pos c) (if_neg c.le.not_gt), e₂, made_half kn hi hj, made_half kn hj hi, xor_bytes]; rfl
  · rw [if_neg c, if_neg (lt.not.2 c), key _ _ (if_neg c) (if_pos (lt_of_le_of_ne (not_lt.1 c) ne)), e₂, made_half kn hi hj, made_half kn hj hi, xor_bytes]; rfl
theorem beside_first (hS : M.Ok) (b : Wallet G) (period : Fin (2 ^ 64)) (seed : Dig) (sent : Party G → Ct) (y y' : Bytes) (hf : M.Listed y M.home) (kn : M.Knows b y M.home) :
    let t : MoulinMajority.Task G := .keygen M.home; let u : Source := (period + 2 ^ 64, seed); let F := M.under b y bare' [] []
    let parts := making (G := G) M.home (M.cx y)
    let H := greeting M.X M.i t parts (List.ofFn (F.asks (.nonce u))) (List.ofFn (F.secret u)) (keyIn y) fun _ => []
    (∀ j ∈ mates M.i t, M.Made b y j (sent j) (H.sent j)) →
    M.Beside b ⟨{ t := t, source := u, nonce := F.asks (.nonce u), parts := parts }, bare', 0, sent, (y, y')⟩ H (.early fun _ _ => afterFirst t M.i) := by
  intro t u F parts H h
  refine ⟨⟨hS, rfl, M.at_home, rfl, rfl, fun d => (d rfl).elim, rfl, fun _ => nofun, rfl, rfl, hf, rfl, kn, fun d => (d rfl).elim⟩, ?_⟩
  unfold Placed
  dsimp only
  rw [if_pos (show H.l.n = 0 from rfl)]
  exact ⟨⟨rfl, fun _ => rfl, rfl, rfl, ⟨_, rfl⟩, h⟩, rfl⟩
theorem making_short (hG : Laid G) (y : Bytes) : ∀ q ∈ making (G := G) M.home (M.cx y), q.length < 2 ^ 64 := by
  have l : (counted (((G.members M.home).sort (· ≤ ·)).map G.point)).length ≤ 129 := by
    have := hG.card_le M.home
    simp only [MoulinMajority.counted, List.length_append, List.length_flatMap, le, List.length_map, List.length_range, List.map_const', List.sum_replicate,
      Finset.length_sort, smul_eq_mul]
    omega
  have c : (M.cx y).length = 64 := List.length_ofFn
  have t : (text "moulin-m-1").length < 2 ^ 64 ∧ (text "sealed").length < 2 ^ 64 := by decide
  generalize M.cx y = z at c
  simp only [making, List.forall_mem_cons, List.length_cons, List.length_nil]
  exact ⟨t.1, by omega, by omega, by omega, by omega, by omega, t.2, nofun⟩
theorem placed_later {k} (n : H.l.n ≠ 0) (h : ∃ c, M.Early b a H c ∧ c.wait = some k ∧
    ∃ s, (a.proc.t.plan.party a.proc.t M.i).after (Packed.heardOf c.transcript.past.reverse) = .send s k) : M.Placed b a H (.early k) := (if_neg n).mpr h
set_option maxHeartbeats 800000 in
theorem replies_first {k s y inner row seed} (g : M.Given b a H (.early k) s y inner row seed) (n0 : H.l.n = 0) (armed) :
    M.RepliesAt b a H (.early k) armed y inner row seed := by
  obtain ⟨su, kp, one, ⟨st, pc⟩, sh, hy, hp, -⟩ := g
  obtain ⟨⟨hb, ph, pa, rg, ⟨secret, eH⟩, snt⟩, rfl⟩ := (if_pos n0).mp pc
  have pr := st.parts
  have hG := su.laid.ok
  have ht := st.task
  have d0 : a.proc.depth = 0 := st.depth.trans n0
  have tk : H.l.task = a.proc.t := sh.task.trans ht.symm
  have ok := sh.flies.ok
  have so : Sound a.proc.t := tk ▸ ok.sound
  have new : a.proc.t.receivers = ∅ := by rw [ht]; rfl
  have ev' : everyone a.proc.t = a.proc.t.parties := by rw [everyone, new, union_empty]
  have home (j) : j ∈ a.proc.t.parties ↔ M.In j := by rw [ht]; rfl
  have hi : M.In M.i := st.member
  have mem := (home _).2 hi
  have du : (M.beneath b a).dueAt a.proc = none := if_pos (by omega)
  have wt : a.proc.depth ≠ 0 → a.proc.waits = true := fun u => (u d0).elim
  unfold RepliesAt
  dsimp only
  obtain ⟨c, ec⟩ : ∃ c, c = unframe inner := ⟨_, rfl⟩
  obtain ⟨o, eo⟩ : ∃ o, o = M.takes b armed a (.reply y) := ⟨_, rfl⟩
  rw [← ec, ← eo]
  rw [takes, reads_passes ht hp] at eo
  dsimp only at eo
  rw [if_pos d0, ← ec] at eo
  rcases hx : H.l.cut c.1 c.2 with _ | x
  · rw [test_none hx, eo]
    have := first_uncut (M := M) sh.task n0 sh.attempts hx
    rw [tk, st.party] at this
    rcases this with u | u
    · rw [u]; exact take_drop ht st.live wt armed
    · rw [u]; cases M.W.nonces a.proc.t c.1 <;> exact take_drop ht st.live wt armed
  obtain ⟨e₁, e₂, e₄, e₅⟩ := first_cut (M := M) sh.task n0 sh.attempts ok hx
  rw [tk, st.party] at e₂ e₅; rw [tk] at e₁ e₄
  rw [e₁, e₂] at eo
  dsimp only at eo
  unfold Sealed.OnBytes.ChosenMoves.Seat.take at eo
  dsimp only at eo
  rw [if_pos ⟨st.live, d0, by rw [ht]; simp, by rw [bare_key ht]; exact e₂, by rw [placed_key ht, ev']; simp only [Fixed.listing, taggers, d0]; rfl⟩] at eo
  have own : Fixed.listing a.proc inner row M.i = (M.beneath b a).point (.hash (.part c.2)) := by
    have := hp.own; rw [du, ← ec] at this; exact this.trans (by rw [Option.elim_none, List.append_nil])
  have nc : H.l.nonce = List.ofFn a.proc.nonce := by rw [eH]; rfl
  have te : H.testAt M.X c.1 c.2 = if x.bytes M.i ≠ List.ofFn a.proc.nonce then .error (.changed, none) else .ok x := by
    unfold Here.testAt
    rw [hx]; dsimp only
    rw [st.party, (e₄ _ mem).2, show H.echo = ∅ by rw [eH]; rfl]
    refine if_congr ⟨fun ⟨z, m, u⟩ => ?_, fun u => ⟨_, rfl, fun e => u (e.trans nc)⟩⟩ rfl (by simp)
    cases m; exact fun e => u (e.trans nc.symm)
  rw [te]
  by_cases hn : x.bytes M.i = List.ofFn a.proc.nonce
  swap
  · rw [if_pos hn, eo]; exact greet_changed fun u => hn ((e₄ _ mem).1.symm.trans (congrArg List.ofFn u))
  rw [if_neg (not_not.2 hn)]
  rw [eval_greet su st.listed st.plain ht own (List.ofFn_injective ((e₄ _ mem).1.trans hn)), ev'] at eo
  obtain ⟨m, p, em, sp, ec', li, spr⟩ := second_plain a.proc.t M.i
  dsimp only at eo
  obtain ⟨rid, hr⟩ : ∃ rid : Dig, (M.beneath b a).point (.hash (.rid a.proc.parts ((a.proc.t.parties.sort (· ≤ ·)).map fun j => block 64 (x.bytes j) 0))) = rid := ⟨_, rfl⟩
  rw [hr] at eo
  obtain ⟨th, hth⟩ : ∃ th : Dig, (M.beneath b a).point (.hash (.view rid (Fixed.listing a.proc inner row).common (Fixed.listing a.proc inner row).row)) = th := ⟨_, rfl⟩
  rw [hth, em] at eo
  have few : #a.proc.t.parties ≤ 128 := by have := so.olds_le; rwa [Task.partyList, Finset.length_sort] at this
  have hps : H.l.parts = making (G := G) M.home (M.cx a.about.1) := by rw [← pr, eH]; rfl
  have er : H.ridAt M.X x = List.ofFn rid := by
    rw [← hr, Fixed.point_rid (pr ▸ making_short su.laid _) (by rw [pr]; rfl) (by rw [List.length_map, Finset.length_sort, pr]; show 7 + _ < _; omega), Here.ridAt, if_pos n0, tk,
      list_plain new, List.append_nil, hps, pr, List.map_map]
    exact congrArg (fun l => Moulin.hashed M.X "rid" (_ ++ l)) (List.map_congr_left fun j u => (e₄ j ((Finset.mem_sort _).1 u)).1.symm)
  have ev : Refine.Moulin.Shut.shutView M.X H x c.1 (row.flatMap List.ofFn) = List.ofFn th := by
    have := Fixed.inner_short hp hy
    have rl : row.length < 2 ^ 32 := by rw [hp.count, d0, taggers, if_neg (by omega)]; omega
    rw [← hth, Fixed.point_view (c := (Fixed.listing a.proc inner row).common) (row := (Fixed.listing a.proc inner row).row) (by show (unframe inner).1.length < _; omega) rl,
      Refine.Moulin.Shut.shutView, if_pos n0, er, ec]; rfl
  let A := M.greeted' a (handedIn x) rid th; let F := M.beneath b A
  have T := Moulin.took_afterAt M.X H (Refine.Moulin.ShutKey.host (M.seeds M.i) seed) x c.1
  have nm : (keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)).Named M.X := Moulin.named_first (X := M.X) (x := x) (common := c.1) ok.sound n0 _
  have ks (j) (hj : M.In j) (ne : j ≠ M.i) : (keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)).keys j = List.ofFn (F.key j) := by
    refine (congrFun (Moulin.keys_afterAt M.X n0 _ x c.1) j).trans ?_
    have := e₅ j ((home j).2 hj) ne mem fun i y => Here.pairKeyAt M.X { H with l := H.linkAt M.X x c.1 } (M.seeds M.i) i y
    refine Eq.trans (by convert congrArg (Option.getD · (H.keys j)) this; rfl) ?_
    exact key_after (H := { H with l := H.linkAt M.X x c.1 }) hG kp one ht hi hj ne tk st.party hps pr st.knows (snt j (by rw [ht]; exact mem_erase.2 ⟨ne, hj⟩))
  have kself : (keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)).keys M.i = [] := by
    have := Moulin.keys_first M.X ok.sound (st.party ▸ Moulin.mem_partiesOf.2 (.inl (tk ▸ mem))) n0 sh.attempts hx (Refine.Moulin.ShutKey.host (M.seeds M.i) seed) M.i
    rw [if_neg (st.party ▸ (Moulin.greeted_nodup ok.sound).2)] at this
    exact this.trans st.self
  have rn (j) (u : j ∈ H.l.task.partners H.l.party) : let H' := keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)
      H'.runs j = H'.runKeyAt M.X (H'.keys j) j := by
    simp only [keyAfter, Refine.Moulin.Shut.rehash, Here.afterAt, Here.tailAt, Here.landingAt, n0, if_true, Here.keyedAt]
    exact if_pos u
  have facts : let H' := keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)
      H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = 1 ∧ H'.l.attempts = 0 ∧ H'.l.sid = H.ridAt M.X x ∧
      H'.l.digest = Refine.Moulin.Shut.shutView M.X H x c.1 (row.flatMap List.ofFn) ∧ H'.handed = 0 ∧ H'.dith = 0 :=
    ⟨T.t, T.party, T.n.trans (by rw [n0]), by show (H.afterAt M.X _ x c.1).l.attempts = _; rw [T.link]; exact sh.attempts,
      by show (H.afterAt M.X _ x c.1).l.sid = _; rw [T.link]; rfl, rfl,
      T.handed.trans (by rw [n0, tk, ht, Task.receives, if_pos (show (Task.keygen M.home : MoulinMajority.Task G).slots = 0 from rfl), if_neg (by omega), eH]; rfl), (T.dith (by omega)).trans (by rw [eH]; rfl)⟩
  show M.Goes b M.Beside a _ _ _ o _
  unfold Goes
  dsimp only at facts rn ⊢
  generalize keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn) = H' at *
  obtain ⟨t', pt, n1, at', sid, dg, hd, dt⟩ := facts
  rw [tk] at t' rn; rw [st.party] at pt rn; rw [er] at sid; rw [ev] at dg
  have sub (j) (u : j ∈ a.proc.t.partners M.i) : M.In j ∧ j ≠ M.i :=
    ⟨(home j).1 (by have := Moulin.mem_partiesOf.1 (Moulin.partners_sub u); rw [new] at this; simpa using this), fun e => so.partners_nodup.2 (e ▸ u)⟩
  have rn' (j) (u : j ∈ a.proc.t.partners M.i) : H'.runs j = List.ofFn (F.runKey j rid) := by
    rw [rn j u, ks j (sub j u).1 (sub j u).2]; exact Fixed.runKey_bytes (F := F) hG (t' ▸ new) pt hi (sub j u).1 sid
  have al : Alike a.proc.t M.i ⟨M.flows b A.ring rid, 0, 0⟩ H'.own :=
    ⟨alike_flows su st.listed (by exact st.plain) (t' ▸ Fixed.alike_keys (F := F) (t' ▸ new) pt (t' ▸ fun j u => (home j).1 u) hi nm (t' ▸ rn')), hd.symm, fun c _ => by show _ = H'.dith c; rw [dt]⟩
  have eb : m.body ⟨M.flows b A.ring rid, 0, 0⟩ = m.body H'.own := by have := reads_second (i := M.i) hG so.task; rw [em] at this; exact this.1 _ _ al
  have f1 : (H'.sent' m).l.fields = [.deal false, .deal true] := by
    show (if H'.l.attempts = 0 then H'.l.task.rounds.getD H'.l.n [] else _) = _
    rw [if_pos at', t', n1, ht]; rfl
  have pk : (H'.sent' m).l.picks = [] := by simp only [Here.sent', Here.sending, Here.staged, sp]
  rw [em]
  let run : Sessions.Batch G := ⟨M.i, ⟨a.proc.t, [{}]⟩, ⟨M.flows b A.ring rid, 0, 0⟩, [(m, m.body ⟨M.flows b A.ring rid, 0, 0⟩)], some fun _ _ => p, none⟩
  let C : Held G := { A with proc.memory := { batch := some run } }
  have dp : C.proc.depth = 1 := by show a.proc.past.length + 1 = _; rw [pa]; rfl
  refine fun _ => ⟨C, ⟨by rw [dp, d0], rfl, rfl, fun u => (u d0).elim, .deal (m.body ⟨M.flows b A.ring rid, 0, 0⟩) [] [], eo, ?_⟩,
    ⟨su, ht, hi, st.live, dp.trans n1.symm, fun _ => rfl, pt, fun j h u => ?_, st.plain, kself, st.listed, st.parts, st.knows, fun _ => ⟨sid, dg, ks⟩⟩, placed_later (show H'.l.n ≠ 0 by omega)
      ⟨run, ⟨rfl, fun _ => rfl, by show _ = (⟨a.proc.t, a.proc.past ++ _⟩ : Transcript G); rw [pa]; rfl, by show H'.l.n = a.proc.past.length + 1; rw [pa]; exact n1,
        ⟨rfl, m, [], by show [(m, _)] = _; rw [eb]; rfl, rfl, rfl, rfl, by rw [sp]; exact (decide_eq_false (show ¬ H'.l.n = 22 by omega)).symm, pk, ?_⟩, al,
        by show ∀ r ∈ a.proc.past, _; rw [pa]; nofun, fun j u ne => ?_⟩, rfl, m, (PartySteps.after_nil (afterFirst a.proc.t M.i)).trans em⟩⟩
  · rw [if_pos d0]
    have lf := (linkOf_batch (f := ⟨a.proc.t, [{}], m.step, m.echo, m.lists, m.spread⟩) (by simp) M.i).1
    show Word.octets (Sealed.OnBytes.body (Sealed.OnBytes.linkOf ⟨a.proc.t, [{}], m.step, m.echo, m.lists, m.spread⟩ M.i) (m.body ⟨M.flows b A.ring rid, 0, 0⟩) _ 0) = _
    have en (f) : (H'.sent' m).entryAt M.X (m.body H'.own) (.deal f) =
        ((MoulinMajority.Field.deal f).targets a.proc.t M.i).flatMap fun j => MoulinMajority.pack (dealForm a.proc.t f) ((m.body H'.own).deal f j) := by rw [← t', ← pt]; rfl
    have r1 : a.proc.t.rounds.getD 1 [] = [.deal false, .deal true] := by rw [ht]; rfl
    rw [eb, Here.messageAt, f1, show (H'.sent' m).l.task = a.proc.t from t', show (H'.sent' m).l.party = M.i from pt, Sealed.OnBytes.body, lf, linkOf_task, linkOf_party]
    congr 1
    simp only [List.length_singleton, r1]
    by_cases dl : M.i ∈ a.proc.t.dealers <;> simp [Field.senders, dl, en, Here.tagsAt]
  · have e : M.ringAfter a (handedIn x) j = some h := u
    simp only [ringAfter] at e
    split at e
    swap; · rw [rg] at e; cases e
    next mt =>
    rw [listing_key ht] at e
    have z (nc : j ∉ G.corrupt) : M.W.sealed a.about.1 j (a.sent j) = (a.sent j, 0) := if_neg nc
    refine ⟨fun _ nc => ?_, fun nc => ?_, ?_⟩
    · have : h.from M.i j = a.sent j := by rw [z nc] at e; cases e; unfold Handle.from; split <;> rfl
      rw [this, lookup_once one ((if_neg nc).mp (snt j mt).2)]; rfl
    · rw [z nc] at e; cases e; split <;> rfl
    · have : h.bare.1 = ⟨(M.cx a.about.1).drop 2, 0, M.home, M.home⟩ := by cases e; rw [pr, ht]; split <;> rfl
      rw [this, show b.tops.lookup _ = _ from st.knows]; rfl
  · refine ⟨fun j u => ?_, fun g u tg => ?_, fun g u tg => ?_, fun g u tg => ?_⟩
    · rw [show (H'.sent' m).echo = ∅ from ec'] at u; simp at u
    all_goals
      rw [f1] at u
      simp only [List.mem_cons, List.not_mem_nil, or_false] at u
      rcases u with rfl | rfl <;> cases tg
  · have hj := (home j).1 u
    have mj : j ∈ (partyList H'.l.task).erase H'.l.party := by
      rw [pt, t']; exact (List.mem_erase_of_ne ne).2 (Moulin.mem_partiesOf.2 (.inl u))
    have nw : H'.l.task.receivers = ∅ := t' ▸ new
    show (M.flows b A.ring rid j).1 .online = (H'.own.streams j).1 .online ∧ (M.flows b A.ring rid j).2 .online = (H'.own.streams j).2 .online
    rw [flows_eq su st.listed (by exact st.plain)]
    refine ⟨funext fun n => ?_, funext fun n => ?_⟩
    · rw [(nm j mj .online n).1]
      simp only [update_self, Here.arcAt, if_true, pt, part_plain nw, ks j hj ne, sid]
      exact made_pad hG hi hj _ n
    · rw [(nm j mj .online n).2]
      simp only [update_self, Here.arcAt, if_true, pt, part_plain nw, ks j hj ne, sid]
      exact made_pad hG hj hi _ n
end Machine
end Refine.MoulinSealedBound.ChosenMoves
