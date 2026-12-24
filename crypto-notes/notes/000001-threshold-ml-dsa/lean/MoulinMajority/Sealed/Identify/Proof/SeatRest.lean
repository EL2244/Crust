import MoulinMajority.Sealed.Identify.Proof.SeatKeep
import MoulinMajority.Proof.Correct.Nonce
import MoulinMajority.Proof.Packed.FindClean
/-! # The phases of one batch -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open MoulinMajority.Packed (heardOf)
variable {e : Seat G} {L : Split.Trace G}
open MoulinMajority.Packed in
theorem lock_any (hG : G.Ok) (hb : t.Batch) (hj : j ∈ t.signers) {l : List (Broadcast G)} {s k} (u : (t.plan.party t j).after (heardOf l) = .send s k)
    (len : l.length = lock t) : ∃ κ, ∀ r, k r r.list = .done κ := by
  by_cases hk : t.slots = 0
  · have c := (shape hb (signers_sub hj) u).2.2.2.2.1.2 (by rw [length_heard, len])
    obtain ⟨σ, hσ, rfl⟩ := (member_fly hk).1 ⟨k, u⟩
    cases σ with
    | lock echo κ => exact ⟨κ, fun r => member_lock hk hσ u r _⟩
    | _ => cases c
  · exact ⟨_, Call.lock_done stages ⟨hG, hb.1, hk⟩ u (by rw [len, lock, if_neg hk]) hj⟩
/-- The reply to round 3. -/
def third (t : Task G) (h : Record G) : Broadcast G :=
  { h.log.rounds[2]?.elim ({} : Broadcast G) (·.2.broadcast) with word := h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word) }
theorem tied_near (hG : G.Ok) (hb : t.Batch) {i} (hi : i ∈ t.signers) {κ} (tied : Tied w t h e c m z) (done : (t.plan.party t i).after h.log.gots = .done κ)
    (len : h.log.rounds.length = lock t + 1) (hj : j ∈ t.signers \ G.corrupt) :
    ∃ a, proc z j (c j) = some a ∧ Near t j h.rid h.salt (third t h) (own w t h e j) κ a := by
  have big := lock_le t
  obtain ⟨-, a, pa, wa⟩ := tied.procs j (by rw [len, taggers_late le_rfl]; exact hj)
  obtain ⟨b, s, k, mb, -, tb, ob, sb, wb, y', ey, lb⟩ := wa.batch
  obtain ⟨l, y, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left fun u => by simp [u] at len
  have ll : l.length = lock t := by simpa [el] using len
  have head := tied.head
  obtain _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, l⟩⟩⟩ := l <;> simp only [List.length_cons, List.length_nil] at ll <;> try omega
  rw [el] at head; cases head
  have past : h.past.tail = (l.map (·.2.broadcast)).reverse ++ [y₂.2.broadcast, y₁.2.broadcast] := by simp [Record.past, el]
  have drop : h.log.gots.dropLast = heardOf (((fun _ => {}, {}) :: y₁ :: y₂ :: l).map (·.2.broadcast)) := by rw [gots_heard, el, List.map_append]; simp only [heardOf, List.map_append, List.map_singleton, List.dropLast_concat]
  have gots : b.transcript.gots = h.log.gots.dropLast := by rw [drop, tb, past]; simp [Transcript.gots, heardOf]
  rw [gots_heard, el, List.map_append, List.map_singleton] at done
  have hs := (mem_sdiff.1 hj).1
  obtain ⟨E, k', ej, -, -, dj⟩ := lock_step hG hb (by simpa using ll) hi done (signers_sub hs)
  obtain ⟨κ', any⟩ := lock_any hG hb hs ej (by simpa using ll)
  cases (any _).symm.trans (dj hs)
  rw [drop, ej] at sb
  cases sb
  refine ⟨a, pa, wa.task, wa.rid, by rw [wa.past, past]; simp, ?_, b, mb, by rw [tb], by rw [tb, past]; simp; omega, ?_, ob, .inl ⟨wa.phases 0, fun k₁ hk => ?_⟩⟩
  · rw [wa.past, past, List.getLastD_eq_getLast?, List.getLast?_append]
    exact (tied.formed 1 y₁ le_rfl (by simp [el])).2.2.2.2.1 (by simp [el])
  · have rp (k) (hk : k < 7) : b.transcript.reply (k + 1) = h.log.rounds[k]?.elim {} (·.2.broadcast) := by
      have e : b.transcript.past.reverse = ((fun _ => {}, {}) :: y₁ :: y₂ :: l).map (·.2.broadcast) := by rw [tb, past]; simp
      rw [Transcript.reply, e, el, Nat.add_sub_cancel, List.getElem?_append_left (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_map]
      cases ((fun _ => {}, {}) :: y₁ :: y₂ :: l)[k]? <;> rfl
    rw [pinned, Identify.wordOf, third, rp 2 (by omega), show b.transcript.task = t by rw [tb]]
    split_ifs
    · rw [rp 3 (by omega)]; cases h.log.rounds[3]? <;> rfl
    · rw [rp 6 (by omega)]; cases h.log.rounds[6]? <;> rfl
  · cases wb.symm.trans hk
    exact ⟨_, _, lb, rfl, by rw [gots, drop]; exact ej, any⟩
open MoulinMajority.Packed in
/-- The shares that the coordinator hands out in round 6 lie on a polynomial through the value that it read. -/
theorem handed_true (hG : G.Ok) (hb : t.Batch) (hk : t.slots ≠ 0) (tied : Tied w t h e c m z) (long : 7 ≤ h.log.rounds.length) {τ k} (hτ : τ < t.attempts) (lt : k < 2816) (told) :
    let n := polysPerUnit t
    shownBy t told (fun j => (own w t h e j).received true j) τ k = h.log.read t 6 (h.log.rounds[5]?.elim (fun _ => {}) (·.1)) (n * (11 * τ + k / 256) + k % 256 % n) (k % 256 / n) := by
  intro n
  have ok : Ok t := ⟨hG, hb.1, hk⟩
  have hS := sizes G _ ok
  obtain ⟨y, hy⟩ : ∃ y, h.log.rounds[5]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have sl : k % 256 / n < t.slots := (Redraw.cx_parts hS k).1
  have top := (Correct.nx_given hS {} hτ lt).2.2
  have pl : place t true 11 = place t true 6 + t.slots * polysPerVector t := by simp [place, gives, sum_range_succ]
  set g := t.slots * (n * (11 * τ + k / 256) + k % 256 % n) + k % 256 / n with hg
  have gl : g < gives t true (5 + 1) := by rw [pl] at top; simp only [gives]; simp; omega
  have rd : RoundLog.read t { rounds := h.log.rounds.take 5 } = h.log.read t := by
    funext a b j s; simp only [RoundLog.read, List.getElem?_take_of_lt (show 1 < 5 by omega), List.getElem?_take_of_lt (show 2 < 5 by omega)]
  let v := h.log.read t 6 y.1 (g / t.slots) (g % t.slots)
  have each (j) : (own w t h e j).received true j (place t true 6 + g) = ((givenAt t true 1 (fun _ => v) g (G.point j)).1, 0) := by
    rw [show (own w t h e j).received true j (place t true 6 + g) = _ from
      Find.fold_at hk (fun y : (Party G → Message G) × View G => (y.2.priv j).received) true j gl _ (a := y) (by rw [List.getElem?_dropLast, if_pos (by omega), hy]),
      (tied.formed 5 y (by omega) hy).2.2.1 j, if_neg hk, List.length_take_of_le (by omega)]
    simp only [RoundLog.gives, rd, if_true, v]; rfl
  have ok' := hb.1.after hG
  have sub := coreOf_subset t.signers t.f
  have card : #(coreOf t.signers t.f) = t.f + 1 := coreOf_card (by have := honest_more hG ok'; rwa [Task.after_old, Task.after_f] at this)
  have thr := through_deg (x := G.point) (s := coreOf t.signers t.f) ((old_injOn hG hb.1).mono fun j hj => signers_sub (mem_sdiff.1 (sub hj)).1) (fun a _ => (point_le hG a).2)
    card.ge (givenAt_deg ok true (fun _ => v) g) 0
  have at0 : givenAt t true 1 (fun _ => v) g 0 = (v, 0) := givenAt_slot hG ok true (n := 1) (by omega) _ g (s := 0) one_pos
  rw [shownBy, if_neg hk, total_eq, hy, Option.elim_some, show h.log.read t 6 y.1 (n * (11 * τ + k / 256) + k % 256 % n) (k % 256 / n) = v by
    simp only [v, hg, Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt sl, Nat.mul_add_mod, Nat.mod_eq_of_lt sl, add_zero]]
  have := congrArg Prod.fst (thr.trans at0)
  simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul] at this ⊢
  exact (sum_congr rfl fun j _ => by rw [each j]; rfl).trans this
open MoulinMajority.Packed in
theorem part_true (hG : G.Ok) (hb : t.Batch) {i} (hi : i ∈ t.signers) {κ} (tied : Tied w t h e c m z) (done : (t.plan.party t i).after h.log.gots = .done κ)
    (len : h.log.rounds.length = lock t + 1) (u : Rounds t) (τ) (live : κ.revealed τ ≠ none) :
    publicNonce t h.log κ.revealed τ = partAt t (third t h) (own w t h e) κ.revealed τ := by
  have big := lock_le t
  obtain ⟨y, hy⟩ : ∃ y, h.log.rounds[2]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have one (i) (hi : i ∈ t.rounders) : (y.1 i).toCoordinator = t.plan.roundingMessage t i (own w t h e i) := by
    have mi : i ∈ t.parties := by simpa using List.mem_of_mem_take (List.mem_toFinset.1 hi)
    obtain ⟨r₁, r₂, e2⟩ : ∃ r₁ r₂, h.log.gots.take 2 = [r₁, r₂] := List.length_eq_two.1 (by rw [List.length_take, length_gots]; omega)
    by_cases hk : t.slots = 0
    · obtain ⟨s, k, v, -⟩ := member_short (P := t.plan) (t := t) (i := i) (γ := h.log.gots.take 2) (by rw [e2]; simp)
      rw [tied.sent i (mem_sdiff.2 ⟨mi, disjoint_left.1 u hi⟩) 2 y s k (by omega) hy v]
      obtain ⟨σ, hσ, rfl⟩ := (member_fly hk).1 ⟨k, v⟩
      rw [e2] at hσ ⊢
      simp only [Plan.stage, if_pos hb.new, Plan.engineStage, Option.some.injEq, Sum.inl.injEq] at hσ
      subst hσ
      rfl
    · have two : h.log.gots.take 2 = heardOf ((h.log.rounds.take 2).map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf, List.map_take]; rfl
      have l2 : ((h.log.rounds.take 2).map (·.2.broadcast)).length = 2 := by rw [List.length_map, List.length_take]; omega
      rcases Call.stage_cases stages ⟨hG, hb.1, hk⟩ t.plan i ((h.log.rounds.take 2).map (·.2.broadcast)) with ⟨-, -, k, v⟩ | ⟨b, -⟩ | ⟨b, -⟩
      · rw [tied.sent i (mem_sdiff.2 ⟨mi, disjoint_left.1 u hi⟩) 2 y _ k (by omega) hy (two ▸ v), l2]; rfl
      · omega
      · exact (b fun e he => test_other (by rw [l2] at he; omega)).elim
  have shown : rounded t ((κ.revealed τ).getD 0) 0 + (if t.slots = 0 then 0 else rounded t (fun g => h.log.read t 6 (h.log.rounds[5]?.elim (fun _ => {}) (·.1))
      (polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t)) 0) =
      rounded t (shownBy t κ.revealed (fun j => (own w t h e j).received true j) τ) 0 := by
    split_ifs with hk
    · rw [add_zero]; exact congrArg (rounded t · 0) (funext fun k => by rw [shownBy, if_pos hk])
    rw [gots_heard] at done
    obtain rfl : κ = ended t (Call.replyOf (h.log.rounds.map (·.2.broadcast))) := by
      rcases Call.stage_cases stages ⟨hG, hb.1, hk⟩ t.plan i (h.log.rounds.map (·.2.broadcast)) with ⟨-, -, k, v⟩ | ⟨-, -, v⟩ | ⟨-, v⟩
      · cases done.symm.trans v
      · rw [if_pos hi] at v; exact PartySteps.done.inj (done.symm.trans v)
      · cases done.symm.trans v
    have lt : τ < t.attempts := by_contra fun n => live (by simp [ended, outs, Packed.coinOf, n])
    have z : (ended t (Call.replyOf (h.log.rounds.map (·.2.broadcast)))).revealed τ = some 0 := by
      simp only [ended, outs] at live ⊢
      cases c : Packed.coinOf t (Call.replyOf (h.log.rounds.map (·.2.broadcast))) τ with
      | none => rw [c] at live; exact (live rfl).elim
      | some _ => rfl
    have zero : rounded t 0 0 = 0 := Prod.ext (funext fun _ => by simp [rounded, residue, both]) (funext fun _ => by simp [rounded, residue, both])
    rw [z, Option.getD_some, zero, zero_add, rounded, rounded]
    exact congrArg (fun x => 0 + residue t.row x 0) (Prod.ext (funext fun k => (handed_true hG hb hk tied (by omega) lt (by have := k.2; omega) _).symm)
      (funext fun k => (handed_true hG hb hk tied (by omega) lt (by have := k.2; omega) _).symm))
  simp only [publicNonce, partAt, third, shown, RoundLog.roundingSum, hy, Option.elim_some]
  exact congrArg (both · + _) (funext fun k => sum_congr rfl fun i hi => by rw [one i hi]; rfl)
variable {o : Party G → OutputShares} {rid v : Dig} {pool : ReadyBatch}
/-- After a phase with no finding, each honest signer is ready. -/
theorem late_firm {i n q x due} {p : PostCommit G β} (first : ∃ s k, p.run (ora w) = .send s k) (bz : Base w z) (cz : Unended z) (door : Door w t o rid c (some n) true h v pool q x m z) :
    Gives w.o (lateKept (D := D) dec t i c (some n) p h x true due) m z fun y _ z' => ∀ b, y.1 = .inr b →
      ∀ j ∈ t.signers \ G.corrupt, ∃ a, proc z' j (c j) = some a ∧ Firm h.th a := by
  induction p with
  | done b => obtain ⟨_, _, e⟩ := first; cases e
  | fail => obtain ⟨_, _, e⟩ := first; cases e
  | ask y k ih =>
    rw [lateKept]
    refine Gives.bind (Gives.oracles (eval_answered (ora w) y).1 ?_)
    rw [(eval_answered (ora w) y).2]
    exact ih _ first
  | send s k => ?_
  rw [kept_send]
  refine Gives.bind ((door_give bz door).both calm_steady cz fun y m₁ z₁ c₁ ⟨_, _, u⟩ => Gives.bind ?_)
  have hear : Gives w.o (hearing (D := D) dec t c (some n) h y) m₁ z₁ fun r m' z' => m' = m₁ ∧ z' = z₁ ∧ ∀ f, r = .inr f → ∀ j ∈ t.signers, y j ≠ .nothing := by
    unfold hearing
    rw [if_neg nofun]
    refine Gives.pure ⟨rfl, rfl, ?_⟩
    split_ifs with ne
    exacts [nofun, fun _ _ j hj => (sorted_none ne hj).1]
  refine hear.mono fun r m₂ z₂ ⟨e₁, e₂, ne⟩ => ?_
  rw [e₁, e₂]
  rcases r with r | r
  · exact Gives.pure nofun
  have now : ∀ j ∈ t.signers \ G.corrupt, ∃ a, proc z₁ j (c j) = some a ∧ Firm h.th a := fun j hj => by
    obtain ⟨-, a, ha, u⟩ := u j hj
    obtain ⟨b, ⟨live, -, -, th, -, ⟨y', hy⟩, load, -⟩, res⟩ : Idle t o rid h.th pool j a := by
      rcases u with u | u | u
      exacts [absurd u.1 (ne _ rfl j (mem_sdiff.1 hj).1), u.2, u.1]
    refine ⟨a, ha, live, th, by rw [hy]; rfl, b, load, Option.not_isSome_iff_eq_none.1 fun wt => ?_⟩
    rw [c₁ j _ a ha b load wt] at res; cases res
  exact (show Gives w.o _ m₁ z₁ fun _ _ _ => True from Wp.trivial).both (Steady.all fun _ _ => firm_steady) now fun _ _ _ u _ _ _ => u
/-- The entry is a phase of the batch t on the processes c, with attempts from the pool p. -/
def Mine (t : Task G) (c : Party G → ℕ) (p : ReadyBatch) : Outcome G → Prop
  | .load .. => True
  | .phase t' c' _ _ ts _ _ => t' = t ∧ c' = c ∧ ∀ τ ∈ ts, p.image τ ≠ none
def Held' (t : Task G) (c : Party G → ℕ) (rid salt : Dig) (r : Broadcast G) (u : Party G → PartyState G) (κ : PrepResult G) (z : St D) : Prop :=
  ∀ j ∈ t.signers \ G.corrupt, Born j (c j) z ∧ ∃ a, proc z j (c j) = some a ∧ Near t j rid salt r (u j) κ a
theorem held_steady {g : Table G} {salt r u κ} : Steady g (Held' (D := D) t c rid salt r u κ) := Steady.all fun _ _ => born_steady.and near_steady
theorem all_steady (l : List (Label G)) : Steady w.o fun z : St D => ∀ x ∈ l, Placed w z L x := Steady.all fun x _ => placed_steady x
theorem phases_placed (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) {i} (hi : i ∈ t.signers) {pub part no salt r u κ}
    (shot : ∃ x ∈ L, x.1.h.no = no ∧ x.1.h.rid = rid ∧ x.2 = salt) (true' : Rounds t → ∀ τ, κ.revealed τ ≠ none → part τ = partAt t r u κ.revealed τ) (n : ℕ) :
    ∀ {p signed m} {z : St D}, Base w z → Unended z → Held' t c rid salt r u κ z → Rests t o rid c h.th p m z → p.key = key →
      ((∀ τ, p.image τ ≠ none → κ.revealed τ ≠ none) ∧ ∀ τ, ∀ y ∈ p.image τ, y = imageBy t r.word κ.revealed τ (ora w (.a p.key.rho))) →
    Gives w.o (phasesKept (D := D) dec t pub i c h part n p signed) m z fun y m' z' => Clashed w m' ∨
      (∀ x ∈ y.2, Placed w z' L (x, no, rid, salt) ∧ Mine t c p x) ∧ y.2.Pairwise fun x x' => Parted (x, no, rid, salt) (x', no, rid, salt) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ => Gives.pure (.inr ⟨nofun, .nil⟩)
  | succ n ih =>
    intro p signed m z bz cz hz rests pk im
    rw [phasesKept]
    have st := (base_steady (w := w)).and ((calm_steady (o := w.o)).and (held_steady (t := t) (c := c) (rid := rid) (salt := salt) (r := r) (u := u) (κ := κ)))
    refine Gives.bind (Gives.hear fun a z₁ f => ?_)
    have b₁ := st.2 (m, {}) _ (st.free f ⟨bz, cz, hz⟩)
    split
    swap
    · exact Gives.pure (.inr ⟨nofun, .nil⟩)
    rename_i ts msg req
    have test : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none := of_decide_eq_true (Option.filter_eq_some_iff.1 req).2
    have hi' : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
    obtain ⟨v', door⟩ := door_sign (w := w) ⟨ok, S, key, K, ht⟩ (rests.free bz f (m, {})) n ts msg (holding G V D.level pub p.key)
    have akin := akin_sign (g := ora w) (o := o) hG (ok.after hG) hi' p ts msg
    refine Gives.bind (((Gives.unmap (late_eq _ _ _ _ _) (late_rule hG ht ok kept hi _ _ b₁.1 door nofun akin (.inr ⟨_, _, rfl⟩))).and
      (late_firm ⟨_, _, rfl⟩ b₁.1 b₁.2.1 door)).both st b₁ fun ⟨y, got⟩ m₂ z₂ b₂ ⟨out, firm⟩ => ?_)
    rcases y with y | y
    · exact Gives.pure (.inr ⟨nofun, .nil⟩)
    refine Gives.bind (Gives.hear fun a z₃ f' => Gives.bind ?_)
    have b₃ := st.2 (m₂, {}) _ (st.free f' b₂)
    rcases out with cl | out
    · exact ((clashed_kept (Q := fun _ _ _ => False) (phases_eq _ _ _) spares_phases b₃.1 cl).mono fun _ _ _ a => a.resolve_right id).mono fun _ _ _ a => Gives.pure (.inl a)
    have now : Placed w z₂ L (.phase t c p part ts msg got, no, rid, salt) := ⟨⟨S, K, pk ▸ ht⟩, ok, pk ▸ kept, shot, test.2.2, κ, h.th, r, u, im, true', fun j hj => by
      obtain ⟨born, a, ha, near⟩ := b₂.2.2 j hj
      obtain ⟨a', ha', fm⟩ := firm y rfl j hj
      cases ha.symm.trans ha'
      exact ⟨born, a, ha, near, fm⟩⟩
    refine (ih b₃.1 b₃.2.1 b₃.2.2 (out.2.free b₂.1 f' _) pk ⟨fun τ hτ => im.1 τ fun z => hτ (by simp [z]), fun τ y hy => im.2 τ y (by
      dsimp only at hy; split_ifs at hy; exacts [(nomatch hy), hy])⟩).both (placed_steady _)
      ((placed_steady _).2 _ _ ((placed_steady _).free f' now)) fun _ _ _ pl res => Gives.pure (res.imp_right fun ⟨all, pair⟩ => ⟨fun x hx => ?_, .cons (fun x hx => ?_) pair⟩)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨pl, rfl, rfl, test.2.2⟩
      refine ⟨(all x hx).1, ?_⟩
      have := (all x hx).2
      cases x with
      | load => trivial
      | phase => exact ⟨this.1, this.2.1, fun τ hτ z => this.2.2 τ hτ (by simp [z])⟩
    · have := (all x hx).2
      cases x with
      | load => trivial
      | phase => exact .inl ⟨this.1.symm, this.2.1.symm, fun τ a b => this.2.2 τ b (if_pos a)⟩
/-- The entry is a phase of the batch t on the processes c. -/
def Of (t : Task G) (c : Party G → ℕ) : Outcome G → Prop | .load .. => True | .phase t' c' .. => t' = t ∧ c' = c
theorem rest_placed (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) (reads : Reads D dec) {i} (hi : i ∈ t.signers) {n κ x no}
    (b : Base w z) (cz : Unended z) (born : ∀ j ∈ t.signers \ G.corrupt, Born j (c j) z) (tied : Tied w t h e c m z) (valid : ∀ j ∈ t.signers \ G.corrupt, Valid w t h e j (x j))
    (done : (t.plan.party t i).after h.log.gots = .done κ) (len : h.log.rounds.length = lock t + 1) (shot : ∃ x ∈ L, x.1.h.no = no ∧ x.1.h.rid = h.rid ∧ x.2 = h.salt) :
    Gives w.o (restKept (D := D) t h dec w.pub.1 i key c n κ x) m z fun y m' z' => Clashed w m' ∨
      (∀ x ∈ y.2, Placed w z' L (x, no, h.rid, h.salt) ∧ Of t c x) ∧ y.2.Pairwise fun x x' => Parted (x, no, h.rid, h.salt) (x', no, h.rid, h.salt) := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  obtain ⟨o, share, door⟩ := door_keyed (w := w) hG ht ok hi ⟨key, 0, 0, fun _ => none⟩ tied valid done len
  have hi' : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
  have load := fun (_ : (none : Option ℕ) = none) => (⟨rfl, fun e => by simp [e] at len, fun j hj => legible_load hG ht ok reads hi tied done len
    (h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) j (mem_sdiff.1 hj).1⟩ : h.th = h.th ∧ h.log.rounds ≠ [] ∧ ∀ j ∈ t.signers \ G.corrupt, _)
  have akin := akin_load (g := ora w) (o := o) hG (ok.after hG) hi' key (h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed
  have st := (base_steady (w := w)).and ((calm_steady (o := w.o)).and
    (held_steady (t := t) (c := c) (rid := h.rid) (salt := h.salt) (r := third t h) (u := own w t h e) (κ := κ)))
  refine Gives.bind (((late_rule hG ht ok kept hi some _ b door load akin (.inl rfl)).and (late_eq (D := D) _ _ _ _ _ ▸ Gives.map (f := Prod.fst)
    (Q := fun (y : Finding G ⊕ Option ReadyBatch × Record G) m' z' => Clashed w m' ∨ ∀ (b : Option ReadyBatch) h', y = Sum.inr (b, h') → b = some (⟨key, ora w (.a key.rho), masked (secretOf t.afterCommit.parties t.afterCommit.f o),
      fun τ => (κ.revealed τ).map fun x => fun k => ((h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word) : Vals) (1536 * τ + k)).2 +
        Common.image (ora w (.a key.rho)) (rounded t.afterCommit x 0) k⟩ : ReadyBatch) ∧ Owns t c o z')
    (late_true ht ok some _ b door load akin (leads_load hG (ok.after hG) hi' key _ _) (.inr ⟨_, _, rfl⟩)))).both st
      ⟨b, cz, fun j hj => ⟨born j hj, tied_near hG hb hi tied done len hj⟩⟩ fun y m₁ z₁ b₁ ⟨out, tru⟩ => ?_)
  rcases y with y | ⟨_ | p, h'⟩
  · exact Gives.pure (.inr ⟨nofun, .nil⟩)
  · exact Gives.pure (.inr ⟨fun x hx => by cases List.mem_singleton.1 hx; exact ⟨nofun, trivial⟩, List.pairwise_singleton ..⟩)
  refine Gives.bind ?_
  have clash (cl : Clashed w m₁) : Gives w.o (phasesKept (D := D) dec t w.pub.1 i c h' (publicNonce t h.log κ.revealed) n p false) m₁ z₁ fun _ m' _ => Clashed w m' :=
    (clashed_kept (Q := fun _ _ _ => False) (phases_eq _ _ _) spares_phases b₁.1 cl).mono fun _ _ _ a => a.resolve_right id
  rcases out with cl | out
  · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
  rcases tru with cl | tru
  · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
  have ep := Option.some.inj (tru _ _ rfl).1
  have now : Placed w z₁ L (.load t c key (some p), no, h.rid, h.salt) := fun _ hp => by
    cases hp
    exact ⟨ok, κ, _, _, fun τ => by rw [ep]; simp only [ne_eq, Option.map_eq_none_iff], fun j hj => (b₁.2.2 j hj).2⟩
  refine (phases_placed hG ht ok kept hi shot (fun u τ => part_true hG hb hi tied done len u τ) n b₁.1 b₁.2.1 b₁.2.2 (out p rfl p rfl) (by rw [ep])
    ⟨fun τ hτ z => hτ (by rw [ep]; simp only [z, Option.map_none]), fun τ y hy => by
      rw [ep] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
      funext k
      simp only [imageBy, third, hx, Option.getD_some]
      rw [show rounded t.afterCommit x 0 = rounded t x 0 by rw [ht]; rcases K with ⟨_, _ | _, _⟩ <;> rfl]⟩).both (placed_steady _) now fun _ _ _ pl res => Gives.pure (res.imp_right fun ⟨all, pair⟩ =>
      ⟨fun x hx => ?_, .cons (fun _ _ => trivial) pair⟩)
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨pl, trivial⟩
  refine ⟨(all x hx).1, ?_⟩
  have := (all x hx).2
  cases x with
  | load => trivial
  | phase => exact ⟨this.1, this.2.1⟩
end MoulinMajority.Sealed.Identify.Sure
