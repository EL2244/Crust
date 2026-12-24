import MoulinHelped.Sealed.Witness.Eval
import MoulinHelped.Witness.Runs.WaveLock
/-! # The steps of a process at a fixed table -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out In Batch Phase Coins hear send asked answered proceed)
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V} (o : Tables G) (K : Party G × Party G → Dig)

def markAt (l : Label) (a b : Party G) (v : Dig) : Mark := o (.inr (.keyed (K (pairOf a b)) (.mark l a b v)))
def echoAt (a b : Party G) (v : Dig) (e : Vals) : Mac := o (.inr (.keyed (K (pairOf a b)) (.echo a b v e)))
def dueAt (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) : Mark := total ((others s i).map fun j => markAt o K l j i v)
def Keyed (st : Party G → Store G) : Prop := ∀ i j, (st i).2.1 j = K (pairOf i j)
theorem swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
variable {o K} {st : Party G → Store G} {i : Party G}
theorem wants_hash (s x) : wants o i s (.hash x) = o (.inr (.hash x)) := rfl
theorem wants_pub (s x) : wants o i s (.pub x) = o (.inr x) := rfl
theorem eval_want (g : (x : Want G) → x.Ans) (x : Want G) : eval g (want x) = g x := rfl
section
variable (g : (x : Want G) → x.Ans)
theorem ev_hash (x) : eval (α := Dig) g (want (.hash x)) = g (.hash x) := rfl
theorem ev_nonce (x) : eval (α := Dig) g (want (.nonce x)) = g (.nonce x) := rfl
theorem ev_due (v s y) : eval (α := Bool) g (want (.due v s y)) = g (.due v s y) := rfl
theorem ev_seeds (s v) : eval (α := Fin 64 → Dig) g (want (.seeds s v)) = g (.seeds s v) := rfl
theorem ev_deposit (r v s) : eval (α := Vals) g (want (.deposit r v s)) = g (.deposit r v s) := rfl
theorem ev_padded (v s n w m) : eval (α := Vals) g (want (.padded v s n w m)) = g (.padded v s n w m) := rfl
theorem ev_verdict (v s n m y) : eval (α := Bool) g (want (.verdict v s n m y)) = g (.verdict v s n m y) := rfl
theorem ev_close (l v s last m) : eval (α := Closed) g (want (.close l v s last m)) = g (.close l v s last m) := rfl
end
theorem wants_tag (h : Keyed K st) (j v e) : wants o i (st i) (.tag j v e) = echoAt o K i j v e := by
  show o (.inr (.keyed ((st i).2.1 j) (.echo i j v e))) = _; rw [h]; rfl
theorem wants_check (h : Keyed K st) (j v e y) : wants o i (st i) (.check j v e y) = decide (y = echoAt o K j i v e) := by
  show decide (y = (o (.inr (.keyed ((st i).2.1 j) (.echo j i v e))) : Mac)) = _; rw [h, swap]; rfl
theorem marks_in (h : Keyed K st) (l v) (s : List (Party G)) :
    eval o (s.mapM fun j => at' (.keyed ((st i).2.1 j) (.mark l j i v))) = s.map fun j => markAt o K l j i v := by
  rw [eval_mapM]; refine List.map_congr_left fun j _ => ?_
  show o (.inr (.keyed ((st i).2.1 j) (.mark l j i v))) = _; rw [h, swap]; rfl
theorem wants_due (h : Keyed K st) (v s y) : wants o i (st i) (.due v s y) = decide (y = dueAt o K .view v s i) := by
  unfold wants Want.real; rw [eval_map, marks_in h]; rfl
theorem wants_close (h : Keyed K st) (l v s last m) : ∃ hs, wants o i (st i) (.close l v s last m) =
    ((others s i).map fun j => markAt o K l i j v, hs, under (o (.inr (.cover l (dueAt o K l v s i) v i))) (List.replicate 48 0 ++ m)) := by
  have a : eval o ((others s i).mapM fun j => at' (.keyed ((st i).2.1 j) (.mark l i j v))) = (others s i).map fun j => markAt o K l i j v := by
    rw [eval_mapM]; refine List.map_congr_left fun j _ => ?_
    show o (.inr (.keyed ((st i).2.1 j) (.mark l i j v))) = _; rw [h]; rfl
  unfold wants Want.real
  simp only [eval_bind, a, marks_in h]
  split_ifs <;> simp only [eval_bind, eval_pure] <;>
    exact ⟨_, Prod.ext rfl (Prod.ext rfl (congrArg (fun s => under (o (.inr (.cover l (total s) v i))) _) (marks_in h l v _)))⟩
variable (o K) in
/-- The pad of party i over s on the context v. -/
def padAt (v : Dig) (s : Finset (Party G)) (i : Party G) : Vals :=
  ((others s i).map fun j => let y : Lane := o (.inr (.keyed (K (pairOf i j)) (.pad v (pairOf i j)))); if i < j then nth y else -nth y).sum
theorem pad_eq (h : Keyed K st) (v s) : eval o (padOf i s fun j => at' (.keyed ((st i).2.1 j) (.pad v (pairOf i j)))) = padAt o K v s i := by
  unfold padOf padAt; rw [eval_map, eval_mapM]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rw [eval_map]; dsimp only; rw [h]; rfl
theorem pads_cancel (v) (s : Finset (Party G)) : ∑ i ∈ s, padAt o K v s i = 0 := by
  let f (i j : Party G) : Vals := if i < j then nth (o (.inr (.keyed (K (pairOf i j)) (.pad v (pairOf i j)))) : Lane) else 0
  have e (i) : padAt o K v s i = ∑ j ∈ s, (f i j - f j i) := by
    rw [padAt, others, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset, ← sum_erase s (a := i) (sub_self _)]
    refine sum_congr rfl fun j m => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase m) with u | u
    · simp only [f, if_pos u, if_neg u.not_gt, zero_sub]; rw [swap j i]
    · simp only [f, if_pos u, if_neg u.not_gt, sub_zero]
  simp only [e, sum_sub_distrib]
  exact sub_eq_zero.2 sum_comm
theorem wants_deposit (h : Keyed K st) (r v S) : wants o i (st i) (.deposit r v S) = padAt o K v S i := pad_eq h ..
theorem wants_padded (h : Keyed K st) (v S n w m) : wants o i (st i) (.padded v S n w m) = leaves S n w i (m + padAt o K v S i) := by
  unfold wants Want.real; rw [eval_map, pad_eq h]
theorem wants_verdict (h : Keyed K st) (v S n m y) :
    wants o i (st i) (.verdict v S n m y) = decide (∀ k, Owns S n i k → (y k).2 + ((m + padAt o K v S i) k).2 = 0) := by
  unfold wants Want.real; rw [eval_map, pad_eq h]
theorem under_under (s : Stream) (m : Bytes) : under s (under s m) = m := by
  refine List.ext_getElem (by simp [under]) fun k _ _ => Fin.ext ?_
  simp only [under, List.getElem_mapIdx, Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ## Inner steps -/
section
variable {O Q : Type} {R : Q → Type} (n : (x : Need G) → x.Ans) (t : Task G) (late : Bool) (a : Run G O O Q R β)
theorem eval_send (s k) : eval n (send t late a (.send s k)) = ((.sent (s.body a.own), if a.party ∈ s.echo then
    fun j => n (.tag t j late a.transcript.past ((s.body a.own).entry j)) else 0), { a with wait := some k, log := (s, s.body a.own) :: a.log }) := by
  unfold send; dsimp only; split_ifs
  · rw [eval_bind, eval_each]; rfl
  · rfl
theorem eval_hear {r handed tags k s b} (hw : a.wait = some k) (hl : a.log.head? = some (s, b)) (l) (e : l = if s.spread then handed false else r.list)
    (own : l a.party = b.entry a.party) (ok : ∀ j ∈ s.echo.erase a.party, n (.check t j late a.transcript.past (l j) (tags j)) = true) :
    eval n (hear t late a r handed tags) = some (.inr (k r l)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← e, if_neg (fun u => u.2 own), filter_eq_empty_iff.2 fun j m u => by
    have := ok j m; simp only [eval_call] at u; rw [this] at u; cases u]
  rfl
theorem eval_asked (p : PostCommit G β) : eval n ((asked p).via fun z => call (Need.ora z)) = (Witness.servedW (fun z => n (.ora z)) p).2 := by
  rw [eval_via]
  induction p with
  | ask x k ih => rw [asked, eval_bind, ih, Witness.servedW]; cases x <;> rfl
  | _ => rfl
end
/-- The answers to the inner steps. -/
def needsAt (o : Tables G) (i : Party G) (s : Store G) (rid old new : Dig) (x : Need G) : x.Ans := eval (wants o i s) (needs i rid old new x)
theorem eval_inner (a : Proc G) (s l c old new k x) : eval (wants o i s) (a.inner i D l c old new k x) =
    eval (needsAt o i s a.rid old new) (Sessions.step D.level i l c a.memory k x) := eval_via ..

/-! ## A round of the batch -/
variable (o K) in
/-- The words w carry the messages b with the tags y: in the clear after d = 1 replies, and else under the streams. -/
def Carried (dec : Bytes → Inner G) (th : Dig) (d : ℕ) (w : Party G → Word G) (b : Party G → Message G) (y : Party G → Party G → Mac) : Prop :=
  ∀ j, if d = 1 then (∃ u v, w j = .deal (b j) u v) ∧ y j = 0 else ∃ hs m sd, w j = .sealed ((others univ j).map fun k => markAt o K .view j k th, hs,
    under (o (.inr (.cover .view (dueAt o K .view th univ j) th j))) (List.replicate 48 0 ++ m)) ∧ dec m = ({ b j with seeds := fun _ => none }, sd, y j)
theorem lookup_zip {γ : Type} (f : Party G → γ) {l : List (Party G)} (h : i ∈ l) : (l.zip (l.map f)).lookup i = some (f i) := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    by_cases u : i = j
    · subst u; simp
    · rw [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne u]; exact ih ((List.mem_cons.1 h).resolve_left u)
variable {dec : Bytes → Inner G} {th : Dig} {d : ℕ} {w : Party G → Word G} {b : Party G → Message G} {y : Party G → Party G → Mac}
theorem Carried.sum (h : Carried o K dec th d w b y) (hd : d ≠ 1) (i) : sumFor w i = dueAt o K .view th univ i := by
  refine congrArg total (List.map_congr_left fun j m => ?_)
  obtain ⟨_, _, _, e, -⟩ := (if_neg hd).mp (h j)
  have : j ≠ i := (mem_erase.1 ((mem_sort _).1 m)).1
  simp only [e]
  rw [lookup_zip (l := others univ j) _ ((mem_sort _).2 (mem_erase.2 ⟨this.symm, mem_univ _⟩))]; rfl
theorem Carried.opened (h : Carried o K dec th d w b y) (c) : ∃ (sd : Party G → _) (sd' : Party G → _), ∀ j, ran o (opened D dec th w j) c = (({ b j with seeds := sd j }, sd' j, y j), c) := by
  by_cases hd : d = 1
  · refine ⟨fun j => (b j).seeds, fun _ _ => none, fun j => ?_⟩
    obtain ⟨⟨u, v, e⟩, e'⟩ := (if_pos hd).mp (h j)
    simp only [Sealed.opened, e, e']; rfl
  · choose hs m sd e e' using fun j => (if_neg hd).mp (h j)
    refine ⟨fun _ _ => none, sd, fun j => ?_⟩
    have s := h.sum hd j
    unfold Sealed.opened
    rw [e j]; dsimp only
    rw [ran_map, ran_point, s, under_under]
    simp [e' j]
/-- The processes stand at the hash th after d replies and wait. -/
structure Stand (t : Task G) (rid th : Dig) (d : ℕ) (a : Proc G) : Prop where
  (task : a.t = t) (rid : a.rid = rid) (th : a.th = th) (live : a.live = true) (depth : a.depth = d) (pos : d ≠ 0)
theorem only_univ {γ : Type} [Zero γ] (x : Party G → γ) : only univ x = x := funext fun j => if_pos (mem_univ j)
variable {t : Task G}
theorem taggers_all (hp : t.parties = univ) (hs : t.holders = univ) (n) : taggers t n = univ := by unfold taggers; split_ifs <;> assumption
/-- A reply whose hash and sum pass reaches the inner step. -/
theorem eval_reply (hK : Keyed K st) (hp : t.parties = univ) (hs : t.holders = univ) {a : Proc G} {rid} (h : Stand t rid th d a) {r handed tags sum list}
    (hl : list i = o (.inr (.hash (.part handed tags sum)))) (hsum : sum = if d = 1 then none else some (dueAt o K .view th univ i)) (hr : r.request.1 = [])
    {z : Out G × Memory G} {th' : Dig} (e' : th' = o (.inr (.hash (.view th r list))))
    (e : eval (wants o i (st i)) (a.inner i D (st i).1 (eval (wants o i (st i)) (a.coins i r.sid)) th th' 0 (.inr (.reply r handed tags))) = z)
    (hb : z.2.batch.isSome) : let a' := { a with th := th', past := r :: a.past, memory := z.2 }
    (∀ m, z.1.1 = .sent m → ∃ hs sd, eval (wants o i (st i)) (a.reply i D (st i).1 r handed tags sum list) =
      some (.sealed ((others univ i).map fun k => markAt o K .view i k th', hs, under (o (.inr (.cover .view (dueAt o K .view th' univ i) th' i)))
        (List.replicate 48 0 ++ a'.bytes i D m sd z.1.2)), a')) ∧
    (z.1.1 = .quiet → ∀ b p, pool z.2 = some (b, p) →
      let term := depositShare b.transcript.task i p (update b.own .pad (padAt o K (o (.inr (.hash (.deposit rid p.maskedKey)))) univ i))
      ∃ hs, eval (wants o i (st i)) (a.reply i D (st i).1 r handed tags sum list) =
      some (.sealed ((others univ i).map fun k => markAt o K .view i k th', hs, under (o (.inr (.cover .view (dueAt o K .view th' univ i) th' i)))
        (List.replicate 48 0 ++ a'.bytes i D (if i ∈ t.signers then {} else { sum := term }) 0 0)),
        { a' with memory.phases := update z.2.phases 0 (some { b with own := update b.own .part term }) })) := by
  intro a'
  have tg (n) : taggers a.t n = univ := h.task ▸ taggers_all hp hs n
  have go : eval (wants o i (st i)) (a.reply i D (st i).1 r handed tags sum list) = eval (wants o i (st i)) (match z.1.1 with
      | .sent b => do
        let last := i ∉ a'.t.holders ∧ commits a'.memory
        let y ← want (.close .view th' (taggers a'.t a'.depth) last (a'.bytes i D b (← want (.seeds a'.source a'.first)) z.1.2))
        pure (some (.sealed y, { a' with live := ¬ last }))
      | .complaint j => a'.drop (.complaint j)
      | _ => a'.deposit i D) := by
    have eth : o (.inr (.hash (.view a.th r (only (taggers a.t a.depth) list)))) = th' := by rw [tg, only_univ, h.th, e']
    unfold Proc.reply
    by_cases hd : d = 1
    · simp only [eval_bind, ev_hash, wants_hash, hl, ne_eq, not_true, if_false, h.depth, hd, if_true, hsum, eval_pure, Option.isNone_none, hr, or_self, tg,
        only_univ, h.th]
      rw [eth, e]; rfl
    · simp only [eval_bind, ev_hash, wants_hash, hl, ne_eq, not_true, if_false, h.depth, hd, hsum, Option.elim_some, ev_due, wants_due hK, decide_true, hr, or_self, tg,
        only_univ, h.th]
      rw [eth, e]; rfl
  rw [go]
  refine ⟨fun m hm => ?_, fun hm b p hp' => ?_⟩
  · obtain ⟨hs', ec⟩ := wants_close (o := o) (i := i) hK .view th' univ false (a'.bytes i D m (wants o i (st i) (.seeds a.source a.first)) z.1.2)
    refine ⟨hs', wants o i (st i) (.seeds a.source a.first), ?_⟩
    have nl : ¬ (i ∉ a'.t.holders ∧ commits a'.memory = true) := fun u => u.1 (by rw [show a'.t = t from h.task, hs]; exact mem_univ _)
    simp only [hm, eval_bind, ev_seeds, ev_close, eval_pure, nl, decide_false, not_false_eq_true, decide_true, show taggers a'.t _ = univ from tg _]
    rw [← ec, show taggers a'.t a'.depth = univ from tg _, decide_eq_false nl]
    exact congrArg (fun x => some (_, { a' with live := x })) h.live.symm
  · intro term
    obtain ⟨hs', ec⟩ := wants_close (o := o) (i := i) hK .view th' univ true (a'.bytes i D (if i ∈ t.signers then {} else { sum := term }) 0 0)
    refine ⟨hs', ?_⟩
    simp only [hm]
    unfold Proc.deposit
    rw [show pool a'.memory = some (b, p) from hp']
    simp only [eval_bind, ev_hash, ev_deposit, ev_close, eval_pure]
    rw [wants_deposit hK, wants_hash, show a'.rid = rid from h.rid, show a'.t.holders = univ from h.task ▸ hs, ← ec, show taggers a'.t a'.depth = univ from tg _, ← h.task]
end MoulinHelped.Sealed.Seen
