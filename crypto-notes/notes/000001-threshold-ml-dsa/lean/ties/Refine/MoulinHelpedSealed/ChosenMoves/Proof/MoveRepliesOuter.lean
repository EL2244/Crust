import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesRead
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesTurn
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Committee
import Refine.MoulinHelpedSealed.Keys.Proof.RepliesFirst
import Refine.MoulinHelpedSealed.Proof.WrapperTask
/-! # Resharing: the outer tests, the task and the pieces of the first reply -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock dealing locking moved storing' afterStore)
open MoulinHelped.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinHelped.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinHelped.Sessions (Memory Mac pairOf)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
open Refine.HelpedLayer (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
open Rounds
open Refine.MoulinHelpedSealed.Keys (handedIn xor_bytes)
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {p : Refine.Helped.Reshare.Fixed G} {a : Held G} {H : Here G} {pos : Pos G} {y inner : Bytes} {l : List Dig} {seed : Dig} {s} {β : Type}
theorem runs_one {x : Wish G} (h : noted x = false) (f : x.Ans → Acts G β) : M.runs b (wish x >>= f) = M.runs b (f (M.asks b x)) := by
  rw [Move.runs_bind, M.runs_hush b (hush_wish h)]; rfl
theorem runs_want (κ : Ring G) (x : Want G) (f : x.Ans → Acts G β) : M.runs b (old κ (want x) >>= f) = M.runs b (f (M.asks b (.old κ x))) := runs_one (x := .old κ x) rfl f

/-! ## The outer tests -/
theorem steps_fails (hG : G.Ok) {S key ρ} (ht : a.proc.t = .reshare S key ρ) (live : a.proc.live = true) (waits : a.proc.depth ≠ 0 → a.proc.waits = true)
    (new : a.ring.new = a.proc.t.receivers) (pr : a.proc.depth ≠ 0 → Paired M a) (armed) (hy : y.length < 2 ^ 60) (no : ∀ inner l, ¬ Passes M b a y inner l) :
    M.steps b armed a (.reply y) = (some (.nothing, { a with proc.live := false }, none), b) := by
  have dr := take_drop (M := M) ht live waits armed
  obtain ⟨m, hm⟩ : ∃ m, m = if a.proc.depth ≤ 1 then 0 else 48 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = y.length - 64 * (row a).length - m := ⟨_, rfl⟩
  let r : List Dig := (List.range (row a).length).map (block 64 (y.drop (n + m)))
  let sum : Option Mark := if m = 0 then none else some (block 48 ((y.drop n).take m) 0)
  have bad (c : ¬ y.length < 64 * (row a).length + m) : r.getD ((row a).idxOf M.i) 0 ≠ M.spot (.hash (.part ((unframe (y.take n)).2 ++ (y.drop n).take m))) ∨ sum ≠ dueAt M b a := by
    by_contra u
    rw [not_or, not_not, not_not] at u
    have ls : ((y.drop n).take m).length = m := by rw [List.length_take, List.length_drop]; omega
    have es : sum.elim [] List.ofFn = (y.drop n).take m := by
      by_cases z : m = 0
      · simp only [sum, if_pos z]; rw [z]; rfl
      · have : m = 48 := by rw [hm] at z ⊢; split_ifs at z ⊢ <;> omega
        simp only [sum, if_neg z]; exact ofFn_block (ls.trans this)
    have er : r.flatMap List.ofFn = y.drop (n + m) := by rw [List.flatMap_map]; exact blocks_flat _ _ (by rw [List.length_drop]; omega)
    refine no (y.take n) r ⟨?_, by simp [r], ?_⟩ <;> rw [← u.2, es]
    · rw [er, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    · refine u.1.trans (spot_part ?_)
      have : (unframe (y.take n)).2.length ≤ y.length := by simp only [unframe, List.length_drop, List.length_take]; omega
      rw [List.length_append, ls, hm]; split <;> omega
  have rd : a.reads M.i M.W (.reply y) = pure (if y.length < 64 * (row a).length + m then .layer .drop else
      let c := unframe (y.take n); let list : Listing G := ⟨fun j => r.getD ((row a).idxOf j) 0, c.1, r⟩
      if a.proc.depth = 0 then match M.W.nonces a.proc.t c.1, M.W.cts (bare a.proc.t) M.i c.2 with | some u, some x => .greet u x list c.2 | _, _ => .layer .drop else
      if Departs M.i a.proc.t ∧ 3 ≤ a.proc.depth then .layer (.reply ((M.W.common a.proc.t a.proc.depth a.proc.rid 0 c.1).getD {}) 0 0 (some (block 48 ((y.drop n).take m) 0)) list
        (c.2 ++ (y.drop n).take m)) else
      match M.W.common a.proc.t a.proc.depth a.proc.rid 0 c.1, M.W.own a.proc.t a.proc.depth M.i (lastEntry M.i a.proc.memory) c.2 with
        | some r, some x => .layer (.reply r x.1 x.2 sum list (c.2 ++ (y.drop n).take m))
        | _, _ => .layer .drop) := by
    unfold Sealed.OnBytes.ChosenMoves.Seat.reads
    dsimp only
    rw [if_neg (by rw [ht]; simp)]
    subst hn hm; rfl
  by_cases z : a.proc.depth = 0
  · rw [steps, rd, pure_bind]
    by_cases c : y.length < 64 * (row a).length + m
    · rw [if_pos c, dr]; rfl
    rw [if_neg c]
    dsimp only
    rw [if_pos z]
    split
    swap; · rw [dr]; rfl
    rename_i u x _ hc
    have m0 : m = 0 := by rw [hm, if_pos (by omega)]
    have bad' := (bad c).resolve_right (by rw [dueAt, if_pos (by omega)]; simp [sum, m0])
    rw [m0, List.take_zero, List.append_nil] at bad'
    unfold Sealed.OnBytes.ChosenMoves.Seat.take
    dsimp only
    rw [if_pos ⟨live, z, by rw [ht]; simp, hc, rfl⟩]
    unfold Sealed.OnBytes.ChosenMoves.Seat.greet
    dsimp only
    rw [runs_one rfl, if_pos (.inl (by rw [(further G M b).1]; exact bad'))]; rfl
  · rw [(wishes G M b).2.2.2.2 armed a _ (.inr z), takes, rd, Hop.eval_pure]
    refine Prod.ext ?_ rfl
    dsimp only
    by_cases c : y.length < 64 * (row a).length + m
    · rw [if_pos c, dr]; rfl
    have fails (u v tags) : Hop.eval (M.asks b) (a.take M.i M.W armed (.layer (.reply u v tags sum ⟨fun j => r.getD ((row a).idxOf j) 0, (unframe (y.take n)).1, r⟩
        ((unframe (y.take n)).2 ++ (y.drop n).take m)))) = some (.nothing, { a with proc.live := false }, none) := by
      rw [take_reply ht live (waits z)]
      refine (eval_reply further ht _ _ _ _ _ _ rfl).trans (if_pos ((bad c).imp id fun u v => u ?_))
      by_cases d1 : a.proc.depth = 1
      · rw [dueAt, if_pos d1.le]; simp only [sum, hm, if_pos d1.le, if_true]
      · rw [if_neg d1] at v
        have ne : m ≠ 0 := by rw [hm, if_neg (by omega)]; omega
        simp only [sum, if_neg ne, Option.elim_some] at v ⊢
        rw [due_eq hG ht new (pr z) further] at v
        rw [dueAt, if_neg (by omega), of_decide_eq_true v]
    rw [if_neg c, if_neg z]
    split
    · next d => have := fails ((M.W.common a.proc.t a.proc.depth a.proc.rid 0 (unframe (y.take n)).1).getD {}) 0 0
                rwa [show sum = some (block 48 ((y.drop n).take m) 0) from if_neg (by rw [hm, if_neg (by omega)]; omega)] at this
    split
    swap; · rw [dr]; rfl
    exact fails ..

/-! ## An old party that rests -/
theorem Resting.waits (h : Resting M b p a) : a.proc.waits = true := by
  obtain ⟨c, k, -, -, -, e, -, w, -⟩ := h.run
  simp only [Proc.waits, e, w]; rfl
theorem Resting.replies (hG : G.Ok) (h : Resting M b p a) (armed) (hy : y.length < 2 ^ 60) (hp : Passes M b a y inner l) :
    ∃ c, Sends M b a c (a.proc.depth = 4) [] none (M.takes b armed a (.reply y)) ∧
      List.ofFn c.proc.th = Refine.Helped.hashed M.X "view" [List.ofFn a.proc.th, (unframe inner).1, l.flatMap List.ofFn] ∧ (a.proc.depth = 3 → Resting M b p c) := by
  obtain ⟨c, k, s, m, lg, ld, pc, wt, el, ec, li, ln⟩ := h.run
  have ht : a.proc.t = .reshare p.S p.key p.ρ := h.task
  have so : Sound a.proc.t := h.task ▸ h.sound
  have dd := h.depth
  have dp : Departs M.i a.proc.t := ⟨by rw [ht], so.apart (h.task ▸ h.old)⟩
  have nw : a.ring.new = a.proc.t.receivers := h.new.trans (by rw [h.task])
  have du : some (block 48 ((dueAt M b a).elim [] List.ofFn) 0) = dueAt M b a := by
    unfold dueAt; rw [if_neg (by omega)]; exact congrArg some (funext fun k => by
      simp only [block, Option.elim, Nat.mul_zero, Nat.zero_add]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  obtain ⟨r, er⟩ : ∃ r, r = (M.W.common a.proc.t a.proc.depth a.proc.rid 0 (unframe inner).1).getD {} := ⟨_, rfl⟩
  let c₁ : Sessions.Phase G := { c with transcript := ⟨a.proc.t, r :: c.transcript.past⟩, wait := none }
  let q : PostCommit G (Option ReadyBatch) := .send {} fun _ _ => .fail
  let c₂ := (sendP (fun _ _ => 0) c₁ q).2
  let mem : Memory G := { a.proc.memory with phases := update a.proc.memory.phases 0 (some c₂) }
  have st : stepped M b a r 0 0 = ((.sent {}, 0), mem, none) := by
    rw [stepped_late ld]
    simp only [Sessions.took, wt, el, List.head?_cons, ec, li]
    simp only [Bool.false_eq_true, false_and, if_false, erase_empty, filter_empty, min_empty]
    show (_, _, _) = _
    rw [if_pos dp, lingers, if_pos (by omega), ← el]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show (if c.party ∈ (∅ : Finset (Party G)) then (fun _ => 0) else 0 : Party G → Mac) = 0
    exact if_neg (notMem_empty _)
  let th := nextHash M a inner l; let u := movedTo a th r mem
  have pl : a.proc.past.length + 1 = a.proc.depth := (if_pos h.batch).symm
  have du' : u.proc.depth = a.proc.depth + 1 := (if_pos h.batch).trans (by rw [← pl]; rfl)
  have ph : mem.phases 0 = some c₂ := by simp only [mem, update_self]
  have fc : faceOf mem 0 = faceAt c₂ := by simp only [faceOf, ph]
  have tg : tagsFor M b a th (faceOf mem 0) {} = 0 := by rw [tagsFor, fc]; exact if_neg (notMem_empty _)
  have eb : u.proc.bytes M.i (formOf M.W) {} 0 (tagsFor M b a th (faceOf mem 0) {}) = [] := by
    refine (code_move (N := plainN G) (i := M.i) (past := u.proc.past) ht so (List.cons_ne_nil _ _) _).1.trans ?_
    rw [Sealed.OnBytes.body, linkAt_fields, linkAt_task, linkAt_party, round_move ht]
    have nr : M.i ∉ a.proc.t.receiverList := fun v => dp.2 (Refine.Helped.mem_news.1 v)
    have : u.proc.past.length + 1 = 4 ∨ u.proc.past.length + 1 = 5 := by show a.proc.past.length + 1 + 1 = 4 ∨ a.proc.past.length + 1 + 1 = 5; omega
    rcases this with e | e <;> rw [e] <;> simp [fieldsAt, Field.senders, nr]
  have el' : (Departs M.i a.proc.t ∧ u.proc.depth = 5) ↔ a.proc.depth = 4 := by rw [du', and_iff_right dp]; omega
  let w : Held G := { u with proc.live := !decide (a.proc.depth = 4) }
  have o : M.takes b armed a (.reply y) = some (.sealed (M.asks b (.old a.ring (.close .view th (tagging u.proc.t u.proc.depth) (a.proc.depth = 4) []))), w, none) := by
    rw [takes, reads_passes ht hp, Hop.eval_pure]; dsimp only
    rw [if_neg (by omega), if_pos ⟨dp, by omega⟩, du, ← er, take_reply ht h.live h.waits]
    refine (eval_reply further ht _ _ _ _ _ _ st).trans ((if_neg ?_).trans ?_)
    · rintro (v | v)
      · exact v (hp.own.trans (spot_part ((inner_short hp hy).2.trans (by norm_num))).symm)
      · refine v ?_
        rw [if_neg (by omega), dueAt, if_neg (by omega), Option.elim_some, due_eq hG ht nw h.paired further]; simp
    · show some (Word.sealed (M.asks b (.old a.ring (.close .view th (tagging u.proc.t u.proc.depth) (decide (Departs M.i a.proc.t ∧ u.proc.depth = 5))
        (u.proc.bytes M.i (formOf M.W) {} 0 (tagsFor M b a th (faceOf mem 0) {}))))), ({ u with proc.live := decide ¬ (Departs M.i a.proc.t ∧ u.proc.depth = 5) } : Held G), none) = _
      rw [eb, decide_eq_decide.2 el', decide_eq_decide.2 (not_congr el'), decide_not]
  refine ⟨w, ⟨rfl, du', rfl, rfl, fun _ => ⟨rfl, rfl, by norm_num⟩, _, o, ?_⟩, congrArg List.ofFn (next_eq so hp hy), fun d => ?_⟩
  · rw [if_neg (by omega)]; exact close_eq (a := w) hG ht nw h.paired further ..
  · exact ⟨h.task, h.ok, h.old, h.sound, by show (!decide _) = true; simp [d], .inr (du'.trans (by rw [d])), h.owns, h.new, h.paired, h.batch, c₂, _, {}, _, c.log, ph, pc, rfl, rfl, rfl, rfl,
      (congrArg (· + 1) ln).trans du'.symm⟩

/-! ## The task -/
theorem enc_le : ∀ {l : List Bytes}, (∀ q ∈ l, q.length ≤ 1000) → (encode l).length ≤ 2002 * l.length
  | [], _ => le_rfl
  | q :: l, h => by
    have := enc_le (l := l) fun x m => h x (by simp [m]); have u := h q (by simp); have v := Nat.log2_le_self (8 * q.length)
    simp only [encode_form, List.flatMap_cons, List.length_append, List.length_cons, List.length_reverse, le, List.length_map, List.length_range] at this ⊢
    omega
theorem names_move (hG : Laid G) (ok : p.t.Ok) {y : Bytes} (k₁ : M.Knows b y p.key.committee) (k₂ : M.Knows b p.new p.ρ) {view : Bytes} (hv : view.length = 64) :
    let parts := taskParts M.X y p.new view p.t ++ [text "sealed"]
    Making.Names (G := G) b.tops.read (.reshare p.S ⟨0, 0, p.key.committee, 0, 0⟩ p.ρ) parts ∧ (∀ q ∈ parts, q.length ≤ 1000) ∧ parts.length = 9 := by
  intro parts
  have sub : p.S ⊆ G.members p.key.committee := ok.1
  have h128 : #p.S ≤ 128 := (card_le_card sub).trans (hG.card_le _)
  have old : (G.members p.key.committee).Nonempty := ok.2.1.mono sub
  let nb := le 1 ((p.S.sort (· ≤ ·)).map G.point).length ++ ((p.S.sort (· ≤ ·)).map G.point).flatMap (le 2)
  have e : parts = [text "moulin-h-1", [3], [0], List.ofFn (M.X.hashOf "cohort" [y]), nb, view,
    List.ofFn (M.X.hashOf "cohort" [p.new]), Refine.Helped.keyHashAt M.X p.key, text "sealed"] := by
    simp only [parts, taskParts, nb, Task.attempts, Task.partyList, Task.parties, List.cons_append, List.nil_append, le_one' 0]; rfl
  have ln : nb.length ≤ 257 := by
    simp only [nb, List.length_append, List.length_flatMap, le, List.length_map, List.length_range, List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul]; omega
  have sm : ∀ q ∈ parts, q.length ≤ 1000 := by
    have t : (text "moulin-h-1").length ≤ 1000 ∧ (text "sealed").length ≤ 1000 := by decide
    have k : (Refine.Helped.keyHashAt M.X p.key).length = 64 := List.length_ofFn
    rw [e]; simp only [List.forall_mem_cons, List.length_cons, List.length_nil, List.length_ofFn]
    exact ⟨t.1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, t.2, nofun⟩
  have es : (G.members p.key.committee).filter (fun i => nb.tail.contains (.ofNat 256 (G.point i))) = p.S := by
    ext i
    simp only [nb, mem_filter, le_one', List.singleton_append, List.tail_cons, List.contains_iff_mem, List.mem_flatMap, List.mem_map, mem_sort]
    refine ⟨fun ⟨m, _, ⟨j, hj, rfl⟩, u⟩ => ?_, fun m => ⟨sub m, _, ⟨i, m, rfl⟩, by simp [le, List.range_succ]⟩⟩
    have a := hG.ok.1 i; have c := hG.ok.1 j
    have : G.point i = G.point j := by
      simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at u
      rcases u with u | u <;> have := congrArg Fin.val u <;> simp only [Fin.ofNat] at this <;> omega
    rwa [(hG.ok.2 _).1.injOn m (sub hj) this]
  have len : parts.length = 9 := rfl
  refine ⟨⟨⟨by omega, fun q m => (sm q m).trans_lt (by norm_num)⟩, brief fun q m => ?_, ?_, by rw [e]; exact k₁.tells old, fun _ => ⟨by rw [e]; exact k₂.tells ok.2.2.2.2.2, ok.2.2.2.1.symm⟩⟩, sm, len⟩
  · rw [List.mem_singleton.1 m]; have := enc_le sm; omega
  · rw [e]
    show Option.map _ (shape _ p.key.committee p.ρ) = _
    simp only [shape, es]
    rw [if_pos ⟨trivial, rfl⟩]
    exact congrArg (Option.map _) (if_pos ⟨trivial, hv, rfl⟩)

/-! ## The first reply -/
section
variable {S key ρ c q} {x : MoulinHelped.Cut G} (ht : H.l.task = .reshare S key ρ) (n0 : H.l.n = 0) (z : H.l.attempts = 0)
include ht n0 z
theorem first_common : Sealed.OnBytes.commonCut H.l.task [.nonces] c = Sealed.OnBytes.commonCut H.l.task H.l.fields c := by
  rw [fields_move ht z, n0]; simp [Sealed.OnBytes.commonCut, Field.common, fieldsAt]
theorem first_own : Sealed.OnBytes.ownCut (Sealed.OnBytes.linkAt (bare H.l.task) 0 H.l.party) q = Sealed.OnBytes.ownCut H.l q := by
  unfold Sealed.OnBytes.ownCut
  rw [linkAt_fields, linkAt_task, linkAt_party, fields_move ht z, n0, ht, round_move (t := bare _) rfl]
  simp only [fieldsAt, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_map, Function.comp_def]
  rfl
theorem first_uncut (hx : H.l.cut c q = none) : M.W.nonces H.l.task c = none ∨ M.W.cts (bare H.l.task) H.l.party q = none := by
  refine (cut_none hx).imp (fun h => ?_) fun h => ?_
  · show (Sealed.OnBytes.commonCut H.l.task [.nonces] c).map _ = _
    rw [first_common ht n0 z, h]; rfl
  · show (Sealed.OnBytes.ownCut (Sealed.OnBytes.linkAt (bare H.l.task) 0 H.l.party) q).map _ = _
    rw [first_own ht n0 z, h]; rfl
theorem first_cut (hK : Refine.Helped.Sized M.X.K) (ok : RoundOk H.l) (hi : H.l.party ∈ partyList H.l.task) (hx : H.l.cut c q = some x) :
    M.W.nonces H.l.task c = some (fun j => block 64 (x.bytes j) 0) ∧ M.W.cts (bare H.l.task) H.l.party q = some (handedIn x) ∧
    (∀ j ∈ partyList H.l.task, List.ofFn (block 64 (x.bytes j) 0) = x.bytes j ∧ x.listed j = some (.nonces, x.bytes j)) ∧
    ∀ j ∈ greeted H.l.task H.l.party, ∀ f : Party G → Bytes → Bytes, (x.ps.map fun y => (y.1.2, f y.1.2 y.2)).lookup j = some (f j (List.ofFn (handedIn x j))) := by
  have m : MoulinHelped.Field.nonces ∈ H.l.fields := by rw [fields_move ht z, n0]; simp [fieldsAt]
  refine ⟨?_, ?_, fun j hj => ?_, fun j hj f => ?_⟩
  · show (Sealed.OnBytes.commonCut H.l.task [.nonces] c).map _ = _
    rw [first_common ht n0 z, (cut_parts hx).1]; rfl
  · show (Sealed.OnBytes.ownCut (Sealed.OnBytes.linkAt (bare H.l.task) 0 H.l.party) q).map _ = _
    rw [first_own ht n0 z, (cut_parts hx).2]; rfl
  · exact ⟨ofFn_block (by simpa [Form.size] using (Refine.Helped.bytes_fit ok hx m rfl hj).length), Refine.Helped.listed_eq ok hx m rfl hj⟩
  · have gen : ∀ l : List ((MoulinHelped.Field G × Party G) × Bytes), (l.map fun y => (y.1.2, f y.1.2 y.2)).lookup j = (l.find? fun y => decide (y.1.2 = j)).map fun y => f y.1.2 y.2 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases e : a.1.2 = j
        · simp [e]
        · rw [List.map_cons, List.lookup_cons, beq_false_of_ne (Ne.symm e), List.find?_cons, decide_eq_false e]; exact ih
    rw [← Refine.Helped.first_ps ok.sound hi n0 z hx] at hj
    obtain ⟨u, hu, eu⟩ := List.mem_map.1 hj
    rcases fd : x.ps.find? fun y => decide (y.1.2 = j) with _ | v
    · exact absurd (decide_eq_true eu) (List.find?_eq_none.1 fd u hu)
    have ln := (hK.ct _).1 (Refine.Helped.first_ct M.X hK ok.sound n0 z hx v (List.mem_of_find?_eq_some fd))
    rw [gen, handedIn, fd, Option.elim_some, ofFn_block ln, ← show v.1.2 = j by simpa using List.find?_some fd]; rfl
end
end Machine.Move
end Refine.MoulinHelpedSealed.ChosenMoves
