import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesDefs
/-! # Resharing: a reply as the process reads and takes it -/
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
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {p : Refine.Helped.Reshare.Fixed G} {a : Held G} {H : Here G} {y inner : Bytes} {l : List Dig} {β : Type}
theorem eval_want (κ : Ring G) (x : Want G) : Hop.eval (M.asks b) (old κ (want x)) = M.asks b (.old κ x) := rfl
theorem eval_needs (fp : FurtherPart) (u) (q : Sessions.Code G α) : Hop.eval (M.asks b) (q.via (a.needs M.i M.W u)) = Hop.eval (answers M b a u) q := by
  rw [Hop.eval_via]; congr 1; funext x
  rcases x with z | ⟨t, j, _ | _⟩ | _ | _
  · exact asks_old fp (.ora z)
  all_goals rfl
theorem eval_tags (f : Face G) (v m) : Hop.eval (M.asks b) (a.tags M.i M.W f v m) = tagsFor M b a v f m := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.tags tagsFor
  split_ifs
  · rw [Hop.eval_each]; rfl
  · rfl
theorem mem_placed {t : MoulinHelped.Task G} {s : Finset (Party G)} {j} : j ∈ Sealed.OnBytes.ChosenMoves.placed t s ↔ j ∈ s := by
  simp only [Sealed.OnBytes.ChosenMoves.placed, List.mem_append, mem_sort, mem_sdiff, mem_inter]; tauto
theorem placed_nodup (t : MoulinHelped.Task G) (s) : (Sealed.OnBytes.ChosenMoves.placed t s).Nodup :=
  (sort_nodup ..).append (sort_nodup ..) fun _ u v => (mem_sdiff.1 ((mem_sort _).1 u)).2 (mem_inter.1 ((mem_sort _).1 v)).2
theorem placed_length (t : MoulinHelped.Task G) (s) : (Sealed.OnBytes.ChosenMoves.placed t s).length = #s := by
  rw [← List.toFinset_card_of_nodup (placed_nodup t s)]; congr 1; ext j; rw [List.mem_toFinset, mem_placed]
theorem peers_perm (a : Held G) : (peers M a).Perm (others (tagging a.proc.t a.proc.depth) M.i) :=
  (List.perm_ext_iff_of_nodup ((placed_nodup ..).filter _) (sort_nodup ..)).2 fun j => by
    simp only [List.mem_filter, mem_placed, decide_eq_true_eq, mem_sort, mem_erase]; tauto
theorem total_perm {u v : List Mark} (h : u.Perm v) : total u = total v := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun z : Mark => fun k => x k ^^^ z k) ih
  | swap x y l =>
    have xv (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 b.2)
    funext k; show y k ^^^ (x k ^^^ total l k) = x k ^^^ (y k ^^^ total l k)
    exact Fin.ext (by simp only [xv, Nat.xor_left_comm])
  | trans _ _ u v => exact u.trans v
theorem tagging_sub {S key ρ} (ht : a.proc.t = .reshare S key ρ) (d) : tagging a.proc.t d ⊆ everyone a.proc.t := by
  rw [ht, tagging]; split; exacts [subset_union_right, subset_rfl]
section
variable (hG : G.Ok) {S key ρ} (ht : a.proc.t = .reshare S key ρ) (new : a.ring.new = a.proc.t.receivers) (pr : Paired M a)
include hG ht new pr
theorem mark_to {j} (m : j ∈ others (tagging a.proc.t a.proc.depth) M.i) : pt M a.ring (.keyed (M.keyAt b j (a.ring j)) (.mark .view M.i j a.proc.th)) = markTo M b a j := by
  have := Fixed.mem_others.1 m
  rw [pt_to, new]; exact spot_mark hG (pr j (tagging_sub ht _ this.2) this.1).1
theorem mark_from {j} (m : j ∈ others (tagging a.proc.t a.proc.depth) M.i) : pt M a.ring (.keyed (M.keyAt b j (a.ring j)) (.mark .view j M.i a.proc.th)) = markFrom M b a j := by
  have := Fixed.mem_others.1 m
  rw [pt_from this.1, new]; exact spot_mark hG (pr j (tagging_sub ht _ this.2) this.1).2
theorem total_from : total ((others (tagging a.proc.t a.proc.depth) M.i).map fun j => pt M a.ring (.keyed (M.keyAt b j (a.ring j)) (.mark .view j M.i a.proc.th))) =
    total ((peers M a).map (markFrom M b a)) := by
  exact (congrArg total (List.map_congr_left fun j m => mark_from hG ht new pr m)).trans (total_perm ((peers_perm a).map _).symm)
theorem due_eq (fp : FurtherPart) (x) : M.asks b (.old a.ring (.due a.proc.th (tagging a.proc.t a.proc.depth) x)) = decide (x = total ((peers M a).map (markFrom M b a))) := by
  rw [asks_due fp, total_from hG ht new pr]
/-- The sealed word, by place. -/
theorem close_eq (fp : FurtherPart) (f last m) : printed M.i (formOf M.W) f (M.placing a (.sealed (M.asks b (.old a.ring (.close .view a.proc.th (tagging a.proc.t a.proc.depth) last m))))) =
    .octets (sealedOf M b a last m) := by
  have at' {γ : Type} (g : Party G → γ) (z : γ) {j} (u : j ∈ peers M a) : ((others (tagging a.proc.t a.proc.depth) M.i).map g).getD ((others (tagging a.proc.t a.proc.depth) M.i).idxOf j) z = g j := by
    have := List.idxOf_lt_length_of_mem ((peers_perm a).subset u)
    rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
  rw [asks_close fp]
  dsimp only
  rw [total_from hG ht new pr]
  unfold placing Desk.byPlace
  dsimp only [Option.elim]
  rw [if_pos (by rw [ht])]
  show Word.octets (List.flatMap _ ((peers M a).map _) ++ List.flatMap _ (if _ then _ else (peers M a).map _) ++ _) = _
  rw [sealedOf, List.flatMap_map]
  congr 3
  · exact List.flatMap_congr fun j u => by rw [at' _ _ u, mark_to hG ht new pr ((peers_perm a).subset u)]
  · cases last
    · rfl
    · rw [if_pos rfl, if_pos rfl]
      split
      · next e => rw [List.length_eq_zero_iff.1 ((peers_perm a).length_eq.trans (by simpa using congrArg List.length e))]; rfl
      · rw [List.flatMap_map]
        refine List.flatMap_congr fun j u => ?_
        rw [at' _ _ u, mark_from hG ht new pr ((peers_perm a).subset u)]
        exact congrArg List.ofFn ((show _ = M.spot (.markHash a.proc.th (number a.ring.new j) (number a.ring.new M.i) _) from rfl).trans (new ▸ spot_markHash hG))
  · show Sealed.OnBytes.under (M.spot (.cover .view _ a.proc.th (number a.ring.new M.i))) _ = _
    rw [new, spot_cover hG]; rfl
end
theorem due_length : ((dueAt M b a).elim [] List.ofFn).length = if a.proc.depth ≤ 1 then 0 else 48 := by unfold dueAt; split <;> simp
theorem reads_passes {S key ρ} (ht : a.proc.t = .reshare S key ρ) (h : Passes M b a y inner l) : a.reads M.i M.W (.reply y) = pure (
    let c := unframe inner; let q := a.proc
    if q.depth = 0 then (match M.W.nonces q.t c.1, M.W.cts (bare q.t) M.i c.2 with | some u, some x => .greet u x (listing a inner l) c.2 | _, _ => .layer .drop) else
    if Departs M.i q.t ∧ 3 ≤ q.depth then .layer (.reply ((M.W.common q.t q.depth q.rid 0 c.1).getD {}) 0 0 (some (block 48 ((dueAt M b a).elim [] List.ofFn) 0)) (listing a inner l)
      (c.2 ++ (dueAt M b a).elim [] List.ofFn)) else
    match M.W.common q.t q.depth q.rid 0 c.1, M.W.own q.t q.depth M.i (lastEntry M.i q.memory) c.2 with
    | some r, some x => .layer (.reply r x.1 x.2 (dueAt M b a) (listing a inner l) (c.2 ++ (dueAt M b a).elim [] List.ofFn))
    | _, _ => .layer .drop) := by
  have hs : (Sealed.OnBytes.ChosenMoves.placed a.proc.t (everyone a.proc.t)).length = l.length := h.count.symm
  have hm := due_length (M := M) (b := b) (a := a)
  have hd : (if (if a.proc.depth ≤ 1 then 0 else 48) = 0 then none else some (block 48 ((dueAt M b a).elim [] List.ofFn) 0)) = dueAt M b a := by
    unfold dueAt; split
    · rfl
    · rw [if_neg (by omega)]; exact congrArg some (funext fun k => by
        simp only [block, Option.elim, Nat.mul_zero, Nat.zero_add]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  have ln := congrArg List.length h.whole
  simp only [List.length_append, Fixed.flat_len, hm] at ln
  generalize hM : (if a.proc.depth ≤ 1 then 0 else 48) = m at hm hd ln
  have e0 : y.length - 64 * l.length - m = inner.length := by omega
  have e1 : y.take inner.length = inner := by rw [h.whole, List.append_assoc, List.take_left]
  have e2 : (y.drop inner.length).take m = (dueAt M b a).elim [] List.ofFn := by rw [h.whole, List.append_assoc, List.drop_left, ← hm, List.take_left]
  have e3 : y.drop (inner.length + m) = l.flatMap List.ofFn := by rw [h.whole, ← hm, ← List.length_append, List.drop_left]
  unfold Sealed.OnBytes.ChosenMoves.Seat.reads
  dsimp only
  rw [if_neg (by rw [ht]; simp)]
  simp only [hM, hs, e0, e1, e2, e3, Fixed.rows_back, hd]
  rw [if_neg (by omega)]
  rfl
theorem drops_self : Drops a (some (.nothing, { a with proc.live := false }, none)) := ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
theorem take_drop {S key ρ} (ht : a.proc.t = .reshare S key ρ) (live : a.proc.live = true) (w : a.proc.depth ≠ 0 → a.proc.waits = true) (armed) :
    a.take M.i M.W armed (.layer .drop) = pure (some (.nothing, { a with proc.live := false }, none)) := by
  have c : a.proc.live = true ∧ (a.proc.depth = 0 ∨ a.proc.waits = true) := ⟨live, (Classical.em _).imp_right w⟩
  unfold Sealed.OnBytes.ChosenMoves.Seat.take
  dsimp only
  rw [if_neg (by rw [ht]; simp), if_pos c]; rfl
theorem take_reply {S key ρ} (ht : a.proc.t = .reshare S key ρ) (live : a.proc.live = true) (w : a.proc.waits = true) (armed r u tags sum list own) :
    a.take M.i M.W armed (.layer (.reply r u tags sum list own)) = a.reply M.i M.W r u tags sum list own := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.take
  dsimp only
  rw [if_neg (by rw [ht]; simp), if_pos ⟨live, w⟩]
theorem jp {γ : Type} (c : Prop) [Decidable c] (u v : Acts G γ) (f : γ → Acts G β) :
    Hop.eval (M.asks b) (if c then u >>= f else v >>= f) = Hop.eval (M.asks b) (f (Hop.eval (M.asks b) (if c then u else v))) := by split <;> exact Hop.eval_bind ..
theorem it (c : Prop) [Decidable c] (u v : Acts G β) : Hop.eval (M.asks b) (if c then u else v) = if c then Hop.eval (M.asks b) u else Hop.eval (M.asks b) v := by
  split <;> rfl
/-- A later reply, by its two outer tests. -/
theorem eval_reply (fp : FurtherPart) {S key ρ} (ht : a.proc.t = .reshare S key ρ) (r u tags sum) (list : Listing G) (own) {z} (hz : stepped M b a r u tags = z) :
    let th := M.spot (.hash (.view a.proc.th list.common list.row)); let c := movedTo a th r z.2.1
    let last : Prop := Departs M.i a.proc.t ∧ c.proc.depth = 5
    Hop.eval (M.asks b) (a.reply M.i M.W r u tags sum list own) =
    if list M.i ≠ M.spot (.hash (.part own)) ∨ ¬ (if a.proc.depth = 1 then sum.isNone else
        sum.elim false fun y => M.asks b (.old a.ring (.due a.proc.th (tagging a.proc.t a.proc.depth) y))) then some (.nothing, { a with proc.live := false }, none) else
    match z.1.1 with
    | .sent m => some (.sealed (M.asks b (.old a.ring (.close .view th (tagging c.proc.t c.proc.depth) last
        (c.proc.bytes M.i (formOf M.W) m 0 (tagsFor M b a th (faceOf z.2.1 0) m))))), { c with proc.live := ¬ last },
        z.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
    | _ => some (confirmed z.2.1, { a with proc.live := false }, none) := by
  intro th c last
  have due : Hop.eval (M.asks b) (if a.proc.depth = 1 then pure sum.isNone else sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th (tagging a.proc.t a.proc.depth) y))) =
      if a.proc.depth = 1 then sum.isNone else sum.elim false fun y => M.asks b (.old a.ring (.due a.proc.th (tagging a.proc.t a.proc.depth) y)) := by
    split
    · rfl
    · cases sum <;> rfl
  unfold Sealed.OnBytes.ChosenMoves.Seat.reply
  dsimp only
  rw [Hop.eval_bind, eval_want, asks_hash fp, it]
  by_cases c₁ : list M.i ≠ M.spot (.hash (.part own))
  · exact (if_pos c₁).trans (if_pos (.inl c₁)).symm
  refine (if_neg c₁).trans ((jp _ _ _ _).trans ?_)
  rw [due, it]
  refine if_ctx_congr ⟨.inr, fun v => v.resolve_left c₁⟩ (fun _ => rfl) fun _ => ?_
  rw [Hop.eval_bind, eval_want, asks_hash fp, if_neg (by rw [ht]; simp), pure_bind, Hop.eval_bind, eval_needs fp]
  rw [show Hop.eval (answers M b a a.proc.th) _ = z from hz]
  clear hz
  simp only [c, last]
  obtain ⟨⟨w, v⟩, m, k⟩ := z
  cases w <;> try rfl
  dsimp only
  rw [Hop.eval_bind, eval_tags, Hop.eval_bind, eval_want]
  rfl
theorem stepped_early {c} (hb : a.proc.memory.batch = some c) (hc : a.proc.memory.phases 0 = none) (r u tags) : stepped M b a r u tags =
    match Sessions.took c r u fun j e => tests M b a a.proc.th (faceOf a.proc.memory 0) j e (tags j) with
    | some (.inr q) =>
      let c' : Sessions.Batch G := { c with transcript := ⟨a.proc.t, r :: c.transcript.past⟩, wait := none
                                            own := ⟨c.own.streams, a.proc.t.receives c.transcript.past.length c.own.received u, c.own.dither⟩ }
      match q with
      | .done κ => Hop.eval (answers M b a a.proc.th) (entered M.i a.proc.t a.proc.memory a.share a.proc.rid 0 c' κ)
      | q => ((sendP (fun _ _ => 0) c' q).1, { a.proc.memory with batch := some (sendP (fun _ _ => 0) c' q).2 }, none)
    | _ => ((.quiet, 0), a.proc.memory, none) := by
  unfold stepped replied
  rw [hb, hc]; dsimp only
  rw [Hop.eval_bind, Ev.eval_hear]
  rcases Sessions.took c r u _ with _ | _ | q
  · rfl
  · rfl
  cases q with
  | done κ => rfl
  | _ => exact (Hop.eval_map ..).trans (by rw [Ev.eval_send])
theorem eval_onward (u t m) (c : Sessions.Phase G) (q) : Hop.eval (answers M b a u) (onward t m c q) =
    let x := Hop.eval M.X.ora (asking c.own q); let z := sendP (fun _ _ => 0) c x.1
    (z.1, { m with phases := update m.phases 0 (some z.2) }, x.2) := by
  rw [onward, Hop.eval_bind, Hop.eval_via, Hop.eval_bind, Ev.eval_send]; rfl
theorem stepped_late {c} (hc : a.proc.memory.phases 0 = some c) (r u tags) : stepped M b a r u tags =
    match Sessions.took c r u fun j e => tests M b a a.proc.th (faceOf a.proc.memory 0) j e (tags j) with
    | some (.inr q) => let c' : Sessions.Phase G := { c with transcript := ⟨a.proc.t, r :: c.transcript.past⟩, wait := none }
      let x := Hop.eval M.X.ora (asking c.own (if Departs M.i a.proc.t then lingers c.transcript.past.length else q)); let z := sendP (fun _ _ => 0) c' x.1
      (z.1, { a.proc.memory with phases := update a.proc.memory.phases 0 (some z.2) }, x.2)
    | _ => ((.quiet, 0), a.proc.memory, none) := by
  unfold stepped replied
  rw [hc]; dsimp only
  rw [Hop.eval_bind, Ev.eval_hear]
  rcases Sessions.took c r u _ with _ | _ | q
  · rfl
  · rfl
  · exact eval_onward ..
end Machine.Move
end Refine.MoulinHelpedSealed.ChosenMoves
