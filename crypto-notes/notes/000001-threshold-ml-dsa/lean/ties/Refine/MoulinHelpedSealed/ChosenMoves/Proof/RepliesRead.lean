import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesDefs
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Wishes
/-! # Key generation: a reply as the process reads and takes it -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn Sound RoundOk)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike)
open MoulinHelped.Sessions (Memory Mac)
open Refine.MoulinHelpedSealed.Keys (restep renum Rests keying_renum follows_next done_at rounding_key tests_key bytes_key knows_key early_key late_key tidy_keep Fit xor_bytes first_fields first_own first_common pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (key_later sending_facts sending_quiet sending_restep)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G} {b : Wallet G} {a : Held G} {H : Here G} {y inner : Bytes} {row : List Dig}
theorem eval_old (hS : M.Ok) {z} (hz : M.Listed z M.home) {κ : Ring G} (pl : κ.new = ∅) (nm l) {p : Steps G α} (f : Fair p) : Hop.eval (M.asks b) (old κ p) = (M.under b z κ nm l).runs p :=
  eval_fair hS hz pl f
theorem eval_needs (hS : M.Ok) (hz : M.Listed a.about.1 M.home) (pl : a.ring.new = ∅) (u) (p : Sessions.Code G α) : Hop.eval (M.asks b) (p.via (a.needs M.i M.W u)) = Hop.eval (M.answers b a u) p := by
  rw [Hop.eval_via]; congr 1; funext x
  rcases x with z | ⟨t, j, _ | _⟩ | _ | _
  · exact eval_old hS hz pl [] [] (fair_needs ..)
  · rfl
  · rfl
  · exact eval_old hS hz pl [] [] (fair_needs ..)
  · exact eval_old hS hz pl [] [] (fair_needs ..)
theorem tagging_eq {ρ} (h : a.proc.t = .keygen ρ) (d) : tagging a.proc.t d = taggers a.proc.t d := by rw [h]; rfl
theorem placed_key {ρ} {t : MoulinHelped.Task G} (h : t = .keygen ρ) (s : Finset (Party G)) : Sealed.OnBytes.ChosenMoves.placed t s = s.sort (· ≤ ·) := by
  subst h; simp [Sealed.OnBytes.ChosenMoves.placed, Task.receivers]
theorem bare_key {ρ} {t : MoulinHelped.Task G} (h : t = .keygen ρ) : bare t = t := by subst h; rfl
theorem listing_key {ρ} {t : MoulinHelped.Task G} (h : t = .keygen ρ) (y : Bytes × Bytes) (j) : listing t y j = y.1 := by subst h; exact if_neg (notMem_empty j)
theorem reads_passes {ρ} (ht : a.proc.t = .keygen ρ) (h : (M.beneath b a).Passes a.proc y inner row) : Hop.eval (M.asks b) (a.reads M.i M.W (.reply y)) =
    let c := unframe inner; let F := M.beneath b a; let p := a.proc
    if p.depth = 0 then (match M.W.nonces p.t c.1, M.W.cts p.t M.i c.2 with | some u, some x => .greet u x (Fixed.listing p inner row) c.2 | _, _ => .layer .drop) else
    match M.W.common p.t p.depth p.rid 0 c.1, M.W.own p.t p.depth M.i (lastEntry M.i p.memory) c.2 with
    | some r, some x => .layer (.reply r x.1 x.2 (F.dueAt p) (Fixed.listing p inner row) (c.2 ++ (F.dueAt p).elim [] List.ofFn))
    | _, _ => .layer .drop := by
  have hs : ((taggers a.proc.t a.proc.depth).sort (· ≤ ·)).length = row.length := by rw [Finset.length_sort, h.count]
  have hm : (((M.beneath b a).dueAt a.proc).elim [] List.ofFn).length = if a.proc.depth ≤ 1 then 0 else 48 := by unfold Fixed.dueAt; split <;> simp
  have hd : (if (if a.proc.depth ≤ 1 then 0 else 48) = 0 then none else some (block 48 (((M.beneath b a).dueAt a.proc).elim [] List.ofFn) 0)) = (M.beneath b a).dueAt a.proc := by
    unfold Fixed.dueAt; split
    · rfl
    · rw [if_neg (by omega)]; exact congrArg some (funext fun k => by
        simp only [block, Option.elim, Nat.mul_zero, Nat.zero_add]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  have ln := congrArg List.length h.whole
  simp only [List.length_append, Fixed.flat_len, hm] at ln
  generalize hM : (if a.proc.depth ≤ 1 then 0 else 48) = m at hm hd ln
  have e0 : y.length - 64 * row.length - m = inner.length := by omega
  have e1 : y.take inner.length = inner := by rw [h.whole, List.append_assoc, List.take_left]
  have e2 : (y.drop inner.length).take m = ((M.beneath b a).dueAt a.proc).elim [] List.ofFn := by rw [h.whole, List.append_assoc, List.drop_left, ← hm, List.take_left]
  have e3 : y.drop (inner.length + m) = row.flatMap List.ofFn := by rw [h.whole, ← hm, ← List.length_append, List.drop_left]
  unfold Sealed.OnBytes.ChosenMoves.Seat.reads
  dsimp only
  rw [if_neg (by rw [ht]; simp), Hop.eval_pure]
  simp only [show everyone a.proc.t = taggers a.proc.t a.proc.depth by rw [ht]; exact (union_empty _).trans (by unfold taggers; split <;> rfl), placed_key ht, bare_key ht, hM, hs, e0, e1, e2, e3, Fixed.rows_back, hd]
  rw [if_neg (by omega), if_neg (c := Departs M.i a.proc.t ∧ _) fun u => by have := u.1.1; rw [ht] at this; cases this]
  rfl
theorem drops_self : Drops a (some (.nothing, { a with proc.live := false }, none)) := ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
theorem take_drop {ρ} (ht : a.proc.t = .keygen ρ) (live : a.proc.live = true) (w : a.proc.depth ≠ 0 → a.proc.waits = true) (armed) :
    Drops a (Hop.eval (M.asks b) (a.take M.i M.W armed (.layer .drop))) := by
  have c : a.proc.live = true ∧ (a.proc.depth = 0 ∨ a.proc.waits = true) := ⟨live, (Classical.em _).imp_right w⟩
  unfold Sealed.OnBytes.ChosenMoves.Seat.take
  dsimp only
  rw [if_neg (by rw [ht]; simp), if_pos c]
  exact drops_self
theorem take_reply {ρ} (ht : a.proc.t = .keygen ρ) (live : a.proc.live = true) (w : a.proc.waits = true) (armed r u tags sum list own) :
    a.take M.i M.W armed (.layer (.reply r u tags sum list own)) = a.reply M.i M.W r u tags sum list own := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.take
  dsimp only
  rw [if_neg (by rw [ht]; simp), if_pos ⟨live, w⟩]
/-- The tags of the message m of the run f on the hash v. -/
theorem eval_tags (hS : M.Ok) (hz : M.Listed a.about.1 M.home) (pl : a.ring.new = ∅) (f : Face G) (v m) : Hop.eval (M.asks b) (a.tags M.i M.W f v m) = (M.beneath b a).tagsFor v f (.sent m) := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.tags Fixed.tagsFor
  split_ifs with c c' c'
  · rw [Hop.eval_each]; funext j; exact eval_old hS hz pl [] [] (fair_want rfl)
  · exact (c' c).elim
  · exact (c c').elim
  · rfl
/-- A later reply that passes the outer tests goes to the inner step. -/
theorem eval_reply (hS : M.Ok) (hz : M.Listed a.about.1 M.home) (pl : a.ring.new = ∅) {ρ} (ht : a.proc.t = .keygen ρ) (h : (M.beneath b a).Passes a.proc y inner row) (d0 : a.proc.depth ≠ 0) (r u tags) :
    let F := M.beneath b a; let th := F.nextHash a.proc inner row; let z := M.stepped b a th r u tags; let c := moved a th r z.2.1
    Hop.eval (M.asks b) (a.reply M.i M.W r u tags (F.dueAt a.proc) (Fixed.listing a.proc inner row) ((unframe inner).2 ++ (F.dueAt a.proc).elim [] List.ofFn)) =
    match z.1.1 with
    | .sent m => some (.sealed (F.asks (.close .view th (taggers c.proc.t c.proc.depth) false
        (c.proc.bytes M.i F.D m 0 (F.tagsFor th (faceOf z.2.1 0) (.sent m))))), { c with proc.live := true },
        z.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
    | _ => some (confirmed z.2.1, { a with proc.live := false }, none) := by
  intro F th
  have o {β : Type} {p : Steps G β} (f : Fair p) : Hop.eval (M.asks b) (old a.ring p) = F.runs p := eval_old hS hz pl [] [] f
  have due : Hop.eval (M.asks b) (if a.proc.depth = 1 then pure (F.dueAt a.proc).isNone else
      (F.dueAt a.proc).elim (pure false) fun y => old a.ring (Sealed.OnBytes.want (.due a.proc.th (tagging a.proc.t a.proc.depth) y))) = true := by
    unfold Fixed.dueAt; split
    · next e => rw [if_pos e.le]; rfl
    · rw [if_neg (by omega), tagging_eq ht]; refine (o (fair_want rfl)).trans ?_; show F.asks _ = _; rw [Fixed.asks_due]; simp
  have jp {β γ : Type} (c : Prop) [Decidable c] (p q : Acts G γ) (f : γ → Acts G β) :
      Hop.eval (M.asks b) (if c then p >>= f else q >>= f) = Hop.eval (M.asks b) (f (Hop.eval (M.asks b) (if c then p else q))) := by split <;> exact Hop.eval_bind ..
  have it {β : Type} (c : Prop) [Decidable c] (p q : Acts G β) : Hop.eval (M.asks b) (if c then p else q) = if c then Hop.eval (M.asks b) p else Hop.eval (M.asks b) q := by
    split <;> rfl
  have wd : Hop.eval (M.asks b) (if (a.proc.t matches .keygen _) ∧ commits a.proc.memory then wish (.wide a.proc.source th) else pure 0) = M.wideFor b a th := by
    unfold wideFor
    by_cases u : commits a.proc.memory = true
    · rw [if_pos u, if_pos ⟨by rw [ht], u⟩]; rfl
    · rw [if_neg u, if_neg fun v => u v.2]; rfl
  unfold Sealed.OnBytes.ChosenMoves.Seat.reply stepped
  dsimp only
  rw [Hop.eval_bind, o (fair_want (by rfl)), it]
  refine (if_neg fun u => u h.own).trans ((jp _ _ _ _).trans ?_)
  rw [due]
  refine (it ..).trans ((if_neg (by simp)).trans ?_)
  rw [Hop.eval_bind, o (fair_want (by rfl))]
  refine (jp _ _ _ _).trans ?_
  erw [wd]
  rw [Hop.eval_bind, eval_needs hS hz pl]
  generalize Hop.eval (M.answers b a a.proc.th) _ = z
  obtain ⟨⟨w, v⟩, m, k⟩ := z
  cases w <;> try rfl
  dsimp only
  rw [Hop.eval_bind, eval_tags hS hz pl, Hop.eval_bind, o (fair_want (by rfl))]
  clear due wd h
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
  cases ht
  have no (d : ℕ) : ¬ (Departs M.i (MoulinHelped.Task.keygen ρ : MoulinHelped.Task G) ∧ d = 5) := fun u => nomatch u.1.1
  rw [decide_eq_false (no _), decide_eq_true (no _)]
  rfl
/-- The inner step before the commit point. -/
theorem stepped_early {c} (hb : a.proc.memory.batch = some c) (hc : a.proc.memory.phases 0 = none) (th r u tags) : M.stepped b a th r u tags =
    match Sessions.took c r u fun j e => (M.beneath b a).tests a.proc.th (faceOf a.proc.memory 0) j e (tags j) with
    | some (.inr p) =>
      let c' : Sessions.Batch G := { c with transcript := ⟨a.proc.t, r :: c.transcript.past⟩, wait := none
                                            own := ⟨c.own.streams, a.proc.t.receives c.transcript.past.length c.own.received u, c.own.dither⟩ }
      match p with
      | .done κ => Hop.eval (M.answers b a a.proc.th) (entered M.i a.proc.t a.proc.memory a.share a.proc.rid (M.wideFor b a th) c' κ)
      | p => ((sendP (fun _ _ => 0) c' p).1, { a.proc.memory with batch := some (sendP (fun _ _ => 0) c' p).2 }, none)
    | _ => ((.quiet, 0), a.proc.memory, none) := by
  unfold stepped replied
  rw [hb, hc]; dsimp only
  rw [Hop.eval_bind, Ev.eval_hear]
  rcases Sessions.took c r u _ with _ | _ | p
  · rfl
  · rfl
  cases p with
  | done κ => rfl
  | _ => exact (Hop.eval_map ..).trans (by rw [Ev.eval_send])
/-- The steps up to the next message past the commit point. -/
theorem eval_onward (u t m) (c : Sessions.Phase G) (p) : Hop.eval (M.answers b a u) (onward t m c p) =
    let q := Hop.eval M.X.ora (asking c.own p); let z := sendP (fun _ _ => 0) c q.1
    (z.1, { m with phases := update m.phases 0 (some z.2) }, q.2) := by
  rw [onward, Hop.eval_bind, Hop.eval_via, Hop.eval_bind, Ev.eval_send]; rfl
theorem stepped_late {c ρ} (ht : a.proc.t = .keygen ρ) (hc : a.proc.memory.phases 0 = some c) (th r u tags) : M.stepped b a th r u tags =
    match Sessions.took c r u fun j e => (M.beneath b a).tests a.proc.th (faceOf a.proc.memory 0) j e (tags j) with
    | some (.inr p) => let c' : Sessions.Phase G := { c with transcript := ⟨a.proc.t, r :: c.transcript.past⟩, wait := none }
      let q := Hop.eval M.X.ora (asking c.own p); let z := sendP (fun _ _ => 0) c' q.1
      (z.1, { a.proc.memory with phases := update a.proc.memory.phases 0 (some z.2) }, q.2)
    | _ => ((.quiet, 0), a.proc.memory, none) := by
  unfold stepped replied
  rw [hc]; dsimp only
  rw [Hop.eval_bind, Ev.eval_hear]
  rcases Sessions.took c r u _ with _ | _ | p
  · rfl
  · rfl
  · dsimp only; rw [if_neg fun u : Departs M.i a.proc.t => by have := u.1; rw [ht] at this; cases this]; exact eval_onward ..
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
