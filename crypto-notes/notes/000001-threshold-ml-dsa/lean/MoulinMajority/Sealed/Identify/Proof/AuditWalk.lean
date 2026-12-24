import MoulinMajority.Sealed.Identify.Proof.AuditMean
import MoulinMajority.Sealed.Identify.Proof.AuditSame
import MoulinMajority.Sealed.Identify.Proof.SeatWalk
/-! # What the walk keeps of each batch at its commit point -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {key : KeyInfo} {m : Held G} {z : St D}

def Shows (w : World D) (h : Record G) (x : Party G → Inner G × Option Mark) : Prop :=
  ∀ j (k : Fin 64), (x j).1.1.seeds k = ((x j).1.2.1 k).map fun u => dithered w u h.rid h.salt j k
theorem opened_shows {s last x} : Gives w.o (h.opened (D := D) dec t s last c x) m z fun y _ _ => ∀ f, y = .inr f → Shows w h f := by
  unfold Record.opened
  refine Gives.all fun r m z => ?_
  rcases r with f | f
  · exact Gives.pure nofun
  have val (j) : Reading w.o (do
      let z := if j ∈ s then (dec t j h.past (f j).1).getD ({}, fun _ => none, 0) else ({}, fun _ => none, 0)
      let d ← each 64 fun k => (z.2.1 k).elim (pure none) fun u => some <$> expand u h.rid h.salt j k
      pure (({ z.1 with seeds := fun k => if e : k < 64 then d ⟨k, e⟩ else none }, z.2), some (f j).2) : Coordinator D (Inner G × Option Mark))
      (let z := if j ∈ s then (dec t j h.past (f j).1).getD ({}, fun _ => none, 0) else ({}, fun _ => none, 0)
       (({ z.1 with seeds := fun k => if e : k < 64 then (z.2.1 ⟨k, e⟩).map fun y => dithered w y h.rid h.salt j ⟨k, e⟩ else none }, z.2), some (f j).2)) := by
    dsimp only
    generalize (if j ∈ s then (dec t j h.past (f j).1).getD ({}, fun _ => none, 0) else ({}, fun _ => none, 0)) = y
    refine (Reading.each (v := fun k => (y.2.1 k).map fun u => dithered w u h.rid h.salt j k) fun k => ?_).bind (.pure _)
    cases y.2.1 k
    exacts [.pure _, Reading.map _ (reading_expand w _ _ _ _ _)]
  dsimp only
  split_ifs
  · exact Gives.pure nofun
  exact Gives.map (Reading.each val _ _ _ fun _ e j k => by cases e; exact dif_pos k.2)
theorem unbound_meets {audited : Finset ℕ} {y : Party G → Inner G × Option Mark} : Gives w.o (h.unbound (D := D) t audited y) m z fun names _ _ => names = [] →
    ∀ i ∈ t.rounders, ∀ k : Fin 64, k.1 ∈ audited → ∃ u, (y i).1.2.1 k = some u ∧ (h.seeds i)[(places t i).idxOf k]? = some (tableOf w h i k u).1 := by
  let ok (i : Party G) (k : Fin 64) : Bool := if i ∈ t.rounders then if k.1 ∈ audited then ((y i).1.2.1 k).elim false fun u =>
    decide ((h.seeds i)[(places t i).idxOf k]? = some (w.o (.inr (.bindSeed u (h.nonces i) i k)))) else true else true
  refine Reading.bind (b := t.sortedParties.filter fun i => ∃ k, ok i k = false) (Reading.each (v := ok) fun i => ?_) (.pure _) _ _ _ fun e i hi k hk => ?_
  · by_cases c : i ∈ t.rounders
    · rw [if_pos c]
      refine Reading.each fun k => ?_
      simp only [ok, if_pos c]
      split_ifs
      · cases (y i).1.2.1 k
        exacts [.pure _, (Reading.point _).map _]
      · exact .pure _
    · rw [if_neg c, show ok i = fun _ => true from funext fun _ => if_neg c]; exact .pure _
  · have := List.filter_eq_nil_iff.1 e i (List.mem_of_mem_take (List.mem_toFinset.1 hi))
    have v : ok i k = true := by simpa using (show ∀ k, ok i k = true by simpa using this) k
    simp only [ok, if_pos hi, if_pos hk] at v
    cases u : (y i).1.2.1 k with
    | none => rw [u] at v; cases v
    | some u' => rw [u] at v; exact ⟨u', rfl, of_decide_eq_true v⟩
theorem Checked.next {y th} (u : Checked w t h) (new : h.log.rounds.length = 3 → ∀ y₂ ∈ h.log.rounds[2]?, (h.log.audit t y₂.2.broadcast y.1).2 ∧
    ∀ i ∈ t.rounders, ∀ c : Fin 64, c.1 ∈ y₂.2.broadcast.audited →
      ∃ u, (h.seeds i)[(places t i).idxOf c]? = some (tableOf w h i c u).1 ∧ (y.1 i).seeds c = some (tableOf w h i c u).2) :
    Checked w t { h with th := th, log.rounds := h.log.rounds ++ [y] } := fun y₂ a y₃ b => by
  have le : 3 ≤ h.log.rounds.length := by have := (List.getElem?_eq_some_iff.1 b).1; simp at this; omega
  dsimp only at a b
  rw [Option.mem_def, List.getElem?_append_left (by omega)] at a
  have e (r x) : (RoundLog.audit t { h.log with rounds := h.log.rounds ++ [y] } r x).2 = (h.log.audit t r x).2 := by
    simp only [RoundLog.audit, RoundLog.roundingSum, List.getElem?_append_left (show 2 < h.log.rounds.length by omega)]
  rw [e]
  rcases le.lt_or_eq with lt | eq
  · exact u y₂ a y₃ (by rwa [Option.mem_def, List.getElem?_append_left lt] at b)
  · rw [eq, Option.mem_def, List.getElem?_concat_length] at b; cases b; exact new eq.symm y₂ a
theorem early_checked (q : PreCommit G (PrepResult G)) : ∀ (h : Record G) x m (z : St D), Checked w t h →
    Gives w.o (early (D := D) dec t key c q h x) m z fun y _ _ => Gets (Checked w t) y := by
  have left {p : Coordinator D (Finding G)} {m z} : Gives w.o (Sum.inl <$> p) m z fun (y : Early (V := V) G) _ _ => Gets (Checked w t) y :=
    Gives.map ((show Gives w.o p m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ => nofun)
  induction q with
  | done κ => exact fun _ _ _ _ u => Gives.pure fun _ _ _ e => by cases e; exact u
  | fail => exact fun _ _ _ _ _ => left
  | ask z => exact z.elim
  | send st κ ih =>
    intro h x m z ok
    rw [Row.early_send]
    refine Gives.all fun y m z => ?_
    have ahead (h₁ : Record G) (f) (e : h₁.log = h.log) (ok₁ : Checked w t h₁) (sh : h.log.rounds.length = 3 → Shows w h₁ f) (m z) :
        Gives w.o (Row.onward (D := D) dec t key c κ h.log.rounds.length (h.log.rounds.getLast?.elim {} (·.2.broadcast)) (.inr (h₁, f))) m z
          fun y _ _ => Gets (Checked w t) y := by
      rw [Row.onward]
      refine Gives.all fun r m z => ?_
      unfold Row.tail; dsimp only
      rw [← Row.ite_bind]
      refine Gives.bind (Gives.mono (Q := fun names _ _ => h.log.rounds.length = 3 → names = [] → ∀ i ∈ t.rounders, ∀ k : Fin 64,
        k.1 ∈ (h.log.rounds.getLast?.elim {} (·.2.broadcast) : Broadcast G).audited → ∃ u, (f i).1.2.1 k = some u ∧ (h₁.seeds i)[(places t i).idxOf k]? = some (tableOf w h₁ i k u).1)
        (by split_ifs with c; exacts [unbound_meets.mono fun _ _ _ u _ => u, Gives.pure fun e => (c e).elim]) fun names m z met => ?_)
      split
      · exact Gives.pure nofun
      rename_i none
      refine Gives.bind (wrap_reading _ _ _ _ _ _ ?_)
      dsimp only
      split
      · exact left
      rename_i pass
      refine ih _ _ _ _ _ _ (ok₁.next fun three y₂ hy => ?_)
      rw [e] at three hy
      have last : h.log.rounds.getLast?.elim {} (·.2.broadcast) = y₂.2.broadcast := by rw [List.getLast?_eq_getElem?, three, Option.mem_def.1 hy]; rfl
      rw [last] at met pass
      refine ⟨by_contra fun n => pass (.inl ⟨three, n⟩), fun i hi k hk => ?_⟩
      obtain ⟨u, a, b⟩ := met three (not_not.1 none) i hi k hk
      exact ⟨u, b, by rw [sh three i k, a]; rfl⟩
    split
    · rename_i one
      refine Gives.bind ?_
      rcases e : Record.dealt t h y with f | ⟨h₁, m₁⟩
      · exact Gives.pure (Gives.pure nofun)
      have l : h₁.log = h.log := Row.dealt_same e
      refine Gives.map ((show Gives w.o (salted ⟨t, c, h₁, fun j => (m₁ j).1.1⟩) m z fun a _ _ => a.log = h₁.log from fun _ _ _ => Eq.refl h₁.log).mono fun a _ _ e' => ?_)
      exact ahead a m₁ (e'.trans l) (fun y₂ u => by rw [e', l, Option.mem_def, List.getElem?_eq_none (by omega)] at u; cases u) (fun three => by omega) _ _
    · refine Gives.bind (Gives.map (opened_shows.mono fun a m z u => ?_))
      rcases a with f | f
      exacts [Gives.pure nofun, ahead h f rfl ok (fun _ => u f rfl) m z]
def Holds (w : World D) (z : St D) (x : Committed G) : Prop := ∃ e κ, Kept w x.t x.h e ∧ ∀ j ∈ x.t.signers \ G.corrupt,
  ∃ a, proc z j (x.c j) = some a ∧ Near x.t j x.h.rid x.h.salt (third x.t x.h) (own w x.t x.h e j) κ a
theorem holds_steady (l : List (Committed G)) : Steady w.o fun z : St D => ∀ x ∈ l, Holds w z x := Steady.all fun x _ =>
  ⟨fun y z ⟨e, κ, k, u⟩ => ⟨e, κ, k, fun j hj => near_steady.1 y z (u j hj)⟩, fun y z ⟨e, κ, k, u⟩ => ⟨e, κ, k, fun j hj => (near_steady (o := w.o)).2 y z (u j hj)⟩⟩
theorem batch_holds (hG : G.Ok) (reads : Reads D dec) {S : List (Party G)} {K i n} (ok : (Task.batch S.toFinset key K).Ok)
    (hi : i ∈ (Task.batch S.toFinset key K).signers) (b : Base w z) :
    Gives w.o (batchAudited (D := D) dec w.pub.1 S i key K n) m z fun y m' z' => Clashed w m' ∨ ∀ x ∈ y.2, Holds w z' x := by
  rw [batchAudited]
  refine Gives.bind (Gives.hear fun a z₁ fr => Gives.bind (Gives.modify ?_))
  have b₁ : Base w z₁ := base_steady.free fr b
  refine Gives.bind ((start_rule (t := .batch S.toFinset key K) (c := a.proc) (z := z₁) rfl b₁ fun j hj =>
    List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩)).mono fun x m₂ z₂ ⟨b₂, le, eqm, tr, _, said⟩ => ?_)
  dsimp only
  split
  · exact Gives.pure (.inr nofun)
  rename_i none
  refine Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind ?_))))))
  refine (((early_rule hG ⟨ok, _, _, _, rfl⟩ reads key hi _ _ ⟨a.source, _, 0⟩ _ m₂ z₂ b₂ (by generalize Plan.party _ _ _ = p; cases p <;> first | rfl | exact (PartySteps.after_nil _).symm)
    (.inl ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩)).and
    (early_checked _ _ _ m₂ z₂ fun y hy => by cases hy)).both base_steady b₂ fun y m₃ z₃ b₃ ⟨u, checked⟩ => ?_)
  · exact funext fun j => by simp only [only]; split_ifs <;> rfl
  · rcases said j hj with ⟨e, -⟩ | ⟨u, e, -, adm, p⟩
    · exact absurd e (sorted_none none (mem_sdiff.1 hj).1).1
    · refine ⟨by rw [eqm]; exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 (mem_sdiff.1 hj).1, rfl⟩), adm, p.trans ?_⟩
      simp only [only, if_pos (mem_sdiff.1 hj).1, e]
  rcases y with f | ⟨κ, h', x'⟩
  · exact Gives.pure (.inr nofun)
  refine Gives.map (p := rest (D := D) (.batch S.toFinset key K) h' dec w.pub.1 i key a.proc n κ x') ?_
  rcases u with u | ⟨-, e', tied, valid, done, len⟩
  · exact (spares_rest m₃ z₃ b₃).mono fun _ _ _ v => .inl (u.mono v.2.1)
  · refine (show Gives w.o _ m₃ z₃ fun _ _ _ => True from Wp.trivial).both (holds_steady [⟨_, a.proc, h'⟩]) (fun x hx => ?_) fun _ _ _ v _ => .inr v
    cases List.mem_singleton.1 hx
    exact ⟨e', κ, ⟨⟨ok, _, _, _, rfl⟩, len, checked _ _ _ rfl, ⟨i, hi, κ, done⟩, tied.formed, tied.sent⟩, fun j hj => tied_near hG ⟨ok, _, _, _, rfl⟩ hi tied done len hj⟩
theorem life_holds (hG : G.Ok) (reads : Reads D dec) {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (n : ℕ) {p : Selector G} (hz : Base w z) (hp : Two p) :
    Gives w.o (lifetimeAudited (D := D) dec w.pub.1 key k n p) m z fun y m' z' => Clashed w m' ∨ ∀ x ∈ y.2, Holds w z' x := by
  induction n generalizing p z m with
  | zero => exact Gives.pure (.inr nofun)
  | succ n ih =>
    rw [lifetimeAudited]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have h₁ : Base w z₁ := base_steady.free hf hz
    change Gives w.o _ m z₁ _
    split
    swap
    · exact Gives.pure (.inr nofun)
    rename_i p₁ i W e
    have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -, -, hon⟩ := Packed.Bound.pick_prefix e2
    have ok : (Task.batch (i :: W).toFinset key ((if p₁.failed then 4 else k : ℕ) : Size)).Ok :=
      ⟨fun j hj => hon j (hA.subset (List.mem_toFinset.1 hj)), ⟨i, by simp [Task.parties]⟩, pick_size' hp e2, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    subst e1
    obtain ⟨okw, keep, -⟩ := Packed.Bound.widen_task e2 ok
    generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep ⊢
    rcases sw with ⟨S, k', w'⟩
    dsimp only at okw keep ⊢
    have hi : i ∈ (Task.batch S.toFinset key ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w'⟩).signers := by
      rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
    refine Gives.bind (((batch_holds hG reads okw hi h₁).and (Gives.unmap batch_eq (batch_rule hG reads okw hi h₁))).both base_steady h₁
      fun ⟨⟨y, b⟩, l⟩ m₂ z₂ h₂ ⟨u, h⟩ => Gives.bind ?_)
    have clash (cl : Clashed w m₂) {q} : Gives w.o (lifetimeAudited (D := D) dec w.pub.1 key k n q) m₂ z₂ fun _ m' _ => Clashed w m' :=
      (clashed_kept (c := 0) (Q := fun _ _ _ => False) (lifetime_eq _ _) spares_lifetime h₂ cl).mono fun _ _ _ a => a.resolve_right id
    rcases u with cl | u
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    rcases h with cl | ⟨-, h⟩
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    have two : Two (p.after key.committee a.search b) := by cases b <;> exact fun e he => hp e (pick_disputes _ p a.search ▸ he)
    have go {q} (two : Two q) : Gives w.o (lifetimeAudited (D := D) dec w.pub.1 key k n q) m₂ z₂ fun y m' z' => Clashed w m' ∨ ∀ e ∈ l ++ y.2, Holds w z' e :=
      (ih h₂ two).both (holds_steady _) u fun _ _ _ r v => v.imp_right fun v e he => (List.mem_append.1 he).elim (r e) (v e)
    rcases y with _ | y
    · exact (go (q := p.after key.committee a.search b) two).mono fun _ _ _ a => Gives.pure a
    refine (go (q := (p.after key.committee a.search b).note key.committee (i :: W) y) fun e he => ?_).mono fun _ _ _ a => Gives.pure a
    rw [(note_fields _ _ _ _).2.1] at he
    refine (((foldl_addNew _ _).2 e).1 he).elim (two e) fun u => ?_
    rcases h y rfl with h' | ⟨-, h'⟩
    · exact (h'.2.1 e u).1
    · rw [h'] at u; cases u
theorem walks : Walks := fun G V D w dec n hG reads b₀ => Gives.bind (Gives.hear fun a z' fr => by
  have b := base_steady.free fr b₀
  refine Gives.bind ((life_holds (p := {}) hG reads ?_ n b nofun).both base_steady b fun _ _ _ b u => ⟨b, u.imp_right fun u x hx => ?_⟩)
  · split_ifs with e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
    · omega
  · obtain ⟨e, κ, k, v⟩ := u x hx
    exact ⟨e, k, fun j hj => let ⟨a, ha, _, _, _, _, b, hb, _, _, _, ow, _⟩ := v j hj; ⟨a, ha, b, hb, ow⟩⟩)
end MoulinMajority.Sealed.Identify.Sure.Audit
