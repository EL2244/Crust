import Ml87.Glaze.Groups.Proof.Early.Inner
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Join` for keys on small groups.
/-! # List, with shares and with shares kept back -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Common.Channels (Twin)
variable {Γ : Setting} {τ : Testing} {S : Session Γ} {C : Finset (Party Γ.ρ)} {σ : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ))
variable {i : Party Γ.ρ} {mem : Memos Γ} {co : Shares Γ} {has : Sid × Party Γ.ρ → Prop} {x : Ideal S × σ} {x' : Ideal (deferred S) × σ}

/-- No call waits. -/
def Idle (mem : Memos Γ) : Prop := ∀ y, (mem y).waiting = []
/-- After a step of party `i` the tie holds again, and nothing moved for the other parties. -/
def Again (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (mem : Memos Γ) (co : Shares Γ) (has : Sid × Party Γ.ρ → Prop) (s s' : State₂ Γ) (x : Ideal S × σ) (x' : Ideal (deferred S) × σ) : Prop :=
  ∃ mem' co' has', (∀ y : Sid × Party Γ.ρ, y.2 ≠ i → mem' y = mem y ∧ co' y = co y ∧ (has' y ↔ has y)) ∧ Idle mem' ∧ s' = (s.1, lowered s.2) ∧ Holds i mem' co' has' s.1.2.1 s.2 ∧ Low C mem' co' has' x x'
theorem Ends.again (idle : Idle mem) {a b} (h : Ends (S := S) (σ := σ) C i mem co has a b) : b.1.1 = a.1.1 ∧ Again C i mem co has a.1.2 b.1.2 a.2 b.2 :=
  ⟨congrArg (·.1) h.1, mem, co, has, fun _ _ => ⟨rfl, rfl, .rfl⟩, idle, congrArg (·.2) h.1, h.2⟩
/-- List after the party took the shares `u`. -/
def listing (flag : Bool) (i : Party Γ.ρ) (s : State₂ Γ) (id : Sid) (T : Finset (Party Γ.ρ)) (B : Order Γ) (u : ℕ → Quartet) : Calls₂ Γ (Said Γ × State₂ Γ) := do
  let r ← each B.quartets fun g => forMembers (T.erase i) 0 fun l => ora₂ (.pads (s.1.2.2.pair l) id (min i l) (max i l) g)
  let pads : ℕ → Quartet := padWith 0 fun g => signed T i (r g)
  let d ← sample (each B.size fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest s.1.2.2.key T i)))
  let d : ℕ → Option _ := padWith none fun n => some (d n)
  let e : ℕ → Option Leaf := fun n => (d n).map fun e => ⟨e.1, 0, 0⟩
  let κ := (e 0).elim 0 (·.entry.κ); let ν ← sample (Common.unif Four)
  let y ← post₂ (.commit id B.blocks κ ν fun n => (e n).map fun x => ⟨x.entry, ((u + pads) (n / 4)).1, ((u + pads) (n / 4)).2⟩)
  let secret ← sample (Common.unif B32); let cm ← ora₂ (.tossCommit id i secret)
  pure (.done, (s.1.1, { s.1.2.1 with pools := update s.1.2.1.pools id (some { set := T, order := B }) }, { s.1.2.2 with listed := fun x => if x.1 = id then d x.2 else s.1.2.2.listed x }),
    update s.2 id (some { set := T, order := B, coins := u + pads, pads, late := flag, step := 1, κ, ν, secret, own := ⟨y.1, y.2, cm⟩ }))
theorem inner_join (flag : Bool) (run marked id T B) (s : State₂ Γ) : inner flag i run marked (.inr (.join id T B)) s = if s.1.2.1.pools id = none ∧ i ∈ T ∧ Γ.Δ.listed T B.row then
    run₂ (.take id T B.bare) >>= fun u => u.elim (pure (.refused, s)) (listing flag i s id T B) else pure (.refused, s) := by
  simp only [inner, control]
  split
  swap; · rfl
  simp only [op, serve_seq, serve_call, serve_map, serve_pure, operate, ask, _root_.map_bind, map_pure, bind_map_left, adapt, LawfulMonad.bind_assoc]
  refine bind_congr fun u => ?_
  cases u with
  | none => rfl
  | some u =>
    simp only [Option.elim_some, listing, LawfulMonad.bind_assoc, pure_bind, if_true, serve_seq, serve_sample, serve_call, serve_pure, bind_map_left, map_pure]
    refine bind_congr fun r => bind_congr fun d => ?_
    unfold adapt
    simp only [Ask.pool, update_self, LawfulMonad.bind_assoc, pure_bind, update_idem]
theorem twin_committing (hi : i ∉ C) (low : Low C mem co has x x') {id} (no : ¬ has (id, i)) (B κ ν) (e : ℕ → Option Leaf) (c c' : ℕ → Quartet) :
    Twin (fun a b => a.1 = b.1 ∧ Low C mem (update co (id, i) c) (fun y => has y ∨ y = (id, i)) a.2 b.2)
      (lawWith (below (C := C) E τ S i) (post₂ (.commit id B κ ν fun n => (e n).map fun x => ⟨x.entry, (c (n / 4)).1, (c (n / 4)).2⟩)) x)
      (lawWith (below (C := C) E τ (deferred S) i) (post₂ (.commit id B κ ν fun n => (e n).map fun x => ⟨x.entry, (c' (n / 4)).1, (c' (n / 4)).2⟩)) x') := by
  rw [post₂, post₂, lawWith_call, lawWith_call, below, below, low.2.2.1, ← raise_update low.2.2.2 no c]
  refine twin_map (Rel := Boards C (update co (id, i) c) fun y => has y ∨ y = (id, i)) ?_ fun a b r => ⟨r.1, low.1, low.2.1, r.2⟩
  refine twin_commit (fun r j y z hj => (low.2.2.2 r j y z hj).imp_right .inl) (fun _ => .inr rfl) fun n => ?_
  simp only [filled, update_self, if_pos (show ∃ j ∈ some i, j ∉ C from ⟨i, rfl, hi⟩), reshare, Option.map_map, comp_def]
theorem twin_listing (hi : i ∉ C) (idle : Idle mem) {id T B u} {s : State₂ Γ} (h : Holds i mem co has s.1.2.1 s.2) (new : s.1.2.1.pools id = none)
    (low : Low C (update mem (id, i) { took := some (B.quartets, u) }) co has x x') :
    Twin (fun a b => b.1.1 = a.1.1 ∧ Again C i mem co has a.1.2 b.1.2 a.2 b.2) (lawWith (below (C := C) E τ S i) (listing false i s id T B u) x)
      (lawWith (below (C := C) E τ (deferred S) i) (listing true i (s.1, lowered s.2) id T B 0) x') := by
  have e := h.new id new
  refine easy_bind E (only_each fun g => only_members fun l => by exact easy_ora _) low fun r _ _ low => easy_bind E (only_sample _) low fun d _ _ low =>
    easy_bind E (only_sample _) low fun ν z z' low => ?_
  generalize (padWith 0 fun g => signed T i (r g) : ℕ → Quartet) = pads
  let co' := update co (id, i) (u + pads)
  let has' (y : Sid × Party Γ.ρ) := has y ∨ y = (id, i)
  refine Twin.seq (Rel := fun a b => a.1 = b.1 ∧ Low C (update mem (id, i) { took := some (B.quartets, u) }) co' has' a.2 b.2) ?_ fun a b q => ?_
  · exact twin_committing E hi low (h.empty id e).2 _ _ _ _ (u + pads) (0 + pads)
  rw [← q.1]
  refine easy_bind E (only_sample _) q.2 fun secret _ _ low => easy_bind E (easy_ora _) low fun cm _ _ low => .pure ⟨rfl, _, co', has', fun y ne => ?_, fun y => ?_, ?_, ?_, low⟩
  · have : y ≠ (id, i) := fun z => ne (z ▸ rfl)
    exact ⟨update_of_ne this .., update_of_ne this .., or_iff_left this⟩
  · by_cases c : y = (id, i)
    · rw [c, update_self]
    · rw [update_of_ne c]; exact idle y
  · dsimp only; rw [lowered_update]; rfl
  dsimp only
  have ne {j : Sid} (c : j ≠ id) : (j, i) ≠ (id, i) := fun z => c (Prod.ext_iff.1 z).1
  refine ⟨fun j z => ?_, fun j p z => ?_, fun j z => ?_, fun j z => ?_, fun j p z => ?_⟩ <;> by_cases c : j = id
  · subst c; simp at z
  · rw [update_of_ne c] at z; rw [update_of_ne (ne c)]; exact ⟨(h.empty j z).1, fun w => w.elim (h.empty j z).2 (ne c)⟩
  · subst c; rw [update_self] at z; cases z
    exact ⟨by rw [update_self]; exact ⟨rfl, ⟨u, rfl, rfl⟩, by simp, rfl, by simp⟩, update_self ..⟩
  · rw [update_of_ne c] at z; simp only [co', update_of_ne (ne c)]; exact h.seat j p z
  · subst c; simp at z
  · rw [update_of_ne c]; exact h.new j (by simpa only [update_of_ne c] using z)
  · subst c; obtain ⟨p, hp, t⟩ := z; obtain rfl := Option.some_inj.1 ((update_self j _ s.1.2.1.pools).symm.trans hp); exact absurd rfl t
  · rw [update_of_ne c]; exact h.ready j (by simpa only [Ready, update_of_ne c] using z)
  · subst c; obtain rfl := Option.some_inj.1 ((update_self j _ s.1.2.1.pools).symm.trans z); exact fun _ w => absurd rfl w
  · exact h.staged j p ((update_of_ne c ..).symm.trans z)
theorem twin_join (hi : i ∉ C) (idle : Idle mem) {run marked id T B} {s : State₂ Γ} (h : Holds i mem co has s.1.2.1 s.2) (low : Low C mem co has x x') :
    Twin (fun a b => b.1.1 = a.1.1 ∧ Again C i mem co has a.1.2 b.1.2 a.2 b.2) (lawWith (below (C := C) E τ S i) (inner false i run marked (.inr (.join id T B)) s) x)
      (lawWith (below (C := C) E τ (deferred S) i) (inner true i run marked (.inr (.join id T B)) (s.1, lowered s.2)) x') := by
  rw [inner_join, inner_join]
  split
  swap; · exact .pure (Ends.again idle ⟨rfl, h, low⟩)
  next c =>
  have m := (h.empty id (h.new id c.1)).1
  rw [lawWith_seq, lawWith_seq, run₂, lawWith_call, lawWith_call, below, below, low.1]
  rw [show (deferred S).own (· ∈ C) i (.take id T B.bare) (x.1.1, mem) = _ from if_neg hi, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  refine (Twin.same _).bind fun r _ e => ?_
  subst e
  obtain ⟨_ | u, z⟩ := r
  · refine .pure (Ends.again idle ⟨rfl, h, ?_, low.2⟩)
    simp only [comp_apply, Option.map_none, Option.or_none, update_eq_self]
  · refine twin_listing E hi idle h c.1 ⟨?_, low.2⟩
    simp only [comp_apply, m]; rfl

end Glaze.Game.Joined.Delay
