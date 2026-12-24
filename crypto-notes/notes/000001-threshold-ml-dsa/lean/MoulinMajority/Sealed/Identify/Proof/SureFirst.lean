import MoulinMajority.Sealed.Identify.Proof.SureRecord
/-! # A round whose messages are open -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
variable {key : KeyInfo} {x : Party G → Input G V} {s : Outgoing G (PartyState G)}
/-- The messages y of the round after the record h are open, and the processes wait for the reply. -/
structure Opened (w : World D) (t : Task G) (h : Record G) (e : Seat G) (c : Party G → ℕ) (y : Party G → Inner G × Option Mark) (m : Held G) (z : St D) : Prop where
  tied : ∀ h' v, Step h h' e { e with old := h.th } (fun j => (y j).1.1, v) → Formed t h.salt h.log (fun j => (y j).1.1, v) → Tied w t h' { e with old := h.th } c m z
  sums : ∀ j ∈ t.parties \ G.corrupt, (y j).2 = if h.log.rounds.length = 1 then none else some (dueAt w.o w.K .view h.th t.parties j)
  tags : ∀ i ∈ t.parties \ G.corrupt, ∀ u k, (t.plan.party t i).after h.log.gots = .send u k → i ∈ u.echo → ∀ j ∈ t.signers.erase i,
    (y i).1.2.2 j = echoAt w.o w.K i j h.th ((y i).1.1.entry j)
  shown : h.log.rounds.length = 3 → ∀ u ∈ h.log.rounds.getLast?, u.2.broadcast.audited ⊆ range t.candidates ∧
    (∀ j ∈ t.parties \ G.corrupt, h.seeds j = (places t j).map fun k => w.o (.inr (.bindSeed (seeds w j (e.source j) e.first k) (h.nonces j) j k))) ∧
    ∀ j ∈ t.rounders \ G.corrupt, ∀ k : Fin 64, k.1 ∈ u.2.broadcast.audited → (y j).1.2.1 k = some (seeds w j (e.source j) e.first k)
/-- What holds after the words of a round are gathered and opened. -/
def Round (w : World D) (t : Task G) (h : Record G) (e : Seat G) (c : Party G → ℕ) (m : Held G) (z : St D)
    (r : Finding G ⊕ Record G × (Party G → Inner G × Option Mark)) (m' : Held G) (z' : St D) : Prop :=
  Base w z' ∧ (Clashed w m' ∨ (Traced w m z → Traced w m' z') ∧ match r with
    | .inl f => True' t f m'
    | .inr y => y.1.log = h.log ∧ Opened w t y.1 e c y.2 m' z')
theorem spares_closing {k n old y} : Spares w t.parties c false (closing (D := D) dec t key c k n old h y) := by
  refine Keeps.spares ?_
  unfold closing
  extract_lets b
  refine .bind ?_ fun r => ?_
  · unfold further
    refine .ite (.map _ (.oracles _)) (.ite (.pure _) ?_)
    split
    exacts [.pure _, .drawn _, .map _ (.oracles _), .pure _]
  · extract_lets v jp
    have u (r) : Keeps w t.parties c false false (jp r) := .ite (.pure _) (.bind keeps_wrap fun _ => .ite (.map _ keeps_disclose) (keeps_early _ _ _ fun e => by cases e))
    exact .ite (.bind keeps_unbound u) (.bind (.pure _) u)
theorem salted_rule {o : Table G} {y : Shot G} {Q : Record G → Held G → St D → Prop} (u : ∀ (a : Dig) z', Free o m z z' →
    Q { y.h with no := m.salts, salt := a } { m with salts := m.salts + 1 } (z'.1, ({ y with h.no := m.salts }, m, z'.1) :: z'.2)) : Gives o (salted y) m z Q :=
  fun a z' f => u a.salt z' f
/-- Round 2: the deals, and the first salt. -/
theorem first_rule (hG : G.Ok) (hb : t.Batch) (b : Base w z) (fresh : Fresh w t h e c x m z) :
    Gives w.o (give (taggers t h.log.rounds.length) false c x >>= opening dec t c s h) m z (Round w t h e c m z) := by
  obtain ⟨list, rounds, hn, hl, rid, th, first, rfl, procs⟩ := fresh
  have len : h.log.rounds.length = 1 := by rw [rounds]; rfl
  have gots : h.log.gots = [({}, 0)] := by rw [RoundLog.gots, rounds]; rfl
  have past : h.past = [] := by rw [Record.past, rounds]; rfl
  choose s' k' go using fun j => member_short (t := t) (P := t.plan) (i := j) (γ := [({}, 0)]) (by simp)
  let A (j : Party G) : Proc G := { t := t, source := e.source j, nonce := h.nonces j }
  let said (j : Party G) : Word G := .deal ((s' j).body ⟨streams w j h.rid, 0, 0⟩) ((places t j).map fun k => w.o (.inr (.bindSeed (seeds w j (e.source j) h.th k) (h.nonces j) j k)))
    ((partners t j).map fun i => w.o (.inr (.bindKey (runKey w j i h.rid) h.rid (pairOf j i))))
  let B (j : Party G) : Proc G := aged (A j) (dealing w t j (A j) h.rid h.th (s' j) (k' j))
  have tk (j) (hj : j ∈ t.parties \ G.corrupt) (armed) : took w armed j (A j) (.first h.nonces list) = some (said j, dealing w t j (A j) h.rid h.th (s' j) (k' j)) :=
    took_first (procs j hj).2.1 rfl (by rw [hl]; exact if_pos (mem_sdiff.1 hj).1) (by rw [← hn]; exact rid)
      (by rw [th, show only t.parties list = list from funext fun i => by rw [hl]; simp only [only]; split_ifs <;> rfl]) (go j).1
  rw [len, show taggers t 1 = t.parties from if_neg (by omega)]
  refine Gives.bind ((give_rule (a := A) b fun j hj => ⟨(procs j hj).1, (procs j hj).2.2⟩).mono fun y m₁ z₁ ⟨armed, b₁, le, eq, tr, heard, after⟩ => ?_)
  have sh : m₁.shown = m.shown := by rw [eq]
  have word (j) (hj : j ∈ t.parties \ G.corrupt) : y j = .nothing ∧ j ∈ m₁.missed ∨ y j = said j := (heard j hj).imp_right fun q => by rw [q.1]; dsimp only; rw [tk j hj]; rfl
  rw [opening, if_pos len, Record.dealt]
  split_ifs with hne
  · have := sorted_sound (ρ := t.committee) (m := m₁) (due := fun j x => ∃ b u v, x = .deal b u v ∧ u.length = (places t j).length ∧ v.length = (partners t j).length)
      (Subset.refl t.parties) fun j hj => (word j hj).imp_right fun q => .inr (by rw [q]; exact ⟨⟨_, _, _, rfl, by simp, by simp⟩, nofun, nofun⟩)
    refine Gives.pure ⟨b₁, .inr ⟨fun q => ⟨tr ▸ q.1, sh ▸ q.2⟩, ?_⟩⟩
    show True' t _ m₁
    rw [True', this.2]; exact this.1
  have got (j) (hj : j ∈ t.parties \ G.corrupt) : y j = said j ∧ proc z₁ j (c j) = some (B j) := by
    have ne := (sorted_none hne (mem_sdiff.1 hj).1).1
    refine ⟨(word j hj).resolve_left fun q => ne q.1, ((after j hj).resolve_left fun q => ne q.1).trans ?_⟩
    dsimp only; rw [tk j hj]; rfl
  refine Gives.map (salted_rule fun a z₂ f => ?_)
  have held (j) (hj : j ∈ t.parties \ G.corrupt) : (j, c j) ∈ m₁.procs ∧ proc z₂ j (c j) = some (B j) :=
    ⟨le.1 (procs j hj).1, free_proc b₁ f (le.1 (procs j hj).1) (mem_sdiff.1 hj).2 (got j hj).2⟩
  have b₂ := base_steady.free f b₁
  refine ⟨⟨b₂.pub, b₂.bad, b₂.st, b₂.kept⟩, .inr ⟨fun q => ⟨fun u hu => ?_, sh ▸ q.2⟩, rfl, fun h' v st form => ?_, fun j _ => (if_pos len).symm, fun i hi u k e' m' => ?_,
    fun e' => absurd (len.symm.trans e') (by decide)⟩⟩
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine fun j hj => ⟨(held j hj).1, B j, _, s' j, (held j hj).2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      all_goals simp only [(got j hj).1, said, if_pos (mem_sdiff.1 hj).1]
      all_goals rfl
    · exact q.1 u (tr ▸ f.trace ▸ hu)
  · have r' := st.rounds
    dsimp only at r'
    rw [rounds] at r'
    have ow (j) : own w t h' { e with old := h.th } j = ⟨streams w j h.rid, 0, 0⟩ := by
      have : t.receives 0 0 0 = 0 := by
        by_cases q : t.slots = 0
        · rw [Task.receives, if_pos q, if_neg (by decide)]
        · rw [Task.receives, if_neg q]
          exact funext fun _ => funext fun _ => funext fun _ => ite_self _
      simp only [own, r', st.rid, List.dropLast_concat, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      rw [if_neg (by omega)]; exact congrArg (⟨_, ·, _⟩ : _ → PartyState G) this
    have msg (j) (hj : j ∈ t.parties \ G.corrupt) : (match y j with | .deal b .. => if j ∈ t.parties then b else {} | _ => ({} : Message G)) = (s' j).body ⟨streams w j h.rid, 0, 0⟩ := by
      simp only [(got j hj).1, said, if_pos (mem_sdiff.1 hj).1]
    have pt : h'.past.tail = [] := (st.past (by show h.log.rounds ≠ []; rw [rounds]; nofun)).trans past
    refine ⟨by rw [r']; rfl, by rw [r']; rfl, st.salt ▸ formed_step (fun n x n1 hx => ?_) st.rounds form, fun j hj => ?_, fun j hj n x u k n1 hx e' => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · change h.log.rounds[n]? = _ at hx
      rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    · rw [show h'.log.rounds.length = 2 by rw [r']; rfl, show taggers t 2 = t.parties from if_neg (by omega)] at hj
      refine ⟨(held j hj).1, B j, (held j hj).2, rfl, rfl, rfl, (congrFun st.nonces j).symm, st.rid.symm, first.symm, rfl, pt.symm, fun _ => rfl, (procs j hj).2.1,
        _, s' j, k' j, rfl, rfl, by rw [pt]; rfl, (ow j).symm, ?_, rfl, _, by rw [r']; rfl, ?_⟩
      · rw [st.gots.1]; exact gots ▸ (go j).1
      · exact congrArg (fun x => some (s' j, x)) (msg j hj).symm
    · obtain rfl : n = 1 := by
        have := (List.getElem?_eq_some_iff.1 hx).1
        rw [r'] at this; simp at this; omega
      rw [r'] at hx; cases hx
      rw [st.gots.2, show ({ h with seeds := _, keys := _, no := _, salt := _ } : Record G).log.gots = [({}, 0)] from gots] at e'
      cases (go j).1.symm.trans e'
      rw [ow]; exact msg j hj
    · rw [st.seeds, st.nonces, first]; simp only [(got j hj).1, said]
    · rw [st.keys, st.rid]; simp only [(got j hj).1, said]
  · cases (go i).1.symm.trans (gots ▸ e')
    rw [(go i).2 (by simp)] at m'; cases m'
end MoulinMajority.Sealed.Identify.Sure
