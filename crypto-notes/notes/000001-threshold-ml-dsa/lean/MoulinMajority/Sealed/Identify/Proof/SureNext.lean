import MoulinMajority.Sealed.Identify.Proof.SureTakes
/-! # The rounds up to the commit point -/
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
open MoulinMajority.Packed (heardOf)
variable {x : Party G → Input G V} {s : Outgoing G (PartyState G)} {i : Party G} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {key : KeyInfo}
theorem true_early {f : Finding G} (u : f.Sound t.committee G.corrupt (G.corrupt ∪ m.missed) t.sortedParties) (v : f.misfit = none) : True' t f m := by
  rw [True', v]; exact u
/-- The rounds from round 3 on. -/
theorem next_rule (hG : G.Ok) (hb : t.Batch) (reads : Reads D dec) (hi : i ∈ t.signers) (go : (t.plan.party t i).after h.log.gots = .send s k) (b : Base w z)
    (tied : Tied w t h e c m z) (valid : ∀ j ∈ taggers t h.log.rounds.length \ G.corrupt, Valid w t h e j (x j)) :
    Gives w.o (give (taggers t h.log.rounds.length) false c x >>= opening dec t c s h) m z (Round w t h e c m z) := by
  have two := tied.two
  have few : h.log.rounds.length ≤ lock t := length_gots h ▸ (shape hb (signers_sub hi) go).2.2.2.1
  have tg := taggers_early few
  have procs := tied.procs
  rw [tg] at valid procs
  haveI : Nonempty (Proc G) := ⟨{ t := t, source := (0, 0), nonce := 0 }⟩
  haveI : Nonempty (Inner G) := ⟨({}, fun _ => none, 0)⟩
  choose! a ha wa using fun j hj => (procs j hj).2
  choose u κ hu using fun j => gots_as_heard h ▸ follows hG hb (gots_as_heard h ▸ go) j
  obtain ⟨last, lk, op⟩ : ∃ last : Party G → Prop, (∀ j, last j ↔ j ∉ t.signers ∧ h.log.rounds.length = lock t) ∧
      ∀ y, opening (D := D) dec t c s h y = (·.map id (h, ·)) <$> h.opened dec t t.parties last c y :=
    by
      refine ⟨_, fun j => ?_, fun y => by rw [opening, if_neg (by omega), tg]⟩
      refine and_congr_right fun _ => ?_
      rw [← length_gots, ← locks hb (signers_sub hi) go]; cases s.step <;> simp
  have hlast (j) (hj : j ∈ t.parties) : decide (last j) = true ↔ j ∉ t.signers ∧ (u j).step = .commit := by
    rw [decide_eq_true_iff, locks hb hj (hu j), length_gots, lk]
  let B (j : Party G) := inner w j (a j) ((u j).body (ownNext w t h e j)) (u j).echo h.th
  obtain ⟨L, hL⟩ : ∃ L, h.log.rounds.map (·.2.broadcast) = {} :: L := by
    have := tied.head
    rcases q : h.log.rounds with _ | ⟨y, l⟩ <;> rw [q] at this <;> cases this
    exact ⟨_, rfl⟩
  have pL : L.reverse = h.past := by rw [Record.past, List.map_tail, hL, List.tail_cons]
  have nL : L ≠ [] := fun q => by have := congrArg List.length hL; simp [q] at this; omega
  choose! Y hY hY' using fun j (hj : j ∈ t.parties \ G.corrupt) => legible hb reads (mem_sdiff.1 hj).1 nL (by rw [← hL, ← gots_as_heard]; exact hu j) (ownNext w t h e j)
    (seeds w j (a j).source (a j).first) (B j).2.2 fun n => if_neg n
  rw [pL] at hY
  rw [tg]
  refine Gives.bind ((give_rule b fun j hj => ⟨(procs j hj).1, ha j hj⟩).mono fun y m₁ z₁ ⟨armed, b₁, le, em', tr, heard, pr⟩ => ?_)
  have tk (j) (hj : j ∈ t.parties \ G.corrupt) := takes hG hb tied few hj (wa j hj) (valid j hj) (hu j) (hlast j (mem_sdiff.1 hj).1) (armed j)
  have held (j) (hj : j ∈ t.parties \ G.corrupt) : (j, c j) ∈ m₁.procs := le.1 (procs j hj).1
  have sealed (j) (hj : j ∈ t.parties \ G.corrupt) (q : y j = closed w .view h.th t.parties (decide (last j)) j (List.ofFn (D.wire.code t j h.past (B j)))) :
      ∃ a', proc z₁ j (c j) = some (aged (a j) a') ∧ a'.live = !decide (last j) ∧ a'.t = t ∧ a'.th = h.th ∧ a'.waits ∧ a'.depth = h.log.rounds.length ∧
        ∀ h' y', Step h h' e { e with old := h.th } y' → y'.1 j = (u j).body (ownNext w t h e j) → decide (last j) = false →
          Waits w t h' { e with old := h.th } j (aged (a j) a') := by
    have ne : y j ≠ .nothing := by rw [q]; nofun
    rcases tk j hj with ⟨i, -, a', r⟩ | ⟨a', r, r'⟩
    · have := ((heard j hj).resolve_left fun v => ne v.1).1
      dsimp only at this
      rw [r, q] at this; cases this
    · exact ⟨a', by simpa only [r, Option.elim_some] using (pr j hj).resolve_left fun v => ne v.1, r'⟩
  rw [op]
  refine Gives.map (((opened_rule (b := B) (y := Y) (ρ := t.committee) b₁ (Subset.refl _) (fun j hj => ?_) hY).and
    (spares_opened (Subset.refl _) m₁ z₁ b₁)).mono fun r m₂ z₂ ⟨p, b₂, le₂, _, q⟩ => ⟨b₂, p.imp_right fun p => ⟨fun v => ?_, ?_⟩⟩)
  · rcases heard j hj with v | ⟨v, -⟩
    · exact .inl v
    rcases tk j hj with ⟨i, hi, a', r⟩ | ⟨a', r, -⟩
    · exact .inr (.inl ⟨i, hi, by rw [v]; dsimp only; rw [r]; rfl⟩)
    have q : y j = closed w .view h.th t.parties (decide (last j)) j (List.ofFn (D.wire.code t j h.past (B j))) := by rw [v]; dsimp only; rw [r]; rfl
    obtain ⟨a', p, l₁, l₂, l₃, l₄, l₅, -⟩ := sealed j hj q
    refine .inr (.inr ⟨q, by rw [List.length_ofFn]; exact D.wire.fits .., fun n => ⟨rfl, held j hj, _, p, ?_, l₄, ?_, l₃, ?_⟩⟩)
    · exact l₁.trans (by rw [decide_eq_false n]; rfl)
    · exact l₅ ▸ two
    · exact show taggers a'.t a'.depth = _ by rw [l₂, l₅, tg]
  · rw [Traced, (q rfl).1, (q rfl).2, tr, em']; exact v
  rcases r with f | f
  · exact true_early p.1 p.2
  obtain ⟨rfl, ep, p⟩ := p
  show h.log = h.log ∧ Opened w t h e c f m₂ z₂
  have msg {h' v} (st : Step h h' e { e with old := h.th } (fun j => (f j).1.1, v)) (j) (hj : j ∈ t.parties \ G.corrupt) : (f j).1.1 = (u j).body (ownNext w t h e j) := by
    rw [(p j hj).2, ← own_next st, ← st.rid, ← st.salt]
    exact read_back hb (shape hb (mem_sdiff.1 hj).1 (hu j)).2.2.2.2.2 (by simp [st.rounds]; omega) (by rw [own_next st]; exact (hY' j hj).1)
      (by rw [own_next st, (hY' j hj).2.1, (wa j hj).source, (wa j hj).first])
  obtain ⟨l, y₀, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left fun u => by simp [u] at two
  refine ⟨rfl, fun h' v st fm => ⟨by simp [st.rounds]; omega, by rw [st.rounds, List.head?_append, tied.head]; rfl,
    st.salt ▸ formed_step tied.formed st.rounds fm, fun j hj => ?_, fun j hj n y' u' k' n1 hy g => ?_, fun j hj => ?_, fun j hj => ?_⟩,
    fun j hj => by rw [(p j hj).2, if_neg (by omega)], fun j hj u' k' g ec i hi => ?_, fun three y' hy' => ⟨?_, tied.seeds, fun j hj k hk => ?_⟩⟩
  · have n : h'.log.rounds.length = h.log.rounds.length + 1 := by simp [st.rounds]
    have hj' : j ∈ t.parties \ G.corrupt := sdiff_subset_sdiff (by unfold taggers; split_ifs; exacts [signers_sub, Subset.refl _]) (Subset.refl _) hj
    obtain ⟨a', q, -, -, -, -, -, wt⟩ := sealed j hj' (p j hj').1
    refine ⟨ep ▸ held j hj', _, q, wt h' _ st (msg st j hj') (decide_eq_false fun n₀ => ((lk j).1 n₀).1 ?_)⟩
    have := ((lk j).1 n₀).2
    by_cases hk : t.slots = 0
    · exact signers_plain hk ▸ (mem_sdiff.1 hj').1
    · rw [n, this, lock, if_neg hk] at hj; exact (mem_sdiff.1 hj).1
  · rw [st.rounds] at hy
    rcases lt_trichotomy n h.log.rounds.length with o | rfl | o
    · rw [List.getElem?_append_left o] at hy
      rw [st.gots.2, List.take_append_of_le_length (by rw [length_gots]; omega)] at g
      rw [tied.sent j hj n y' u' k' n1 hy g, body_step hG hb st el n1 o g]
    · rw [List.getElem?_concat_length] at hy
      cases hy
      rw [st.gots.2, List.take_left' (length_gots h), hu j] at g
      cases g
      rw [own_next st]; exact msg st j hj
    · rw [List.getElem?_eq_none (by simp; omega)] at hy; cases hy
  · rw [st.seeds, st.nonces]; exact tied.seeds j hj
  · rw [st.keys, st.rid]; exact tied.keys j hj
  · cases (hu j).symm.trans g
    rw [msg (h' := { h with log.rounds := h.log.rounds ++ [(fun j => (f j).1.1, {})] }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ j hj, (p j hj).2]
    exact ((hY' j hj).2.2 i hi).trans (by simp only [B, inner, if_pos ec])
  · rw [el, List.getLast?_concat] at hy'; cases hy'
    have l2 : l.length = 2 := by simpa [el] using three
    exact ((tied.formed 2 y₀ (by omega) (by simp [el, ← l2])).2.2.2.2.2 (by simp [three])).2
  · have hj' : j ∈ t.parties \ G.corrupt := sdiff_subset_sdiff (fun _ v => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 v))) (Subset.refl _) hj
    rw [el, List.getLast?_concat] at hy'; cases hy'
    obtain ⟨y₁, y₂, rfl⟩ := List.length_eq_two.1 (show l.length = 2 by simpa [el] using three)
    have g := hu j
    rw [gots_as_heard, el] at g
    rw [(p j hj').2]
    dsimp only
    rw [(hY' j hj').2.1]
    dsimp only
    rw [audit_seeds hG hb g (mem_sdiff.1 hj).1 hk, (wa j hj').source, (wa j hj').first]; rfl
end MoulinMajority.Sealed.Identify.Sure
