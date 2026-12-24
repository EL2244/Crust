import MoulinMajority.Sealed.Identify.Proof.SureFirst
/-! # A sealed round before the commit point -/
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
variable {x : Party G → Input G V} {s : Outgoing G (PartyState G)} {i j : Party G} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
theorem locks (hb : t.Batch) (hj : j ∈ t.parties) {γ} (u : (t.plan.party t j).after γ = .send s k) : s.step = .commit ↔ γ.length = lock t := by
  have := (shape hb hj u).2.2.2.2.1
  revert this; cases s.step <;> simp
theorem taggers_early {n} (u : n ≤ lock t) : taggers t n = t.parties := if_neg (by unfold lock at u; split_ifs at u <;> omega)
/-- What party j holds after the last reply of the record. -/
def ownNext (w : World D) (t : Task G) (h : Record G) (e : Seat G) (j : Party G) : PartyState G :=
  own w t { h with log.rounds := h.log.rounds ++ [(fun _ => {}, {})] } e j
theorem own_next {h' e' y'} (u : Step h h' e e' y') : own w t h' e' j = ownNext w t h e j := by
  simp only [ownNext, own, u.rounds, u.rid, u.salt, u.source, u.first, List.dropLast_concat, List.length_append, List.length_singleton]
/-- A waiting process takes the last reply of the record: it complains of a corrupt party, or seals its next message and waits again. -/
theorem takes (hG : G.Ok) (hb : t.Batch) (tied : Tied w t h e c m z) (few : h.log.rounds.length ≤ lock t) (hj : j ∈ t.parties \ G.corrupt) {a} (wa : Waits w t h e j a)
    {y} (valid : Valid w t h e j y) (go : (t.plan.party t j).after h.log.gots = .send s k) {last : Bool} (hlast : last = true ↔ j ∉ t.signers ∧ s.step = .commit) (armed) :
    (∃ i ∈ t.parties.erase j ∩ G.corrupt, ∃ a', took w armed j a y = some (.complaint i, a')) ∨ ∃ a', took w armed j a y = some (closed w .view h.th t.parties last j
      (List.ofFn (D.wire.code t j h.past (inner w j a (s.body (ownNext w t h e j)) s.echo h.th))), a') ∧ a'.live = !last ∧ a'.t = t ∧ a'.th = h.th ∧ a'.waits ∧
      a'.depth = h.log.rounds.length ∧ ∀ h' y', Step h h' e { e with old := h.th } y' → y'.1 j = s.body (ownNext w t h e j) → last = false →
        Waits w t h' { e with old := h.th } j (aged a a') := by
  obtain ⟨l, y₀, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left fun u => by simpa [u] using tied.two
  have len : h.log.rounds.length = l.length + 1 := by simp [el]
  have two := tied.two
  have ne : l ≠ [] := fun u => by rw [u] at len; simp at len; omega
  obtain ⟨p₁, p₂⟩ := past_last el ne
  obtain ⟨b, u, k₀, mem, party, tr, ow, was, wait, y₁, hy₁, head⟩ := wa.batch
  obtain ⟨y₂, hy₂, tags, sum, list, rfl, hl, hs, ht, ok⟩ := valid
  simp only [el, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hy₁ hy₂
  subst hy₁ hy₂
  have hp := (mem_sdiff.1 hj).1
  have f := tied.formed l.length y₀ (List.length_pos_iff.2 ne) (by simp [el])
  have dl : h.log.gots.dropLast = heardOf (l.map (·.2.broadcast)) := by rw [gots_drop, el, List.dropLast_concat]
  have pl : h.past.tail.length + 1 = l.length := by rw [← p₂]; conv_rhs => rw [p₁]
                                                    rfl
  have dep : a.depth = l.length := by simp only [Proc.depth, mem, wa.past, pl, Option.isSome_some, if_true]
  have tg : taggers t (h.log.rounds.length - 1) = t.parties := taggers_early (by omega)
  have listed (i) (hi : i ∈ t.parties) : y₀.2.broadcast.list i = (y₀.1 i).entry i := by rw [f.1]; simp [replyTo, hi]
  have next : k₀ y₀.2.broadcast y₀.2.broadcast.list = .send s k := by
    have : h.log.gots = h.log.gots.dropLast ++ [(y₀.2.broadcast, y₀.2.broadcast.list)] := by simp [RoundLog.gots, el]
    rw [this, PartySteps.after_append, was] at go
    exact (PartySteps.after_nil _).symm.trans go
  have gr : grown w j a b y₀.2.broadcast (y₀.2.priv j).received = ownNext w t h e j := by
    have st : Step h { h with log.rounds := h.log.rounds ++ [y₀] } e { e with old := h.th } y₀ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← own_next st, own_step st el]
    simp only [grown, tr, ow, List.length_append, List.length_singleton, pl, wa.task, wa.source, wa.first, wa.rid, two, true_and]
    congr 1
    by_cases one : l.length = 1
    · simp only [one, true_and, f.2.2.2.2.1 (by simp [el, one]), own, len]; simp
    · simp only [one, false_and, if_false, own, show 3 ≤ h.log.rounds.length by omega, true_and]
  have sh := shape hb hp was
  have tg₁ : taggers a.t a.depth = t.parties := by rw [wa.task]; exact taggers_early (by omega)
  have tg₂ : taggers a.t (a.depth + 1) = t.parties := by rw [wa.task]; exact taggers_early (by omega)
  rcases took_next (w := w) (armed := armed) (tags := tags) (sum := sum) (list := list) (handed := (y₀.2.priv j).received) (th := h.th) (last := last) wa.live mem wa.phases party
    (by rw [tr, wa.task]) (by rw [tr, dep, ← pl]; exact List.length_append) (by rw [wa.task]; exact hb.tries) wait head sh.2.1 (listed j hp)
    (fun i hi n => by
      have pi := sh.1 (mem_of_mem_erase hi)
      obtain ⟨u', k', was'⟩ := follows hG hb (dl ▸ was) i
      have hi' := mem_sdiff.2 ⟨pi, n⟩
      rw [ok i hi' u' k' (dl ▸ was') (echo_mine hG hb (dl ▸ was) was' hp (mem_of_mem_erase hi))
        (mem_erase.2 ⟨(mem_erase.1 hi).1.symm, echo_signer hG hb (dl ▸ was) hp hi⟩), wa.th, listed i pi,
        tied.sent i hi' l.length y₀ u' k' (List.length_pos_iff.2 ne) (by simp [el]) (by rw [← was', ← dl]; simp [RoundLog.gots, el]), entry_same hG hb was'])
    hl (by rw [hs, tg, tg₁, wa.th, dep]; simp only [len, Nat.add_right_cancel_iff (n := 1) (k := 1)]) (by rw [f.2.1]) (by rw [ht, tg, tg₁, wa.th]) next
    (by rw [wa.task]; exact hlast) with ⟨i, hi, a', q⟩ | q
  · exact .inl ⟨i, inter_subset_inter (erase_subset_erase _ sh.1) (Subset.refl _) hi, a', q⟩
  have pa : y₀.2.broadcast :: a.past = h.past := by rw [wa.past, ← p₁]
  refine .inr ⟨nexted w j a b y₀.2.broadcast (y₀.2.priv j).received h.th s k last, by rw [q, tg₂, gr, wa.task, pa], rfl, wa.task, rfl, by simp [Proc.waits, nexted, wa.phases],
    by simp only [Proc.depth, nexted, wa.past, pl, len, Option.isSome_some, if_true, List.length_cons],
    fun h' y' st ey lf => ?_⟩
  have pt := st.past (by simp [el])
  refine ⟨by simp [aged, nexted, lf], wa.task, wa.source, wa.nonce.trans (by rw [st.nonces]), wa.rid.trans st.rid.symm, wa.first, rfl, by rw [pt]; exact pa, wa.phases,
    wa.admits, _, s, k, rfl, party, ?_, gr.trans (own_next st).symm, by rw [st.gots.1]; exact go, rfl, y', by simp [st.rounds], by rw [ey, ← gr]; rfl⟩
  show (⟨a.t, y₀.2.broadcast :: b.transcript.past⟩ : Transcript G) = _
  rw [pt, tr, wa.task]; conv_rhs => rw [p₁]
  rfl
end MoulinMajority.Sealed.Identify.Sure
