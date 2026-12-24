import MoulinMajority.Witness.SigningOnBytes.Here
/-! # Starts of runs, over a set of states that the moves keep -/
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign.Falls
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Approvals MoulinMajority.ByteMove.Run.Gate
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.OnBytes (walk_of still_answer does_start WS ws_bind ws_get ws_need ws_down ws_hash ws_set ws_put ws_failure)
open MoulinMajority.ByteMove.Run.Ideal (mark code table code_view home_zero decode_short seats seats_length begun Fresh')

variable {σ : Type} {o : Oracles} {h : Bytes → Dig} (tab : Wires Tri × σ → Prop) (L : Low2 σ o h)
/-- The set tab of states is closed under the moves of plain runs. -/
structure Shut : Prop where
  committee : ∀ d y z z', tab z → L.Makes (.committee 0 d) z (some y) z' → tab z'
  start : ∀ j d y z z', (∀ parts, decodeParts d = some parts → parts.getD 1 [] ≠ [4]) → tab z → L.Makes (.start j d) z (some y) z' → tab z'
  reply : ∀ c a b y z z', (∀ l ∈ z.1.links[c]?, l.task.receivers = ∅) → tab z → L.Makes (.reply c a b) z (some y) z' → tab z'
  sign : ∀ c d y z z', tab z → L.Makes (.sign c d) z (some y) z' → tab z'
/-- The record d only keeps the books of the static proof. -/
def Rch (_ : Hosts Tri) (z : Wires Tri × σ) : Prop := tab z
variable {L tab} (sd : Shut tab L) {d d' : Hosts Tri} {z z' : Wires Tri × σ} {K : Bytes → Prop} {y : Bytes} {j : Sit}
include sd
theorem gate_roster {data} (r : Rch tab d z) (e : d.seen = [] ∧ d.committees = [] ∧ d.disk = [])
    (m : L.Makes (.committee 0 data) z (some []) z') : ∃ d', Rch tab d' z' ∧ Kept' K (hashOf h "cohort" [data]) [] d' ∧ d'.traces = d.traces :=
  ⟨{ d with committees := [(0, hashOf h "cohort" [data])] }, sd.committee _ _ _ _ r m, ⟨by simp [e.1], rfl, e.2.2⟩, rfl⟩
theorem gate_key {data b} (e : y = hashOf h "cohort" [data]) (r : Rch tab d z) (s : Kept' K y [] d)
    (m : L.Makes (.start j (encode (keyTask y))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K y [] d' ∧
      d'.traces = d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩] := by
  have dc : decodeParts (encode (keyTask y)) = some (keyTask y) := decode_short (by simp [keyTask]) (by
    simp only [keyTask, List.forall_mem_cons, e, hashOf_length]; decide)
  exact ⟨{ d with traces := d.traces ++ [⟨j, keyTask y, ⟨[], [], 0, 0, []⟩, y, true, true, 0, [], true⟩] },
    sd.start _ _ _ _ _ (fun p u => by cases dc.symm.trans u; exact (by decide : ([1] : Bytes) ≠ [4])) r m, s, rfl⟩
theorem gate_batch {r₀ : Report} {disk b} (l : y.length = 64 ∧ r₀.name.length = 64) (r : Rch tab d z) (s : Kept' K y disk d)
    (m : L.Makes (.start j (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t)))) z (some b) z') : ∃ d', Rch tab d' z' ∧ Kept' K y disk d' ∧
      d'.traces = d.traces ++ [⟨j, batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩] := by
  have dc : decodeParts (encode (batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t))) = some _ := decode_short (by simp [batchTask]) (by
    simp only [batchTask, List.forall_mem_cons, l.1, l.2, Approvals.keyOf, hashOf_length]; decide)
  exact ⟨{ d with traces := d.traces ++ [⟨j, batchTask y r₀.name (Approvals.keyOf o h r₀.rho r₀.t), r₀, y, false, false, 0, [], true⟩] },
    sd.start _ _ _ _ _ (fun p u => by cases dc.symm.trans u; exact (by decide : ([2] : Bytes) ≠ [4])) r m, s, rfl⟩
theorem gate_reply {c a b} (d') (r : Rch tab d z) (e : ∀ l ∈ z.1.links[c]?, l.task.receivers = ∅) (m : L.Makes (.reply c a b) z (some y) z') : Rch tab d' z' :=
  sd.reply _ _ _ _ _ _ e r m
omit sd in
theorem start_all {t : Task Tri} {parts} {Q : Hosts Tri → Prop} {τ : Sit → Trace Tri} {w : Wires Tri} {m : σ} {z : World Tri} {s : State Tri}
    (gate : ∀ j d x b x', Rch tab d x → Q d → L.Makes (.start j (encode parts)) x (some b) x' → ∃ d', Rch tab d' x' ∧ Q d' ∧ d'.traces = d.traces ++ [τ j])
    (r : Rch tab d (w, m)) (c : L.core m = (z, s)) (q : Q d) (nm : ∀ j, Names o h w j parts t) (room : t.attempts = 0 → 6 ≤ L.room m) (lz : z.runs.length ≤ 3)
    (ok : t.Ok) (all : t.parties = univ) (sh : ∀ j, (s.share t j).isSome) (cap : ∀ a ∈ z.runs, a.transcript.task.cap.1 ≠ t.cap.1) (cap' : t.cap.2 = 1) :
    ∃ (d' : Hosts Tri) (l : Sit → Link Tri) (m' : σ), Rch tab d' ({ w with links := w.links ++ seats.map l }, m') ∧
      L.core m' = ({ z with runs := z.runs ++ seats.map (begun t) }, s) ∧ Q d' ∧ d'.traces = d.traces ++ seats.map τ ∧
      ∀ j : Sit, Fresh' t parts (z.runs.length + j) j (l j) := by
  have one (j : Sit) (d : Hosts Tri) (A : List (Link Tri)) (B : List (PrepRun Tri)) (m) (lZ : B.length = j) (z0 : j.val = 0 → B = [])
      (r : Rch tab d ({ w with links := w.links ++ A }, m)) (c : L.core m = ({ z with runs := z.runs ++ B }, s)) (q : Q d)
      (room : t.attempts = 0 → 6 ≤ L.room m + 2 * j) :
      ∃ d' l m', Rch tab d' ({ w with links := w.links ++ (A ++ [l]) }, m') ∧ L.core m' = ({ z with runs := z.runs ++ (B ++ [begun t j]) }, s) ∧ Q d' ∧
        d'.traces = d.traces ++ [τ j] ∧ Fresh' t parts (z.runs.length + j) j l ∧ (t.attempts = 0 → 6 ≤ L.room m' + 2 * (j + 1)) := by
    have j3 : j.val < 3 := j.2
    have st : World.Starts { z with runs := z.runs ++ B } j t (s.share t j).isSome := ⟨ok, by simp [all, show Tri.corrupt = ∅ from rfl],
      by simp only [List.length_append]; show _ < 64; omega, sh j, fun ld => by
        rw [z0 (OnBytes.leads_zero all ld), List.append_nil, cap', List.countP_eq_zero.2 fun a m => by simp [cap a m]]; norm_num⟩
    obtain ⟨b, l, m', mv, e, kp, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, -, l12, l13, -⟩ := walks.2.1 _ o h L.toLow { w with links := w.links ++ A }
      m j parts t {} _ (nm j) (fun t0 => by have := room t0; omega) (c ▸ does_start st)
    obtain ⟨d', r', q', t'⟩ := gate j d _ b _ r q mv
    have c' : (L.core m).1.runs.length = z.runs.length + j := by simp [c, lZ]
    have c0 (t0 : t.attempts = 0) : t.candidates = 0 := by
      rcases t with ρ | ⟨S, key, ⟨K, kk, ww⟩⟩ | ⟨S, key, ρ⟩
      · rfl
      · exact absurd ok.2.2.2.1 (by simp only [Task.attempts] at t0; omega)
      · rfl
    refine ⟨d', l, m', by simpa only [List.append_assoc] using r', by simpa only [World.begun, List.append_assoc, begun] using e, q', t',
      ⟨l1, l2, l3, c' ▸ l4, c' ▸ l5, l6, l7, l8, l9, l10, l11, fun t0 => ⟨List.length_eq_zero_iff.1 (by simp [l13, c0 t0]), l12 t0⟩⟩, fun t0 => ?_⟩
    have := kp.1; have := room t0; rw [if_pos t0] at *; omega
  obtain ⟨d₀, l₀, m₀, r₀, c₀, q₀, t₀, f₀, n₀⟩ := one ⟨0, by decide⟩ d [] [] m rfl (fun _ => rfl) (by simpa using r) (by simpa using c) q room
  obtain ⟨d₁, l₁, m₁, r₁, c₁, q₁, t₁, f₁, n₁⟩ := one ⟨1, by decide⟩ d₀ _ _ m₀ rfl (by simp) r₀ c₀ q₀ n₀
  obtain ⟨d₂, l₂, m₂, r₂, c₂, q₂, t₂, f₂, -⟩ := one ⟨2, by decide⟩ d₁ _ _ m₁ rfl (by simp) r₁ c₁ q₁ n₁
  refine ⟨d₂, fun j => [l₀, l₁, l₂].getD j l₀, m₂, r₂, c₂, q₂, by rw [t₂, t₁, t₀]; simp only [List.append_assoc]; rfl, fun j => ?_⟩
  rcases j with ⟨_ | _ | _ | j, hj⟩; exacts [f₀, f₁, f₂, absurd hj (by show ¬ _ < 3; omega)]
end MoulinMajority.ByteMove.Run.Sign.Falls
