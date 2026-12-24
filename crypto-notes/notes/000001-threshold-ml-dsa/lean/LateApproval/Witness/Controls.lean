import LateApproval.Witness.Gates
import LateApproval.Proof.Honest.ThreeSigns
import LateApproval.Witness.Play
import MoulinTables.Witness.Signs

/-! # Controls in three rounds: gates with one rule less

The adversary runs the code of the honest coordinator, and its applications approve nothing, or something else. Behind a gate with one rule less, at one point
under a chosen constant hash, a position passes and gives a signature on a message that is not approved. Behind the true gate no position on it passes. Validity
alone does not part the gates, since a constant hash lets anyone sign. No chance beside a random oracle is stated. -/
noncomputable section
namespace LateApproval.Three.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinTables
open MoulinTables.Witness (large small rows_sign runs_met around_eq)
open MoulinCores (Valid)
open LateApproval.Witness (unapproved)
variable {p : Profile} {α : Type} (C C' : Finset p.Party)

/-- A run behind the gate with the rule `W`. -/
def runBy (Q : ℕ) (W : Gate p → p.Party → Name → Prop) (H : Bytes → Out) (key : Key) (A : Late p α) : PMF (((α × Gate p) × Book p) × Vault p) :=
  fixed H ((around C C' Q (door.gatedBy W A)).serve (keeper key) {})
/-- With the true rule this is the run behind the gate. -/
theorem runBy_waits (Q H key) (A : Late p α) : runBy C C' Q Gate.Waits H key A = run C C' Q H key A := by rw [runBy, door.gatedBy_waits, run]
/-- Under some cap, choices, key and hash, the honest coordinator with the applications `app` has a position pass through the gate with the rule `W`, and gets a
signature on `msg`, which is not approved. Behind the true gate no notion excuses the message, so no position of a list on it passes. -/
def Breaks (W : Gate p → p.Party → Name → Prop) (app : Adversary p Outcome → Late p Outcome) (msg msg' : Bytes) : Prop :=
  ∃ (Q : ℕ) (v : Choices p) (key : Key) (H : Bytes → Out), Runs C Q v key ∧ let A := app (coordinate C v msg msg')
    (∃ r ∈ (runBy C C' Q W H key A).support, Released r.1.2 msg ∧ ¬ r.1.1.2.Approved C msg ∧ ∃ x ∈ r.1.1.1.first, ∃ σ ∈ x.sig, Valid H key.pub.pk msg σ) ∧
    ∀ r ∈ (run C C' Q H key A).support, ∀ ν, ¬ Excused C r.1.2 r.1.1.2 msg ν
/-- **Behind the true gate each released message is approved,** whatever the adversary does. So the first half of `Breaks` fails there. -/
theorem true_gate (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (Q H key) (A : Late p α) (msg) :
    ∀ r ∈ (runBy C C' Q Gate.Waits H key A).support, Released r.1.2 msg → r.1.1.2.Approved C msg := by
  intro r hr rel
  rw [runBy_waits] at hr
  obtain ⟨kept, late⟩ := Ends.fixed (Ends.served (orders p C C' _ _ _ ok hC hf) _ _) _ r hr
  exact kept.2 _ (late _ rel)

theorem breaks (hp : p ∈ [large, small]) (hC : C ⊆ C') (hf : #C' ≤ p.f) {W app} {msg : Bytes} (msg' : Bytes) (P : Approval p → Prop)
    (no : p.Ok → ∀ G : Gate p, (∀ a ∈ G.given, P a) → ¬ G.Approved C msg)
    (pass : ∀ A, Prod.fst <$> door.gatedBy W (app A) = A) (other : ∀ W A, Leaves (fun r => ∀ a ∈ r.2.given, P a) (door.gatedBy W (app A))) :
    Breaks C C' W app msg msg' := by
  obtain ⟨S, hS⟩ := (runs_met p hp).2.2.1
  obtain ⟨v, s, out, -, -, -, -, runs, e, he, x, hx, -, -, -, ⟨-, -, y, z, j, -, -, -, sig, valid⟩, -⟩ :=
    rows_sign p hp C C' S S 2 11 0 0 msg msg' hC hf hS hS (by norm_num) (by norm_num) le_rfl
  have rel : Released e.1.2 msg := by
    rw [honestRun, ← run_prompt] at he
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
    exact ((signsLate p C C' 2 v _ _ msg msg' runs hC hf t ht).2.1 .released).1 (Option.ne_none_iff_exists'.2 ⟨x, hx⟩)
  refine ⟨2, v, (0, s), fun _ => out, runs, ?_, fun r hr ν => ?_⟩
  · rw [honestRun, ← pass (coordinate ..), around_eq, serve_map, serve_map, Threshold.Witness.fixed_map, ← around_eq] at he
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
    exact ⟨r, hr, rel, no runs.1 _ (Ends.fixed (Ends.served (Ends.served (other W _) _ _) _ _) _ r hr), x, hx, _, sig, valid⟩
  · have a := no runs.1 _ (Ends.fixed (Ends.served (Ends.served (door.gatedBy_waits _ ▸ other Gate.Waits _) _ _) _ _) _ r hr)
    obtain ⟨kept, rel⟩ := Ends.fixed (Ends.served (orders p C C' _ _ _ runs.1 hC hf) _ _) _ r hr
    cases ν with
    | released => exact fun h => a (kept.2 _ (rel _ h))
    | signedLate => exact fun h => a (kept.2 _ h)
    | approved => exact a

/-- **The gate is needed.** If no request waits, a message is released with no approval at all. -/
theorem gate_needed : ∀ p ∈ [large, small], ∀ (C C' : Finset p.Party) (msg msg' : Bytes), C ⊆ C' → #C' ≤ p.f →
    Breaks C C' Gate.Never silent msg msg' := fun _ hp C C' msg msg' hC hf =>
  breaks C C' hp hC hf msg' (·.msg ≠ msg) (fun ok _ => unapproved ok.overlap ((card_le_card hC).trans hf)) door.silent_passes
    fun _ A => Ends.mono (door.silent_given A) fun _ e => by simp [e]
/-- **The test on the message is needed.** If an approval counts for its list whatever message it names, approvals of `m` let another message out. -/
theorem message_needed : ∀ p ∈ [large, small], ∀ (C C' : Finset p.Party) (msg msg' m : Bytes), C ⊆ C' → #C' ≤ p.f → m ≠ msg →
    Breaks C C' Gate.AnyMessage (door.promptBy fun j l => ⟨j, l, m⟩) msg msg' := fun _ hp C C' msg msg' m hC hf ne =>
  breaks C C' hp hC hf msg' (·.msg ≠ msg) (fun ok _ => unapproved ok.overlap ((card_le_card hC).trans hf))
    (door.promptBy_passes (fun _ _ _ e ⟨_, h, _⟩ => by simp [e] at h) fun _ _ _ _ e g ⟨_, h, no⟩ => by
      obtain rfl := Option.some.inj (e.symm.trans h); exact no m g) fun _ => door.promptBy_given fun _ _ => ne
/-- **The test on the party is needed.** If the approval of any party counts, the approvals of one corrupt party let the message out. -/
theorem party_needed : ∀ p ∈ [large, small], ∀ (C C' : Finset p.Party) (msg msg' : Bytes) (j₀ : p.Party), C ⊆ C' → #C' ≤ p.f → j₀ ∈ C →
    Breaks C C' Gate.AnyParty (door.promptBy fun _ l => ⟨j₀, l, l.msg⟩) msg msg' := fun p hp C C' msg msg' j₀ hC hf hj =>
  breaks C C' hp hC hf msg' (·.party = j₀) (fun ok G h ⟨l, _, sub, card, all⟩ => by
      have a := card_le_card sub
      have b := le_card_sdiff C l.signers
      have c := card_le_card hC
      have d := ok.overlap
      obtain ⟨j, hj'⟩ := card_pos.1 (show 0 < #(l.signers \ C) by omega)
      have e : j = j₀ := h _ (all j hj')
      exact (mem_sdiff.1 hj').2 (e ▸ hj))
    (door.promptBy_passes (fun _ _ _ e ⟨_, h, _⟩ => by simp [e] at h) fun _ _ _ _ e g ⟨_, h, no⟩ => by
      obtain rfl := Option.some.inj (e.symm.trans h); exact no j₀ g) fun _ => door.promptBy_given fun _ _ => rfl
/-- **The test on the list is needed for the letter of `approved`,** which names one list. If an approval of the message for any list counts, and each signer approves the true
message for a list of its own, the message comes out and is not approved in the sense of the notion. -/
theorem list_alone : ∀ p ∈ [large, small], ∀ (C C' : Finset p.Party) (msg msg' : Bytes), C ⊆ C' → #C' ≤ p.f →
    Breaks C C' Gate.AnyList (door.promptBy fun j l => ⟨j, { l with coin := j.val }, l.msg⟩) msg msg' := fun p hp C C' msg msg' hC hf =>
  breaks C C' hp hC hf msg' (fun a => a.list.coin = a.party.val) (fun ok G h ⟨l, _, sub, card, all⟩ => by
      have b := le_card_sdiff C l.signers
      have c := card_le_card hC
      have d : p.f + 2 ≤ p.T := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide
      obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.1 (show 1 < #(l.signers \ C) by omega)
      exact ne (Fin.ext ((h _ (all i hi)).symm.trans (h _ (all j hj)))))
    (door.promptBy_passes (fun _ _ _ e ⟨_, h, _⟩ => by simp [e] at h) fun _ j _ l e g ⟨_, h, no⟩ => by
      obtain rfl := Option.some.inj (e.symm.trans h); exact no { l with coin := j.val } g) fun _ => door.promptBy_given fun _ _ => rfl

section
variable {X X' σ : Type} {R : X → Type} {R' : X' → Type}
/-- `Door.keeps`, for a changed gate. -/
theorem keepsBy (d : Door p R) (W : Gate p → p.Party → Name → Prop) {I : Gate p → σ → Prop} {h : (x : Bytes ⊕ X) → σ → Prog X' R' (Two (fun _ => Out) R x × σ)}
    (hash : ∀ z G s, I G s → Leaves (fun r => I G r.2) (h (.inl z) s))
    (give : ∀ a G s, I G s → I { G with given := insert a G.given } s)
    (move : ∀ x G s, I G s → (∀ y ∈ d.opens x, ¬ W G y.1 y.2.1) → Leaves (fun r => I (G.join (d.joins x r.1)) r.2) (h (.inr x) s))
    (A : Announcer p R α) {G : Gate p} {s : σ} (i : I G s) : Leaves (fun r => I r.1.2 r.2) ((A.serve (d.stepBy W) G).serve h s) := by
  induction A using Prog.induction_do generalizing G s with
  | hp a => exact i
  | hs β l k ih => exact fun b => ih b i
  | hc x k ih =>
    rw [serve_seq, serve_call, serve_seq]
    rcases x with z | x | a
    · simp only [Door.stepBy, Door.step, serve_map, serve_call, bind_map_left]
      exact Ends.after (hash z G s i) fun r e => ih _ e
    · by_cases w : ∀ y ∈ d.opens x, ¬ W G y.1 y.2.1
      · rw [d.stepBy_open w]
        simp only [serve_map, serve_call, bind_map_left]
        exact Ends.after (move x G s i w) fun r e => ih _ e
      · push Not at w
        obtain ⟨y, e, w⟩ := w
        have : d.stepBy W (.inr (.inl x)) G = pure (y.2.2, G) := by
          simp only [Door.stepBy]
          rw [show d.opens x = some y from e, Option.filter_some, if_pos (by simpa using w)]; rfl
        rw [this]
        exact ih _ i
    · exact ih _ (give a G s i)
end
/-- The gate in which an approval counts for all lists. -/
def wide (G : Gate p) : Gate p := { G with given := {a | ∃ l', (⟨a.party, l', a.msg⟩ : Approval p) ∈ G.given} }
theorem wide_join (G : Gate p) (x) : wide (G.join x) = (wide G).join x := by rcases x with _ | ⟨j, l⟩ <;> rfl
/-- **With no test on the list,** all honest members of a set of T preparers have still approved each released message, each for some list. -/
theorem list_spared (Q : ℕ) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (A : Late p α) :
    Leaves (fun r => ∀ msg, Released r.2 msg → ∃ S ⊆ p.preparers, #S = p.T ∧ ∀ j ∈ S \ C, ∃ l, ⟨j, l, msg⟩ ∈ r.1.2.given)
      (around C C' Q (door.gatedBy Gate.AnyList A)) := by
  have held : Leaves (fun r => Held (wide r.1.2) r.2) (around C C' Q (door.gatedBy Gate.AnyList A)) := by
    unfold MoulinTables.around Door.gatedBy
    refine keepsBy door Gate.AnyList (I := fun G B => Held (wide G) B) ?_ ?_ ?_ A (.first rfl rfl)
    · exact fun _ _ _ i => Ends.fmap _ fun _ => i
    · exact fun a G B i => ⟨i.lists, i.sized, fun j v e o => let ⟨l, h⟩ := i.given j v e o; ⟨l, .inr h⟩⟩
    · intro x G B i w
      simp only [wide_join]
      exact i.step C' x fun y hy ⟨l, a, b⟩ => w y hy ⟨l, a, fun l' g => b ⟨l', g⟩⟩
  refine Ends.mono (Ends.and held (released_late ok hC hf _)) fun r ⟨h, late⟩ msg rel => ?_
  obtain ⟨l, -, sub, card, all⟩ := (h.kept (C := C)).2 msg (late msg rel)
  exact ⟨l.signers, sub, card, fun j hj => all j hj⟩

/-- The premises of `stronger` are met on both rows. -/
theorem stronger_met : ∀ p ∈ [large, small], ∀ C C' : Finset p.Party, C ⊆ C' → #C' ≤ p.f →
    p.Ok ∧ ∃ v : Choices p, ∀ key : Key, MoulinTables.KeyTest key.2 → Runs C 16 v key := fun p hp C C' hC hf => by
  obtain ⟨-, -, ⟨S, hS⟩, met⟩ := runs_met p hp
  obtain ⟨v, -, -, -, -, -, -, ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩, -⟩ := met C C' S S 16 11 0 hC hf hS hS (by norm_num) le_rfl
  exact ⟨a1, v, fun _ test => ⟨a1, a2, a3, a4, a5, a6, a7, a8, test⟩⟩

end LateApproval.Three.Witness
