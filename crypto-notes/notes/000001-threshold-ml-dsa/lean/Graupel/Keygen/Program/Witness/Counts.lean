import MoulinUnaided.Proof.Played.ValuesCounts
/-! # The calls of a relayed session -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common Moulin.Engine MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Played
open MoulinUnaided.WireKeys (calls_mapM)
variable {G : Setup} {F : Face G} {Γ : Suite G} {c : MoulinUnaided.EngineWire.Move F Γ ⊕ Small Γ → Bool} {a b : ℕ}

/-- A session with n rounds of replies, if a start counts 0, a call of G counts b and any other move counts a at most. -/
theorem calls_session (ha : ∀ x, (c (.inl x)).toNat ≤ match x with | .start .. => 0 | .G _ => b | _ => a) (Φ : Wider Γ) (t o s ρ n v) :
    (session Φ t o s ρ n v).Calls c (((n + 1) * G.n + 1) * a + G.n * (n * (G.n + 1) + 4) * b) := by
  have len (S : Finset (Moulin.Engine.Party G)) : (S.sort (· ≤ ·)).length ≤ G.n := by
    rw [length_sort]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have len' : (crowd t).length ≤ G.n := crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)
  have one (x) : (Played.move x).Calls c _ := ⟨ha x, fun _ => trivial⟩
  have step (z i) : (round Φ t o F (ρ.lay t) z i).Calls c (G.n * a + G.n * (G.n * b + b)) := by
    refine (calls_turn (k := a) (fun _ _ => one _) len').bind fun _ => (calls_turn (fun _ j => ?_) (len _)).bind (b := 0) fun _ => trivial
    split
    · refine Prog.Calls.bind (b := 0) ?_ fun _ => .sample _ _
      rename_i m _ _
      cases m.echo
      exacts [trivial, ((calls_mapM (k := b) (fun _ => (one _).map) _).mono (Nat.mul_le_mul_right _ (len _))).bind fun _ => one _]
    · trivial
  have loop (l : List ℕ) (z) : (l.foldlM (round Φ t o F (ρ.lay t)) z).Calls c (l.length * (G.n * a + G.n * (G.n * b + b))) := by
    induction l generalizing z with
    | nil => trivial
    | cons x l ih => rw [List.foldlM_cons]; exact ((step z x).bind ih).mono (by simp [add_mul, add_comm])
  refine (calls_turn (k := 0) (fun _ _ => one _) len').bind_le (fun _ => (calls_turn (k := a) (fun _ _ => one _) len').bind fun _ =>
    (calls_turn (k := 4 * b) (fun _ j => .sample_bind fun _ => Prog.Calls.bind (b := 0) (Prog.Calls.map (calls_mapM (k := b) (fun e => ?_) _))
      fun _ => .pure _ 0) (len _)).bind fun _ => (loop _ _).bind (b := a) fun z => Prog.Calls.bind (b := 0) ?_ fun _ => trivial)
    (le_of_eq (by rw [List.length_range]; ring))
  · split_ifs; exacts [(one _).map, trivial]
  · cases (honest t.old).head?; exacts [trivial, one _]
end Graupel.Keygen.Program.Witness
