import Block.Active.Keyed.Proof.Engine
import Block.Active.Proof.Engine
import Block.Active.Proof.Played.EngineCounts
import Block.Active.Proof.Played.Engine
import MoulinUnaided.Proof.Active.CutPath
/-! # The number of runs in the engine, move by move -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.EngineWire.Counted
open MoulinUnaided.EngineWire
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinBlock.EngineWire.Apart MoulinBlock.EngineWire.Keyed MoulinBlock.EngineWire.Played
open MoulinUnaided.Active.Keyed (any)
open MoulinUnaided.Played
open MoulinUnaided.EngineWire.Apart.Witness (walk_leaves)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} {Φ : Wider Γ} {ρ : Rules G} {L : Limits} {s : Crs G} {w : Whole Γ}
open MoulinUnaided.Active.Keyed renaming Fine → Good
def Sound (w : Whole Γ) : Prop := ∃ rs N mv, Noted rs N mv w
abbrev len (w : Whole Γ) : ℕ := w.2.2.1.runs.length
theorem Noted.len {rs N mv} (I : Noted rs N mv w) : rs.length = len w := by rw [I.same.runs, List.length_map]
theorem sound_init : Sound (Whole.init : Whole Γ) := ⟨[], _, ∅, rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩
def calm : Top F ⊕ Handle G × (Input G Piece Piece ⊕ PadInput G) → Prop | .inl (.enter ..) => False | _ => True
theorem forget {x} {En P} (h : Good (good (fun _ _ => True) En) any P (Named.lines (F := F) Φ ρ L s x w)) :
    Good (fun | .inl (.enter v e) => En v e.t | _ => True) any P (lines Φ ρ L s x w) := by
  rw [← (Join.forgets G F Γ Φ ρ L s x w).1]
  refine MoulinUnaided.Active.Keyed.Fine.via ?_ h
  rintro ((_ | _ | _) | _) o <;> first | exact ⟨o, fun _ _ => trivial⟩ | exact ⟨trivial, fun _ _ => trivial⟩
theorem start_len (hρ : ρ.Ok) (I : Sound w) (j t) : Good calm any (fun r => Sound r.2 ∧ len r.2 = len w + if r.1 = true then 1 else 0)
    (lines (F := F) Φ ρ L s (.inl (.start j t)) w) := by
  obtain ⟨rs, N, mv, I⟩ := I
  refine ((forget (lines_start (En := fun _ _ => False) I hρ j t)).weaken ?_).mono fun r J => ⟨⟨_, _, _, J⟩, ?_⟩
  · rintro ((_ | _ | _) | _) o <;> first | exact o | trivial
  · rw [← Noted.len J, ← Noted.len I]; split_ifs <;> simp
def later : Move F Γ ⊕ Small Γ → Prop | .inl (.start ..) | .inl (.base _) => False | _ => True
theorem later_len (I : Sound w) (x) (hx : later x) : Leaves (fun r => Sound r.2 ∧ len r.2 = len w) (lines (F := F) Φ ρ L s x w) := by
  obtain ⟨rs, N, mv, I⟩ := I
  have fin {P : _ → Prop} (h : Good (good (fun _ _ => True) fun _ _ => True) any P (Named.lines (F := F) Φ ρ L s x w))
      (e : ∀ r, P r → ∃ N mv, Noted rs N mv r.2) : Leaves (fun r => Sound r.2 ∧ len r.2 = len w) (lines (F := F) Φ ρ L s x w) :=
    (((forget h).weaken fun _ _ => trivial).mono fun r p => let ⟨_, _, J⟩ := e r p; ⟨⟨_, _, _, J⟩, (Noted.len J).symm.trans (Noted.len I)⟩).ends
  rcases x with (_ | _ | ⟨c, ns⟩ | ⟨c, r, h, y, t⟩ | ⟨c, v, t⟩ | _ | _) | _
  · exact hx.elim
  · exact hx.elim
  · exact fin (lines_begin I c ns) fun _ J => ⟨_, _, J⟩
  · exact fin (lines_reply I (fun _ _ _ _ _ _ _ => trivial) r h y t) fun _ J => ⟨_, _, J⟩
  · by_cases m : c ∈ mv
    · exact fin (lines_pass I (fun _ _ _ _ _ _ _ => trivial) v t m fun _ _ _ => trivial) fun _ J => ⟨_, _, J⟩
    · rw [← (Join.forgets G F Γ Φ ρ L s _ w).1]
      exact Apart.leaves_via (leaves_mono ((lines_idle I m v t).weaken fun _ _ => trivial).ends fun r e => by rw [e]; exact ⟨⟨_, _, _, I⟩, rfl⟩) _
  all_goals exact fin (lines_other I _ trivial) fun _ J => ⟨_, _, J⟩
theorem tail_len {p : Player F Γ β} {P} (h : Good later any P p) (I : Sound w) :
    Leaves (fun r => Sound r.2 ∧ len r.2 = len w) (p.serve (lines Φ ρ L s) w) := by
  induction p generalizing w with
  | ret => exact ⟨I, rfl⟩
  | draw _ _ ih => exact fun b => ih b (h b) I
  | ask x k ih => exact leaves_bind (later_len I x h.1) fun r J => J.2 ▸ ih r.1 (h.2 r.1 trivial) J.1
/-- The starts of a session. -/
def starting (t : Task G) (l : List (Party G × ℕ)) : Player F Γ (List Bool) := l.mapM fun x => Played.move (.start x.1 t)
theorem starts_len (hρ : ρ.Ok) (t) (l) (I : Sound w) :
    Leaves (fun r => Sound r.2 ∧ len r.2 ≤ len w + l.length) ((starting (F := F) t l).serve (lines Φ ρ L s) w) := by
  induction l generalizing w with
  | nil => exact ⟨I, le_rfl⟩
  | cons x l ih =>
    rw [starting, List.mapM_cons, serve_seq]
    refine leaves_bind (P := fun r => Sound r.2 ∧ len r.2 ≤ len w + 1) ?_ fun r J => ?_
    · show Leaves _ ((lines Φ ρ L s _ w).bind _)
      exact leaves_bind ((start_len hρ I x.1 t).weaken fun _ _ => trivial).ends fun r J => ⟨J.1, by rw [J.2]; split_ifs <;> omega⟩
    · rw [serve_seq]
      exact leaves_bind (ih J.1) fun r' J' => ⟨J'.1, by have := J'.2; have := J.2; simp only [List.length_cons]; omega⟩
/-- The moves after the starts. -/
def tailOk (t : Task G) (o : ℕ) (v : Piece → F.W) : Move F Γ ⊕ Small Γ → Prop
  | .inl (.start ..) | .inl (.base _) => False | .inl (.begin k ns) => o ≤ k ∧ ns = nonces t o
  | .inl (.reply c ..) => c < o + (crowd t).length | .inl (.pass k u _) => k = o ∧ ∃ d, u = v d | _ => True
theorem turn_fine {ok} {l : List (Party G)} {d : β} {f : ℕ → Party G → Player F Γ β}
    (h : ∀ c < l.length, ∀ j ∈ l, Good ok any (fun _ => True) (f c j)) : Good ok any (fun _ => True) (turn l d f) :=
  MoulinUnaided.Active.Keyed.Fine.map (MoulinUnaided.Active.Keyed.Fine.mapM fun x m =>
    h _ (by simpa using List.snd_lt_add_of_mem_zipIdx m) _ (List.fst_mem_of_mem_zipIdx m))
open MoulinUnaided.Active.Keyed in
theorem session_tail (t o n v) : ∃ f, session (F := F) Φ t o s ρ n v = starting t (crowd t).zipIdx >>= f ∧
    ∀ x, Good (tailOk (Γ := Γ) t o v) any (fun _ => True) (f x) := by
  have toss (e d r) : Good (tailOk (Γ := Γ) t o v) any (fun _ => True) (tossed (F := F) e d r) :=
    Fine.bind (P := fun _ => True) (Fine.mapM fun _ _ => Fine.map (by exact ⟨trivial, fun _ _ => trivial⟩)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  have step (z i) : Good (tailOk t o v) any (fun _ => True) (round Φ t o F (ρ.lay t) z i) := by
    refine (turn_fine fun _ h _ _ => by exact ⟨Nat.add_lt_add_left h _, fun _ _ => trivial⟩).bind fun _ _ => (turn_fine fun _ _ j _ => ?_).bind fun _ _ =>
      .ite (fun _ => Fine.bind (P := fun _ => True) (Fine.map (toss ..)) fun _ _ => trivial) fun _ => trivial
    split
    · refine Fine.bind (P := fun _ => True) ?_ fun _ _ _ => trivial
      rename_i m _ _
      cases m.echo; exacts [trivial, toss ..]
    · trivial
  have loop (l : List ℕ) (z) : Good (tailOk t o v) any (fun _ => True) (l.foldlM (round Φ t o F (ρ.lay t)) z) := by
    induction l generalizing z with
    | nil => trivial
    | cons x l ih => rw [List.foldlM_cons]; exact (step z x).bind fun _ _ => ih _
  refine ⟨_, Prog.bind_assoc .., fun _ => (turn_fine fun c _ _ _ => by exact ⟨⟨Nat.le_add_right .., rfl⟩, fun _ _ => trivial⟩).bind fun _ _ =>
    (turn_fine fun _ _ j _ => ?_).bind fun _ _ => (loop _ _).bind fun z _ => Fine.bind (P := fun _ => True) ?_ fun _ _ => trivial⟩
  · refine fun _ => ?_
    show Good _ _ _ (vows _ j >>= _)
    refine Fine.bind (P := fun _ => True) (Fine.map (Fine.mapM fun e _ => ?_)) fun _ _ => trivial
    exact .ite (fun _ => Fine.map ⟨trivial, fun _ _ => trivial⟩) fun _ => trivial
  · cases (honest t.old).head?; exacts [trivial, ⟨⟨rfl, _, rfl⟩, fun _ _ => trivial⟩]
end MoulinBlock.EngineWire.Counted
