import Block.Active.Proof.Played.EngineRound
import MoulinUnaided.Proof.WireKeys.Streams
/-! # The moves of a session of the relay -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Played
open Common Common.Channels MoulinBlock.Engine Classical Finset
variable {G : Setup} {F : Face G} {Γ : Suite G} {β : Type} {c : Move F Γ ⊕ Small Γ → Bool} {a b : ℕ}
theorem calls_each {Q ι : Type} {R : Q → Type} {c : Q → Bool} {f : ι → Prog Q R β} {k} : ∀ l : List ι, (∀ x ∈ l, (f x).Calls c k) → (l.mapM f).Calls c (l.length * k)
  | [], _ => trivial
  | x :: l, h => by
    rw [List.mapM_cons]
    exact (h x (.head _)).bind_le (fun _ => (calls_each l fun y m => h y (.tail _ m)).bind (b := 0) fun _ => trivial) (by simp [add_mul, add_comm])
theorem calls_turn {l d} {f : ℕ → Party G → Player F Γ β} {k n} (h : ∀ x < List.length l, ∀ y, (f x y).Calls c k) (hl : List.length l ≤ n) :
    (turn l d f).Calls c (n * k) :=
  ((calls_each _ fun x m => h _ (by simpa using List.snd_lt_add_of_mem_zipIdx m) _).mono (Nat.mul_le_mul_right _ (by rwa [List.length_zipIdx]))).map
def isG : Move F Γ → Bool | .G _ => true | _ => false
/-- The moves of a session: replies go to its own runs, and the last echo to its first run. -/
def Used (t : Task G) (o : ℕ) (v : Piece → F.W) : Move F Γ → Prop
  | .reply c .. => c < o + (crowd t).length | .pass c w _ => c = o ∧ ∃ d, w = v d | _ => True
/-- A session in a setup of three parties, if a call of `G` counts `b` and any other move `a` at most. -/
theorem calls_session (hn : G.n ≤ 3) (Φ : Wider Γ) (t o s ρ n v) (ha : ∀ x, Used t o v x → (c (.inl x)).toNat ≤ if isG x then b else a) :
    (session Φ t o s ρ n v).Calls c (7 * a + 12 * b + n * (3 * a + 16 * b)) := by
  have len (S : Finset (Party G)) : (S.sort (· ≤ ·)).length ≤ 3 := by
    rw [length_sort]; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le hn)
  have len' : (crowd t).length ≤ 3 := (crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)).trans hn
  have one (x : Move F Γ) (u : Used t o v x := by trivial) : (move x).Calls c (if isG x then b else a) := ⟨ha x u, fun _ => trivial⟩
  have toss (e d r) : (tossed (F := F) (Γ := Γ) e d r).Calls c (3 * b + b) :=
    ((MoulinUnaided.WireKeys.calls_mapM (k := b) (fun _ => (one _).map) _).mono (Nat.mul_le_mul_right _ (len _))).bind fun _ => one _
  have step (z i) : (round Φ t o F (ρ.lay t) z i).Calls c (3 * a + 16 * b) := by
    refine (calls_turn (k := a) (fun _ h _ => one _ (by exact Nat.add_lt_add_left h o)) len').bind fun _ => (calls_turn (k := 3 * b + b) (fun _ _ j => ?_) (len _)).bind_le
      (b := 3 * b + b) (fun _ => .ite ((toss ..).map.bind (b := 0) fun _ => trivial) trivial) (by omega)
    split
    · refine Prog.Calls.bind (b := 0) ?_ fun _ => .sample _ _
      rename_i m _ _
      cases m.echo; exacts [trivial, toss ..]
    · trivial
  have loop (l : List ℕ) (z) : (l.foldlM (round Φ t o F (ρ.lay t)) z).Calls c (l.length * (3 * a + 16 * b)) := by
    induction l generalizing z with
    | nil => trivial
    | cons x l ih => rw [List.foldlM_cons]; exact ((step z x).bind ih).mono (by simp [add_mul, add_comm])
  refine (calls_turn (k := a) (fun _ _ _ => one _) len').bind_le (fun _ => (calls_turn (k := a) (fun _ _ _ => one _) len').bind fun _ =>
    (calls_turn (k := 4 * b) (fun _ _ j => .sample_bind fun _ => Prog.Calls.bind (b := 0) (Prog.Calls.map (MoulinUnaided.WireKeys.calls_mapM (k := b) (fun e => ?_) _))
      fun _ => .pure _ 0) (len _)).bind fun _ => (loop _ _).bind (b := a) fun z => Prog.Calls.bind (b := 0) ?_ fun _ => .pure _ 0)
    (by rw [List.length_range]; omega)
  · split_ifs; exacts [(one _).map, trivial]
  · cases (honest t.old).head?; exacts [trivial, one _ (by exact ⟨rfl, _, rfl⟩)]
end MoulinBlock.EngineWire.Played

