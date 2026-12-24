import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.PackedOnBytes.PassCalm
import MoulinHelped.Witness.PackedOnBytes.PassHub
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Byte
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf)
open MoulinHelped.ByteMove.PkWit.R5.Walk (Can Calm can_get can_need can_modify can_down can_calm0 keeps_refl calm_hash calm_sec calm_filterM calm_map calm_pure calm_message)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h}

def PkReplies : Prop := ∀ (σ : Type) (o : Oracles) (h : Bytes → Dig) (L : Low2 σ o h) (w : Wires Tri) (s : σ) (key : KeyInfo)
    (B : ℕ → Sit → Message Tri) (X : ℕ → Vals) (given : ℕ → Bool → Sit → Vals) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes)
    (parts : List Bytes) (f : Sit → ℕ) (c : ℕ) (j : Sit) (n : ℕ) (l : Link Tri) (Q : Response Tri → GameState Tri → Prop),
  n < 18 → (∀ i, (ν i).length = 64) → w.links[c]? = some l → WaitsP (tP key) ν B X h parts j n l → l.isOpen → l.last = B n j →
  (n = 0 → ∀ i, ∃ l' ∈ w.links.find? fun x => x.party = i ∧ ν i = x.nonce, l'.first = f i) →
  (∀ l' s₁, WaitsP (tP key) ν B X h parts j (n + 1) l' → l'.runBelow = l.runBelow → l'.seeds = l.seeds → L.core s₁ = L.core s →
    (n = 0 → Marked L s₁ l') → ∃ said s₂,
      L.act (.step l' (heardP (tP key) (at' (tP key) n) (B n) ν (X n) (ridOf ν h parts) (if n = 0 then some f else none))
        ⟨fun _ => none, gotAll (tP key) (at' (tP key) n) (given n) j, ∅⟩) s₁ said s₂ ∧ L.Keeps 0 s₁ s₂ ∧ Q said (L.core s₂)) →
  ∃ y w' s' said l₂, L.Makes (.reply c (commonP (tP key) (at' (tP key) n) (B n) ν (X n))
      (privateP (tP key) (at' (tP key) n) (B n) ct (given n) j)) (w, s) (some y) (w', s') ∧
    L.Keeps 0 s s' ∧ Q said (L.core s') ∧ w'.pk = w.pk ∧ w'.committees = w.committees ∧ w'.links = w.links.set c l₂ ∧
    l₂.party = j ∧ l₂.first = l.first ∧ l₂.seeds = l.seeds ∧ l₂.nonce = l.nonce ∧
    ((L.core s).2.runs.length < (L.core s').2.runs.length → l₂.task = (tP key).afterCommit ∧ l₂.n = 17 ∧ l₂.attempts = 0 ∧
      l₂.runBelow = .inr (L.core s).2.runs.length) ∧
    (¬ (L.core s).2.runs.length < (L.core s').2.runs.length → WaitsP (tP key) ν B X h parts j (n + 1) l₂ ∧ l₂.runBelow = l.runBelow) ∧
    (∀ b, said = .sent b → l₂.last = b ∧ l₂.isOpen = !closes l₂) ∧
    (if n = 0 then ∀ i ∈ (tP key).partners j, L.named s' (l₂.runs i) else l₂.runs = l.runs) ∧
    w'.stored = (if (L.core s).2.stored.length < (L.core s').2.stored.length then
      ((Approvals.pubs (L.core s')).take 1).map fun y => (j, l₂.digest, y.2, l₂.keys) else []) ++ w.stored ∧
    ∀ b, said = .sent b → ∀ name by' to', l₂.fields = [.echo name by' to'] → l₂.party ∈ by' → l₂.party ∉ to' →
      y.length = 32 * to'.length

theorem calm_echo (l : Link Tri) (b : Message Tri) {name : String} {by' to' : List Sit} (hf : l.fields = [.echo name by' to'])
    (hs : l.party ∈ by') (ht : l.party ∉ to') : Calm L.toLow 0 (l.message b) fun y _ => y.length = 32 * to'.length := by
  have he : l.entry b (.echo name by' to') = pure [] := by
    show pure (pack ((Field.echo name by' to').entry l.task l.party) (b.entry l.party)) = pure []
    simp [Field.entry, pack]
  have hT : (Field.echo name by' to').targets l.task l.party = to' := List.erase_of_not_mem ht
  have len : ∀ {ts : List Sit} {ys : List Bytes}, List.Forall₂ (fun _ y => y = R5.zeros 32) ts ys →
      ys.flatten.length = 32 * ts.length := by
    intro ts ys v
    induction v with
    | nil => rfl
    | cons e _ ih => rw [List.flatten_cons, List.length_append, ih, e]; simp [R5.zeros]; ring
  unfold Link.message
  rw [hf, List.filter_cons_of_pos (by simp [Field.senders, hs]), List.filter_nil]
  refine calm_map ((R5.Walk.calm_mapM0 (V := fun _ y _ => y.length = 32 * to'.length) (by intros; assumption) _
    fun f m => ?_).mono ?_)
  · obtain rfl := List.mem_singleton.1 m
    rw [he, pure_bind]
    dsimp only
    rw [hT]
    refine calm_map ((R5.Walk.calm_mapM0 (V := fun _ y _ => y = R5.zeros 32) (by intros; assumption) to'
      fun j _ => (calm_sec (.tag ..) rfl).mono fun _ _ v => v).mono fun ys _ v _ _ => ?_)
    rw [List.nil_append, len v]
  · intro ys _ v _ _
    obtain ⟨y, e, rfl⟩ : ∃ y, y.length = 32 * to'.length ∧ ys = [y] := by
      cases v with | cons e v => cases v; exact ⟨_, e, rfl⟩
    simp [e]
theorem calm_lock (l : Link Tri) (b : Message Tri) : Calm L.toLow 0 (l.message b) fun y _ =>
    ∀ name by' to', l.fields = [.echo name by' to'] → l.party ∈ by' → l.party ∉ to' → y.length = 32 * to'.length := by
  by_cases e : ∃ name by' to', l.fields = [.echo name by' to'] ∧ l.party ∈ by' ∧ l.party ∉ to'
  · obtain ⟨name, by', to', hf, hs, ht⟩ := e
    refine (calm_echo l b hf hs ht).mono fun y _ v name' by'' to'' hf' _ _ => ?_
    rw [hf] at hf'
    simp only [List.cons.injEq, Field.echo.injEq, and_true] at hf'
    rw [← hf'.2.2]
    exact v
  · exact (calm_message l b).mono fun _ _ _ name by' to' hf hs ht => absurd ⟨name, by', to', hf, hs, ht⟩ e
theorem can_putP {w : Wires Tri} {s : σ} {P : Bytes → Wires Tri → σ → Prop} (l : Link Tri) (c : ℕ) (x : Response Tri)
    (go : ∀ y b op s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → Stays L s s₁ → (∀ b', x = .sent b' → b = b' ∧ op = !closes l) →
      (∀ b', x = .sent b' → ∀ name by' to', l.fields = [.echo name by' to'] → l.party ∈ by' → l.party ∉ to' →
        y.length = 32 * to'.length) →
      P y { w with links := w.links.set c { l with last := b, isOpen := op } } s₁) : Can L.toLow (l.put c x) w s P := by
  cases x with
  | sent b =>
    refine can_modify ?_
    obtain ⟨y, s₁, a, k, kp, v⟩ := calm_lock l b { w with links := w.links.set c { l with last := b, isOpen := !closes l } } s
      (Nat.zero_le _)
    exact ⟨y, _, s₁, a, go y b _ s₁ k kp (Stays.path a) (fun _ e => by cases e; exact ⟨rfl, rfl⟩) fun _ e => by cases e; exact v⟩
  | _ => exact can_modify (R5.Walk.can_pure (go _ l.last false s rfl keeps_refl (Stays.refl s) (fun _ e => by cases e)
      fun _ e => by cases e))
end MoulinHelped.ByteMove.PkWit.Pass
