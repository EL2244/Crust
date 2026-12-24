import Refine.MoulinMajorityFull.Proof.JoinFrameCore
import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Frame Frame Common.Frame
variable {G : Setup} {α β : Type}

def PairsLong (s : Safe G) : Prop := ∀ y ∈ s.pairs, y.length = 64
theorem pairsLong_nil {s : Safe G} (h : s.pairs = []) : PairsLong s := by simp [PairsLong, h]

theorem long_source {s : Safe G} (h : PairsLong s) : Alw PairsLong (s.source true) :=
  (Alw.any _).bind fun _ _ => (Alw.any _).bind fun _ _ => .pure h
theorem long_next {s : Safe G} (h : PairsLong s) (n : ℕ) : Alw (fun y => PairsLong y.2) (s.next true n) := by
  refine Alw.map (P := PairsLong) ?_ fun _ h => h
  split
  exacts [long_source h, .pure h]
theorem long_answer (k : Kit G) {s : Safe G} (h : PairsLong s) (x : SecretCall G) : Alw (fun y => PairsLong y.2) (s.answer k true x) := by
  cases x with
  | ask | hash => exact .ask fun _ => .ret h
  | hedge | disclose => exact .pure h
  | source => exact (long_source h).map fun _ h => h
  | nonce => exact long_next h _
  | seed => exact (long_next h _).map fun _ h => h
  | enc e =>
    refine (long_next h _).bind fun _ g => (Alw.any _).bind fun y _ => ?_
    cases y <;> exact .pure g
  | pair =>
    refine (Alw.any _).bind fun _ _ => (Alw.any _).bind fun _ _ => (Alw.any _).bind fun _ _ => Alw.pure fun y hy => ?_
    rcases List.mem_append.1 hy with a | a
    · exact h y a
    · rw [List.mem_singleton.1 a]; simp [xor64]
  | outside => exact (Alw.any _).bind fun _ _ => .all _ fun _ => h
  | draws n x =>
    simp only [Safe.answer]
    cases x.input
    · exact .pure h
    · exact .all _ fun _ => h
  | wideMask => exact (long_source h).bind fun _ g => (long_next g _).bind fun _ h => .all _ fun _ => h
  | refused n x =>
    rcases x with x | ⟨y, e⟩
    · simp only [Safe.answer]
      cases x.input
      · exact .pure h
      · exact (Alw.any _).map fun _ _ => h
    · simp only [Safe.answer]
      exact (Alw.any _).map fun _ _ => h
  | _ => exact .all _ fun _ => h
theorem runC_keeps {Q σ : Type} {R : Q → Type} (ch : Pick) {ans : (q : Q) → σ → Feed → R q × σ × Feed} {I : σ → Prop}
    (h : ∀ q s f, I s → I (ans q s f).2.1) (p : Prog Q R α) : ∀ s f, I s → I (runC ch ans p s f).2.1 := by
  induction p with
  | ret a => exact fun _ _ a => a
  | ask q k ih => exact fun s f a => ih _ _ _ (h q s f a)
  | draw p k ih => exact fun s f a => ih _ _ _ a
theorem pairsLong_wire (k : Kit G) (X : Tables) (ch : Pick) (x : ByteMove G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed)
    (h : PairsLong b.2.1) : PairsLong (wireAt k X ch x w b f).2.1.2.2.1 :=
  runC_keeps ch (I := fun b : GameState G × Safe G × KemState G => PairsLong b.2.1) (fun _ b f h => runC_keeps ch
    (I := fun b : GameState G × Safe G × KemState G => PairsLong b.2.1) (fun q b f h => by
      cases q with
      | inl => exact h
      | inr y => exact (long_answer k h y).runP ch _ _ _) _ b f h) _ b f h

theorem Secrets.keys_long {s : Safe G} {l : Link G} {H : Here G} (h : Secrets s l H) (hP : PairsLong s) (hn : 1 ≤ l.n)
    {j : Party G} (hj : j ∈ l.task.partyList ++ l.task.receiverList) (ne : j ≠ l.party) : (H.keys j).length = 64 := by
  obtain ⟨e, lt⟩ := h.keys j hj ne (.inl hn)
  rw [← e, List.getD_eq_getElem _ _ lt]; exact hP _ (List.getElem_mem lt)
theorem Joined.keys_long {K : Kem} {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
    (h : Joined K view d s c p) (hP : PairsLong s.2.1) (hn : 1 ≤ p.H.l.n) (home : newHome p.H.l.task = some (G.committee p.H.l.party)) :
    ∀ i ∈ G.members (G.committee p.H.l.party), i ≠ p.H.l.party → (p.H.keys i).length = 64 := fun i hi ne => by
  obtain ⟨l, same, sec⟩ : ∃ l, Same l p.H.l ∧ Secrets s.2.1 l p.H := by
    rcases h with ⟨_, _, ⟨l, _, _, _, _, _, a, b, _⟩, _⟩ | ⟨_, _, _, _, ⟨l, _, _, _, _, _, a, b, _⟩, _⟩ <;> exact ⟨l, a, b⟩
  refine sec.keys_long hP (same.n ▸ hn) ?_ (same.party ▸ ne)
  rw [same.t]
  generalize p.H.l.task = t at home
  cases t with
  | keygen ρ => cases home; exact List.mem_append_left _ ((mem_sort _).2 hi)
  | batch => cases home
  | reshare S key ρ => cases home; exact List.mem_append_right _ ((mem_sort _).2 hi)
end Refine.MoulinMajorityFull
