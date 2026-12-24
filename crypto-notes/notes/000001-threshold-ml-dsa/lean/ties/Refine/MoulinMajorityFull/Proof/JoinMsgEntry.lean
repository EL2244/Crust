import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.JoinMsgForm
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Msg
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α γ δ : Type} {k : Kit G} {X : Tables} {ch : Pick} {w : Wires G} {b : GameState G × Safe G × KemState G}
  {f : Feed} {L : Line}

theorem fields_eq {l l' : Link G} (hS : Same l l') : l.fields = l'.fields := hS.fields
theorem ends_eq {l l' : Link G} (hS : Same l l') (j : Party G) : l.ends j = l'.ends j := by
  unfold Link.ends; rw [hS.t, hS.party]
theorem tagged_eq {l l' : Link G} (hS : Same l l') (nm : String) (i j : Party G) (x : Bytes) :
    l.tagged nm i j x = l'.tagged nm i j x := by
  unfold Link.tagged; rw [hS.t, hS.dg, hS.picks]

theorem zipIdx_map' (xs : List γ) (e : γ → δ) (n : ℕ) : (xs.map e).zipIdx n = (xs.zipIdx n).map (Prod.map e id) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zipIdx_cons, ih]; rfl
theorem Alike.mapM_map (xs : List γ) (e : γ → δ) {g : γ → W G α} {h : δ → Prg α}
    (hg : ∀ x ∈ xs, Alike k X ch w b f L (g x) (h (e x))) : Alike k X ch w b f L (xs.mapM g) ((xs.map e).mapM h) := by
  induction xs with
  | nil => exact Alike.pure []
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons]
    exact (hg x (by simp)).bind fun a => (ih fun y hy => hg y (by simp [hy])).bind fun zs => Alike.pure (a :: zs)

theorem alike_entry (l : Link G) (H : Here G) (fd : MoulinMajority.Field G) (hS : Same l H.l) (hsent : ∀ j, (l.sent j).1 = (H.sent j).1)
    (hseeds : l.seeds.map (b.2.1.names.getD · []) = H.seeds)
    (hruns : l.n = 1 → ∀ j ∈ l.task.partners l.party, b.2.1.names.getD (l.runs j) [] = H.runs j)
    (haud : ∀ by' : List (Party G), fd = Field.octets by' → 2 ≤ l.n → ∀ c ∈ l.audited, c < l.seeds.length) (B : Message G) :
    Alike k X ch w b f L (l.entry B fd) (H.entry B fd) := by
  cases fd with
  | ciphertexts by' to' =>
    simp only [Link.entry, Here.entry, ← hS.t, ← hS.party, hsent]; exact Alike.pure _
  | octets by' =>
    simp only [Link.entry, Here.entry, ← hS.n]
    rcases hn : l.n with _ | _ | n
    · simp only [← hS.nonce, ← hS.t, ← hS.party, ← hseeds, zipIdx_map']
      exact (Alike.mapM_map _ _ fun y _ => alike_brief y.1 false _ _ rfl).map _
    · simp only [← hS.sid, ← hS.t, ← hS.party, ← ends_eq hS]
      exact (Alike.mapM _ fun j hj => by exact alike_brief (l.runs j) true _ (H.runs j) (hruns hn j hj)).map _
    · simp only [← hS.audited]
      exact alike_audit l B H.seeds hseeds (haud by' rfl (by omega))
  | _ => simp only [Link.entry, Here.entry, ← hS.t, ← hS.party, ← hS.nonce]; exact Alike.pure _

def Tags : MoulinMajority.Field G → Prop | .echo .. => True | .batched .. => True | _ => False

theorem alike_message (l : Link G) (H : Here G) (hS : Same l H.l) (hbare : H.bare = false) (hsent : ∀ j, (l.sent j).1 = (H.sent j).1)
    (hseeds : l.seeds.map (b.2.1.names.getD · []) = H.seeds)
    (hruns : l.n = 1 → ∀ j ∈ l.task.partners l.party, b.2.1.names.getD (l.runs j) [] = H.runs j)
    (haud : ∀ by' : List (Party G), Field.octets by' ∈ l.fields → l.party ∈ by' → 2 ≤ l.n → ∀ c ∈ l.audited, c < l.seeds.length)
    (hkeys : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Tags fd → ∀ j ∈ fd.targets l.task l.party,
      b.2.1.pairs.getD (l.keys j) [] = H.keys j) (B : Message G) :
    Alike k X ch w b f L (l.message B) (H.message B) := by
  unfold Link.message Here.message
  simp only [← fields_eq hS, ← hS.party, ← hS.t]
  refine (Alike.mapM _ fun fd hfd => ?_).map _
  obtain ⟨hfd, hse⟩ := List.mem_filter.1 hfd
  have hse : l.party ∈ fd.senders l.task := by simpa using hse
  refine (alike_entry l H fd hS hsent hseeds hruns (fun by' h => haud by' (h ▸ hfd) (by subst h; exact hse)) B).bind fun x => ?_
  cases fd with
  | echo nm by' to' f' more =>
    simp only [Here.tag, ← tagged_eq hS, hbare, Bool.false_eq_true, ↓reduceIte]
    exact (Alike.mapM _ fun j hj => by exact alike_tag (l.keys j) _ (H.keys j) (hkeys _ hfd hse trivial j hj)).map _
  | batched nm x' =>
    simp only [Here.tag, ← tagged_eq hS, hbare, Bool.false_eq_true, ↓reduceIte]
    exact (Alike.mapM _ fun j hj => by exact alike_tag (l.keys j) _ (H.keys j) (hkeys _ hfd hse trivial j hj)).map _
  | _ => exact Alike.pure _
end Msg
end Refine.MoulinMajorityFull
