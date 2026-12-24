import Refine.MoulinMajorityFull.Proof.PartyRefOnlinePrune
import Refine.MoulinMajorityFull.Proof.PartyTakes
noncomputable section
namespace Refine.MoulinMajorityFull.RefOnline
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical alloc.collections.btree.map
open Refine.MoulinMajorityFull.PartyQ (sound afterStep dropIfEnded settle advance begin)

section
variable {D B J : Type}
theorem phases_sound (q : PartyQ D B J) : q.sound.2.phases = q.phases := by
  unfold sound; split <;> rfl
theorem phases_afterStep (q : PartyQ D B J) (stood : Stood (DoneQ B) EndQ) (h : Host) : (q.afterStep stood h).phases = q.phases := by
  unfold afterStep; split <;> rfl
theorem phases_dropIfEnded (q : PartyQ D B J) (stood : Stood (DoneQ B) EndQ) (o : ℕ) : (q.dropIfEnded stood o).phases = q.phases := by
  unfold dropIfEnded; split <;> rfl
theorem phases_settle (q : PartyQ D B J) (r o n : ℕ) (c : Chain D) (stood : Stood (DoneQ B) EndQ) :
    (q.settle r o n c stood).2.phases = q.phases := by
  have h := phases_dropIfEnded q stood o
  unfold settle; split <;> exact h
theorem phases_advance (run : RunQ D B) (q : PartyQ D B J) (r o : ℕ) (c : Chain D) (n : ℕ) (g : Option Got) :
    OkKeeps (fun y => y.2.phases = q.phases) (q.advance run r o c n g) := by
  unfold advance
  rcases e1 : q.sound with ⟨e, q1⟩
  have h1 : q1.phases = q.phases := by have := phases_sound q; rw [e1] at this; exact this
  cases e with
  | error e => exact okKeeps_pure h1
  | ok u =>
    cases u
    refine okKeeps_bind fun y => ?_
    obtain ⟨stood, c', h'⟩ := y
    change OkKeeps _ (if ¬ PartyQ.Fits stood c' then .fail .panic else match (q1.afterStep stood h').sound with
      | (.error e, q) => pure (.error e, q)
      | (.ok (), q) => pure (q.settle r o n c' stood))
    split
    · exact okKeeps_fail _
    rcases e2 : (q1.afterStep stood h').sound with ⟨e, q2⟩
    have h2 : q2.phases = q.phases := by
      have := phases_sound (q1.afterStep stood h'); rw [e2] at this
      exact this.trans ((phases_afterStep q1 stood h').trans h1)
    cases e with
    | error e => exact okKeeps_pure h2
    | ok u => cases u; exact okKeeps_pure ((phases_settle q2 r o n c' stood).trans h2)
theorem phases_begin (run : RunQ D B) (q : PartyQ D B J) (batch : Option ℕ) (c : Chain D) :
    OkKeeps (fun y => y.2.2.phases = q.phases) (q.begin run batch c) := by
  unfold begin; split
  · exact okKeeps_map' (phases_advance run _ _ _ _ _ _) fun _ h => h
  · exact okKeeps_fail _
end

theorem rises_keys_nodup {K V : Type} [LinearOrder K] {l : List (K × V)} (h : Map.Rises l) : (l.map Prod.fst).Nodup := by
  unfold Map.Rises at h
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.imp fun hab => ne_of_lt hab

theorem mem_keys_iff_look {K V : Type} [LinearOrder K] (l : List (K × V)) (k : K) :
    k ∈ l.map Prod.fst ↔ (Map.look l k).isSome := by
  simp only [List.mem_map, Map.look, Option.isSome_map, List.find?_isSome, decide_eq_true_eq]

theorem MapIs_length {K V V' K' W : Type} {o : LinearOrder K} {key : K → K'} {R : V → W → Prop} {R' : V' → W → Prop}
    {m : BTreeMap K V Global} {m' : BTreeMap K V' Global} {f : K' → Option W}
    (h : Rel.MapIs o key R m f) (h' : Rel.MapIs o key R' m' f) : m.items.length = m'.items.length := by
  have e : (m.items.map Prod.fst).Perm (m'.items.map Prod.fst) := by
    refine (List.perm_ext_iff_of_nodup (@rises_keys_nodup _ _ o _ h.rises) (@rises_keys_nodup _ _ o _ h'.rises)).2 fun k => ?_
    rw [@mem_keys_iff_look _ _ o, @mem_keys_iff_look _ _ o, rel_isSome (h.holds k),
      rel_isSome (h'.holds k)]
  simpa using e.length_eq

theorem MapIs_update_len {K V K' W : Type} [DecidableEq K'] {o : LinearOrder K} {key : K → K'} {R : V → W → Prop}
    (hk : Function.Injective key) {m m' : BTreeMap K V Global} {f : K' → Option W} (h : Rel.MapIs o key R m f) (k : K)
    (w : W) (h' : Rel.MapIs o key R m' (Function.update f (key k) (some w))) : m'.items.length ≤ m.items.length + 1 := by
  have sub : m'.items.map Prod.fst ⊆ k :: m.items.map Prod.fst := by
    intro j hj
    rw [@mem_keys_iff_look _ _ o, rel_isSome (h'.holds j)] at hj
    by_cases c : j = k
    · exact c ▸ List.mem_cons_self
    · rw [Function.update_of_ne (fun e => c (hk e))] at hj
      refine List.mem_cons_of_mem _ ?_
      rw [@mem_keys_iff_look _ _ o, rel_isSome (h.holds j)]; exact hj
  have := (@rises_keys_nodup _ _ o _ h'.rises).subperm sub
  simpa using this.length_le
end Refine.MoulinMajorityFull.RefOnline
