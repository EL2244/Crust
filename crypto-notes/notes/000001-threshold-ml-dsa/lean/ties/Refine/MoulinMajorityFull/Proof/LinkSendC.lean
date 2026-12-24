import Refine.MoulinMajorityFull.Proof.LinkSend
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
variable {G : Setup}

def Cleared (t : MoulinMajority.Task G) (fs : List (MoulinMajority.Field G)) : Prop := (codeFields fs = fs ∧ Field.packed 11 ∉ fs) ∨
  ∃ rest, fs = .packed 11 :: .clear (t.slots * Packed.openedIn t 11) :: rest ∧ codeFields rest = rest ∧ Field.packed 11 ∉ rest

structure RoundC (X : Tables) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) (H : Here G)
    (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop where
  (cleared : Cleared H.l.task (H.staged step).l.fields)
  (fields : ∃ kept, List.Forall₂ (FieldIs H.l.task H.l.n kept) fs.val (codeFields (H.staged step).l.fields))
  (length : dt.val.length = fs.val.length)
  (sent : ∀ i (hi : i < fs.val.length) f, (codeFields (H.staged step).l.fields)[i]? = some f → H.l.party ∈ f.senders H.l.task →
    Yields X ((H.staged step).entry b f) (bytes (dt.val[i]'(length ▸ hi)).val))
  (sizes : ∀ i (hi : i < fs.val.length) f, (codeFields (H.staged step).l.fields)[i]? = some f → H.l.party ∈ f.senders H.l.task →
    (dt.val[i]'(length ▸ hi)).val.length = entrySize (H.staged step).l H.l.party f)
  (tags : ∀ f ∈ (H.staged step).l.fields, H.l.party ∈ f.senders H.l.task → 0 < tagCount H.l.task H.l.party f →
    H.bare = false → H.l.n ≠ 0 ∧ ∀ j ∈ f.targets H.l.task H.l.party, (H.keys j).length = 64)
  (rows : ∀ (cr : quorum.Quorum) i (hi : i < fs.val.length) w xf, (codeFields (H.staged step).l.fields)[i]? = some (.batched w xf) →
    H.l.party ∈ (Field.batched w xf : MoulinMajority.Field G).senders H.l.task → H.bare = false → QuorumIs cr H.l.task →
    SpreadRows (fs.val[i]) cr (dt.val[i]'(length ▸ hi)) H.l.task fun j => MoulinMajority.pack ((Field.batched w xf : MoulinMajority.Field G).piece H.l.task).1 (b.entry j))
  (named : ∀ i (hi : i < fs.val.length) f, (codeFields (H.staged step).l.fields)[i]? = some f → (f matches .echo .. | .batched ..) →
    bytes (fs.val[i]).named.val = (H.staged step).l.picks)

def SendOutC (fs : alloc.vec.Vec wire.Field) (ld : link.received.Received) (H' : Here G) (y : Landing G) : Prop :=
  ∃ kept common private', LandedAt ld H'.l.task y.n kept (codeFields { H'.l with n := y.n }.fields) common private' ∧
    CommonFitsAt H'.l.task (codeFields { H'.l with n := y.n }.fields) common ∧
    ld.fields = fs ∧ partyOfPlace H'.l.task ld.place.val = some H'.l.party ∧
    cutAt H'.bare { H'.l with n := y.n } common private' = some y.x

variable {t : MoulinMajority.Task G} {fs : List (MoulinMajority.Field G)} {f : MoulinMajority.Field G}
theorem codeFields_sub (fs : List (MoulinMajority.Field G)) : (codeFields fs).Sublist fs := List.filter_sublist
theorem mem_codeFields (h : f ∈ fs) (c : ∀ n, f ≠ .clear n) : f ∈ codeFields fs :=
  List.mem_filter.2 ⟨h, by cases f <;> first | rfl | exact absurd rfl (c _)⟩
theorem mem_codeFields_sent {j} (h : f ∈ fs) (s : j ∈ f.senders t) : f ∈ codeFields fs :=
  mem_codeFields h fun _ e => by subst e; cases s
theorem flatMap_codeFields {α : Type} (φ : MoulinMajority.Field G → List α) (h : ∀ n, φ (.clear n) = []) (fs : List (MoulinMajority.Field G)) :
    (codeFields fs).flatMap φ = fs.flatMap φ := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp_all [codeFields, List.filter_cons]
theorem filter_codeFields (p : MoulinMajority.Field G → Bool) (h : ∀ n, p (.clear n) = false) (fs : List (MoulinMajority.Field G)) :
    (codeFields fs).filter p = fs.filter p := by
  rw [codeFields, List.filter_filter]
  exact List.filter_congr fun f _ => by cases f <;> simp [h]
theorem Cleared.common (h : Cleared t fs) : formsOf (commonAt t) (codeFields fs) = formsOf (·.common t) fs := by
  rcases h with ⟨e, h⟩ | ⟨rest, rfl, e, h⟩
  · rw [e]; exact flatMap_commonAt h
  · rw [show codeFields (_ :: _ :: rest) = .packed 11 :: codeFields rest from rfl, e]
    simp only [formsOf, List.flatMap_cons, flatMap_commonAt h, commonAt, if_true]
    rfl
theorem fields_packed (l : Link G) : (Field.packed 11 ∈ l.fields → ∃ n, Field.clear n ∈ l.fields) ∧
    (Loops.packedCount l.fields ≠ 0 →
      Loops.piecesCount (formsOf (·.common l.task) l.fields) + Loops.packedCount l.fields ≤ l.task.partyList.length + 20) := by
  have all : ∀ fl ∈ [] :: l.task.rounds ++ onlineRounds l.task l.attempts l.live l.taken, (Field.packed 11 ∈ fl → ∃ n, Field.clear n ∈ fl) ∧
      (Loops.packedCount fl ≠ 0 → Loops.piecesCount (formsOf (·.common l.task) fl) + Loops.packedCount fl ≤ l.task.partyList.length + 20) := by
    generalize l.task = t
    rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;>
      simp [Task.rounds, checkRounds, onlineRounds, Loops.packedCount, List.countP_cons, Loops.isPacked, Loops.piecesCount, formsOf, Field.common, Field.entry, Field.senders,
        Function.comp_def] <;> omega
  refine all _ ?_
  unfold Link.fields
  split <;> rw [List.getD_eq_getElem?_getD]
  · cases e : l.task.rounds[l.n]? with
    | none => simp
    | some x => simp [List.mem_of_getElem? e]
  · cases e : (onlineRounds l.task l.attempts l.live l.taken)[l.n - l.start]? with
    | none => simp
    | some x => simp [List.mem_of_getElem? e]
theorem common_count {l : Link G} (c : Cleared l.task l.fields) (h : Loops.piecesCount (l.fields.flatMap (·.common l.task)) ≤ Usize.max)
    (s : l.task.partyList.length + 20 ≤ Usize.max) :
    Loops.piecesCount ((codeFields l.fields).flatMap (commonAt l.task)) + Loops.packedCount (codeFields l.fields) ≤ Usize.max := by
  have a := (fields_packed l).2
  have b : Loops.packedCount (codeFields l.fields) ≤ Loops.packedCount l.fields := (codeFields_sub _).countP_le
  have e := c.common
  simp only [formsOf] at a e
  rw [e]
  omega
theorem plain_of_fields {l : Link G} {n kept cs} (h : List.Forall₂ (FieldIs t n kept) cs l.fields) : Field.packed 11 ∉ l.fields :=
  fun m => by
    obtain ⟨k, c⟩ := (fields_packed l).1 m
    rw [← codeFields_eq h] at c
    simpa using (List.mem_filter.1 c).2
theorem Round.toC {X : Tables} {fs dt} {H : Here G} {b echo lists spread step} (h : Round X fs dt H b echo lists spread step) :
    RoundC X fs dt H b echo lists spread step := by
  obtain ⟨kept, hf⟩ := h.fields
  have e := codeFields_eq hf
  refine ⟨.inl ⟨e, plain_of_fields hf⟩, ⟨kept, e.symm ▸ hf⟩, h.length, e.symm ▸ h.sent, e.symm ▸ h.sizes, fun f m => ?_,
    e.symm ▸ h.rows, e.symm ▸ h.named⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
  exact h.tags i f hi
theorem SendOutC.plain {fs ld} {H' : Here G} {y : Landing G} (h : SendOutC fs ld H' y) {t n kept cs}
    (hf : List.Forall₂ (FieldIs t n kept) cs { H'.l with n := y.n }.fields) : SendOut fs ld H' y := by
  obtain ⟨k, c, p, a, -, r⟩ := h
  rw [codeFields_eq hf] at a
  exact ⟨k, c, p, ⟨a, plain_of_fields hf⟩, r⟩
end Refine.MoulinMajorityFull
