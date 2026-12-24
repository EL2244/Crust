import ExactSeeds.SlotBatch.Statement.WholeLong
import ExactSeeds.SlotBatch.Proof.Joined.LongSparse
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsCalls
/-! The labels of seeds that batches read. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Long
open Classical Finset Function Common Suite WholeCounts
open SlotRuns (Engine)
open SeedEngine.Setting (Call asks)
open SeedEngine.Setup.Setting (Top Wire)
open SeedEngine.Keyed.Proof (Named asks_reads reading_zero asks_named stepped_asks)
open Label (leaves_map leaves_seq leaves_all leaves_mono leaves_serve_result)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H}
  {P : SeedEngine.Setup.Setting} {W : P.Wiring}
/-- The start of a batch. -/
def begins {J : Setup Γ G} : J.Calls → Bool
  | .inr (.start ..) => true
  | _ => false
/-- Names of batches under keys. -/
abbrev Names (S : Suite Γ G) := Finset ((kid : S.Kid) × kid.J.E.Dg)

/-- The whole game names few labels, if each call under a key does. -/
theorem sparse_whole {I : Names S → S.Stores → Prop} {a : S.E.KeyName} {long : Y.keying.Other → Prop}
    {may : Names S → Finset Y.keying.Other} {k n : ℕ} (mono : ∀ Z Z', Z ⊆ Z' → may Z ⊆ may Z') (few : ∀ Z, #(may Z) ≤ k * #Z)
    (only : ∀ kid key x w Z, I Z w → (onStore Y H C kid (streamed Y W kid) key x w).Calls
      (fun c => ∃ b ∈ reads (B := Wire W) a long c, b ∉ may Z) 0)
    (keep : ∀ kid key x w Z, I Z w → Leaves (fun r => Grown I Z (begins x).toNat r.2) (onStore Y H C kid (streamed Y W kid) key x w))
    (first : I ∅ Stores.start) {B : S.Attacker W} (hB : B.Calls (Acts.mark (onKeys begins)) n) (cap strong) :
    Sparse (reads (B := Wire W) a long) (k * n) (Suite.whole Y W H C cap strong B) ∅ := by
  refine sparse_map _ (sparse_serve (I := fun Z (s : S.Memory × S.Stores) => I Z s.2) mono few ?_ ?_ hB (Z := ∅) first (by simp)
    (empty_subset _))
  · rintro ((c | ⟨i, m⟩) | c) s Z i
    · exact (Prog.Calls.call_zero (by simp [reads]) _).map
    · exact (Prog.Calls.call_zero (by simp [reads]) _).map
    · simp only [parties]
      exact weigh_host (o := fun c => ∃ b ∈ reads (B := Wire W) a long c, b ∉ may Z) (n := 0)
        (below := fun kid => onStore Y H C kid (streamed Y W kid)) (fun c => Prog.Calls.call_zero (by simp [reads]) _) c s
        fun kid y key _ => only kid key y _ Z i
  · intro c s Z i
    have same (m) : Grown I Z m s.2 := ⟨Z, Subset.rfl, le_self_add, i⟩
    obtain ⟨m, t⟩ := s
    rcases c with (c | ⟨j, l⟩) | z | x
    · exact leaves_map.2 (leaves_all (fun _ => same _) _)
    · exact leaves_map.2 (leaves_all (fun _ => same _) _)
    · exact leaves_map.2 (leaves_all (fun _ => same _) _)
    cases x <;> simp only [parties, Suite.host]
    case under kid y =>
      split
      exacts [leaves_map.2 (keep kid _ y t Z i), same _]
    case verdict =>
      split
      exacts [leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun o => by cases o <;> exact same _) _)) _), same _]
    case join => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> exact same _) _), same _]
    case round => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> exact same _) _), same _]
    case fix => exact leaves_map.2 (leaves_all (fun _ => same _) _)
    case draw => exact leaves_map.2 (leaves_all (fun o => by cases o <;> exact same _) _)
    case start => exact leaves_map.2 (leaves_all (fun o => by rcases o with _ | ⟨_, _⟩ <;> exact same _) _)

variable {kid : S.Kid} {key : G.H → G.Wires}
/-- The calls of the engine in one call under a key. -/
theorem engine_asking {o : kid.J.E.Call → Bool} {u : kid.J.Calls → Bool} (U : Under o u) (x : kid.J.Calls) {st : kid.J.State}
    (b : Brief st) : (asking H C kid key x st).Calls (Sum.elim (onEngine o) fun _ => false) (u x).toNat := by
  have other {x : kid.J.Calls} (h : isAct x = false) : (Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key
      (gathers kid) x st).Calls (Sum.elim (onEngine o) fun _ => false) (u x).toNat := by
    rw [hostOn_other h st]
    refine (Prog.Calls.via (o := onEngine o) (k := 1) ?_ (calls_host U x st)).mono (by simp)
    rintro (c | z) <;> exact (Prog.Calls.call _).mono (Nat.one_mul _).ge
  obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) x st
  · simp only [asking]
    rw [hostOn_other (x := .inr (.fix _ _ _)) rfl]
    exact (Prog.Calls.via (o := onEngine o) (k := 1) (m := 0) (by rintro (c | z) <;> exact (Prog.Calls.call _).mono (Nat.one_mul _).ge)
      (by simp only [Setup.host]; exact .ite (quiet_engine (U.fix _)).map trivial)).mono (Nat.zero_le _)
  rw [e]
  cases h : isAct x
  · exact other h
  · exact (calls_act (γ := 0) (read := gathers kid) (fun _ => Prog.Calls.call_zero rfl _)
      (fun st i u _ => (calls_gathers kid _ st i u).mono
        (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ k => Bool.false_ne_true k.2)).le) h b).mono (Nat.zero_le _)

/-- The names under one key. -/
def under (Z : Names S) (kid : S.Kid) : Finset kid.J.E.Dg := univ.filter fun r => ⟨kid, r⟩ ∈ Z
def OfBatch (x : Y.keying.Other) : Prop := ∃ kid rid V, x = ⟨kid, .inl (.seed rid V)⟩
variable (Y) in
def batchLabels (a : S.E.KeyName) (Z : Names S) : Finset Y.keying.Other :=
  univ.filter fun x => ∃ y ∈ Z, ∃ V, x = ⟨y.1, .inl (.seed y.2 V)⟩ ∧ Y.name y.1 (.inl (.seed y.2 V)) = a
theorem card_batchLabels (a) (Z : Names S) : #(batchLabels Y a Z) ≤ 1 * #Z := by
  haveI (kid : S.Kid) : Nonempty kid.J.E.Sets := ⟨kid.J.E.plus⟩
  rw [one_mul]
  refine (card_le_card (t := Z.image fun y => (⟨y.1, .inl (.seed y.2 (epsilon fun V => Y.name y.1 (.inl (.seed y.2 V)) = a))⟩ :
    Y.keying.Other)) fun x hx => ?_).trans card_image_le
  obtain ⟨y, hy, V, rfl, e⟩ := (mem_filter.1 hx).2
  refine mem_image.2 ⟨y, hy, ?_⟩
  have := (epsilon_spec (p := fun V => Y.name y.1 (.inl (.seed y.2 V)) = a) ⟨V, e⟩).trans e.symm
  rw [Subtype.ext (map_injective _ (congrArg Subtype.val (Sum.inl.inj this)))]
/-- The engine under each key has run on names in the set only. -/
def Listed (Z : Names S) (w : S.Stores) : Prop := ∀ kid, Brief (w kid).1 ∧ Named (under Z kid) (w kid).2.1
theorem named_mono {E : SeedEngine.Setting} [E.Chosen] {B B' : Finset E.Dg} (h : B ⊆ B') {s : E.Real} (n : Named B s) : Named B' s :=
  ⟨fun i m L e => h (n.1 i m L e), fun i m y e => h (n.2 i m y e)⟩

section Supplies
variable {Q : Type} {R : Q → Type} {stream : S.E.H → (l : Label kid) → Prog Q R (Y.Raw kid l)}
theorem supplies_named (c : Needs kid) (s) (B : Finset kid.J.E.Dg) (n : Named B s.1) :
    Leaves (fun r => Grown (fun B (s : kid.J.E.Real × _) => Named B s.1) B
      (Sum.elim (onEngine Call.starts) (fun _ => false) c).toNat r.2) (supplies Y kid stream c s) := by
  obtain ⟨s, T, T'⟩ := s
  rcases c with (c | z) | ⟨i, u⟩
  · exact leaves_map.2 (leaves_mono (leaves_serve_result (stepped_asks c s) _ _) fun _ h => n.step h)
  · exact leaves_map.2 (leaves_all (fun _ => ⟨B, Subset.rfl, le_self_add, n⟩) _)
  · exact leaves_map.2 (leaves_all (fun _ => ⟨B, Subset.rfl, le_self_add, n⟩) _)
/-- If a step reads no marked label of the engine, it asks for no marked stream. -/
theorem supplies_calls {o : Q → Bool} {w : kid.J.E.Use → Bool} (h₁ : ∀ j u, (stream j (.inl u)).Calls o (w u).toNat)
    (h₂ : ∀ j u, (stream j (.inr u)).Calls o 0) (c : Needs kid) (s)
    (h : ∀ c', c = .inl (.inl c') → (asks kid.J.X c' s.1).Calls (Sum.elim (fun _ => false) fun y => w y.2.2) 0) :
    (supplies Y kid stream c s).Calls o 0 := by
  obtain ⟨s, T, T'⟩ := s
  rcases c with (c | z) | ⟨i, u⟩
  · refine .map ((Prog.Calls.serve (k := 1) ?_ (h c rfl) T).mono le_rfl)
    rintro (z | ⟨j, P, u⟩) T
    exacts [quiet_fetch .., ((h₁ ..).mono (Nat.one_mul _).ge).map]
  · exact (quiet_fetch ..).map
  · exact (h₂ ..).map
end Supplies

theorem listed_keep (x) (w : S.Stores) (Z) (i : Listed Z w) :
    Leaves (fun r => Grown Listed Z (begins x).toNat r.2) (onStore Y H C kid (streamed Y W kid) key x w) := by
  refine leaves_map.2 (leaves_mono (Label.leaves_and (leaves_serve_result (brief_asking x (i kid).1) _ _)
    (grown_serve supplies_named (engine_asking (u := begins) ?_ x (i kid).1) (i kid).2)) fun r ⟨b, B, sub, le, n⟩ => ?_)
  · constructor <;> simp [begins, Call.starts]
  refine ⟨Z ∪ (B \ under Z kid).image (⟨kid, ·⟩), subset_union_left, (card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans ?_) _), fun k => ?_⟩
  · rw [card_sdiff_of_subset sub]; omega
  by_cases e : k = kid
  · subst e
    simp only [update_self]
    refine ⟨b, named_mono (fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩) n⟩
    by_cases d : y ∈ under Z k
    exacts [mem_union_left _ (mem_filter.1 d).2, mem_union_right _ (mem_image.2 ⟨y, mem_sdiff.2 ⟨hy, d⟩, rfl⟩)]
  · simp only [update_of_ne e]
    exact ⟨(i k).1, named_mono (fun y hy => mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_filter.1 hy).2⟩) (i k).2⟩

theorem listed_only (a) (x) (w : S.Stores) (Z) (i : Listed Z w) : (onStore Y H C kid (streamed Y W kid) key x w).Calls
    (fun c => ∃ b ∈ reads (B := Wire W) a OfBatch c, b ∉ batchLabels Y a Z) 0 := by
  have run (j) (u : Use G) : (streamed Y W kid j (.inr u)).Calls
      (fun c => ∃ b ∈ reads (B := Wire W) a OfBatch c, b ∉ batchLabels Y a Z) 0 := by
    refine (Prog.Calls.call_zero ?_ _).map
    refine decide_eq_false fun ⟨b, hb, _⟩ => ?_
    obtain ⟨-, ⟨k, n, V, d⟩, -⟩ := reads_some a OfBatch hb
    obtain ⟨rfl, d⟩ := Sigma.mk.inj_iff.1 d
    cases eq_of_heq d
  have batch (j) (u : kid.J.E.Use) : (streamed Y W kid j (.inl u)).Calls
      (fun c => ∃ b ∈ reads (B := Wire W) a OfBatch c, b ∉ batchLabels Y a Z) (decide (∃ n U, u = .seed n U ∧ n ∉ under Z kid)).toNat := by
    refine ((Prog.Calls.call _).mono ((toNat_le fun h => ?_).trans (Nat.one_mul _).le)).map
    obtain ⟨b, hb, out⟩ := of_decide_eq_true h
    obtain ⟨e, ⟨k, n, V, d⟩, rfl⟩ := reads_some a OfBatch hb
    obtain ⟨rfl, d⟩ := Sigma.mk.inj_iff.1 d
    cases eq_of_heq d
    exact decide_eq_true ⟨n, V, rfl, fun m => out (mem_filter.2 ⟨mem_univ _, ⟨kid, n⟩, (mem_filter.1 m).2, V, rfl, e⟩)⟩
  refine .map ?_
  cases h : begins x
  · refine calls_within (I := fun s => Named (under Z kid) s.1) (fun c s e n => ⟨supplies_calls batch run c s fun c' _ =>
      asks_named n c', leaves_mono (supplies_named c s _ n) fun r ⟨B, sub, le, m⟩ => ?_⟩)
      ((engine_asking (o := Call.starts) (u := begins) ?_ x (i kid).1).mono (by rw [h]; rfl)) (i kid).2
    · rwa [eq_of_subset_of_card_le sub (by simpa [e] using le)]
    · constructor <;> simp [begins, Call.starts]
  · refine calls_within (I := fun _ => True) (fun c s e _ => ⟨supplies_calls batch run c s ?_, leaves_all (fun _ => trivial) _⟩)
      ((engine_asking (o := fun c => c.reads && !c.starts) (u := fun x => !begins x) ?_ x (i kid).1).mono (by rw [h]; rfl)) trivial
    · rintro c rfl
      refine asks_reads (fun _ => rfl) fun j P p k => reading_zero fun u _ hu => ?_
      cases k with
      | start => obtain ⟨_, rfl⟩ := hu; simp
      | _ => cases e
    · constructor <;> simp [begins, Call.starts, Call.reads]

theorem sparse_batches (a) {B : S.Attacker W} {n} (hB : B.Calls (Acts.mark (onKeys begins)) n) (cap strong) :
    Sparse (reads (B := Wire W) a OfBatch) (1 * n) (Suite.whole Y W H C cap strong B) ∅ :=
  sparse_whole (I := Listed) (fun _ _ h x hx => let ⟨y, hy, k⟩ := (mem_filter.1 hx).2; mem_filter.2 ⟨mem_univ _, y, h hy, k⟩)
    (card_batchLabels a) (fun _ _ x w Z => listed_only a x w Z) (fun _ _ x w Z => listed_keep x w Z)
    (fun _ => ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (by rcases h with h | h <;> cases h), fun _ _ _ h => by cases h⟩) hB cap strong
end ExactSeeds.SlotBatch.Joined.Proof.Long
