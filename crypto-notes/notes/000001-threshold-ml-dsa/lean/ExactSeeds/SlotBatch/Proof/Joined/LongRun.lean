import ExactSeeds.SlotBatch.Proof.Joined.LongParty
/-! The labels of seeds that runs read. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Long
open Classical Finset Function Common Suite Setup WholeCounts
open SlotRuns (Engine)
open SeedEngine (Sets)
open SeedEngine.Setup.Setting (Top Wire)
open Label (leaves_map leaves_all leaves_mono leaves_serve_result)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H}
  {P : SeedEngine.Setup.Setting} {W : P.Wiring} {kid : S.Kid} {key : G.H → G.Wires} {size : ℕ}
def OfRun (x : Y.keying.Other) : Prop := ∃ kid y V, x = ⟨kid, .inr (.seed y V)⟩
variable (Y size) in
def runLabels (a : S.E.KeyName) (Z : Names S) : Finset Y.keying.Other := univ.filter fun x => ∃ y ∈ Z, ∃ j < size, ∃ V,
  x = ⟨y.1, .inr (.seed (y.1.J.digest y.2, (j : ℕ)) V)⟩ ∧ Y.name y.1 (.inr (.seed (y.1.J.digest y.2, (j : ℕ)) V)) = a
theorem card_runLabels (a) (Z : Names S) : #(runLabels Y size a Z) ≤ size * #Z := by
  haveI : Nonempty (Sets G.H Γ.f) := ⟨G.plus⟩
  refine (card_le_card (t := (range size ×ˢ Z).image fun y => (⟨y.2.1, .inr (.seed (y.2.1.J.digest y.2.2, (y.1 : ℕ))
    (epsilon fun V => Y.name y.2.1 (.inr (.seed (y.2.1.J.digest y.2.2, (y.1 : ℕ)) V)) = a))⟩ : Y.keying.Other)) fun x hx => ?_).trans
    (card_image_le.trans (by simp))
  obtain ⟨y, hy, j, l, V, rfl, e⟩ := (mem_filter.1 hx).2
  refine mem_image.2 ⟨(j, y), mem_product.2 ⟨mem_range.2 l, hy⟩, ?_⟩
  have := (epsilon_spec (p := fun V => Y.name y.1 (.inr (.seed (y.1.J.digest y.2, (j : ℕ)) V)) = a) ⟨V, e⟩).trans e.symm
  rw [Subtype.ext (map_injective _ (congrArg Subtype.val (Sum.inl.inj this)))]
variable (C size) in
def Booked (Z : Names S) (w : S.Stores) : Prop := ∀ kid, AllFine C size (under Z kid) (w kid).1
/-- A read of a seed under a label outside the set. -/
def stray (kid : S.Kid) (size : ℕ) (Z : Finset kid.J.E.Dg) : Needs kid → Bool
  | .inr (_, .seed x _) => ¬ ∃ r ∈ Z, ∃ j < size, x = (kid.J.digest r, ((j : ℕ) : ZMod (2 ^ 16)))
  | _ => false
theorem fine_asking (small : ∀ x y, kid.J.order x = some y → y.r.attempts.length ≤ size) (x : kid.J.Calls) {st : kid.J.State} {Z}
    (f : AllFine C size Z st) : (asking H C kid key x st).Calls (stray kid size Z) 0 ∧
      Leaves (fun r => Grown (AllFine C size) Z (begins x).toNat r.2) (asking H C kid key x st) := by
  have other {x : kid.J.Calls} (h : isAct x = false) :
      (hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) x st).Calls (stray kid size Z) 0 ∧
      Leaves (fun r => Grown (AllFine C size) Z (begins x).toNat r.2)
        (hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) x st) := by
    rw [hostOn_other h st]
    exact ⟨KeyCounts.quiet_via (fun c => Prog.Calls.call_zero rfl _) _, Guess.leaves_via (fine_host small h f) _⟩
  obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) x st
  · simp only [asking]
    exact other (x := .inr (.fix _ _ _)) rfl
  rw [e]
  cases h : isAct x
  · exact other h
  · have := fine_act (H := H) (pk := kid.pk) (key := key) (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (read := gathers kid) f
      (o := stray kid size Z) (fun _ => Prog.Calls.call_zero rfl _) (fun i u t => (calls_gathers kid _ st i u).mono
        (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ k => ?_)).le) h
    · exact ⟨this.1, leaves_mono this.2 fun _ k => ⟨Z, Subset.rfl, le_self_add, k⟩⟩
    obtain ⟨w, bad⟩ := k
    cases l <;> try cases bad
    obtain ⟨-, a, l, e₂, e₁⟩ := w
    obtain ⟨⟨B, m, d⟩, j, lt, ej⟩ := t a l
    refine of_decide_eq_true bad ?_
    cases q : byDigest (st.party i).books (u.seen a).tag.1 with
    | none => exact absurd (List.findIdx?_eq_none_iff.1 q B m) (by simp [d])
    | some n =>
      have lt' := (List.findIdx?_eq_some_iff_getElem.1 q).1
      rw [q, Option.bind_some, List.getElem?_eq_getElem lt'] at e₁
      exact ⟨_, ((f i).books _ (List.getElem_mem lt')).1, j, lt, Prod.ext e₁ (e₂.trans ej)⟩

variable (small : ∀ A x y, (S.J A).order x = some y → y.r.attempts.length ≤ size)
include small
theorem booked_keep (x) (w : S.Stores) (Z) (i : Booked C size Z w) :
    Leaves (fun r => Grown (Booked C size) Z (begins x).toNat r.2) (onStore Y H C kid (streamed Y W kid) key x w) := by
  refine leaves_map.2 (leaves_mono (leaves_serve_result (fine_asking (small _) x (i kid)).2 _ _) fun r ⟨B, sub, le, n⟩ => ?_)
  refine ⟨Z ∪ (B \ under Z kid).image (⟨kid, ·⟩), subset_union_left, (card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans ?_) _), fun k j => ?_⟩
  · rw [card_sdiff_of_subset sub]; omega
  by_cases e : k = kid
  · subst e
    simp only [update_self]
    refine (n j).mono fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩
    by_cases d : y ∈ under Z k
    exacts [mem_union_left _ (mem_filter.1 d).2, mem_union_right _ (mem_image.2 ⟨y, mem_sdiff.2 ⟨hy, d⟩, rfl⟩)]
  · simp only [update_of_ne e]
    exact (i k j).mono fun y hy => mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_filter.1 hy).2⟩
theorem booked_only (a) (x) (w : S.Stores) (Z) (i : Booked C size Z w) : (onStore Y H C kid (streamed Y W kid) key x w).Calls
    (fun c => ∃ b ∈ reads (B := Wire W) a OfRun c, b ∉ runLabels Y size a Z) 0 := by
  refine .map ((Prog.Calls.serve (k := 1) ?_ (fine_asking (small _) x (i kid)).1 _).mono le_rfl)
  rintro ((c | z) | ⟨j, u⟩) ⟨s, T, T'⟩
  · refine .map (quiet_serve ?_ _ _)
    rintro (z | ⟨j, p, u⟩) T
    · exact quiet_fetch ..
    · refine (Prog.Calls.call_zero ?_ _).map.map
      refine decide_eq_false fun ⟨b, hb, _⟩ => ?_
      obtain ⟨-, ⟨k, n, V, d⟩, -⟩ := reads_some a OfRun hb
      obtain ⟨rfl, d⟩ := Sigma.mk.inj_iff.1 d
      cases eq_of_heq d
  · exact (quiet_fetch ..).map
  · refine ((Prog.Calls.call _).mono (toNat_le fun h => ?_)).map.map
    obtain ⟨b, hb, out⟩ := of_decide_eq_true h
    obtain ⟨e, ⟨k, n, V, d⟩, rfl⟩ := reads_some a OfRun hb
    obtain ⟨rfl, d⟩ := Sigma.mk.inj_iff.1 d
    cases eq_of_heq d
    exact decide_eq_true fun ⟨r, m, l, lt, q⟩ => out (mem_filter.2 ⟨mem_univ _, ⟨kid, r⟩, (mem_filter.1 m).2, l, lt, V, q ▸ rfl, q ▸ e⟩)
theorem sparse_runs (a) {B : S.Attacker W} {n} (hB : B.Calls (Acts.mark (onKeys begins)) n) (cap strong) :
    Sparse (reads (B := Wire W) a (OfRun (Y := Y))) (size * n) (Suite.whole Y W H C cap strong B) ∅ :=
  sparse_whole (I := Booked C size) (fun _ _ h x hx => let ⟨y, hy, k⟩ := (mem_filter.1 hx).2; mem_filter.2 ⟨mem_univ _, y, h hy, k⟩)
    (card_runLabels a) (fun _ _ x w Z => booked_only small a x w Z) (fun _ _ x w Z => booked_keep small x w Z)
    (fun _ _ => ⟨fun _ h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => nomatch h⟩) hB cap strong
end ExactSeeds.SlotBatch.Joined.Proof.Long
