import Nunatak.Engine.Keygen.Proof.Bind.Counts
/-! # The host that plays the other instances, beside the run below

It reads a share or a record below only at such a read above. An instance of the pair whose run has not started has kept no
share in the run below. -/
noncomputable section
namespace Nunatak.Whole.Bound
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Keygen Nunatak.Engine.Keygen.Bind
variable {G : FieldQ} {κ : Kem} {Yb α : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb]
  (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) (K : Party → ℕ)

/-- The reads of a share or of a record, above and below. -/
def isRead : Call G κ ⊕ Bind.Ask G κ Yb → Bool | .inr (.share ..) | .inr (.batch ..) => true | _ => false
def isReadBelow : Call G κ ⊕ Wire.Ask G κ Yb → Bool | .inr (.share ..) | .inr (.batch ..) => true | _ => false
omit [Fintype Yb] [Nonempty Yb] in
theorem via_zero (p : OProg G κ α) : (p.via oracle : GProg G κ (Wire.Ask G κ Yb) Wire.Ask.Reply α).Calls isReadBelow 0 :=
  Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun _ => .call_zero rfl _) (.none _ _)
theorem others_reads (x t) (hx : isRead x = false) : (others c C nm Mac F expandA dg K x t).Calls isReadBelow 0 := by
  obtain ⟨s, z⟩ := t
  have own (x) (z : Party → Option (Sent G κ)) : ((fun y => (y.1, y.2, z)) <$>
      host (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply) c C nm Mac F expandA dg x s).Calls isReadBelow 0 := by
    rw [host_eq]; exact (via_zero _).map
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;> simp only [others]
  · exact own _ z
  · split
    · exact bind0 (.call_zero rfl 0) fun _ => bind0 (.call_zero rfl 0) fun _ => bind0 (.call_zero rfl 0) fun _ => (own _ z).map
    · exact own _ z
  · split
    · trivial
    split
    · exact own _ z
    split
    · exact bind0 (Prog.Calls.pure _ 0) fun _ => (via_zero _).map
    · exact bind0 (.call_zero rfl 0) fun _ => (via_zero _).map
  · cases hx
  · cases hx
  · split
    exacts [(Prog.Calls.call_zero rfl _).map, own _ z]
  · exact own _ z

/-- The run below has not started while neither run of the pair has, and an instance whose run has not started has kept nothing. -/
def Unkept (t : (Runs G κ Yb L × (Party → Option (Sent G κ))) × List (Engine.Keygen.Run G κ (Yb × Wire.Link L))) : Prop :=
  (t.1.1.length ≤ min (K (c + 1)) (K (c + 2)) → t.2 = []) ∧
    ∀ i, t.1.1.length ≤ K i → ∀ r, t.2[0]? = some r → (r.party i).kept = none
/-- A delivery below leaves the share of another party, and in round 0 the party's own. -/
theorem wire_keeps (i bad honest xs) (u : List (Engine.Keygen.Run G κ (Yb × Wire.Link L))) :
    Leaves (fun y => (u = [] → y.2 = []) ∧ ∀ r', y.2[0]? = some r' → ∃ r, u[0]? = some r ∧
        (∀ j ≠ i, r'.party j = r.party j) ∧ ((r.party i).stage ≤ 1 → (r'.party i).kept = (r.party i).kept))
      (wireOn c C nm Mac F expandA (fun _ => draws) (.inr (.deliver 0 i bad honest xs)) u) := by
  simp only [wireOn]
  rcases e : u[0]? with _ | r
  · exact ⟨id, fun r' h => by rw [e] at h; cases h⟩
  dsimp only
  split
  · exact ⟨id, fun r' h => ⟨r', e.symm.trans h, fun _ _ => rfl, fun _ => rfl⟩⟩
  refine leaves_map _ (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ =>
    leaves_mono (act_spec ..) fun y hy => ⟨fun h => (by rw [h] at e; cases e), fun r' h => ⟨r, rfl, ?_⟩⟩)
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at h
  obtain rfl := Option.some.inj h
  refine ⟨(hy.moved _).2, fun l => ?_⟩
  rcases hy with rfl | ⟨z, out, st', rfl, -, k⟩ <;> simp only [Run.after, update_self]
  exacts [rfl, (k l).1]
theorem oracle_serve (p : OProg G κ α) (u) :
    (p.via oracle : GProg G κ (Wire.Ask G κ Yb) Wire.Ask.Reply α).serve (wireOn c C nm Mac F expandA fun _ => draws) u =
      (·, u) <$> p := by
  rw [serve_via]
  exact (serve_still call p u).trans (by rw [via_self])
theorem others_unkept (x t) (ht : Unkept c K t) : Leaves (fun y => Unkept c K y.2) ((fun r => (r.1.1, r.1.2, r.2)) <$>
    (others c C nm Mac F expandA dg K x t.1).serve (wireOn c C nm Mac F expandA fun _ => draws) t.2) := by
  obtain ⟨⟨s, z⟩, u⟩ := t
  have any {β : Type} (p : OProg G κ β) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
  have grow {s' z'} (l : s.length ≤ s'.length) : Unkept c K ((s', z'), u) :=
    ⟨fun h => ht.1 (l.trans h), fun i h => ht.2 i (l.trans h)⟩
  have own (x) : Leaves (fun y => Unkept c K y.2) ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun y => (y.1, y.2, z)) <$>
      host (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply) c C nm Mac F expandA dg x s).serve
        (wireOn c C nm Mac F expandA fun _ => draws) u) := by
    rw [host_eq, serve_map, oracle_serve, Functor.map_map, Functor.map_map]
    exact leaves_map _ (leaves_mono (host_length c C nm Mac F expandA dg _ x s) fun y hy => grow (hy ▸ Nat.le_add_right _ _))
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;> simp only [others]
  · exact own _
  · split
    swap
    · exact own _
    next h =>
    obtain rfl : u = [] := ht.1 h.le
    simp only [outerCall, serve_seq, serve_call, map_bind]
    refine leaves_bind (P := fun y => ∃ w, y.2 = [started ρ w]) (leaves_map _ (leaves_all (fun w => ⟨w, rfl⟩) _)) ?_
    rintro ⟨_, _⟩ ⟨w, rfl⟩
    refine leaves_bind (wire_keeps c C nm Mac F expandA ..) fun y₁ h₁ => ?_
    refine leaves_bind (wire_keeps c C nm Mac F expandA ..) fun y₂ h₂ => ?_
    rw [host_eq, Functor.map_map, serve_map, oracle_serve, Functor.map_map, Functor.map_map]
    refine leaves_map _ (leaves_mono (host_length c C nm Mac F expandA dg _ _ s) fun y hy => ⟨fun l => ?_, fun j _ r₂ e₂ => ?_⟩)
    · exact absurd (hy.ge.trans (l.trans h.ge)) (by simp)
    obtain ⟨r₁, e₁, a₂, b₂⟩ := h₂.2 r₂ e₂
    obtain ⟨r₀, e₀, a₁, b₁⟩ := h₁.2 r₁ e₁
    obtain rfl := Option.some.inj e₀
    have ne : c + 2 ≠ c + 1 := (by decide : ∀ c : Party, c + 2 ≠ c + 1) c
    by_cases x : j = c + 2
    · rw [x, b₂ (by rw [a₁ _ ne]; exact Nat.zero_le _), a₁ _ ne]; rfl
    rw [a₂ j x]
    by_cases x' : j = c + 1
    · rw [x', b₁ (Nat.zero_le _)]; rfl
    · rw [a₁ j x']; rfl
  · split
    · exact ht
    next r e =>
    split
    · exact own _
    next h =>
    have hk : K i < s.length := (not_not.1 fun a => h (.inl a)) ▸ (List.getElem?_eq_some_iff.1 e).1
    split
    · simp only [pure_bind, serve_map, oracle_serve, Functor.map_map]
      exact leaves_map _ (leaves_all (fun _ => grow List.length_set.ge) _)
    · simp only [outerCall, serve_seq, serve_call, map_bind, serve_map, oracle_serve, Functor.map_map]
      refine leaves_bind (wire_keeps c C nm Mac F expandA ..) fun y hy => leaves_map _ (leaves_all (fun w =>
        ⟨fun l => hy.1 (ht.1 (List.length_set.ge.trans l)), fun j l r' e' => ?_⟩) _)
      obtain ⟨r₀, e₀, a, -⟩ := hy.2 r' e'
      replace l : s.length ≤ K j := List.length_set.ge.trans l
      rw [a j fun x => by rw [x] at l; omega]
      exact ht.2 j l r₀ e₀
  iterate 3
    · split
      exacts [ht, own _]
  exact own _
end Nunatak.Whole.Bound
