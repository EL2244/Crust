import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.NamesBase
/-! # The table game on places in use reads nothing of an unused place -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Rare
open Classical Common Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (pickOne)
variable {G : Setup} {k : Kit G} {S : Type} {RS : S → Type}

abbrev InUse (b : Book k) (e : Spot k) : Prop := true = true → e ∈ b.made
/-- The two states agree but at the place e, which is unused and has the ciphertext c in the first. -/
structure Rel (e : Spot k) (c : Bytes) (s s' : Eager k) : Prop where
  free : e ∉ s.1.made
  made : s'.1.made = s.1.made
  down : s'.1.down = s.1.down
  seen : s'.2.seen = s.2.seen
  seeds : s'.2.coins.1 = s.2.coins.1
  here : s.2.pub.2 e = c
  off : ∀ e' ≠ e, s'.1.pub.2 e' = s.1.pub.2 e' ∧ s'.2.pub.2 e' = s.2.pub.2 e' ∧ s'.2.key e' = s.2.key e' ∧ s'.2.coins.2 e' = s.2.coins.2 e'
variable {e : Spot k} {c : Bytes} {s s' : Eager k}
theorem Rel.ne (r : Rel e c s s') {e' : Spot k} (m : e' ∈ s.1.made) : e' ≠ e := fun q => r.free (q ▸ m)
/-- A read of the table. -/
def rd (s : Eager k) (x : (box k).Place × (box k).X) : Prog ((Fin 1 → Spot k ⊕ MoulinMajority.Coins) × (box k).X) (fun _ => Stream) Stream :=
  if s.2.Allows (fun _ => x.1) x.2 then call (tablePoint InUse s x) else pure 0
theorem Rel.rd (r : Rel e c s s') (x : (box k).Place × (box k).X) (u : ∀ e', x.1 = .sent e' ∨ x.1 = .got e' → e' ∈ s.1.made) : rd s' x = rd s x := by
  have a : s'.2.Allows (fun _ => x.1) x.2 ↔ s.2.Allows (fun _ => x.1) x.2 :=
    forall_congr' fun j => forall_congr' fun e' => imp_congr_right fun q => by
      show _ ∧ s'.2.pub.2 e' ∈ _ ↔ _ ∧ s.2.pub.2 e' ∈ _
      rw [(r.off e' (r.ne (u e' q))).2.1]
  have p : tablePoint InUse s' x = tablePoint InUse s x := by
    obtain ⟨pl, y⟩ := x
    refine Prod.ext (funext fun j => ?_) rfl
    cases pl with
    | sent e' => rfl
    | got e' => rfl
    | str key =>
      refine congrArg (fun o : Option (Spot k) => o.elim (Sum.inr key) Sum.inl) (congrArg pickOne (funext fun e' => propext ?_))
      show ((∃ e'' ∈ s'.2.seen, _) ∧ (true = true → e' ∈ s'.1.made)) ∧ (_ ∧ s'.2.pub.2 e' ∈ _) ∧ s'.2.key e' = key ↔
        ((∃ e'' ∈ s.2.seen, _) ∧ (true = true → e' ∈ s.1.made)) ∧ (_ ∧ s.2.pub.2 e' ∈ _) ∧ s.2.key e' = key
      rw [r.seen, r.made]
      refine and_congr_right fun q => ?_
      have o := r.off e' (r.ne (q.2 rfl))
      rw [o.2.1, o.2.2.1]
  unfold Rare.rd; rw [p]; exact if_congr a rfl rfl
theorem inOpen_str (key y : Bytes) (e' : Spot k) : ¬ ((inOpen (k := k) key y).1 = .sent e' ∨ (inOpen (k := k) key y).1 = .got e') := by
  unfold inOpen; split_ifs <;> simp
theorem next_congr {b b' : Book k} (m : b'.made = b.made) (d : b'.down = b.down) (g h : Party G) : b'.next g h = b.next g h := by
  obtain ⟨p, l, o⟩ := b; obtain ⟨p', l', o'⟩ := b'; cases m; cases d; rfl
theorem direct_step (r : Rel e c s s') (x : RingCall G) :
    (∃ f s₁ s₁', direct (tablePoint InUse) InUse x s = (·, s₁) <$> f ∧ direct (tablePoint InUse) InUse x s' = (·, s₁') <$> f ∧ Rel e c s₁ s₁') ∨
      ∃ y, direct (tablePoint InUse) InUse x s = pure y ∧ e ∈ y.2.1.made := by
  cases x with
  | ask key y => exact .inl ⟨rd s (inOpen key y), s, s', rfl, congrArg (fun p => (·, s') <$> p) (r.rd _ fun e' q => (inOpen_str key y e' q).elim), r⟩
  | mine n y =>
    have u : s'.1.under n y = s.1.under n y := by unfold Book.under; rw [r.made]
    refine .inl ⟨rd s (s.1.under n y), s, s', rfl, congrArg (fun p => (·, s') <$> p) ((congrArg (rd s') u).trans (r.rd _ fun e' q => ?_)), r⟩
    unfold Book.under at q
    cases m : s.1.made[n]? with
    | none => rw [m] at q; exact (inOpen_str [] y e' q).elim
    | some e₀ =>
      rw [m] at q
      rcases q with q | q
      · cases q; exact List.mem_of_getElem? m
      · cases q
  | theirs h ct y =>
    have u : (pickOne fun e' : Spot k => InUse s'.1 e' ∧ e'.1.1.2 = h ∧ s'.2.pub.2 e' = ct) =
        pickOne fun e' : Spot k => InUse s.1 e' ∧ e'.1.1.2 = h ∧ s.2.pub.2 e' = ct := congrArg pickOne (funext fun e' => propext (by
      unfold InUse; rw [r.made]
      exact and_congr_right fun q => by rw [(r.off e' (r.ne (q rfl))).2.1]))
    have d : Box.decaps h ct s'.2 = Box.decaps h ct s.2 := by unfold Box.decaps; rw [r.seeds]
    let pl (s : Eager k) : (box k).Place × (box k).X := ((pickOne fun e' : Spot k => InUse s.1 e' ∧ e'.1.1.2 = h ∧ s.2.pub.2 e' = ct).elim
      (.str (Box.decaps h ct s.2)) (Box.Place.got (M := box k)), y, none)
    have e₁ : pl s' = pl s := by simp only [pl, u, d]
    refine .inl ⟨rd s (pl s), s, s', rfl, congrArg (fun p => (·, s') <$> p) ((congrArg (rd s') e₁).trans (r.rd _ fun e' q => ?_)), r⟩
    simp only [pl, pickOne] at q
    split_ifs at q with m
    · rcases q with q | q
      · cases q
      · cases q; exact m.choose_spec.1 rfl
    · rcases q with q | q <;> cases q
  | enc g h co =>
    have u : s'.1.next g h = s.1.next g h := next_congr r.made r.down g h
    cases m : s.1.next g h with
    | none => exact .inl ⟨pure none, s, s', by simp only [direct, m]; rfl, by simp only [direct, u, m]; rfl, r⟩
    | some e₀ =>
      by_cases q : e₀ = e
      · exact .inr ⟨_, by simp only [direct, m]; rfl, by simp [q]⟩
      · refine .inl ⟨pure (some (s.1.pub.2 e₀, s.1.made.length)), ({ s.1 with made := s.1.made ++ [e₀] }, s.2), ({ s'.1 with made := s'.1.made ++ [e₀] }, s'.2),
          by simp only [direct, m]; rfl, by simp only [direct, u, m, Option.elim_some, (r.off e₀ q).1, r.made]; rfl, ?_⟩
        exact ⟨by simpa [r.free] using Ne.symm q, by simp [r.made], r.down, r.seen, r.seeds, r.here, r.off⟩
  | fall h =>
    have l : (s'.1.made.map fun e' => if e'.1.1.1 = h then List.ofFn (s'.2.coins.2 e') else []) =
        s.1.made.map fun e' => if e'.1.1.1 = h then List.ofFn (s.2.coins.2 e') else [] := by
      rw [r.made]; exact List.map_congr_left fun e' m => by rw [(r.off e' (r.ne m)).2.2.2]
    refine .inl ⟨pure (s.2.coins.1 h, ((s.1.made.map fun e' => if e'.1.1.1 = h then List.ofFn (s.2.coins.2 e') else []).getD · [])), _, _, rfl,
      by simp only [direct, l, r.seeds]; rfl, ?_⟩
    exact ⟨r.free, r.made, by simp [r.down], by simp only [r.seen, r.made], r.seeds, r.here, r.off⟩
theorem direct_stay (x : RingCall G) (s : Eager k) (m : e ∈ s.1.made) : Leaves (fun r => e ∈ r.2.1.made) (direct (tablePoint InUse) InUse x s) := by
  cases x with
  | ask key y => exact Hop.leaves_map _ fun _ => m
  | mine n y => exact Hop.leaves_map _ fun _ => m
  | theirs h ct y => exact Hop.leaves_map _ fun _ => m
  | enc g h co =>
    show e ∈ ((s.1.next g h).elim _ _ : _ × Eager k).2.1.made
    cases s.1.next g h with
    | none => exact m
    | some e₀ => exact List.mem_append_left _ m
  | fall h => exact m
end MoulinHelped.Adaptive.OnBytes.Superposed.Rare
