import KeyMoves.Bytes.Proof.AheadCaps
import KeyMoves.Bytes.Proof.CoreEarly
import KeyMoves.Bytes.Proof.Moves

/-! # With no accident both worlds run alike to the end -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical

section
variable {Z Q S α β : Type} {V : Z → Type} {R : Q → Type} (ω : (z : Z) → V z)
variable {h : (c : Q) → S → Prog Z V (R c × S)}
theorem solved_keeps {I : S → Prop} (hh : ∀ c s, I s → I (solve ω (h c s)).2) (p : Prog Q R α) {s} (i : I s) : I (solve ω (p.serve h s)).2 := by
  induction p generalizing s with
  | ret a => exact i
  | draw l k ih => exact ih _ i
  | ask c k ih => rw [Prog.serve, ← Prog.bind_eq, solve_bind]; exact ih _ (hh c s i)
/-- A measure that grows by at most one at a marked call, along the first part of a program. -/
theorem solved_counts {o : Q → Bool} {μ : S → ℕ} (hh : ∀ c s, μ (solve ω (h c s)).2 ≤ μ s + (o c).toNat) (p : Prog Q R α) {f : α → Prog Q R β} {n}
    (hp : (p >>= f).Calls o n) (s : S) : ∃ n', (f (solve ω (p.serve h s)).1).Calls o n' ∧ μ (solve ω (p.serve h s)).2 + n' ≤ μ s + n := by
  induction p generalizing s n with
  | ret a => exact ⟨n, hp, le_rfl⟩
  | draw l k ih => exact ih _ (hp _) s
  | ask c k ih =>
    rw [Prog.serve, ← Prog.bind_eq, solve_bind]
    obtain ⟨n', a, b⟩ := ih _ (hp.2 (solve ω (h c s)).1) (solve ω (h c s)).2
    exact ⟨n', a, by have := hh c s; have := hp.1; omega⟩
end

variable {T : Sorts} {F : Frame T} (G : Scene F) (ω : (z : Spot T) → Spot.Val F z) {α : Type}
variable {ω}
/-- One call names at most one term that can be found, and a ciphertext only at an encapsulation. -/
theorem answer_step (c : Call F) (u : Store F) : let u' := (solve ω (Store.answer G c u)).2
    u'.found G ≤ u.found G + c.isOracle.toNat ∧ u'.caps ≤ u.caps + c.encaps.toNat := by
  have one (u : Store F) (σ) (n m : ℕ) (hn : (G.shown σ (Raw.zero F)).isSome.toNat ≤ n) (hm : (∃ k, σ = .cap k) → 1 ≤ m) : let u' := (solve ω (u.fresh σ)).2
      u'.found G ≤ u.found G + n ∧ u'.caps ≤ u.caps + m := by
    obtain ⟨σ', a, e⟩ : ∃ σ', (σ' = σ ∨ σ' = .spare u.named.length) ∧ (solve ω (u.fresh σ)).2.named = σ' :: u.named :=
      ⟨_, by split; exacts [.inr rfl, .inl rfl], rfl⟩
    simp only [e, Store.found, Store.caps, List.countP_cons]
    refine ⟨Nat.add_le_add_left ?_ _, Nat.add_le_add_left ?_ _⟩ <;> rcases a with rfl | rfl
    · revert hn; cases (G.shown σ' (Raw.zero F)).isSome <;> simp
    · simp [Scene.shown]
    · split_ifs with h
      exacts [hm (by split at h; exacts [⟨_, rfl⟩, nomatch h]), Nat.zero_le _]
    · simp
  have plain {u : Store F} {σ} (hσ : ∀ k, σ ≠ .cap k) := one u σ 1 0 (Bool.toNat_le _) fun ⟨k, e⟩ => (hσ k e).elim
  have same {n m} : u.found G ≤ u.found G + n ∧ u.caps ≤ u.caps + m := ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
  rcases c with z | o | ⟨p, K, j, n⟩ | (x | _) | _ | _ | _ <;> simp only [Store.answer]
  case val =>
    split; · exact same
    split
    · split
      · rw [solve_map]; exact plain nofun
      · exact same
    · rename_i σ e
      rw [solve_map]; exact plain (by rintro k rfl; unfold Book.spot at e; (repeat' split at e) <;> cases e)
  case str =>
    split; · exact same
    rw [solve_map]; exact plain fun k e => by cases o <;> simp only [Store.term, Book.term] at e <;> (repeat' split at e) <;> cases e
  case coins =>
    split; · exact same
    rw [solve_map]; exact one u _ 1 1 (Bool.toNat_le _) fun _ => le_rfl
  case kem.link =>
    split; · exact same
    obtain ⟨b, c⟩ := one u (.cap (u.mode.toward x)) 1 1 (Bool.toNat_le _) fun _ => le_rfl
    obtain ⟨b', c'⟩ := one (solve ω (u.fresh (.cap (u.mode.toward x)))).2 (.sec (u.mode.toward x)) 0 0 le_rfl nofun
    simp only [solve_bind]
    exact ⟨b'.trans b, c'.trans c⟩
  all_goals exact same
theorem lift_serve (p : Prog (Call F) Call.Ans α) (u) : (lift p).serve (namer G) u = p.serve (Store.answer G) u := by
  simp only [lift, serve_via, serve_call, namer]
theorem desk_grows {η : Type} (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) (p : Tr F α) (y : Desk F × η) :
    (G.case ω (solve ω (p.serve (inner G h) y)).2.1).Notes y.1 := by
  refine solved_keeps ω (I := fun y' : Desk F × η => (G.case ω y'.1).Notes y.1) (fun c y' a => ?_) p ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  rw [inner, solve_map]
  rcases c with x | σ | _
  · simp only [desk, serve_map, solve_map]; exact a
  · cases σ <;> simp only [desk, serve_map, solve_map] <;> exact a
  · exact ⟨List.subset_append_of_subset_left _ a.1, List.subset_append_of_subset_left _ a.2.1, List.subset_append_of_subset_left _ a.2.2⟩

variable {C : Picks (On T)} {i : Bool}
/-- A move under the namer is the calls ahead and then the move, up to modes. -/
theorem told_val (m : @Move T) (z : Held T × Store F) : ∃ (p : Prog (Call F) Call.Ans Unit) (a b : Mode F),
    longer G.P (·.1) (midB C i G.P) m z.1 = (p >>= fun _ => world (midB C i G.P) m z.1) ∧ (p = pure () ∨ ∃ x, p = ahead G.P z.1.1.1 x) ∧
    let r := solve ω ((world (midB C i G.P) m z.1).serve (Store.answer G) { (solve ω (p.serve (Store.answer G) z.2)).2 with mode := a })
    solve ω (onBytes G (toldB G C i) m z) = (r.1.1, r.1.2, { r.2 with mode := b }) := by
  have plain : toldB G C i m z.1 = lift (world (midB C i G.P) m z.1) → solve ω (onBytes G (toldB G C i) m z) =
      let r := solve ω ((world (midB C i G.P) m z.1).serve (Store.answer G) z.2); (r.1.1, r.1.2, r.2) := fun e => by
    rw [onBytes, solve_map, e, lift_serve]
  cases m
  case act x ev =>
    by_cases w : Wire x
    · refine ⟨ahead G.P z.1.1.1 x, modeOf G z.1.1.1 x (solve ω ((ahead G.P z.1.1.1 x).serve (Store.answer G) z.2)).2.book, {}, if_pos w, .inr ⟨x, rfl⟩, ?_⟩
      simp only [onBytes, toldB, told, if_pos w, solve_map, serve_seq, solve_bind, lift_serve, tell, serve_call]; rfl
    · exact ⟨pure (), _, _, if_neg w, .inl rfl, plain (if_neg w)⟩
  all_goals exact ⟨pure (), _, _, rfl, .inl rfl, plain rfl⟩

theorem course (hC : i = true → PicksOk F G.P C) {N M : ℕ} (A : Prog (@Move T) (fun _ => @Answer T) α) {z : Held T × Store F} {y : View T × Desk F × Held T}
    (inv : (G.case ω y.2.1).Inv C i z y) {n m : ℕ} (hn : (A.serve (longer G.P (·.1) (midB (F := F) C i G.P)) z.1).Calls Call.isOracle n) (hN : z.2.found G + n ≤ N)
    (hm : (A.serve (world (midB (F := F) C i G.P)) z.1).Calls Call.encaps m) (hM : z.2.caps + m ≤ M)
    (no : ¬ Dies G (hostT G C i) (toldB G C i) (Tr.move G) N M ω A z y) :
    let r := solve ω (A.serve (onBytes G (toldB G C i)) z); let r' := solve ω (A.serve (onTable G (hostT G C i) (Tr.move G)) y)
    r.1 = r'.1 ∧ (G.case ω r'.2.2.1).Inv C i r.2 r'.2 := by
  induction A generalizing z y n m with
  | ret a => exact ⟨rfl, inv⟩
  | draw l k ih => exact ih _ inv (hn _) hN (hm _) hM no
  | ask c k ih =>
    simp only [Prog.serve, ← Prog.bind_eq, solve_bind] at hn hm ⊢
    obtain ⟨p, a, b, e, form, val⟩ := told_val G (ω := ω) (C := C) (i := i) c z
    rw [e, bind_assoc] at hn
    obtain ⟨n₁, h₁, f₁⟩ := solved_counts ω (μ := (·.found G)) (fun c u => (answer_step G c u).1) p hn z.2
    generalize eu : (solve ω (p.serve (Store.answer G) z.2)).2 = u at val f₁
    obtain ⟨n₂, h₂, f₂⟩ := solved_counts ω (μ := (·.found G)) (fun c u => (answer_step G c u).1) _ h₁ { u with mode := a }
    obtain ⟨m₂, g₂, c₂⟩ := solved_counts ω (μ := (·.caps)) (fun c u => (answer_step G c u).2) _ hm { u with mode := a }
    have caps : u.caps = z.2.caps := by
      rcases form with rfl | ⟨x, rfl⟩
      exacts [eu ▸ rfl, eu ▸ lift_serve G _ _ ▸ ahead_caps' inv x]
    obtain ⟨tr, base⟩ := inv.base
    have grows {β : Type} (q : Prog (Call F) Call.Ans β) {v} := solved_keeps ω (I := fun v : Store F => (G.case ω y.2.1).True' v.book ∧ z.2.book ≤ v.book)
      (h := Store.answer G) (fun c _ h => ⟨(Case.once_le h.1 c).1, h.2.trans (Case.once_le h.1 c).2⟩) q (s := v)
    have le := (grows (world (midB C i G.P) c z.1) (v := { u with mode := a }) (eu ▸ grows p ⟨(base _ fun _ _ => rfl).wf.fit.got, le_rfl⟩)).2
    generalize solve ω ((world (midB C i G.P) c z.1).serve (Store.answer G) { u with mode := a }) = r at val h₂ f₂ g₂ c₂ le
    have found : r.2.found G + n₂ ≤ N := by change r.2.found G + n₂ ≤ u.found G + n₁ at f₂; omega
    have made : r.2.caps + m₂ ≤ M := by change r.2.caps + m₂ ≤ u.caps + m at c₂; omega
    rw [Dies] at no
    replace no := fun h => no ⟨fun x hx => by obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx; exact Option.isSome_iff_exists.2 ⟨v, inv.pub.le x v hv⟩, h⟩
    split at no <;> rename_i good
    · have notes : (G.case ω (solve ω (onTable G (hostT G C i) (Tr.move G) c y)).2.2.1).Notes y.2.1 := by
        rw [onTable, solve_map]; exact desk_grows G ..
      obtain ⟨same, next⟩ := (G.case ω _).moveOk i hC c z y (inv_more inv notes (good.down (val ▸ le)))
        ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩ good
      change (solve ω (onBytes G (toldB G C i) c z)).1 = (solve ω (onTable G (hostT G C i) (Tr.move G) c y)).1 at same
      rw [same]
      refine ih _ next (n := n₂) (m := m₂) ?_ ?_ ?_ ?_ no <;> simp only [← same, val] <;> assumption
    · exact (no (val ▸ ⟨(Nat.le_add_right ..).trans found, (Nat.le_add_right ..).trans made⟩)).elim

end KeyMoves.Bytes
