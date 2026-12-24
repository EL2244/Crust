import Refine.GraupelReshare.Statement
import Refine.Graupel.Proof.Value
import Refine.Graupel.Proof.Replies
import Refine.Graupel.Proof.Gated
import Common.Tools.Prog
/-! # Participants of a run, and the value of the model's programs -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
variable {L : Line} {q : Request L} {α β : Type}
theorem mem_members {k : Number} : k ∈ members q ↔ q.Old k ∨ q.New k := by
  unfold members; exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
theorem old_party (j : Party) : (oldNo j).party = j := Fin.ext (by simp [oldNo, Number.party, Fin.ofNat, Nat.mod_eq_of_lt j.2])
theorem new_party (i : Party) : (newNo i).party = i := Fin.ext (by simp [newNo, Number.party, Fin.ofNat, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
theorem old_val (j : Party) : (oldNo j).val = j.val := rfl
theorem new_val (i : Party) : (newNo i).val = 128 + i.val := by simp [newNo]; omega
theorem old_mem {j : Party} : oldNo j ∈ members q ↔ j ∈ q.signers := by
  rw [mem_members, Request.Old, Request.New, old_party, old_val]
  have := j.2
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · omega
  · exact fun h => .inl ⟨this, h⟩
theorem new_mem {i : Party} : newNo i ∈ members q ↔ i.val < L.n q.new := by
  rw [mem_members, Request.Old, Request.New, new_party, new_val]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · omega
    · exact h
  · exact fun h => .inr ⟨by omega, h⟩
theorem oldNo_inj : Function.Injective oldNo := fun a b h => Fin.ext (by simpa [oldNo] using congrArg Fin.val h)
theorem newNo_inj : Function.Injective newNo := fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [newNo] at this; omega)
theorem number_cases (k : Number) : (∃ j, k = oldNo j) ∨ ∃ i, k = newNo i := by
  by_cases h : k.val < 128
  · exact .inl ⟨⟨k.val, h⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨k.val - 128, by omega⟩, Fin.ext (by simp [newNo]; omega)⟩
theorem oldNo_lt {a b : Party} : oldNo a < oldNo b ↔ a < b := by rw [Fin.lt_def, Fin.lt_def, old_val, old_val]
theorem old_lt_new (a b : Party) : oldNo a < newNo b := by rw [Fin.lt_def, old_val, new_val]; omega
theorem not_new_lt_old (a b : Party) : ¬ newNo a < oldNo b := by rw [Fin.lt_def, old_val, new_val]; omega
theorem newNo_lt {a b : Party} : newNo a < newNo b ↔ a < b := by rw [Fin.lt_def, Fin.lt_def, new_val, new_val]; omega
theorem old_ne_new (a b : Party) : oldNo a ≠ newNo b := fun e => by have := congrArg Fin.val e; rw [old_val, new_val] at this; omega
theorem card_below (m : ℕ) (h : m ≤ 128) : #({i : Party | i.val < m} : Finset Party) = m := by
  have e : ({i : Party | i.val < m} : Finset Party).image Fin.val = Finset.range m := by
    ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩
  have := Finset.card_image_of_injective ({i : Party | i.val < m} : Finset Party) Fin.val_injective
  rw [e, Finset.card_range] at this; exact this.symm
theorem members_eq (h : L.n q.new ≤ 128) : members q = q.signers.image oldNo ∪ ({i : Party | i.val < L.n q.new} : Finset Party).image newNo := by
  ext k
  rcases number_cases k with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · rw [old_mem]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => .inl ⟨j, h, rfl⟩
    · rintro (⟨a, ha, e⟩ | ⟨a, -, e⟩)
      · rwa [← oldNo_inj e]
      · first | exact absurd e (old_ne_new _ _) | exact absurd e.symm (old_ne_new _ _)
  · rw [new_mem]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => .inr ⟨i, h, rfl⟩
    · rintro (⟨a, -, e⟩ | ⟨a, ha, e⟩)
      · first | exact absurd e (old_ne_new _ _) | exact absurd e.symm (old_ne_new _ _)
      · rwa [← newNo_inj e]
theorem card_members (h : L.n q.new ≤ 128) : #(members q) = #q.signers + L.n q.new := by
  rw [members_eq h, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ oldNo_inj,
    Finset.card_image_of_injective _ newNo_inj]
  · rw [card_below _ h]
  · rw [Finset.disjoint_left]
    rintro k hk hk'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨b, -, e⟩ := Finset.mem_image.1 hk'
    first | exact absurd e (old_ne_new _ _) | exact absurd e.symm (old_ne_new _ _)
theorem place_old {j : Party} (h : j ∈ q.signers) : place (members q) (oldNo j) = place q.signers j := by
  unfold place
  rw [show ({k ∈ members q | k < oldNo j} : Finset Number) = ({i ∈ q.signers | i < j} : Finset Party).image oldNo from ?_,
    Finset.card_image_of_injective _ oldNo_inj]
  ext k
  simp only [Finset.mem_filter, Finset.mem_image]
  rcases number_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [old_mem]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨a, ⟨h1, oldNo_lt.1 h2⟩, rfl⟩
    · rintro ⟨b, ⟨h1, h2⟩, e⟩; rw [← oldNo_inj e]; exact ⟨h1, oldNo_lt.2 h2⟩
  · constructor
    · rintro ⟨-, h2⟩; exact absurd h2 (not_new_lt_old _ _)
    · rintro ⟨b, -, e⟩; first | exact absurd e (old_ne_new _ _) | exact absurd e.symm (old_ne_new _ _)
theorem place_new {i : Party} (h : i.val < L.n q.new) : place (members q) (newNo i) = #q.signers + i.val := by
  unfold place
  rw [show ({k ∈ members q | k < newNo i} : Finset Number) = q.signers.image oldNo ∪
      ({a : Party | a < i} : Finset Party).image newNo from ?_, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ oldNo_inj, Finset.card_image_of_injective _ newNo_inj]
  · rw [show ({a : Party | a < i} : Finset Party) = ({a : Party | a.val < i.val} : Finset Party) from by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def], card_below _ (by omega)]
  · rw [Finset.disjoint_left]
    rintro k hk hk'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨b, -, e⟩ := Finset.mem_image.1 hk'
    first | exact absurd e (old_ne_new _ _) | exact absurd e.symm (old_ne_new _ _)
  ext k
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  rcases number_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [old_mem]
    constructor
    · exact fun ⟨h1, _⟩ => .inl ⟨a, h1, rfl⟩
    · rintro (⟨b, h1, e⟩ | ⟨b, -, e⟩)
      · rw [← oldNo_inj e]; exact ⟨h1, old_lt_new _ _⟩
      · first | exact absurd e (old_ne_new _ _) | exact absurd e.symm (old_ne_new _ _)
  · rw [new_mem]
    constructor
    · rintro ⟨-, h2⟩; exact .inr ⟨a, by simpa using newNo_lt.1 h2, rfl⟩
    · rintro (⟨b, -, e⟩ | ⟨b, h1, e⟩)
      · first | exact absurd e (old_ne_new _ _) | exact absurd e.symm (old_ne_new _ _)
      · rw [← newNo_inj e]; have h1' : b < i := by simpa using h1
        exact ⟨by have := Fin.lt_def.1 h1'; omega, newNo_lt.2 h1'⟩
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (s : Seed)
theorem serve_call' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) :
    (call x : Prog Q R (R x)).serve h s = h x s := by
  show h x s >>= (fun r => pure (r.1, r.2)) = h x s
  simp
theorem serve_sample' {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : PMF γ) (s : σ) :
    (sample p : Prog Q R γ).serve h s = (·, s) <$> sample p := rfl
@[simp] theorem run_pure (a : α) : C.run c g (pure a) s = (a, g) := by
  rfl
@[simp] theorem run_bind (p : Steps C.E C.L Capsule α) (f : α → Steps C.E C.L Capsule β) :
    C.run c g (p >>= f) s = C.run c (C.run c g p s).2 (f (C.run c g p s).1) s := by
  simp only [Setting.run]; rw [Common.Prog.bind_eq, Common.Prog.serve_bind, ← Common.Prog.bind_eq, value_bind]
@[simp] theorem run_map (f : α → β) (p : Steps C.E C.L Capsule α) :
    C.run c g (f <$> p) s = (f (C.run c g p s).1, (C.run c g p s).2) := by
  rw [map_eq_bind_pure_comp, run_bind]; rfl
@[simp] theorem run_seed : C.run c g (sample (unif Seed)) s = (s, g) := by
  simp only [Setting.run, serve_sample', value_map, value_seed]
@[simp] theorem run_digest (x : RunInput C.L) : C.run c g (digestOf x) s = (C.F.hash (.inr x), g) := by
  simp only [Setting.run, digestOf, serve_call']; rfl
@[simp] theorem run_keys (x : KeyCall C.L Capsule) :
    C.run c g (keys x) s = Reshare.Ring.answer (kem := C.M.kem) C.F C.ek c.seat.2 x g := by
  simp only [Setting.run, Reshare.keys, serve_call']; rfl
@[simp] theorem run_oracle (z : Oracles) : C.run c g (call (Ask.oracle z)) s = (C.W z, g) := by
  simp only [Setting.run, serve_call']; rfl
/-- Calls that leave the key store as it is. -/
theorem run_whenever {n : ℕ} (p : Fin n → Prop) (f : Fin n → Steps C.E C.L Capsule α) (v : Fin n → α)
    (h : ∀ k, p k → C.run c g (f k) s = (v k, g)) : C.run c g (whenever p f) s = (fun k => if p k then some (v k) else none, g) := by
  unfold whenever
  induction n with
  | zero => simp only [each, run_pure]; congr 1; funext k; exact k.elim0
  | succ n ih =>
    rw [Common.each_succ, run_bind, run_bind]
    have h0 : C.run c g (if p 0 then some <$> f 0 else pure none) s = (if p 0 then some (v 0) else none, g) := by
      split
      · rw [run_map, h 0 ‹_›]
      · rfl
    rw [h0]
    dsimp only
    rw [ih (fun k => p k.succ) (fun k => f k.succ) (fun k => v k.succ) (fun k hk => h k.succ hk), run_pure]
    congr 1; funext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp
/-- The key of the pair with participant k. -/
def Setting.pairKey (r : ℕ) (o : Role C.L) (k : Number) : Key := if o.q.Keyed o.me k then g.made r k else g.held k.party
/-- The tag on a view in the pair with k, from the sender. -/
def Setting.tagOf (r : ℕ) (o : Role C.L) (rid : Digest) (t : TagName) (view : Digest) (k sender : Number) : Key :=
  C.F.prf (C.pairKey g r o k) (.tag (o.tagIn rid t view k sender))
theorem run_tags (r : ℕ) (o : Role C.L) (P : Number → Prop) (rid : Digest) (t : TagName) (view : Digest) :
    C.run c g (o.tags r P rid t view) s = (fun k => if P k ∧ k ≠ o.me then some (C.tagOf g r o rid t view k o.me) else none, g) := by
  unfold Role.tags
  refine (run_whenever C c g s _ _ (fun k => C.tagOf g r o rid t view k o.me) fun k _ => ?_).trans ?_
  · rw [run_keys]
    by_cases hk : o.q.Keyed o.me k <;> simp [Role.ref, hk, Reshare.Ring.answer, Setting.tagOf, Setting.pairKey]
  · congr 1; funext k; by_cases h : P k ∧ k ≠ o.me
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
theorem run_heard (r : ℕ) (o : Role C.L) (P : Number → Prop) (rid : Digest) (t : TagName) (view : Digest)
    (x : Number → Option Key) (hx : On (fun k => P k ∧ k ≠ o.me) x) : C.run c g (o.heard r P rid t view x) s =
      (∀ k, P k ∧ k ≠ o.me → x k = some (C.tagOf g r o rid t view k k), g) := by
  unfold Role.heard
  rw [run_map, run_whenever C c g s _ _ (fun k => decide (C.F.prf (C.pairKey g r o k) (.tag (o.tagIn rid t view k k)) = (x k).getD 0)) fun k _ => by
    rw [run_keys]; by_cases hk : o.q.Keyed o.me k <;> simp [Role.ref, hk, Reshare.Ring.answer, Setting.pairKey]]
  simp only [Prod.mk.injEq, and_true, Setting.tagOf]
  refine propext ⟨fun ⟨_, h⟩ k hk => ?_, fun h => ⟨hx, fun k => ?_⟩⟩
  · have := h k; rw [if_pos hk] at this
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hx k).2 hk)
    rw [hy] at this ⊢; simp at this; exact congrArg some this.symm
  · split
    · rename_i hk; rw [h k hk]; simp
    · simp
end Refine.GraupelReshare
