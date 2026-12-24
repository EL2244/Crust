import Refine.Freshet.Proof.Carry.Joint
import Common.Tools.Encoding
/-! # Runs of the reduction on tables drawn as they are read, and the marks that the tables give -/
noncomputable section
namespace Refine.Freshet.Whole.Met
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
variable [Lock] {Y : Setting}

abbrev Seen (Y : Setting) := Tab (Point.Ans (G := Y.G))
/-- The second table holds all values of the first. -/
def Grown (S S' : Seen Y) : Prop := ∀ z v, S z = some v → S' z = some v
theorem Grown.trans {S S' S'' : Seen Y} (h : Grown S S') (h' : Grown S' S'') : Grown S S'' := fun z v e => h' z v (h z v e)
theorem Grown.ro {z} {S : Seen Y} {r} (hr : r ∈ (ro Point.law z S).support) : Grown S r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, old⟩ := mem_ro _ hr
  rw [e]
  refine ⟨fun y v hv => ?_, update_self ..⟩
  by_cases hy : y = z
  · subst hy; rw [update_self, old v hv]
  · rwa [update_of_ne hy]
theorem Grown.run {α : Type} (p : Dealing.O Y.G α) (S : Seen Y) : ∀ r ∈ (lawWith (Common.ro Point.law) p S).support, Grown S r.2 :=
  lawWith_inv (h := Common.ro Point.law) (Inv := Grown S) (fun _ _ hs _ hr => hs.trans (Grown.ro hr).1) p fun _ _ e => e

section Goes
variable (a : Rho × Mat) (k : Pairs Y) {α β : Type}
/-- Each run of p from the table S ends with a result and a table that meet Q. -/
def Goes (p : Below Y α) (S : Seen Y) (Q : α → Seen Y → Prop) : Prop :=
  ∀ m, ∀ r ∈ (lawWith (ro Point.law) (p.serve (beneath a k) m) S).support, Q r.1.1 r.2
variable {a k} {S : Seen Y} {Q : α → Seen Y → Prop}
theorem Goes.pure {v : α} (h : Q v S) : Goes a k (pure v) S Q := fun m r hr => by
  rw [serve_pure, mem_lawWith_pure] at hr; subst hr; exact h
theorem Goes.bind {p : Below Y β} {f : β → Below Y α} (h : Goes a k p S fun b S' => Goes a k (f b) S' Q) :
    Goes a k (p >>= f) S Q := fun m r hr => by
  rw [serve_seq, mem_lawWith_seq] at hr
  obtain ⟨x, hx, hr⟩ := hr
  exact h m x hx _ r hr
theorem Goes.map {p : Below Y β} {f : β → α} (h : Goes a k p S fun b => Q (f b)) : Goes a k (f <$> p) S Q := fun m r hr => by
  rw [serve_map, mem_lawWith_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact h m x hx
theorem Goes.any {p : Below Y α} (h : ∀ b S', Grown S S' → Q b S') : Goes a k p S Q := fun _ r hr => h _ _ (Grown.run _ S r hr)
theorem Goes.mono {p : Below Y α} {Q' : α → Seen Y → Prop} (h : Goes a k p S Q') (h' : ∀ b S', Grown S S' → Q' b S' → Q b S') :
    Goes a k p S Q := fun m r hr => h' _ _ (Grown.run _ S r hr) (h m r hr)
theorem Goes.ite {c : Prop} [Decidable c] {p p' : Below Y α} (h : c → Goes a k p S Q) (h' : ¬ c → Goes a k p' S Q) :
    Goes a k (if c then p else p') S Q := by split; exacts [h ‹_›, h' ‹_›]
/-- A step whose result does not matter. -/
theorem Goes.skip {p : Below Y β} {f : β → Below Y α} (h : ∀ b S', Grown S S' → Goes a k (f b) S' Q) : Goes a k (p >>= f) S Q :=
  .bind (.any h)
theorem Goes.call {z : Point Y.G} (hz : Callable z) {Q : Option z.Ans → Seen Y → Prop}
    (h : ∀ v S', Grown S S' → S' z = some v → Q (some v) S') : Goes a k (move (.call z)) S Q := fun m r hr => by
  have e : (move (.call z)).serve (beneath a k) m = (fun v => (some v, m)) <$> (Common.call z : Dealing.O Y.G z.Ans) := by
    rw [move, serve_call, beneath]
    cases z with
    | coins => exact hz.elim
    | salt κ i l => simp only [Dealing.host]; rw [if_pos (show i ∈ Y.C ∨ l ∈ Y.C from hz)]; rfl
    | _ => rfl
  rw [e, mem_lawWith_map, lawWith_call] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact h _ _ (Grown.ro hx).1 (Grown.ro hx).2
/-- A fetched table holds the drawn values at the listed points, and keeps those that it held. -/
theorem Goes.fetch {T : Y.Table} {zs : List (Point Y.G)} (hz : ∀ z ∈ zs, Callable z) {Q : Y.Table → Seen Y → Prop}
    (h : ∀ T' S', Grown S S' → (∀ z ∈ zs, S' z = some (T' z)) → (∀ z, S z = some (T z) ∨ z ∉ zs → T' z = T z) → Q T' S') :
    Goes a k (fetch T zs) S Q := by
  unfold Whole.fetch
  induction zs generalizing T S with
  | nil => exact .pure (h T S (fun _ _ e => e) nofun fun _ _ => rfl)
  | cons z zs ih =>
    rw [List.foldlM_cons]
    refine .bind (.map (.call (hz z List.mem_cons_self) fun v S₁ g e => ?_))
    refine ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)) fun T' S' g' new old => h T' S' (g.trans g') (fun y hy => ?_) fun y hy => ?_
    · rcases List.mem_cons.1 hy with rfl | hy
      · have e' : S₁ y = some (update T y ((some v).getD (T y)) y) := by rw [update_self]; exact e
        rw [old y (.inl e')]; exact g' _ _ e'
      · exact new y hy
    · by_cases c : y = z
      · subst c
        have was := hy.resolve_right (not_not.2 List.mem_cons_self)
        have ev : v = T y := Option.some.inj (e.symm.trans (g _ _ was))
        rw [old y (.inl (by rw [update_self]; exact e)), update_self]; exact ev
      · rw [old y (hy.imp (fun was => by rw [update_of_ne c]; exact g _ _ was) fun n m => n (List.mem_cons_of_mem _ m)), update_of_ne c]
theorem Goes.fetch_then {T : Y.Table} {zs : List (Point Y.G)} (hz : ∀ z ∈ zs, Callable z) {f : Y.Table → Below Y α}
    (h : ∀ T' S', Grown S S' → (∀ z ∈ zs, S' z = some (T' z)) → (∀ z, S z = some (T z) ∨ z ∉ zs → T' z = T z) → Goes a k (f T') S' Q) :
    Goes a k (Whole.fetch T zs >>= f) S Q := .bind (.fetch hz h)
end Goes

/-! ## Marks -/

/-- The 64 bytes that an answer gives to a mark. The other points keep their names, so they meet nothing. -/
def markOf : (z : Point Y.G) → z.Ans → Bytes ⊕ Point Y.G
  | .h _, o => .inl (take 64 o)
  | .g (.digest _), d => .inl (.ofFn d)
  | .g (.table ..), d => .inl (.ofFn d)
  | .tab .., d => .inl (.ofFn d)
  | z, _ => .inr z
def Collide (S : Seen Y) : Prop := ∃ z z' v v', z ≠ z' ∧ S z = some v ∧ S z' = some v' ∧ markOf z v = markOf z' v'
theorem Collide.mono {S S' : Seen Y} (h : Collide S) (g : Grown S S') : Collide S' :=
  let ⟨z, z', v, v', ne, e, e', r⟩ := h; ⟨z, z', v, v', ne, g _ _ e, g _ _ e', r⟩
/-- The table gives the mark b at some point. -/
def Named (S : Seen Y) (b : Bytes) : Prop := ∃ z v, S z = some v ∧ markOf z v = .inl b
theorem Named.mono {S S' : Seen Y} {b} (h : Named S b) (g : Grown S S') : Named S' b := let ⟨z, v, e, r⟩ := h; ⟨z, v, g z v e, r⟩
/-- The table gives a mark of all zeros or all ones. -/
def Odd (S : Seen Y) : Prop := Named S (zeros 64) ∨ Named S plain
theorem Odd.mono {S S' : Seen Y} (h : Odd S) (g : Grown S S') : Odd S' := h.imp (·.mono g) (·.mono g)
/-- The table holds v at the point of the message M: its digest, or a message representative that ends in M. -/
def Tied (S : Seen Y) (tab : Bytes) (final : Bool) (M v : Bytes) : Prop := ∃ z w, S z = some w ∧ markOf z w = .inl v ∧
  ∃ pre : Bytes, pre.length = 114 ∧ z = if final then .h (pre ++ M) else .g (.digest (tab ++ M))
theorem Tied.mono {S S' : Seen Y} {tab final M v} (h : Tied S tab final M v) (g : Grown S S') : Tied S' tab final M v :=
  let ⟨z, w, e, r⟩ := h; ⟨z, w, g z w e, r⟩
theorem Tied.named {S : Seen Y} {tab final M v} (h : Tied S tab final M v) : Named S v := let ⟨z, w, e, f, _⟩ := h; ⟨z, w, e, f⟩
theorem Tied.collide {S : Seen Y} {tab final M M' v} (h : Tied S tab final M v) (h' : Tied S tab final M' v) (ne : M ≠ M') :
    Collide S := by
  obtain ⟨z, w, e, f, pre, l, hz⟩ := h
  obtain ⟨z', w', e', f', pre', l', hz'⟩ := h'
  refine ⟨z, z', w, w', fun q => ne ?_, e, e', f.trans f'.symm⟩
  have q := hz.symm.trans (q.trans hz')
  cases final
  · simpa using q
  · exact (List.append_inj (by simpa using q) (l.trans l'.symm)).2
/-- The table holds b as the digest of a table, which begins with the digest of a plan of session κ. -/
def Tabbed (S : Seen Y) (κ : Fin Y.U) (b : Bytes) : Prop := ∃ (π : Dealing.Plan Y.G) (keys : _) (pd tab : Dig) (tb : Bytes) (e : _),
  S (.tab κ π keys) = some pd ∧ S (.g (.table (.ofFn pd ++ tb) e)) = some tab ∧ b = .ofFn tab
theorem Tabbed.mono {S S' : Seen Y} {κ b} (h : Tabbed S κ b) (g : Grown S S') : Tabbed S' κ b :=
  let ⟨π, keys, pd, tab, tb, e, p, q, r⟩ := h; ⟨π, keys, pd, tab, tb, e, g _ _ p, g _ _ q, r⟩
theorem Tabbed.collide {S : Seen Y} {κ κ' b} (h : Tabbed S κ b) (h' : Tabbed S κ' b) (ne : κ ≠ κ') : Collide S := by
  obtain ⟨π, keys, pd, tab, tb, e, p, q, r⟩ := h
  obtain ⟨π', keys', pd', tab', tb', e', p', q', r'⟩ := h'
  by_cases c : pd = pd'
  · exact ⟨.tab κ π keys, .tab κ' π' keys', pd, pd', fun x => ne (Point.tab.inj x).1, p, p', congrArg (fun d : Dig => Sum.inl (List.ofFn d)) c⟩
  · refine ⟨.g (.table (.ofFn pd ++ tb) e), .g (.table (.ofFn pd' ++ tb') e'), tab, tab', fun x => c ?_, q, q', congrArg Sum.inl (r.symm.trans r')⟩
    exact List.ofFn_injective (List.append_inj (Views.GIn.table.inj (Point.g.inj x)).1 (by simp)).1

/-- A new answer gives a named mark with chance 2^-512 at most. -/
theorem mark_mass (z : Point Y.G) (b : Bytes) : mean (Point.law z) (fun v => ind (markOf z v = .inl b)) ≤ 1 / 2 ^ 512 := by
  have dig : mean (unif Dig) (fun d => ind ((Sum.inl (List.ofFn d) : Bytes ⊕ Point Y.G) = .inl b)) ≤ 1 / 2 ^ 512 := by
    have := mean_unif_set {d : Dig | List.ofFn d = b} 1 (Set.encard_le_one_iff.2 fun d d' e e' =>
      List.ofFn_injective (e.trans e'.symm))
    rw [card_Dig, Nat.cast_one] at this
    exact (mean_ind_mono _ fun _ _ e => Sum.inl.inj e).trans this
  cases z with
  | h x =>
    have := mean_take_set 64 (by norm_num) {b} 1 (by simp)
    rw [Nat.cast_one] at this
    exact (mean_ind_mono _ fun _ _ e => Sum.inl.inj e).trans this
  | g z =>
    cases z with
    | digest => exact dig
    | table => exact dig
    | _ => simp [markOf]
  | tab => exact dig
  | _ => simp [markOf]
theorem mark_inr {z z' : Point Y.G} {v} (h : markOf z v = .inr z') : z = z' := by
  cases z with
  | g z => cases z <;> cases h <;> rfl
  | _ => cases h <;> rfl

end Refine.Freshet.Whole.Met
