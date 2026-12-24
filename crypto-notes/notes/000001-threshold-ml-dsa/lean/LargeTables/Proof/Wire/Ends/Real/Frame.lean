import LargeTables.Proof.Wire.Ends.Real.Tools

/-! # Steps that keep wires, points and noises -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}

/-- The values of items that were drawn stay. -/
def Stays (made : Set Item) (V V' : Vault p) : Prop := (∀ a, .attempt a ∈ made → V'.nonces a = V.nonces a ∧ V'.masks a = V.masks a) ∧
  (∀ κ, .kit κ ∈ made → V'.kits κ = V.kits κ) ∧ ∀ n, .coin n ∈ made → V'.coins n = V.coins n
theorem Stays.refl (made : Set Item) (V : Vault p) : Stays made V V := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
theorem learn_stays {made seen : Set Item} {V V' : Vault p} (h : Stays made V V') (sub : seen ⊆ made) (m : Named R) (hm : m.item ∈ seen) (s d) :
    m.learn C' s (cutVault seen V') d = m.learn C' s (cutVault seen V) d := by
  have e₁ : cutNonces seen V'.nonces = cutNonces seen V.nonces := funext fun b => if_ctx_congr Iff.rfl (fun e => (h.1 b (sub e)).1) fun _ => rfl
  have e₂ : cutKits seen V'.kits = cutKits seen V.kits := funext fun b => if_ctx_congr Iff.rfl (fun e => h.2.1 b (sub e)) fun _ => rfl
  funext j x
  cases m with
  | attempt a => simp only [Named.learn, cutVault, e₁, (h.1 a (sub hm)).2]
  | kit κ => simp only [Named.learn]; rw [show (cutVault seen V').kits = (cutVault seen V).kits from e₂]
  | coin n => simp only [Named.learn, cutVault, h.2.2 n (sub hm)]
theorem Holds.grow {T T' : Cells R} {y d} (h : Holds T y d) (e : Grows T T') : Holds T' y d := by
  cases y with
  | coin => trivial
  | _ => exact e _ _ h

variable (g C C' key) in
/-- The states after a step that names nothing and sends no Commit. -/
structure After (t : Stock R) (s : State R) (T : Cells R) (t' : Stock R) (u : State R × Rec R × Mem R) (T' : Cells R) : Prop where
  inv : Inv g C C' key u.1 u.2.1
  set : u.2.2.set = fun _ => none
  (book : t'.desk.book = u.1.desk.book) (committed : t'.desk.committed = u.1.desk.committed) (shifts : t'.desk.shifts = u.1.desk.shifts)
  (vault : t'.vault = u.1.vault) (shared : t'.shared = u.1.shared)
  (wires : t'.wires = t.wires) (mine : t'.desk.mine = t.desk.mine) (named : u.1.named = s.named) (mine' : u.1.desk.mine = s.desk.mine)
  (shared' : u.1.shared = s.shared) (noise : u.1.noise = s.noise)
  marks : ∀ j y, u.1.desk.book.mark j y ≠ none → s.desk.book.mark j y ≠ none
  stays : Stays s.desk.book.made s.vault u.1.vault
  off : Off T T'
theorem After.points {t t' : Stock R} {s u T T'} (h : After g C C' key t s T t' u T') (k : Kept g C C' key s) (q : Points C' key t s T) :
    Points C' key t' u.1 T' := by
  refine ⟨fun y e => ?_, fun y m seen e => ?_, fun e => ?_⟩
  · obtain ⟨a, b, c⟩ := q.unnamed y (h.named ▸ e)
    exact ⟨h.wires ▸ a, fun x e => (h.off.2 _ (by simp)).trans (b x e), fun x e => (h.off.2 _ (by simp)).trans (c x e)⟩
  · rw [h.named] at e
    obtain ⟨d, a, b, c⟩ := q.named y m seen e
    obtain ⟨i, -, s₁, s₂, -⟩ := k.named y m seen e
    simp only [learn_stays h.stays s₂ m (i ▸ s₁), h.wires, h.mine]
    exact ⟨d, a.grow h.off.1, b, fun j e => c j (h.marks j y e)⟩
  · rw [h.mine, h.mine']; exact q.key (h.shared' ▸ e)
theorem After.rel {t t' : Stock R} {TX TX' : Tab (XVal R)} {s B M u T T'} (r : Rel g C C' key (t, TX) ((s, B, M), T)) (h : After g C C' key t s T t' u T')
    (same : u.1.desk.book.committed = s.desk.book.committed) (c₁ : ∀ c, TX' (.inl c) = T' c) (c₂ : ∀ y, TX' (.inr y) = TX (.inr y)) :
    Rel g C C' key (t', TX') (u, T') := by
  refine ⟨h.inv, h.set, h.book, h.committed, h.shifts, h.vault, h.shared, c₁, h.points r.inv.1 r.points, fun a l => ?_⟩
  have := r.noise a l
  have e : sharesAt t' a l = sharesAt t a l := by simp only [sharesAt, h.wires]
  have b : t'.desk.book.committed = t.desk.book.committed := by rw [h.book, same]; exact congrArg _ r.book.symm
  refine ⟨fun x y => ?_, fun x y => (c₂ _).trans (this.2 (b ▸ x) y)⟩
  show TX' (.inr (a, l, sharesAt t' a l)) = some (u.1.noise a l)
  rw [e, c₂, h.noise]; exact this.1 (b ▸ x) y

/-- What asks gives for the key and for a new item. -/
theorem asks_stays (B : Book p) (V : Vault p) (x : Call p) (hx : x = .key ∨ ∃ y, x = making y) :
    ∀ r ∈ (lawWith (whole g key) (Book.step C Q x B) V).support, Stays B.made V r.2 := by
  have ret {α : Type} {a : α} {r : α × Vault p} (e : r ∈ (lawWith (whole g key) (pure a) V).support) : Stays B.made V r.2 := by
    rw [mem_lawWith_pure.1 e]; exact .refl ..
  have ask {α : Type} {z : Ask p} {f : z.Reply → α} {r : α × Vault p} (e : r ∈ (lawWith (whole g key) (f <$> vault z) V).support) :
      ∃ o ∈ (Vault.answer key z V).support, r.2 = o.2 := by
    obtain ⟨o, a, rfl⟩ := mem_lawWith_map.1 e
    rw [vault, lawWith_call] at a
    exact ⟨o, a, rfl⟩
  intro r hr
  unfold Book.step at hr
  cases hB : B.key with
  | none =>
    rw [hB] at hr
    rcases hx with rfl | ⟨y, rfl⟩
    · dsimp only at hr; split_ifs at hr
      · exact ret hr
      · obtain ⟨o, a, e⟩ := ask hr; rw [e, (PMF.mem_support_pure_iff ..).1 a]; exact .refl ..
    · cases y <;> exact ret hr
  | some k =>
    rw [hB] at hr
    rcases hx with rfl | ⟨y, rfl⟩
    · exact ret hr
    cases y <;> simp only [making, act] at hr <;> split_ifs at hr with n
    any_goals exact ret hr
    all_goals obtain ⟨o, a, e⟩ := ask hr; rw [e]
    · obtain ⟨x, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
      obtain ⟨μ, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
      rw [(PMF.mem_support_pure_iff ..).1 a]
      exact ⟨fun b m => ⟨update_of_ne (by rintro rfl; exact n m) .., update_of_ne (by rintro rfl; exact n m) ..⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨x, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
      rw [(PMF.mem_support_pure_iff ..).1 a]
      exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun b m => update_of_ne (by rintro rfl; exact n m) .., fun _ _ => rfl⟩
    · obtain ⟨x, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
      rw [(PMF.mem_support_pure_iff ..).1 a]
      exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun b m => update_of_ne (by rintro rfl; exact n m) ..⟩

end LargeTables.Wire.Ends.Real
