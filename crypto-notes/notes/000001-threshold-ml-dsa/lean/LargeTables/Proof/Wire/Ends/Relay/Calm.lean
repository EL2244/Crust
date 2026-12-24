import LargeTables.Proof.Wire.Ends.Relay.Tied
import LargeTables.Proof.Wire.Ends.Relay.Twins

/-! # The turns that send no message -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares lookUp KeyTest)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
  {s : State R} {B : Rec R} {N : Mem R} {M : Notes R} {ρ : Name → Option (Record p)} {S : Side R} {T : Cells R} {T' : Tbl R}

theorem map_on {α β γ : Type} {Rel : β → γ → Prop} (μ : PMF α) {f : α → β} {f' : α → γ} (h : ∀ a ∈ μ.support, Rel (f a) (f' a)) :
    Coupled Rel 1 0 (μ.map f) (μ.map f') := bind_same μ fun a ha => .pure (h a ha)
theorem map_vault {τ α : Type} {h : (z : Bytes ⊕ Ask p) → τ → PMF (Two (fun _ => Out) Ask.Reply z × τ)} (z : Ask p) (f : z.Reply → α) (u : τ) :
    lawWith h (f <$> vault z) u = (h (.inr z) u).map fun r => (f r.1, r.2) := by rw [lawWith_map, law_vault]
variable (C) in
/-- Equal replies and near states. -/
def Pairs {β : Type} (a : (β × State R) × (Rec R × Mem R) × Side R × Cells R) (b : (β × Notes R) × Tbl R × Book p × Vault p) : Prop :=
  a.1.1 = b.1.1 ∧ Near C (a.1.2, a.2) (b.1.2, b.2)
theorem Tied.book (t : Tied C s B N M ρ) : ∃ ρ', M.desk.book = swap s.desk.book ρ' := by obtain ⟨ρ', U, e⟩ := t.desk; exact ⟨ρ', by rw [e]⟩
theorem Tied.mine (t : Tied C s B N M ρ) : M.desk.mine = s.desk.mine ∧ M.desk.committed = s.desk.committed ∧ M.desk.matrix = s.desk.matrix := by
  obtain ⟨ρ', U, e⟩ := t.desk; rw [e]; exact ⟨rfl, rfl, rfl⟩
/-- The book, the table of H₊ and the vault change, and the sums of Commit stay. -/
theorem Tied.move (t : Tied C s B N M ρ) {D : Book p} (U V) (ρ')
    (h : ∀ a ∈ D.committed, a ∈ s.desk.book.committed ∧ D.key = s.desk.book.key ∧ V.masks a = s.vault.masks a) :
    Tied C { s with desk := { s.desk with book := D, shifts := U }, vault := V } B N (M.onBook (swap D ρ')) ρ := by
  obtain ⟨ρ₀, U₀, e⟩ := t.desk
  refine ⟨⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩, t.passed, ⟨ρ', U₀, by simp only [Notes.onBook, e]⟩, t.shared, t.named,
    fun a ha => ?_, t.recs⟩
  obtain ⟨x, y, z⟩ := h a ha
  refine (t.sums a x).trans ?_
  simp only [Job.sums, State.commitJob, Desk.matrix, y, z]
theorem Tied.self (t : Tied C s B N M ρ) (U) : Tied C (s.onDesk { s.desk with shifts := U }) B N M ρ := by
  obtain ⟨ρ₀, U₀, e⟩ := t.desk
  exact ⟨t.alike, t.passed, ⟨ρ₀, U₀, e⟩, t.shared, t.named, t.sums, t.recs⟩
theorem still_keeps {D} (h : Loc C D s.desk.book) {x : Call p} (hx : Plain' x) :
    (still C Q s.desk.book x).committed = s.desk.book.committed ∧ (still C Q s.desk.book x).key = s.desk.book.key := by
  rcases hx with hx | hx | hx | hx | ⟨j, y, rfl⟩
  · exact ⟨(h.calm (.inl hx)).committed, (h.calm (.inl hx)).key⟩
  · exact ⟨(h.calm (.inr (.inl hx))).committed, (h.calm (.inr (.inl hx))).key⟩
  · exact ⟨(h.calm (.inr (.inr (.inl hx)))).committed, (h.calm (.inr (.inr (.inl hx)))).key⟩
  · exact ⟨(h.calm (.inr (.inr (.inr hx)))).committed, (h.calm (.inr (.inr (.inr hx)))).key⟩
  · cases e : s.desk.book.key with
    | none => rw [still_none e (by simp)]; exact ⟨rfl, e⟩
    | some k => rw [still_act e rfl]; dsimp only; split_ifs <;> exact ⟨rfl, e⟩
/-- A call that asks nothing, passed on and copied. -/
theorem plain {D} (h : Loc C D s.desk.book) (t : Tied C s B N M ρ) (e : Same T T') {x : Call p} (hx : Plain' x) {β : Type} (r : β) :
    Coupled (Pairs C) 1 0 (PMF.pure ((r, s.onBook (still C Q s.desk.book x)), (B, N), S, T))
      (lawWith (above g C Q ν key) ((fun _ => (r, M.copy C Q x)) <$> pass x) (T', swap s.desk.book ρ, vaultOf s)) := by
  obtain ⟨ρ', b⟩ := t.book
  rw [lawWith_map, above_pure (step_plain hx _ _), PMF.pure_map, copy_eq (r := x.refuse) (B' := swap (still C Q s.desk.book x) ρ') (by rw [b, step_plain hx]; rfl)]
  have k := still_keeps (Q := Q) h hx
  exact .pure ⟨rfl, e, rfl, ρ, rfl, t.move _ _ ρ' fun a ha => ⟨k.1 ▸ ha, k.2, rfl⟩⟩

variable (i : Inv g C C' key s B) (t : Tied C s B N M ρ) (e : Same T T')
include t e
theorem stay {β : Type} (r : β) : Coupled (Pairs C) 1 0
    (lawWith (below C C') (pure (r, s)) ((B, N), S, T)) (lawWith (above g C Q ν key) (pure (r, M)) (T', swap s.desk.book ρ, vaultOf s)) :=
  .pure ⟨rfl, e, rfl, ρ, rfl, t⟩
theorem turn_hash (z) : Turns g C C' Q ν key (.move (.hash z)) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  simp only [outerTurn, outerMove, Notes.turn, Notes.move, lawWith_map]
  erw [below_post]
  rw [leanO, board, if_pos (show B.Allows C (.hash z) from trivial)]
  erw [lawWith_map]
  simp only [PMF.map_comp]
  refine Coupled.map ((twin_hash t.alike z g Q ν key S T T' _ e).mono ?_ le_rfl le_rfl)
  rintro a ⟨b, U, _⟩ ⟨c, d, rfl⟩
  exact ⟨c, d, rfl, ρ, rfl, t⟩
theorem turn_share (y) : Turns g C C' Q ν key (.share y) s B N M ρ S T T' := by
  obtain ⟨ρ', U, d⟩ := t.desk
  change Coupled (Pairs C) 1 0 _ _
  simp only [outerTurn, Notes.turn, lawWith_pure, show M.desk.book.key = s.desk.book.key by rw [d]; rfl, t.shared]
  split_ifs
  · refine .pure ⟨rfl, e, rfl, ρ, rfl, ⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩, t.passed, ⟨ρ', U, by simp only [d]⟩, rfl, t.named,
      t.sums, t.recs⟩
  · exact .pure ⟨rfl, e, rfl, ρ, rfl, t⟩
include i
theorem turn_hold (j y) : Turns g C C' Q ν key (.hold j y) s B N M ρ S T T' := by
  obtain ⟨ρ', U, d⟩ := t.desk
  have ps : Passing C M.desk.book M.shared j y.fixed ↔ Tested C s.desk.book s.shared (s.named y.fixed.item = none) j y.fixed := by
    rw [← passing_iff _ y.fixed_right, d, t.shared]; rfl
  change Coupled (Pairs C) 1 0 _ _
  simp only [outerTurn, Notes.turn, ps]
  clear ps
  generalize y.fixed = y
  split
  swap
  · exact stay t e _
  have t' : Tied C (s.name C' y) B N (if M.named y.item = none then { M with
        named := update M.named y.item (some (y, M.desk.book.made))
        desk := { M.desk with mine := fun c => y.learn C' 0 {} 0 c (M.desk.mine c) } } else M) ρ := by
    rw [State.name, t.named]
    split_ifs
    · exact ⟨⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩, t.passed, ⟨ρ', U, by simp only [d]⟩, t.shared, by simp only [d]; rfl,
        t.sums, t.recs⟩
    · exact t
  have b : (s.name C' y).desk.book = s.desk.book ∧ vaultOf (s.name C' y) = vaultOf s := by rw [State.name]; split_ifs <;> exact ⟨rfl, rfl⟩
  have := plain (g := g) (Q := Q) (ν := ν) (key := key) (S := S) (b.1 ▸ i.1.loc) t' e (x := .hold j y.item) (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))) ()
  rwa [b.1, b.2] at this
theorem turn_take (j a w) : Turns g C C' Q ν key (.move (.late (.take j a w))) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  simp only [outerTurn, outerMove, Notes.turn, Notes.move, t.mine.2.1]
  split
  · exact plain i.1.loc t e (.inl ⟨_, _, _, rfl⟩) none
  · exact stay t e _
theorem turn_plus (κ l k) : Turns g C C' Q ν key (.move (.late (.plus κ l k))) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  simp only [outerTurn, outerMove, Notes.turn, Notes.move, lawWith_map, lawWith_sample, booked]
  erw [above_call]
  cases hk : s.desk.book.key with
  | none =>
    rw [Laws.step_none hk (by simp), Laws.step_none (B := swap _ ρ) hk (by simp)]
    simp only [lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, e, rfl, ρ, rfl, t⟩
  | some k' =>
    have hk' : (swap s.desk.book ρ).key = some k' := hk
    have lv : lawWith (sampledBy g ν key) (vault (.plus κ l k)) (vaultOf s) =
        (lookUp s.desk.shifts (κ, l, k)).map fun r => (r.1, { vaultOf s with shifts := r.2 }) := law_vault ..
    simp only [Book.step, hk, hk', act, lawWith_map, law_vault, PMF.map_comp]
    erw [lv, PMF.map_comp, PMF.map_comp]
    exact map_on (lookUp s.desk.shifts (κ, l, k)) fun a _ => ⟨rfl, e, rfl, ρ, rfl, t.self a.2⟩

/-- The steps that draw an item or give the key read neither records nor the table of H₊. -/
theorem drawn {x : Call p} (hx : x = .key ∨ ∃ y, x = making y) {β : Type} (r : x.Reply → β) (f : x.Reply → Notes R)
    (hf : ∀ o ∈ (lawWith (whole g key) (Book.step C Q x s.desk.book) s.vault).support, ∃ ρ', f o.1.1 = M.onBook (swap o.1.2 ρ')) :
    Coupled (Pairs C) 1 0 ((asks g C Q key s x).map fun o => ((r o.1, o.2), (B, N), S, T))
      (lawWith (above g C Q ν key) ((fun k => (r k, f k)) <$> pass x) (T', swap s.desk.book ρ, vaultOf s)) := by
  have law : lawWith (sampledBy g ν key) (Book.step C Q x (swap s.desk.book ρ)) (vaultOf s) =
      (lawWith (whole g key) (Book.step C Q x s.desk.book) s.vault).map fun o => ((o.1.1, swap o.1.2 ρ), { o.2 with shifts := s.desk.shifts }) := by
    cases hk : s.desk.book.key with
    | none =>
      have hk' : (swap s.desk.book ρ).key = none := hk
      rcases hx with rfl | ⟨y, rfl⟩
      · simp only [Book.step, hk, hk', show (swap s.desk.book ρ).keyed = s.desk.book.keyed from rfl]
        split_ifs
        · (erw [lawWith_pure, lawWith_pure, PMF.pure_map]; rfl)
        · erw [map_vault, map_vault]; simp only [whole, sampledBy, Vault.sampled, Vault.answer, pure, PMF.pure_map]; rfl
      · rw [Laws.step_none hk (by cases y <;> simp [making]), Laws.step_none hk' (by cases y <;> simp [making])]; (erw [lawWith_pure, lawWith_pure, PMF.pure_map]; rfl)
    | some k =>
      have hk' : (swap s.desk.book ρ).key = some k := hk
      rcases hx with rfl | ⟨y, rfl⟩
      · simp only [Book.step, hk, hk', act]; (erw [lawWith_pure, lawWith_pure, PMF.pure_map]; rfl)
      · cases y <;> simp only [making, Book.step, hk, hk', act, show (swap s.desk.book ρ).made = s.desk.book.made from rfl] <;> split_ifs <;>
          first
          | (erw [lawWith_pure, lawWith_pure, PMF.pure_map]; rfl)
          | (refine (map_vault (h := sampledBy g ν key) _ _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (map_vault (h := whole g key) _ _ _)).symm)
             simp only [whole, sampledBy, Vault.sampled, Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map]; rfl)
  rw [lawWith_map, above_call, law, asks, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine map_on (lawWith (whole g key) (Book.step C Q x s.desk.book) s.vault) fun o ho => ?_
  obtain ⟨ρ', z⟩ := hf o ho
  simp only [comp_apply, z]
  refine ⟨rfl, e, rfl, ρ, rfl, t.move _ _ ρ' fun a ha => ?_⟩
  have mem : (o.1.1, { s.onBook o.1.2 with vault := o.2 }) ∈ (asks g C Q key s x).support := (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩
  have made {a} (h : a ∈ s.desk.book.committed) := let ⟨j, hj⟩ := i.1.committed.2 a h; i.1.of_named (i.1.marks j _ (i.1.committed.1 j a hj).2)
  have same (z : ({ s.onBook o.1.2 with vault := o.2 } : State R) = s) : a ∈ s.desk.book.committed ∧ o.1.2.key = s.desk.book.key ∧ o.2.masks a = s.vault.masks a := by
    have b : o.1.2 = s.desk.book := congrArg (·.desk.book) z
    have v : o.2 = s.vault := congrArg (·.vault) z
    rw [b] at ha; exact ⟨ha, by rw [b], by rw [v]⟩
  rcases hx with rfl | ⟨y, rfl⟩
  · rcases Always.asks_key mem with z | ⟨k, z⟩
    · exact same z
    · have b : o.1.2.committed = s.desk.book.committed := congrArg (·.desk.book.committed) z
      exact ((made (b ▸ ha)).2.2 k).elim
  · rcases Always.asks_make mem with z | ⟨k, V, d, z⟩
    · exact same z
    · have b : o.1.2.committed = s.desk.book.committed := congrArg (·.desk.book.committed) z
      have v : o.2 = V := congrArg (·.vault) z
      exact ⟨b ▸ ha, congrArg (·.desk.book.key) z, v ▸ (d.1 a fun q => k (q ▸ (made (b ▸ ha)).1)).2⟩
theorem turn_key (keyed : s.desk.book.key ≠ none → s.desk.book.keyed) : Turns g C C' Q ν key .key s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  obtain ⟨ρ', b⟩ := t.book
  simp only [outerTurn, Notes.turn, lawWith_sample]
  refine drawn i t e (.inl rfl) id _ fun o ho => ⟨ρ', congrArg M.onBook ?_⟩
  rw [b]
  cases hk : s.desk.book.key with
  | some k =>
    simp only [Book.step, hk, act] at ho
    rw [mem_lawWith_pure.1 ho]
    simp only [swap, ← hk, eq_true (keyed (by simp [hk]))]
  | none =>
    simp only [Book.step, hk] at ho
    split_ifs at ho with z
    · rw [mem_lawWith_pure.1 ho]; simp only [swap, ← hk, eq_true z]
    · obtain ⟨y, -, rfl⟩ := Always.of_map (β := Unit) ho; rfl
theorem turn_make (y) : Turns g C C' Q ν key (.make y) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  obtain ⟨ρ', b⟩ := t.book
  rw [outerTurn, Notes.turn, lawWith_map, lawWith_sample, PMF.map_comp]
  refine drawn i t e (.inr ⟨y, rfl⟩) (fun _ => ()) (fun _ => M.copy C Q (making y)) fun o ho => ⟨ρ', copy_eq (r := (making y).refuse) ?_⟩
  rw [b]
  cases hk : s.desk.book.key with
  | none =>
    rw [Laws.step_none hk (by cases y <;> simp [making])] at ho
    rw [Laws.step_none (B := swap _ ρ') hk (by cases y <;> simp [making]), mem_lawWith_pure.1 ho]; rfl
  | some k =>
    have hk' : (swap s.desk.book ρ').key = some k := hk
    cases y <;> simp only [making, Book.step, hk, hk', act, show (swap s.desk.book ρ').made = s.desk.book.made from rfl] at ho ⊢ <;> split_ifs at ho ⊢ <;>
      first
      | (rw [mem_lawWith_pure.1 ho]; rfl)
      | (obtain ⟨y, -, rfl⟩ := Always.of_map (β := Unit) ho; rfl)

end LargeTables.Wire.Ends.Relay
