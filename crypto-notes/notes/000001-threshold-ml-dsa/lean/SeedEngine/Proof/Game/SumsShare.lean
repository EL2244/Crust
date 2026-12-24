import SeedEngine.Proof.Game.SumsWire
/-! The rows, the claims of the check and the tested wires are shared. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {P : G.Program} {W : G.World} {D : G.H → G.World} {S : Set G.H}

/-- The world at a position. -/
def posed (W : G.World) (D : G.H → G.World) : Option G.H → G.World
  | none => W
  | some j => D j

/-- The elements at holders share the element at the position of values. -/
abbrev Sh (c : CheckRing G.H G.σ) (s : G.σ) (S : Set G.H) (d : ℕ) (y : Option G.H → c.Λ) : Prop :=
  c.pts.Shares (c.slot s) S d (fun j => y (some j)) (y none)

/-- Rows with one shape, whose factors and linear parts are shared. -/
structure RowSh (c : CheckRing G.H G.σ) (S : Set G.H) (r : Option G.H → G.Row c.Λ) : Prop where
  prods : ∃ L : List (G.σ × (Option G.H → c.Λ × c.Λ)), (∀ o, (r o).prods = L.map fun t => (t.1, t.2 o)) ∧
    ∀ t ∈ L, Sh c t.1 S G.f (fun o => (t.2 o).1) ∧ Sh c t.1 S G.f fun o => (t.2 o).2
  lin : ∀ s, Sh c s S G.f fun o => (r o).lin s

/-- Claims whose entries are shared. -/
structure TripleSh (c : CheckRing G.H G.σ) (S : Set G.H) (T : Option G.H → Triple G.σ c.Λ) : Prop where
  X : ∀ s n, Sh c s S G.f fun o => (T o).X s n
  Y : ∀ s n, Sh c s S G.f fun o => (T o).Y s n
  Z : ∀ s, Sh c s S G.f fun o => (T o).Z s

theorem RowSh.linear {c : CheckRing G.H G.σ} {y : Option G.H → G.σ → c.Λ} (h : ∀ s, Sh c s S G.f fun o => y o s) :
    RowSh c S fun o => ⟨[], y o⟩ := ⟨⟨[], fun _ => rfl, by simp⟩, h⟩

theorem RowSh.empty {c : CheckRing G.H G.σ} : RowSh c S fun _ => (⟨[], 0⟩ : G.Row c.Λ) :=
  RowSh.linear (y := fun _ => 0) fun _ => Points.Shares.zero _ _ _ _

theorem only_shares {R : Type} [CommRing R] {π : Points G.H R} {a : G.σ → R} {t : G.σ} {d : ℕ} {y : G.H → R} {v : R}
    (h : π.Shares (a t) S d y v) (s : G.σ) : π.Shares (a s) S d (fun j => only t (y j) s) (only t v s) := by
  unfold only
  split_ifs with e
  · exact e ▸ h
  · exact Points.Shares.zero _ _ _ _

/-- A ring map that keeps points and slots keeps a sharing. -/
theorem hom_shares {R R' : Type} [CommRing R] [CommRing R'] {π : Points G.H R} {π' : Points G.H R'} {a : R} {a' : R'}
    (m : R →+* R') (hp : ∀ j, m (π.x j) = π'.x j) (ha : m a = a') {d : ℕ} {y : G.H → R} {v : R} (h : π.Shares a S d y v) :
    π'.Shares a' S d (fun j => m (y j)) (m v) :=
  h.map_add m.toAddMonoidHom (fun j z => by simp [hp]) fun z => by simp [ha]

theorem linear_only_shares (h : Spread P W D S) {k : Kind G.H G.σ} {ws : List (G.Wire k)} {lasting : Prop}
    (hw : ∀ w ∈ ws, P.Placed lasting w) (hl : lasting → Lasts P W D S)
    (e : G.Replies) (s : G.σ) : k.pts.Shares (k.slot s) S G.f (fun j => P.linear ws (only s 1) (some j) (D j).toHand e)
      (P.linear ws (only s 1) none W.toHand e) := by
  refine Points.Shares.list_sum ws fun w hm => ?_
  unfold only
  split_ifs with hs
  · exact hs ▸ (wire_shares_of h (hw w hm) hl e).const_mul 1
  · simpa using Points.Shares.zero _ _ _ _

theorem formRow_shared (h : Spread P W D S) {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) {φ : G.Form k}
    {lasting : Prop} (hw : φ.All (P.Placed lasting)) (hl : lasting → Lasts P W D S) {y : Option G.H → G.σ → k.P}
    (hy : ∀ s, k.pts.Shares (k.slot s) S G.f (fun j => y (some j) s) (y none s)) (e : G.Replies) :
    RowSh c S fun o => P.formRow ι φ (y o) o (posed W D o).toHand e := by
  refine ⟨⟨φ.prods.map fun t => (t.1.slot, fun o => (ι.factor * ι.emb (P.wire t.1 o (posed W D o).toHand e),
    ι.emb (P.wire t.2 o (posed W D o).toHand e))), fun o => by simp [Program.formRow], fun t ht => ?_⟩, fun s => ?_⟩
  · obtain ⟨t, hm, rfl⟩ := List.mem_map.1 ht
    obtain ⟨h1, h2, h3⟩ := hw.1 t hm
    exact ⟨(hom_shares ι.emb ι.point (ι.slot _) (wire_shares_of h h1 hl e)).const_mul _,
      hom_shares ι.emb ι.point (ι.slot _) (h3 ▸ wire_shares_of h h2 hl e)⟩
  · exact (hom_shares ι.emb ι.point (ι.slot _) ((linear_only_shares h hw.2 hl e s).sub (hy s))).const_mul _

/-! ## The link -/

theorem coin_shares (h : Spread P W D S) (b : Bool) : Sh G.K G.base S G.f fun o => Program.coin b o (posed W D o) :=
  at_shares _ (G.K.isSlot _) fun j hj U hU => congrArg (·.coin b) (h.t j hj U hU).2

theorem nu_shares (h : Spread P W D S) (i : G.H) (t : G.Sums) :
    (G.ptsQ t.1).Shares (G.slotQ t.1 G.base) S G.f (fun j => Program.nu i t (some j) (D j)) (Program.nu i t none W) :=
  at_without_shares _ (G.isSlotQ _ _) i fun j hj U hU => congrArg (·.nu i t) (h.t j hj U hU).2

theorem partWire_shares (h : Spread P W D S) (i : G.H) (v : G.Seen) (n : ℕ) :
    Sh G.K G.base S G.f (fun o => (P.partWire i o (posed W D o) v n).1) ∧
      Sh G.K G.base S G.f fun o => (P.partWire i o (posed W D o) v n).2 := by
  unfold Program.partWire
  split_ifs with hn
  · exact ⟨(at_without_shares _ (G.K.isSlot _) i fun j hj U hU =>
        congrArg (fun x => (x.part i ⟨n, hn⟩).1) (h.t j hj U hU).2).add_const _,
      (at_without_shares _ (G.K.isSlot _) i fun j hj U hU =>
        congrArg (fun x => (x.part i ⟨n, hn⟩).2) (h.t j hj U hU).2).add_const _⟩
  · exact ⟨Points.Shares.zero _ _ _ _, Points.Shares.zero _ _ _ _⟩

theorem after_shared {c : CheckRing G.H G.σ} {s : G.σ} {d : ℕ} {pos : ℕ → ℕ} (c₀ : c.Λ)
    {part : Option G.H → ℕ → c.Λ × c.Λ}
    (hp : ∀ n, Sh c s S d (fun o => (part o n).1) ∧ Sh c s S d fun o => (part o n).2) (z : ℕ → c.Λ) (i : ℕ) :
    ∃ u t, ∃ y : Option G.H → c.Λ, (∀ o, Stage.afterAt pos c₀ (part o) z i = ⟨u, t, y o⟩) ∧ Sh c s S d y := by
  induction i with
  | zero => exact ⟨[], [], fun _ => c₀, fun _ => rfl, Points.Shares.const _ _ _ _ _⟩
  | succ i ih =>
    obtain ⟨u, t, y, h1, h2⟩ := ih
    obtain ⟨ha, hb⟩ := hp i
    by_cases he : u.length ≤ t.length
    · exact ⟨putAt pos t (z i), [], fun o => (part o i).1 + z i * ((part o i).1 + (part o i).2),
        fun o => by rw [Stage.afterAt, h1 o]; exact if_pos he, ha.add ((ha.add hb).const_mul (z i))⟩
    · exact ⟨u, t ++ [z i], fun o => y o + u.getD t.length 0 * ((part o i).1 + (part o i).2) + z i * (part o i).1 +
          z i ^ 2 * (part o i).2, fun o => by rw [Stage.afterAt, h1 o]; exact if_neg he,
        ((h2.add ((ha.add hb).const_mul _)).add (ha.const_mul _)).add (hb.const_mul _)⟩

/-- The states of a tree differ in the claimed value only, and this value is shared. -/
theorem stage_shared (h : Spread P W D S) (i : G.H) (v : G.Seen) (n : ℕ) :
    ∃ u t, ∃ y : Option G.H → G.K.Λ, (∀ o, P.stage i o (posed W D o) v n = ⟨u, t, y o⟩) ∧ Sh G.K G.base S G.f y :=
  after_shared _ (partWire_shares h i v) _ n

theorem extend_shares {R : Type} [CommRing R] {π : Points G.H R} {a : R} {d : ℕ} (u : List R) {y : G.H → List Bool → R}
    {v : List Bool → R} (h : ∀ x, π.Shares a S d (fun j => y j x) (v x)) :
    π.Shares a S d (fun j => extend u (y j)) (extend u v) := by
  induction u generalizing y v with
  | nil => exact h []
  | cons b u ih => exact ((ih fun x => h (false :: x)).const_mul _).add ((ih fun x => h (true :: x)).const_mul _)

theorem leafBit_shares (hP : P.Shape X) (h : Spread P W D S) {i : G.H} (hi : i ∈ P.dealers) {l : G.Leaf} (hl : P.Uses i l)
    (v : G.Seen) : G.ptsE.Shares (G.slotE (P.leafSlot i l)) S G.f (fun j => P.leafBit i (some j) (D j) v l)
      (P.leafBit i none W v l) := by
  cases l with
  | num l n => exact (wire_shares h (((hP.dealers i hi).2.2.2.1 l hl.1).2 n).1 _).1
  | nu t n => exact (at_without_shares _ (G.isSlotE _) i fun j hj U hU =>
      congrArg (fun x => G.bits.up (x.nbit i t n)) (h.t j hj U hU).2).add_const _
  | quot t n => exact (at_without_shares _ (G.isSlotE _) i fun j hj U hU =>
      congrArg (fun x => G.bits.up (x.kbit i t n)) (h.t j hj U hU).2).add_const _

theorem linkRow_shared (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (v : G.Seen) (l : G.Line) :
    RowSh G.K S fun o => P.linkRow o (posed W D o) v l := by
  cases l with
  | place | claim => exact RowSh.empty
  | coin b =>
    refine RowSh.linear fun s => ?_
    split_ifs
    · exact only_shares ((coin_shares h b).sub_const _) s
    · exact Points.Shares.zero _ _ _ _
  | layer i n =>
    obtain ⟨u, t, y, h1, h2⟩ := stage_shared h i v n
    simp only [Program.linkRow, h1, Stage.Ends]
    split_ifs
    · exact ⟨⟨[(G.base, fun o => P.partWire i o (posed W D o) v n)], fun _ => rfl,
        fun t ht => List.mem_singleton.1 ht ▸ partWire_shares h i v n⟩, only_shares h2.neg⟩
    · exact RowSh.empty
  | leaves i =>
    obtain ⟨u, t, y, h1, h2⟩ := stage_shared h i v (parts (P.layers i))
    simp only [Program.linkRow, h1]
    refine RowSh.linear fun s => ?_
    split_ifs with hi
    · refine (only_shares (h2.sub_const 1) s).sub (extend_shares u fun x => ?_)
      cases hx : P.leafAt i x with
      | none => exact Points.Shares.zero _ _ _ _
      | some l =>
        exact only_shares ((hom_shares G.embE ok.pointE (ok.slotE _)
          (leafBit_shares hP h hi ((hP.dealers i hi).2.2.2.2.1 x l hx) v)).const_mul _) s
    · exact Points.Shares.zero _ _ _ _

/-! ## The check -/

theorem row_shared (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (c : G.Rg) (v : G.Seen) (l : G.Line) :
    RowSh (G.ring c) S fun o => P.row c o (posed W D o) v l := by
  cases l with
  | place p =>
    have hf := (hP.places p).1
    have hm := masked_shares h p
    unfold Program.Fitted at hf
    simp only [Program.row]
    generalize P.role p = r at hf ⊢
    cases P.into (G.sort p) c with
    | none => cases r <;> exact RowSh.empty
    | some ι =>
      cases r with
      | kept A φ | opened A φ _ =>
        exact formRow_shared h ι hf.2.2.1 (fun _ => hl) (y := fun o => only (P.maskSlot p) (P.masked p o (posed W D o).toHand) +
          only (P.maskSlot p) ((G.kind _).up (P.replies v p))) (fun s => (only_shares hm s).add_const _) _
      | _ => exact RowSh.empty
  | claim n =>
    simp only [Program.row]
    cases hc : P.claim n with
    | none => exact RowSh.empty
    | some a =>
      cases P.into (G.claimSort n) c with
      | none => exact RowSh.empty
      | some ι =>
        have hw := (hP.claims n a.1 a.2 hc).2.1
        exact formRow_shared h ι ⟨fun t ht => ⟨(hw.1 t ht).1.1, (hw.1 t ht).2.1.1, (hw.1 t ht).2.2⟩, fun w hm => (hw.2 w hm).1⟩
          False.elim (y := fun _ => 0) (fun _ => Points.Shares.zero _ _ _ _) _
  | coin b =>
    cases c with
    | two => exact linkRow_shared ok hP h v (.coin b)
    | _ => exact RowSh.empty
  | layer i n =>
    cases c with
    | two => exact linkRow_shared ok hP h v (.layer i n)
    | _ => exact RowSh.empty
  | leaves i =>
    cases c with
    | two => exact linkRow_shared ok hP h v (.leaves i)
    | _ => exact RowSh.empty

theorem entries_shared (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (c : G.Rg) (v : G.Seen) (s : G.σ) :
    ∃ L : List (Option G.H → (G.ring c).Λ × (G.ring c).Λ), (∀ o, P.entries c o (posed W D o) v s = L.map (· o)) ∧
      ∀ t ∈ L, Sh (G.ring c) s S G.f (fun o => (t o).1) ∧ Sh (G.ring c) s S G.f fun o => (t o).2 := by
  choose L h1 h2 using fun l => (row_shared ok hP h hl c v l).prods
  refine ⟨P.lines.flatMap fun l => ((L l).filter fun t => t.1 = s).map fun t o => (P.omega c v l * (t.2 o).1, (t.2 o).2),
    fun o => ?_, fun t ht => ?_⟩
  · simp only [Program.entries, h1, List.map_flatMap, List.filter_map, List.map_map, Function.comp_def]
  · obtain ⟨l, _, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨hm, hs⟩ := List.mem_filter.1 hu
    obtain rfl : u.1 = s := of_decide_eq_true hs
    exact ⟨(h2 l u hm).1.const_mul _, (h2 l u hm).2⟩

/-- All positions have the same number of products. -/
theorem entries_length (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (c : G.Rg) (v : G.Seen) (s : G.σ) (j : G.H) :
    (P.entries c (some j) (D j) v s).length = (P.entries c none W v s).length := by
  obtain ⟨L, h1, _⟩ := entries_shared ok hP h hl c v s
  exact ((congrArg _ (h1 (some j))).trans (List.length_map _)).trans ((congrArg _ (h1 none)).trans (List.length_map _)).symm

/-- Joined factors are sums of shared factors with fixed coefficients. -/
theorem products_shared (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (c : G.Rg) (v : G.Seen) (s : G.σ) :
    ∃ L : List (Option G.H → (G.ring c).Λ × (G.ring c).Λ), (∀ o, P.products c o (posed W D o) v s = L.map (· o)) ∧
      ∀ t ∈ L, Sh (G.ring c) s S G.f (fun o => (t o).1) ∧ Sh (G.ring c) s S G.f fun o => (t o).2 := by
  obtain ⟨L, h1, h2⟩ := entries_shared ok hP h hl c v s
  cases hJ : P.joins c s with
  | none => exact ⟨L, fun o => by simp only [Program.products, hJ, h1, Option.map_none, Option.getD_none], h2⟩
  | some J =>
    have e (o i) : (L.map (· o)).getD i 0 = L.getD i 0 o := List.getD_map L 0 (· o)
    have m (i) (hi : i ∈ range L.length) : L.getD i 0 ∈ L := by
      rw [List.getD_eq_getElem _ _ (mem_range.1 hi)]; exact List.getElem_mem _
    refine ⟨J.map fun j o => j.on (L.map (· o)), fun o => ?_, fun t ht => ?_⟩
    · simp only [Program.products, hJ, h1, Option.map_some, Option.getD_some, List.map_map, Function.comp_def]
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 ht
      simp only [JoinedProduct.on, List.length_map, e]
      exact ⟨Points.Shares.sum _ fun i hi => (h2 _ (m i hi)).1.const_mul _,
        Points.Shares.sum _ fun i hi => (h2 _ (m i hi)).2.const_mul _⟩

theorem batch_shared (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (c : G.Rg) (v : G.Seen) :
    TripleSh (G.ring c) S fun o => P.batch c o (posed W D o) v := by
  refine ⟨fun s n => ?_, fun s n => ?_, fun s => ?_⟩
  · obtain ⟨L, h1, h2⟩ := products_shared ok hP h hl c v s
    simp only [Program.batch, h1, List.getElem?_map, List.length_map]
    cases P.layout c s n with
    | none => exact Points.Shares.zero _ _ _ _
    | some i =>
      cases hi : L[i]? with
      | some t => simpa only [Option.map_some, Option.getD_some, hi] using (h2 t (List.mem_of_getElem? hi)).1
      | none =>
        simp only [Option.map_some, Option.getD_some, hi, Option.map_none, Option.getD_none]
        exact Points.Shares.ite _ (at_shares _ ((G.ring c).isSlot _) fun j hj U hU =>
          congrArg (·.last c s) (h.t j hj U hU).2) (Points.Shares.zero _ _ _ _)
  · obtain ⟨L, h1, h2⟩ := products_shared ok hP h hl c v s
    simp only [Program.batch, h1, List.getElem?_map]
    cases P.layout c s n with
    | none => exact Points.Shares.zero _ _ _ _
    | some i =>
      cases hi : L[i]? with
      | some t => simpa only [Option.bind_some, Option.map_some, Option.getD_some, hi] using (h2 t (List.mem_of_getElem? hi)).2
      | none =>
        simp only [Option.bind_some, hi, Option.map_none, Option.getD_none]
        exact Points.Shares.zero _ _ _ _
  · exact (Points.Shares.list_sum P.lines fun l _ => ((row_shared ok hP h hl c v l).lin s).const_mul _).neg

theorem levelMask_shares (h : Spread P W D S) (c : G.Rg) (i : Fin G.top) (m : Fin 14) :
    Sh (G.ring c) G.base S G.f fun o => Program.levelMask c i m o (posed W D o) :=
  at_shares _ ((G.ring c).isSlot _) fun j hj U hU => congrArg (·.level c i m) (h.t j hj U hU).2

theorem levelWire_shares (h : Spread P W D S) (c : G.Rg) (v : G.Seen) (i m : ℕ) :
    Sh (G.ring c) G.base S G.f fun o => P.levelWire c o (posed W D o) v i m := by
  unfold Program.levelWire
  split_ifs
  · exact (levelMask_shares h c _ _).add_const _
  · exact Points.Shares.zero _ _ _ _

theorem fold_shares {c : CheckRing G.H G.σ} {s : G.σ} {y : Option G.H → ℕ → c.Λ} (h : ∀ n, Sh c s S G.f fun o => y o n)
    (ν : ℕ → c.Λ) (b B : ℕ) (z : c.Λ) (n : ℕ) : Sh c s S G.f fun o => fold ν b B (y o) z n :=
  Points.Shares.sum (range b) fun m _ => (h (m * B + n)).const_mul (lag ν b m z)

theorem TripleSh.next {c : CheckRing G.H G.σ} {T : Option G.H → Triple G.σ c.Λ} (h : TripleSh c S T) (ν : ℕ → c.Λ) (b B : ℕ)
    (s₀ : G.σ) {g : Option G.H → ℕ → c.Λ} (hg : ∀ m, Sh c s₀ S G.f fun o => g o m) (z : c.Λ) :
    TripleSh c S fun o => (T o).next ν b B s₀ (g o) z := by
  refine ⟨fun s => fold_shares (h.X s) ν b B z, fun s => fold_shares (h.Y s) ν b B z, fun s => ((h.Z s).const_mul _).add ?_⟩
  split_ifs with hs
  · subst hs
    exact (Points.Shares.sum _ fun m _ => (hg m).const_mul _).sub ((Points.Shares.sum _ fun m _ => hg m).const_mul _)
  · exact Points.Shares.zero _ _ _ _

theorem TripleSh.part {c : CheckRing G.H G.σ} {T : Option G.H → Triple G.σ c.Λ} (h : TripleSh c S T) (ν : ℕ → c.Λ) (b B : ℕ)
    (z : c.Λ) (s : G.σ) : Sh c s S (2 * G.f) fun o => (T o).part ν b B z s :=
  Points.Shares.sum (range B) fun n _ => (fold_shares (h.X s) ν b B z n).mul_two (fold_shares (h.Y s) ν b B z n)

theorem TripleSh.tested {c : CheckRing G.H G.σ} {T : Option G.H → Triple G.σ c.Λ} (h : TripleSh c S T) (x : G.σ → c.Λ)
    (i : Option G.σ) (s : G.σ) : Sh c s S G.f fun o => (T o).tested x i s := by
  cases i with
  | none => exact ((h.Y s 0).const_mul _).sub (h.Z s)
  | some t => exact Points.Shares.ite _ ((h.X s 0).sub_const _) (Points.Shares.zero _ _ _ _)

theorem folded_shared (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (c : G.Rg) (v : G.Seen) (i : ℕ) :
    TripleSh (G.ring c) S fun o => P.folded c o (posed W D o) v i := by
  induction i with
  | zero => exact batch_shared ok hP h hl c v
  | succ i ih => exact ih.next _ _ _ _ (levelWire_shares h c v i) _

theorem delta_shares (hP : P.Shape X) (h : Spread P W D S) (v : G.Seen) (t : G.Sums) (s : G.σ) :
    (G.ptsQ t.1).Shares (G.slotQ t.1 s) S G.f (fun j => P.delta (some j) (D j) v t s) (P.delta none W v t s) :=
  (only_shares (Points.Shares.sum _ fun i _ => (nu_shares h i t).add_const _) s).sub
    (Points.Shares.sum _ fun ι _ => (only_shares (a := G.slotQ t.1) (wire_shares h (hP.sides ⟨t.1, ι⟩) _).1 s).const_mul _)

/-- A tested wire is shared with degree f, or with degree 2f in a ring that does not fold and has products. -/
theorem tested_shares (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (c : G.Rg) (v : G.Seen) (i : G.Tested) (s : G.σ) {d : ℕ}
    (hd : G.f ≤ d) (h2 : ¬ P.Folds c → P.entries c none W v s ≠ [] → 2 * G.f ≤ d) :
    Sh (G.ring c) s S d fun o => P.tested c o (posed W D o) v i s := by
  cases i with
  | none =>
    cases c with
    | odd m =>
      exact Points.Shares.ite _ (Points.Shares.sum _ fun t _ =>
        ((hom_shares (G.embQ m) (ok.pointQ m) (ok.slotQ m s) (delta_shares hP h v ⟨m, t⟩ s)).const_mul _).mono hd)
          (Points.Shares.zero _ _ _ _)
    | _ => exact Points.Shares.zero _ _ _ _
  | some i =>
    simp only [Program.tested]
    split_ifs with hc hi
    · exact ((folded_shared ok hP h hl c v _).tested _ i s).mono hd
    · refine Points.Shares.sub ?_ (((batch_shared ok hP h hl c v).Z s).mono hd)
      obtain ⟨L, h1, h3⟩ := entries_shared ok hP h hl c v s
      simp only [h1, List.map_map, Function.comp_def]
      refine Points.Shares.list_sum L fun t ht => ((h3 t ht).1.mul_two (h3 t ht).2).mono (h2 hc fun he => ?_)
      exact List.ne_nil_of_mem ht (List.map_eq_nil_iff.1 ((h1 none).symm.trans he))
    · exact Points.Shares.zero _ _ _ _

theorem sum_terms (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) {y : G.Spot} (hy : P.when y ≠ 0) (ho : P.owner y = none)
    (nb : ¬ y.IsBundle) (np : ¬ P.Bundled y) (hS : ↑(P.senders y) ⊆ S) (hl : ¬ P.IsSum y → Lasts P W D S) (v : G.Seen) :
    ∑ j ∈ P.senders y, P.term (some j) (D j) v y = P.term none W v y := by
  cases y with
  | prog p => exact sum_terms_prog hP h np hS hl v
  | coin b => exact sum_weights (coin_shares h b) hS hP.narrow.2
  | opened c s =>
    exact sum_weights ((folded_shared ok hP h (hl fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e) c v _).X s 0) hS hP.narrow.2
  | level c i m =>
    replace hl := hl fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e
    have h1 := sum_weights (levelMask_shares h c i m) hS (show G.f < #P.wide by have := hP.wide.2; omega)
    have h2 := fun s => sum_weights ((folded_shared ok hP h hl c v i).part (G.ring c).node ((P.blocks c).getD i 0)
      ((P.blocks c).drop (i + 1)).prod ((G.ring c).node (m + 1)) s) hS hP.wide.2
    exact ((sum_sub_distrib _ _).trans (congrArg₂ (· - ·) (sum_comm.trans (sum_congr rfl fun s _ => h2 s)) h1) :)
  | bundle b => exact absurd ⟨b, rfl⟩ nb
  | _ => cases ho

theorem sum_blinded (ok : G.Ok) (hP : P.Shape X) (h : Spread P W D S) (hl : Lasts P W D S) (hS : ↑P.preparers ⊆ S) (c : G.Rg)
    (v : G.Seen)
    (b : G.H → G.Sets → G.Tested → (G.ring c).Λ) (b₀ : G.Sets → G.Tested → (G.ring c).Λ)
    (hb : ∀ j ∈ S, ∀ U : G.Sets, j ∉ U.1 → b j U = b₀ U) :
    ∑ j ∈ P.preparers, P.blinded c (some j) (D j) v (b j) = ∑ i, (∑ U, b₀ U i) * ∑ s, P.tested c none W v i s := by
  unfold Program.blinded
  simp only [mul_sum univ (P.tested c none W v _)]
  rw [sum_comm, sum_comm (s := (univ : Finset G.Tested))]
  refine sum_congr rfl fun s _ => ?_
  obtain ⟨d, h1, h2, h3⟩ : ∃ d, G.f ≤ d ∧ (¬ P.Folds c → P.entries c none W v s ≠ [] → 2 * G.f ≤ d) ∧
      G.f + d < #P.preparers := by
    have hf := hP.folds c none W v s
    have hp := hP.preparers.2
    by_cases hc : P.Folds c
    · exact ⟨G.f, le_rfl, fun h => absurd hc h, by omega⟩
    · rw [if_neg hc] at hf
      rcases hf with he | he
      · exact ⟨G.f, le_rfl, fun _ h => absurd he h, by omega⟩
      · exact ⟨2 * G.f, by omega, fun _ _ => le_rfl, by omega⟩
  exact (Points.Shares.sum univ fun i _ => (at_shares _ ((G.ring c).isSlot s) (p := fun j U => b j U i) (p₀ := fun U => b₀ U i)
    fun j hj U hU => congrFun (hb j hj U hU) i).mul (tested_shares ok hP h hl c v i s h1 h2)).interpolate hS h3

end SeedEngine.Proof.Game
