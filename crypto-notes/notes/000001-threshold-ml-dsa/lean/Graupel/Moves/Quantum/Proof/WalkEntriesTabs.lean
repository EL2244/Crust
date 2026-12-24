import Graupel.Moves.Quantum.Proof.WalkRead
/-! # The two worlds with entries: the tables, and single reads -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk.Entry
open Classical Finset Common Adaptive.Tables
open Function hiding eval
open Adaptive.Tables.Box (Distinct pickOne)
variable {L : Line} {kem : Kem} {α β : Type} {n : L.Place → ℕ} {σ : Seeded kem}

/-! ## The box with its table -/
/-- The points of the table of the box, and all tables. -/
abbrev Pt (kem : Kem) (n : L.Place → ℕ) := (Fin 1 → Slot L n ⊕ Key) × Twin kem
abbrev Val (kem : Kem) (n : L.Place → ℕ) : Spot L kem.CT ⊕ Pt kem n → Type := Two Spot.Ans fun _ => Key
abbrev law (kem : Kem) (n : L.Place → ℕ) : (c : Spot L kem.CT ⊕ Pt kem n) → PMF (Val kem n c) := laws Spot.law fun _ => unif Key
/-- The point of a symbol or a string. -/
abbrev pt (p : Slot L n ⊕ Key) (x : Twin kem) : Spot L kem.CT ⊕ Pt kem n := .inr (fun _ => p, x)
variable (σ n) in
/-- The box on random tables. -/
def world : (c : (box L σ n).Call (Spot L kem.CT)) → (box L σ n).State × Tab (Val kem n) → PMF (Answers σ n c × (box L σ n).State × Tab (Val kem n)) :=
  Common.under (ro (law kem n)) (Adaptive.Tables.plain Box.State.entry Spot.Ans)
variable (u : (box L σ n).State) (H H' : Tab (Val kem n))
theorem spot_law (s : Spot L kem.CT) : lawWith (world n σ) (spot s) (u, H) = (ro (law kem n) (.inl s) H).map fun r => (r.1, u, r.2) := by
  rw [spot, lawWith_call, world, Common.under]
  erw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem hash_law (p x) : lawWith (world n σ) (hash p x) (u, H) = if u.Allows (fun _ => p) x then
    (ro (law kem n) (pt (u.symbol x 0 p) x) H).map fun r => (r.1, u, r.2) else .pure (0, u, H) := by
  rw [hash, lawWith_map, lawWith_call, world, Common.under]
  simp only [Box.host]
  split
  · have : lawWith (ro (law kem n)) (.ask (.inr (u.entry (fun _ => p) x)) fun y => .ret (some y, u) : Prog _ _ (Option Key × _)) H =
        (ro (law kem n) (pt (u.symbol x 0 p) x) H).map fun r => ((some r.1, u), r.2) := by cases p <;> rfl
    erw [this, PMF.map_comp, PMF.map_comp]; rfl
  · erw [PMF.pure_map, PMF.pure_map]; rfl
theorem open_law (b c) : world n σ (.open b c) (u, H) =
    .pure ((pickOne fun e : Slot L n => e.1 = b ∧ u.pub.2 e = c).elim (.inr (Box.decaps b c u)) .inl, u, H) := by
  rw [world, Common.under]
  simp only [Box.host]
  cases (pickOne fun e : Slot L n => e.1 = b ∧ u.pub.2 e = c) <;> exact PMF.pure_map ..
theorem sender_law (e) : world n σ (.sender e) (u, H) = .pure (u.coins.2 e, { u with seen := insert e u.seen }, H) := PMF.pure_map ..
theorem receiver_law (b) : world n σ (.receiver b) (u, H) = .pure (u.coins.1 b, { u with seen := u.seen ∪ {e | e.1 = b} }, H) := PMF.pure_map ..

/-! ## What holds on the way back, and how the tables correspond -/
variable (z : (box L σ n).Coins) (t : Shell kem n) (l : List (Mark L kem.CT))
/-- The slot was used. -/
def Used (e : Slot L n) : Prop := ∃ y ∈ t.used, y.1 = e
/-- The shell, the ledger and the box fit. -/
structure Book : Prop where
  pub : u.pub = shown σ z
  key : u.key = (start z).key
  coins : u.coins = z
  coin : ∀ e c, t.coins e = some c → c = z.2 e ∧ e ∈ u.seen
  seen : ∀ e ∈ u.seen, t.coins e ≠ none ∨ e.1 ∈ t.v.fallen
  fell : ∀ e, Used t e → e.1 ∈ t.v.fallen → t.coins e ≠ none
  used : ∀ e, Used t e → ∃ k a, .event (.wrapped ((shown σ z).2 e) k a e.1 true) ∈ l
  noted : ∀ e x, (e, x) ∈ t.noted → sentIn x.input = some ((shown σ z).2 e) ∧ Used t e
/-- A cell under the name of a capsule, and that of a slot. -/
abbrev sealed (c : kem.CT) (a b : Seat L) (x : PrfIn kem.CT) : Spot L kem.CT := .own (.inl (.inr (.capsule c a b), x))
abbrev cell (e : Slot L n) (x : Twin kem) : Spot L kem.CT ⊕ Pt kem n := .inl (sealed ((shown σ z).2 e) (t.sender e) e.1 x.input)
/-- The entry of a noted input lies in the private table, and all others keep their places. -/
structure Tabs : Prop where
  spot : ∀ s, (∀ c a b x, s ≠ sealed c a b x) → H (.inl s) = H' (.inl s)
  str : ∀ k x, H (pt (.inr k) x) = H' (pt (.inr k) x)
  moved : ∀ e x, (e, x) ∈ t.noted → H (pt (.inl e) x) = H' (cell z t e x)
  kept : ∀ e x, (e, x) ∉ t.noted → H (pt (.inl e) x) = H' (pt (.inl e) x)
  fresh : ∀ c a b (x : Twin kem), H' (.inl (sealed c a b x.input)) ≠ none → ∃ e, (e, x) ∈ t.noted ∧ c = (shown σ z).2 e
  early : ∀ e x, (e, x) ∉ t.noted → H' (pt (.inl e) x) ≠ none → e ∈ u.seen ∨ ¬ Used t e ∧ .opened e.1 ((shown σ z).2 e) ∈ l
variable {u H H' z t l}
/-- A table with one more value. -/
def upd {Z : Type} {V : Z → Type} (T : Tab V) (c : Z) (v : V c) : Tab V := update T c (some v)
section
variable {Z : Type} {V : Z → Type} {T T' : Tab V} {c y : Z} {v : V c}
theorem upd_self : upd T c v c = some v := update_self ..
theorem upd_ne (o : y ≠ c) : upd T c v y = T y := update_of_ne o ..
theorem upd_eq (e : T y = T' y) : upd T c v y = upd T' c v y := by
  by_cases o : y = c
  · subst o; rw [upd_self, upd_self]
  · rw [upd_ne o, upd_ne o, e]
theorem upd_some (o : y ≠ c) (m : upd T c v y ≠ none) : T y ≠ none := upd_ne (T := T) o ▸ m
end
theorem input_inj {x x' : Twin kem} (e : x.input = x'.input) : x = x' := by
  obtain ⟨_, _, _, _, _⟩ := x; obtain ⟨_, _, _, _, _⟩ := x'; cases e; rfl
theorem pt_inj {p p' : Slot L n ⊕ Key} {x x' : Twin kem} (e : pt p x = pt p' x') : p = p' ∧ x = x' :=
  ⟨congrFun (congrArg Prod.fst (Sum.inr.inj e)) 0, congrArg Prod.snd (Sum.inr.inj e)⟩
theorem pt_ne {e e' : Slot L n} {x x' : Twin kem} (q : (e', x') ≠ (e, x)) : pt (.inl e') x' ≠ pt (.inl e) x := fun w =>
  q (Prod.ext (Sum.inl.inj (pt_inj w).1) (pt_inj w).2)
theorem sealed_inj {c c' a a' b b'} {x x' : Twin kem}
    (e : (.inl (sealed c a b x.input) : Spot L kem.CT ⊕ Pt kem n) = .inl (sealed c' a' b' x'.input)) : c = c' ∧ x = x' := by
  simp only [Sum.inl.injEq, Spot.own.injEq, Prod.mk.injEq, Sum.inr.injEq, Label.capsule.injEq] at e
  exact ⟨e.1.1, input_inj e.2⟩
/-- A read of one cell on both sides, which is no entry of a slot and no cell of a capsule. -/
theorem Tabs.other (a : Tabs u H H' z t l) (c) (o : ∀ e x, pt (.inl e) x ≠ c) (o' : ∀ c' a b x, .inl (sealed c' a b x) ≠ c) (v) :
    Tabs u (upd H c v) (upd H' c v) z t l where
  spot s w := upd_eq (a.spot s w)
  str k x := upd_eq (a.str k x)
  moved e x m := (upd_ne (o e x)).trans ((a.moved e x m).trans (upd_ne (o' _ _ _ _)).symm)
  kept e x m := upd_eq (a.kept e x m)
  fresh c' b d x m := a.fresh c' b d x (upd_some (o' _ _ _ _) m)
  early e x m w := a.early e x m (upd_some (o e x) w)
/-- A read of the entry of an input that is not noted. -/
theorem Tabs.keep (a : Tabs u H H' z t l) {e x} (m : (e, x) ∉ t.noted) (w : e ∈ u.seen ∨ ¬ Used t e ∧ .opened e.1 ((shown σ z).2 e) ∈ l) (v) :
    Tabs u (upd H (pt (.inl e) x) v) (upd H' (pt (.inl e) x) v) z t l where
  spot s w := upd_eq (a.spot s w)
  str k x := upd_eq (a.str k x)
  moved e' x' m' := (upd_ne (pt_ne fun q => m (q ▸ m'))).trans ((a.moved e' x' m').trans (upd_ne Sum.inl_ne_inr).symm)
  kept e x m := upd_eq (a.kept e x m)
  fresh c' b d x m := a.fresh c' b d x (upd_some Sum.inl_ne_inr m)
  early e' x' m' w' := by
    by_cases q : (e', x') = (e, x)
    · cases q; exact w
    · exact a.early e' x' m' (upd_some (pt_ne q) w')
/-- A read of the entry of a noted input against its private cell. -/
theorem Tabs.move (d : Distinct (shown σ z)) (a : Tabs u H H' z t l) {e x} (m : (e, x) ∈ t.noted) (v : Key) :
    Tabs u (upd H (pt (.inl e) x) v) (upd H' (cell z t e x) v) z t l where
  spot s w := (upd_ne Sum.inl_ne_inr).trans ((a.spot s w).trans (upd_ne fun q => w _ _ _ _ (Sum.inl.inj q)).symm)
  str k x := (upd_ne fun q => Sum.inr_ne_inl (pt_inj q).1).trans ((a.str k x).trans (upd_ne Sum.inr_ne_inl).symm)
  moved e' x' m' := by
    by_cases q : (e', x') = (e, x)
    · cases q; exact upd_self.trans (Eq.symm upd_self)
    · exact (upd_ne (pt_ne q)).trans ((a.moved e' x' m').trans
        (upd_ne fun w => q (Prod.ext (d _ _ (sealed_inj w).1) (sealed_inj w).2)).symm)
  kept e' x' m' := (upd_ne (pt_ne fun q => m' (q.symm ▸ m))).trans ((a.kept e' x' m').trans (upd_ne Sum.inr_ne_inl).symm)
  fresh c' b f x' w := by
    by_cases q : (.inl (sealed c' b f x'.input) : Spot L kem.CT ⊕ Pt kem n) = cell z t e x
    · exact ⟨e, (sealed_inj q).2 ▸ m, (sealed_inj q).1⟩
    · exact a.fresh c' b f x' (upd_some q w)
  early e' x' m' w := a.early e' x' m' (upd_some Sum.inr_ne_inl w)
/-- An input is noted when both of its cells hold one value or none. -/
theorem Tabs.note (a : Tabs u H H' z t l) {e x} (w : H (pt (.inl e) x) = H' (cell z t e x)) :
    Tabs u H H' z { t with noted := (e, x) :: t.noted } l where
  spot := a.spot
  str := a.str
  moved e' x' m := (List.mem_cons.1 m).elim (fun q => by cases q; exact w) (a.moved e' x')
  kept e' x' m := a.kept e' x' fun q => m (List.mem_cons_of_mem _ q)
  fresh c b f x' m := let ⟨e', i, q⟩ := a.fresh c b f x' m; ⟨e', List.mem_cons_of_mem _ i, q⟩
  early e' x' m := a.early e' x' fun q => m (List.mem_cons_of_mem _ q)
theorem Book.unseen (b : Book u z t l) {e} (c : t.coins e = none) (o : Used t e) : e ∉ u.seen := fun m =>
  (b.seen e m).elim (· c) fun f => b.fell e o f c

/-! ## Reads that keep the shell -/
variable (u z t l) in
/-- Both programs give one value and keep the box and the tie of the tables. -/
def Both (p p' : Boxed σ n α) : Prop := ∀ H H', Tabs u H H' z t l → Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = u ∧ r'.2.1 = u ∧
  Tabs u r.2.2 r'.2.2 z t l) 1 0 (lawWith (world n σ) p (u, H)) (lawWith (world n σ) p' (u, H'))
theorem Both.pure (a : α) : Both u z t l (pure a) (pure a) := fun _ _ w => .pure ⟨rfl, rfl, rfl, w⟩
theorem Both.map {p p' : Boxed σ n α} (f : α → β) (a : Both u z t l p p') : Both u z t l (f <$> p) (f <$> p') := fun H H' w => by
  rw [lawWith_map, lawWith_map]
  exact .map ((a H H' w).mono (fun _ _ r => ⟨congrArg f r.1, r.2⟩) le_rfl le_rfl)
theorem both_cells {c c'} {V : Type} (f : Val kem n c → V) (g : Val kem n c' → Val kem n c) (e : (law kem n c').map g = law kem n c)
    (q : H c = (H' c').map g) (w : ∀ v, Tabs u (upd H c (g v)) (upd H' c' v) z t l) :
    Coupled (fun r r' : V × _ × _ => r.1 = r'.1 ∧ r.2.1 = u ∧ r'.2.1 = u ∧ Tabs u r.2.2 r'.2.2 z t l) 1 0
      ((ro (law kem n) c H).map fun r => (f r.1, u, r.2)) ((ro (law kem n) c' H').map fun r => (f (g r.1), u, r.2)) :=
  .map ((ro_both g e q).mono (fun _ _ r => ⟨congrArg f r.1, rfl, rfl, by rw [r.2.1, r.2.2, r.1]; exact w _⟩) le_rfl le_rfl)
theorem both_spot (s : Spot L kem.CT) (o : ∀ c a b x, s ≠ sealed c a b x) : Both u z t l (spot s) (spot s) := fun H H' w => by
  rw [spot_law, spot_law]
  exact both_cells id id (PMF.map_id _) ((w.spot s o).trans Option.map_id'.symm) fun v =>
    w.other _ (fun _ _ => Sum.inr_ne_inl) (fun _ _ _ _ q => o _ _ _ _ (Sum.inl.inj q).symm) _
theorem both_moved (d : Distinct (shown σ z)) {e x p} (m : (e, x) ∈ t.noted) (o : u.Allows (fun _ => p) x) (q : u.symbol x 0 p = .inl e) :
    Both u z t l (hash p x) (own (shown σ z) t e x) := fun H H' w => by
  rw [hash_law, if_pos o, q, own]; erw [spot_law]
  exact both_cells (c := pt (.inl e) x) (c' := cell z t e x) id id (PMF.map_id _) ((w.moved e x m).trans Option.map_id'.symm) (w.move d m)
theorem both_hash {x p} (q : u.Allows (fun _ => p) x → ∀ e, u.symbol x 0 p = .inl e →
    (e, x) ∉ t.noted ∧ (e ∈ u.seen ∨ ¬ Used t e ∧ .opened e.1 ((shown σ z).2 e) ∈ l)) : Both u z t l (hash p x) (hash p x) := fun H H' w => by
  rw [hash_law, hash_law]
  split
  · rename_i o
    rcases y : u.symbol x 0 p with e | k
    · exact both_cells id id (PMF.map_id _) ((w.kept e x (q o e y).1).trans Option.map_id'.symm) fun v => w.keep (q o e y).1 (q o e y).2 _
    · exact both_cells id id (PMF.map_id _) ((w.str k x).trans Option.map_id'.symm) fun v =>
        w.other _ (fun _ _ q => Sum.inl_ne_inr (pt_inj q).1) (fun _ _ _ _ => Sum.inl_ne_inr) _
  · exact .pure ⟨rfl, rfl, rfl, w⟩
end Graupel.Reshare.Moves.Steady.Walk.Entry
