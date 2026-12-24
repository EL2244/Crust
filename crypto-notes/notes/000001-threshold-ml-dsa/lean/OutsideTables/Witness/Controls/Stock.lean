import OutsideTables.Witness.Controls.Steps

/-! # One batch for one honest signer, and the steps on one position -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp KeyTest)
open MoulinTables.Witness (Steady)
variable {N T : ℕ}

/-- The name of item `i` of the batch 0. -/
abbrev nm (i : ℕ) : Name := nameOf 0 i
/-- Two attempts, three kits and two coins for the set `S`. -/
def order (S : Finset (few N T).Holder) : Order (few N T) := ⟨S, 2, 3, 2, fun _ => 1⟩
/-- The key, the items of the batch and both Commits. -/
def items (N T : ℕ) : Steps (few N T) := [fun _ => .key, fun _ => .nonce (nm 0) 0, fun _ => .nonce (nm 1) 0, fun _ => .kit (nm 0) 0, fun _ => .kit (nm 1) 0,
  fun _ => .kit (nm 2) 0, fun _ => .commit (nm 0) (whole N T), fun _ => .commit (nm 1) (whole N T)]
/-- The signer `j` draws a salt, joins the batch `b` and takes it. -/
def taking {p : Profile} (j : p.Holder) (b : Name) : Steps p := [fun _ => .draw j, fun _ => .join j b, fun _ => .take j b 0 0]
def stock (S : Finset (few N T).Holder) (j : (few N T).Holder) : Steps (few N T) := items N T ++ (fun _ => .order 0 (order S)) :: taking j 0
/-- The book once the items are made and committed. -/
def filled (N T : ℕ) (key : Key) : Book (few N T) :=
  { key := some key.pub, keyed := True, made := {.kit (nm 2), .kit (nm 1), .kit (nm 0), .attempt (nm 1), .attempt (nm 0)}, committed := {nm 1, nm 0}, tries := 2 }
/-- The three kits pass at each number. -/
def Sure (V : Vault (few N T)) : Prop := ∀ i < 3, (V.items.kits (nm i)).coin.2 = 123

variable {r : Option Rule} {Cs : Finset (few N T).Holder} {H : Bytes → Out} {key : Key} {P : Memory (few N T) × Book (few N T) → Vault (few N T) → Prop}
  {l : Steps (few N T)}
attribute [local irreducible] after
attribute [local simp] Nat.pair_eq_pair whole_sums
theorem commits {V} (nx : ∀ V', V'.items = V.items → Ends H key P (after r Cs 2 l {} (filled N T key)) V') : Ends H key P (after r Cs 2
    ((fun _ => .commit (nm 0) (whole N T)) :: (fun _ => .commit (nm 1) (whole N T)) :: l) {} { filled N T key with committed := ∅, tries := 0 }) V := by
  refine on_commit (by simp [filled]) fun V₁ e₁ => on_commit (by simp [filled]) fun V₂ e₂ => ?_
  simpa [filled] using nx V₂ (e₂.trans e₁)
theorem on_items (hk : KeyTest key.2) (nx : ∀ V, Ends H key P (after r Cs 2 l {} (filled N T key)) V) : Ends H key P (after r Cs 2 (items N T ++ l) {} {}) {} := by
  simp only [items, List.cons_append, List.nil_append]
  refine on_key hk (on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun V => ?_)
  simpa [filled] using commits (V := V) fun V' _ => nx V'
theorem at_items (hk : KeyTest key.2) (nx : ∀ V, Sure V → Ends H key P (after r Cs 2 l {} (filled N T key)) V) :
    Reaches H key P (after r Cs 2 (items N T ++ l) {} {}) {} := by
  simp only [items, List.cons_append, List.nil_append]
  refine at_key hk (at_nonce (by simp) fun _ => at_nonce (by simp) fun _ => at_kit (by simp) fun _ K₀ e₀ t₀ => at_kit (by simp) fun _ K₁ e₁ t₁ =>
    at_kit (by simp) fun V K₂ e₂ t₂ => Ends.reaches ?_)
  have := commits (V := V) fun V' e => nx V' fun i hi => by rw [e, e₂, e₁, e₀]; interval_cases i <;> simp [t₀, t₁, t₂]
  simpa [filled] using this

/-- The signer `j` holds the batch 0 and nothing else. -/
structure Stocked (key : Key) (S : Finset (few N T).Holder) (j : (few N T).Holder) (B : Book (few N T)) : Prop where
  keyed : B.key = some key.pub
  made : B.made = (filled N T key).made ∧ B.committed = (filled N T key).committed
  orders : B.orders = update (fun _ => none) 0 (some (order S))
  mark : B.mark j = fun y => if (order S).Has 0 y then .free else .spent
  took : B.took j = 0 ∧ B.kept j = 0
  salts : B.salts j = 1
  empty : B.lists j = (fun _ => none) ∧ B.records = (fun _ => none) ∧ B.called = (fun _ => ∅) ∧ B.live j = ∅ ∧ B.signed = []
theorem has_attempt {S : Finset (few N T).Holder} {a : Name} : (order S).Has 0 (.attempt a) ↔ a = nm 0 ∨ a = nm 1 := by
  obtain ⟨⟨b, i⟩, rfl⟩ := Nat.pairEquiv.surjective a
  simp only [Nat.pairEquiv_apply, uncurry, Order.Has, order, batch, named, Nat.unpair_pair, Nat.pair_eq_pair]; grind
theorem has_kit {S : Finset (few N T).Holder} {a : Name} : (order S).Has 0 (.kit a) ↔ a = nm 0 ∨ a = nm 1 ∨ a = nm 2 := by
  obtain ⟨⟨b, i⟩, rfl⟩ := Nat.pairEquiv.surjective a
  simp only [Nat.pairEquiv_apply, uncurry, Order.Has, order, batch, named, Nat.unpair_pair, Nat.pair_eq_pair]; grind
theorem has_coin {S : Finset (few N T).Holder} {a : Name} : (order S).Has 0 (.coin a) ↔ a = nm 0 ∨ a = nm 1 := by
  obtain ⟨⟨b, i⟩, rfl⟩ := Nat.pairEquiv.surjective a
  simp only [Nat.pairEquiv_apply, uncurry, Order.Has, order, batch, named, Nat.unpair_pair, Nat.pair_eq_pair]; grind
/-- The functionality lets a signer take the batch. -/
theorem lets_take {S j w s} {B : Book (few N T)} (hm : B.made = (filled N T key).made ∧ B.committed = (filled N T key).committed)
    (ho : B.orders 0 = some (order S)) : B.Lets (.take j 0 w s) := by
  rintro x hx
  obtain rfl : order S = x := by simpa [ho] using hx
  exact ⟨fun a h => by simpa [hm.2, filled, or_comm] using has_attempt.1 h, fun a h => by rcases has_kit.1 h with rfl | rfl | rfl <;> simp [hm.1, filled]⟩
theorem on_taking {S j V} (h : j ∉ Cs ∧ j ∈ S ∧ (On r .size → #S = T)) (nx : ∀ B, Stocked key S j B → Ends H key P (after r Cs 2 l {} B) V) :
    Ends H key P (after r Cs 2 ((fun _ => .order 0 (order S)) :: (taking j 0 ++ l)) {} (filled N T key)) V := by
  simp only [taking, List.cons_append, List.nil_append]
  refine on_order (by simp [filled]) (on_draw (by simp [filled, h.1]) (on_join ⟨rfl, order S, by simp, fun k => ⟨h.2.2 k, by simp [order]⟩, h.2.1,
    by simp [filled, order]⟩ (on_take ⟨rfl, by simp, lets_take (key := key) (S := S) ⟨rfl, rfl⟩ (by simp)⟩ (nx _ ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_, ⟨?_, ?_⟩, ?_, rfl, rfl, rfl, ?_, rfl⟩))))
  · funext y; simp [filled]
  · funext y; simp [filled]
  · simp [filled]
  · simp [filled]
  · simp [filled]
/-- Each end of the script meets `E`, and some end meets `E'`. At most `Q` attempts are committed. -/
def Shows {p : Profile} (r : Option Rule) (Cs : Finset p.Holder) (Q : ℕ) (H : Bytes → Out) (key : Key) (l : Steps p) (E E' : Memory p × Book p → Vault p → Prop) :
    Prop := (∀ e ∈ played r Cs Q H key l, E e.1 e.2) ∧ ∃ e ∈ played r Cs Q H key l, E' e.1 e.2
/-- What holds after each stocked book holds at each end, and at some end with kits that pass. -/
theorem from_stock {S j} (hk : KeyTest key.2) (h : j ∉ Cs ∧ j ∈ S ∧ (On r .size → #S = T)) {E E' : Memory (few N T) × Book (few N T) → Vault (few N T) → Prop}
    (nx : ∀ V B, Stocked key S j B → Ends H key (fun o V' => E o V' ∧ (Sure V → E' o V')) (after r Cs 2 l {} B) V) :
    Shows r Cs 2 H key (stock S j ++ l) E E' := by
  rw [Shows, played_eq, stock, List.append_assoc, List.cons_append]
  exact ⟨on_items hk fun V => on_taking h fun B hB => (nx V B hB).mono fun _ _ k => k.1,
    at_items hk fun V s => on_taking h fun B hB => (nx V B hB).mono fun _ _ k => k.2 s⟩

/-- The list of the set `S` on the coin `n`, with `w* = 0` and zero commitments. -/
abbrev lst {p : Profile} (S : Finset p.Holder) (msg : Bytes) (n : Name) (xs : List (Name × Name)) : Listing p := ⟨S, msg, n, 0, xs.map fun x => ⟨x.1, 0, x.2⟩⟩
/-- List and the reply with the seeds that have shown. -/
def listing {p : Profile} (j : p.Holder) (n : Name) (msg : Bytes) (xs : List (Name × Name)) : Steps p :=
  [fun _ => .list j n msg xs (some 0), fun m => .seeds j n m.seeds]
/-- Open on the number that was shown as the `k`-th, Answer, and the ask for a release. -/
def testing {p : Profile} (j : p.Holder) (n i k : ℕ) : Steps p := [fun m => .open j n i (m.nums.getD k 0), fun _ => .answer j n i, fun _ => .ask n i]

end OutsideTables.Controls
