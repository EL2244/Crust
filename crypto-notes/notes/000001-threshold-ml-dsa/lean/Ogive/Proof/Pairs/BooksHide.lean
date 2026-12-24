import Ogive.Proof.Pairs.BooksBase
/-! # Books for two pairs: moves that keep the facts -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {ℓ : Trace slots Γ} {A : Mat} {s : Pair} {g : Table slots Γ} {facts : List (terms slots Γ A s).Fact}

/-- The values a' are the values a with δ added on U. -/
structure Shifted {n : ℕ} (U : Hd slots Γ → Prop) (ty : ∀ h, U h → h.V = Bits n) (δ : Bits n) (a a' : Vals slots Γ) : Prop where
  off : ∀ h, ¬ U h → a' h = a h
  add : ∀ h (u : U h), cast (ty h u) (a' h) = cast (ty h u) (a h) + δ
/-- Adding a string to the values on U keeps the facts. -/
structure Mover (facts : List (terms slots Γ A s).Fact) (n : ℕ) (U : Hd slots Γ → Prop) : Prop where
  ty : ∀ h, U h → h.V = Bits n
  flat : ∀ h, U h → Terms.Flat h.law
  keep : ∀ φ ∈ facts, (∀ d ∈ φ.reads, ¬ U d) ∨ ∃ b y, φ = .seen b y ∧ ∀ δ a a', Shifted U ty δ a a' → Look.view A s b a' = Look.view A s b a
theorem Mover.price {n : ℕ} {U : Hd slots Γ → Prop} (m : Mover facts n U) {E : Vals slots Γ → Prop} (f f' : Vals slots Γ → Bits n)
    (hf : ∀ δ a a', Shifted U m.ty δ a a' → f a' = f a + δ) (hf' : ∀ δ a a', Shifted U m.ty δ a a' → f' a' = f' a) (he : ∀ a, E a → f a = f' a) :
    Terms.price facts E ≤ 1 / 2 ^ n := by
  have mv (δ : Bits n) (a : Vals slots Γ) : Shifted U m.ty δ a ((Terms.Move.add (𝒯 := terms slots Γ A s) U m.ty δ).act a) :=
    ⟨fun h u => Terms.Move.act_add_of_not (𝒯 := terms slots Γ A s) u a, fun h u => Terms.Move.act_add_of_mem (𝒯 := terms slots Γ A s) u a⟩
  rw [← Terms.inv_card_bits]
  refine Terms.price_add (𝒯 := terms slots Γ A s) U m.ty m.flat (fun φ r => (m.keep φ r).imp_right ?_) fun a _ δ δ' x y => ?_
  · rintro ⟨b, y, rfl, k⟩ δ; exact Terms.Move.spares_seen y fun a => k δ a _ (mv δ a)
  · have := (he _ x).trans ((hf' δ a _ (mv δ a)).trans ((hf' δ' a _ (mv δ' a)).symm.trans (he _ y).symm))
    rwa [hf δ a _ (mv δ a), hf δ' a _ (mv δ' a), add_right_inj] at this
theorem mover_one {n : ℕ} {d : Hd slots Γ} (ty : d.V = Bits n) (flat : Terms.Flat d.law) (k : ∀ φ ∈ facts, d ∉ φ.reads) : Mover facts n (· = d) :=
  ⟨fun _ e => e ▸ ty, fun _ e => e ▸ flat, fun φ m => .inl fun _ r e => k φ m (e ▸ r)⟩

theorem mem_seen {b : Look slots Γ} {y} {d : Hd slots Γ} (m : d ∈ (Terms.Fact.seen (𝒯 := terms slots Γ A s) b y).reads) : d ∈ b.reads := m
theorem two (b : Fin 2) : b = 0 ∨ b = 1 := by revert b; decide
/-- The ways in which a fact reads a handle. -/
def Read (ℓ : Trace slots Γ) (g : Table slots Γ) (d : Hd slots Γ) : Prop :=
  d.Open ∨ d.late ∨ d.plain ∧ Shows ℓ d ∨ d.single ∨ (∃ pid S l, d = .str pid S (.link (S l)) ∧ S l = Γ.u) ∨
  (∃ pid S p a K, d = .tag pid a K (S p) ∧ Proper ℓ g (.com pid S p a K) ∧ Unlocked ℓ (.com pid S p a K)) ∨
  (∃ pid S d₁ κ k, d ∈ Hd.pieces pid S d₁ ∧ Unlocked ℓ (.shf pid S d₁ κ k)) ∨ (∃ pid S j, d = .str pid S (.nonce pid j) ∨ d = .str pid S (.accept j))
theorem Allowed.read {φ} (h : Allowed ℓ A s g φ) {d : Hd slots Γ} (m : d ∈ φ.reads) : Read ℓ g d ∨
    (∃ pid a K i l ct y, φ = .seen (.salted pid a K i l ct) y ∧ .mark (.opens i l pid a K ct) ∈ ℓ) ∨
    ∃ pid S p y, φ = .seen (.string pid S p) y ∧ .mark (.seat pid S) ∈ ℓ ∧ groupOf p = hidden Γ := by
  cases φ with
  | has x v =>
    obtain rfl := List.mem_singleton.1 m
    rcases h with h | h | h | h
    exacts [.inl (.inl h), .inl (.inr (.inl h.1)), .inl (.inr (.inr (.inl h))), .inl (.inr (.inr (.inr (.inl h))))]
  | «at» x z =>
    refine .inl ?_
    obtain ⟨p, h | ⟨h, u⟩⟩ := h <;> cases x <;> first | exact h.elim | skip
    · cases m
    · cases m
    · obtain rfl := List.mem_singleton.1 m; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, h⟩))))
    · obtain rfl := List.mem_singleton.1 m; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, p, u⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, m, u⟩))))))
  | seen b y =>
    have nonce {pid S j} : Read ℓ g (.str pid S (.nonce pid j)) := .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, .inl rfl⟩))))))
    cases b with
    | sent pid S p a K =>
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl (.inr (.inl trivial))
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 m; exact .inl nonce
    | flag pid S j c =>
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl nonce
      · obtain rfl := List.mem_singleton.1 m; exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, .inr rfl⟩)))))))
    | salted pid a K i l ct => exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl, h.2⟩)
    | string pid S p => exact .inr (.inr ⟨_, _, _, _, rfl, h.1 _ (List.mem_cons_self ..), h.2⟩)
    | _ => obtain rfl := List.mem_singleton.1 m; exact .inl nonce
/-- A handle that is no tag, gate, link key or pad, and that no other fact may read. -/
theorem Ctx.unread (c : Ctx ℓ A s g facts) {d : Hd slots Γ} (n : ¬ Read ℓ g d) (n₁ : ∀ pid a K i, d ≠ .tag pid a K i) (n₂ : ∀ l m ct, d ≠ .gate l m ct)
    (n₃ : ∀ pid S j, d ≠ .str pid S (.link j)) (n₄ : ∀ l m pid, d ≠ .pad l m pid) : ∀ φ ∈ facts, d ∉ φ.reads := fun φ r m => by
  rcases (c.allowed φ r).read m with k | ⟨_, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩
  · exact n k
  · rcases List.mem_cons.1 m with rfl | m
    exacts [n₁ _ _ _ _ rfl, n₂ _ _ _ (List.mem_singleton.1 m)]
  · rcases List.mem_cons.1 m with rfl | m
    exacts [n₃ _ _ _ rfl, n₄ _ _ _ (List.mem_singleton.1 m)]
variable (c : Ctx ℓ A s g facts) {pid d : Hash} {S : Seats slots Γ}
include c
theorem Ctx.key (G : Finset Γ.Party) (pid : Hash) : Mover facts 256 (· = .key G pid) :=
  mover_one rfl (Terms.flat_unif _) (c.unread (by simp [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces]) nofun nofun nofun nofun)
theorem Ctx.ch (pid S d e) : Mover facts 512 (· = .ch pid S d e) :=
  mover_one rfl (Terms.flat_unif _) (c.unread (by simp [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces]) nofun nofun nofun nofun)
theorem Ctx.sho (pid S d e k) : Mover facts 256 (· = .sho pid S d e k) :=
  mover_one rfl (Terms.flat_unif _) (c.unread (by simp [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces]) nofun nofun nofun nofun)
theorem Ctx.start {l : Fin 4} (u : S l ≠ Γ.u) (m : .mark (.side d false) ∈ ℓ) : Mover facts 256 (· = .under pid S l 0 (.start d)) :=
  mover_one rfl (Terms.flat_unif _) (c.unread (by
    simpa [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces, Shows, u] using fun k => side_ne c.sound k m) nofun nofun nofun nofun)
theorem Ctx.bit {l : Fin 4} {k : ℕ} {b : Bool} (u : S l ≠ Γ.u) (m : .mark (.bit d k !b) ∈ ℓ) : Mover facts 256 (· = .under pid S l 0 (.key d k b)) :=
  mover_one rfl (Terms.flat_unif _) (c.unread (by
    have : .mark (.bit d k b) ∉ ℓ := fun r => by cases b; exacts [bit_ne c.sound m r, bit_ne c.sound r m]
    simpa [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces, Shows, u] using this) nofun nofun nofun nofun)
/-- The piece of B moves while it is secret. -/
theorem Ctx.piece (st : Seated _ S) (h : Secret ℓ S d) (x : Key) {E : Vals slots Γ → Prop} (he : ∀ a, E a → Sym.piece a pid S d = x) :
    Terms.price facts E ≤ 1 / 2 ^ 256 := by
  obtain ⟨h₁, h₂, l, u, h₃⟩ := h
  have un : ∀ pid S κ k, ¬ Unlocked ℓ (.shf pid S d κ k) := fun _ _ _ _ ⟨l, a, b⟩ => h₁ l a _ _ _ _ b
  have inj := seated_inj st
  have ne : S (inB Γ 0) ≠ S (inB Γ 1) := fun e => (by decide : ∀ g : Fin 2, seat g 0 ≠ seat g 1) _ (inj e)
  have ne' : inA Γ 0 ≠ inA Γ 1 := (by decide : ∀ g : Fin 2, seat (g + 1) 0 ≠ seat (g + 1) 1) _
  obtain ⟨b, rfl | rfl⟩ := place_cases (Γ := Γ) l
  · have m : Mover facts 256 (· = .str pid S (.half d (S (inB Γ b)))) := mover_one rfl (Terms.flat_unif _) (c.unread (by
      simp only [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces, Shows, h₂, h₃]
      simp; intro pid S d' e; have : d = d' := by tauto
      subst this; exact un _ _) nofun nofun nofun nofun)
    refine m.price (Sym.piece · pid S d) (fun _ => x) (fun δ a a' e => ?_) (fun _ _ _ _ => rfl) he
    have := e.add _ rfl
    simp only [cast_eq] at this
    rcases two b with rfl | rfl <;> simp only [Sym.piece] <;> rw [e.off (.under ..) nofun, e.off (.under ..) nofun]
    · rw [e.off (.str _ _ (.half _ (S (inB Γ 1)))) (by simp [ne.symm]), this]; abel
    · rw [e.off (.str _ _ (.half _ (S (inB Γ 0)))) (by simp [ne]), this]; abel
  · have m : Mover facts 256 (· = .under pid S (inA Γ b) 0 (.across d)) := mover_one rfl (Terms.flat_unif _) (c.unread (by
      simp only [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces, Shows, h₂, h₃, u]
      simp; intro pid S d' e; have : d = d' := by tauto
      subst this; exact un _ _) nofun nofun nofun nofun)
    refine m.price (Sym.piece · pid S d) (fun _ => x) (fun δ a a' e => ?_) (fun _ _ _ _ => rfl) he
    have := e.add _ rfl
    simp only [cast_eq] at this
    rcases two b with rfl | rfl <;> simp only [Sym.piece] <;> rw [e.off (.str ..) nofun, e.off (.str _ _ (.half _ (S (inB Γ 1)))) nofun]
    · rw [e.off (.under _ _ (inA Γ 1) ..) (by simp [ne'.symm]), this]; abel
    · rw [e.off (.under _ _ (inA Γ 0) ..) (by simp [ne']), this]; abel
/-- A link key moves together with its pad. -/
theorem Ctx.link {l : Fin 4} (st : .mark (.seat pid S) ∈ ℓ) (u : S l ≠ Γ.u) :
    Mover facts 256 fun h => h = .str pid S (.link (S l)) ∨ h = .pad (S (mateOf l)) (S l) pid := by
  refine ⟨by rintro _ (rfl | rfl) <;> rfl, by rintro _ (rfl | rfl) <;> exact Terms.flat_unif _, fun φ r => ?_⟩
  by_cases n : ∀ d ∈ φ.reads, ¬ (d = .str pid S (.link (S l)) ∨ d = .pad (S (mateOf l)) (S l) pid)
  · exact .inl n
  push Not at n
  obtain ⟨d, m, e⟩ := n
  rcases (c.allowed φ r).read m with k | ⟨_, _, _, _, _, _, _, rfl, -⟩ | ⟨pid', S', p, y, rfl, st', -⟩
  · exfalso; rcases e with rfl | rfl <;> simp [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces, u] at k
    obtain ⟨_, e, e'⟩ := k; exact u (e.trans e')
  · exfalso; rcases e with rfl | rfl <;> replace m := mem_seen m <;> simp [Look.reads] at m
  · have : pid' = pid ∧ S' = S ∧ mateOf p = l := by
      have inj := seated_inj (seated c.sound st)
      rcases e with rfl | rfl <;> replace m := mem_seen m <;> simp [Look.reads] at m
      · obtain ⟨rfl, rfl, e⟩ := m; exact ⟨rfl, rfl, (inj e).symm⟩
      · obtain ⟨-, e, rfl⟩ := m; obtain rfl := seat_eq c.sound st st'; exact ⟨rfl, rfl, (inj e).symm⟩
    obtain ⟨rfl, rfl, rfl⟩ := this
    refine .inr ⟨_, _, rfl, fun δ a a' e => ?_⟩
    have e₁ : @Eq Key (a' (.str pid' S' (.link (S' (mateOf p))))) (a (.str pid' S' (.link (S' (mateOf p)))) + δ) := e.add _ (.inl rfl)
    have e₂ : @Eq Key (a' (.pad (S' p) (S' (mateOf p)) pid')) (a (.pad (S' p) (S' (mateOf p)) pid') + δ) := e.add (.pad (S' p) (S' (mateOf p)) pid') (.inr (by rw [mate_mate]))
    simp only [Look.view, e₁, e₂]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
/-- The string sd moves together with the gate that covers it. -/
theorem Ctx.salt {p a K} (pr : Proper ℓ g (.com pid S p a K)) (h : Hidden ℓ (.com pid S p a K)) :
    Mover facts 384 fun h => h = .tag pid a K (S p) ∨ ∃ l ct, h = .gate l (S p) ct ∧ .mark (.opens (S p) l pid a K ct) ∈ ℓ := by
  refine ⟨by rintro _ (rfl | ⟨_, _, rfl, -⟩) <;> rfl, by rintro _ (rfl | ⟨_, _, rfl, -⟩) <;> exact Terms.flat_unif _, fun φ r => ?_⟩
  by_cases n : ∀ d ∈ φ.reads, ¬ (d = .tag pid a K (S p) ∨ ∃ l ct, d = .gate l (S p) ct ∧ .mark (.opens (S p) l pid a K ct) ∈ ℓ)
  · exact .inl n
  push Not at n
  obtain ⟨d, m, e⟩ := n
  rcases (c.allowed φ r).read m with k | ⟨pid', a', K', i, l', ct', y, rfl, o⟩ | ⟨_, _, _, _, rfl, -⟩
  · exfalso; rcases e with rfl | ⟨l, ct, rfl, o⟩ <;> simp [Read, Hd.Open, Hd.late, Hd.plain, Hd.single, Hd.pieces, Shows] at k
    · obtain ⟨S', p', e, pr', un⟩ := k
      obtain rfl := seat_eq c.sound pr.2.1 pr'.2.1
      obtain rfl := seated_inj (seated c.sound pr.2.1) e
      exact h.2 un
    · obtain ⟨_, _, _, k⟩ := k; exact h.1 l ct o _ _ _ k
  · have : pid' = pid ∧ a' = a ∧ K' = K ∧ i = S p := by
      rcases e with rfl | ⟨l, ct, rfl, o'⟩ <;> replace m := mem_seen m <;> simp [Look.reads] at m
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := m; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := m; obtain ⟨rfl, rfl, rfl⟩ := opens_eq c.sound o o'; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    refine .inr ⟨_, _, rfl, fun δ a a'' e => ?_⟩
    have e₁ : @Eq Salt (a'' (.tag pid' a' K' (S p))) (a (.tag pid' a' K' (S p)) + δ) := e.add _ (.inl rfl)
    have e₂ : @Eq Salt (a'' (.gate l' (S p) ct')) (a (.gate l' (S p) ct') + δ) := e.add _ (.inr ⟨_, _, rfl, o⟩)
    simp only [Look.view, e₁, e₂]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  · exfalso; rcases e with rfl | ⟨l, ct, rfl, o⟩ <;> replace m := mem_seen m <;> simp [Look.reads] at m
end Ogive.Pairs.Sym.Ledger
