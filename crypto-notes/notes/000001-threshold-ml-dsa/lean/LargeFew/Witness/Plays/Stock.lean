import LargeFew.Witness.Plays.Script

/-! # A script up to Take -/
noncomputable section
namespace LargeFew.Plays
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item KeyTest)
variable {p : Profile} (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (x : p.Req)

/-- All items of both batches, which have the largest size. -/
def items : List Item := let y : p.Req := { x with groups := univ, wires := univ }
  y.allAttempts.toList.map .attempt ++ y.allKits.toList.map .kit
def making : Item → Book p → Call p | .attempt a, _ => .nonce a | .kit κ, _ => .kit κ | .coin _, _ => .key
def shape : Shape p := ⟨x.helpers, x.slots, p.most⟩
/-- Key, items, batches, passes, hand-offs, Commit on zero shares that are put right, salts with two coins, and Take with w* = 0. -/
def stock : Steps p := (fun _ => .key) :: ((items x).map making ++ ((fun _ => .batch .attempts x.attempts (shape x)) :: (fun _ => .batch .kits x.kits (shape x)) ::
  ((x.helpers \ C).toList.map (fun a _ => .hold a .attempts x.attempts) ++ ((x.helpers \ C).toList.map (fun a _ => .hold a .kits x.kits) ++
  ((x.helpers \ C).toList.map (fun a _ => .hand a x) ++ (x.allAttempts.toList.map (fun a _ => .commit x a ⟨0, 0, 0, 0, 0, 0⟩) ++
  ((x.signers \ Cs).toList.map (fun j _ => .draw j 2) ++ (x.signers \ Cs).toList.map fun j _ => .take j x 0)))))))
/-- The request fits, within the cap, with the first salt of each honest signer. A signer that is honest is an honest helper. -/
structure Setting : Prop where
  (bounded : Bounded C Cs) (fits : Fits x) (cap : #x.allAttempts ≤ Q) (coins : 2 ≤ p.most)
  (salts : ∀ j ∈ x.signers \ Cs, x.salt j = 1) (self : ∀ j ∈ x.signers \ Cs, ∀ a ∈ p.self j, a ∉ C)
/-- The kits pass at each number. -/
def Sure (V : Vault p) : Prop := ∀ κ ∈ x.allKits, (V.kits κ).coin.2 = 123
/-- The memory of an honest signer after Take. -/
def pool : Own p := ⟨1, none, fun y => if x.Has y then .free else .spent, {n | n.1 = x ∧ n.2 < 2}, 0, fun _ => none, ∅⟩
structure Stocked (key : Key) (B : Book p) (V : Vault p) : Prop where
  (key : B.key = some key.pub) (shown : B.shown = 0) (barred : B.barred = fun _ => none) (signed : B.signed = [])
  (own : ∀ j ∈ x.signers \ Cs, own B j = pool x) (sure : Sure x V)

variable {C Cs Q x} {H : Bytes → Out} {key : Key} {B : Book p} {V : Vault p}
theorem mem_items {y : Item} : y ∈ items x ↔ ∃ g < p.most, ∃ s < x.slots, y = .attempt (nameOf x.attempts g s) ∨ y = .kit (nameOf x.kits g s) := by
  simp only [items, Request.allAttempts, Request.allKits, List.mem_append, List.mem_map, mem_toList, mem_image, mem_product, mem_univ, mem_range, true_and,
    Prod.exists]
  constructor
  · rintro (⟨_, ⟨g, s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨g, s, hs, rfl⟩, rfl⟩)
    exacts [⟨g, g.2, s, hs, .inl rfl⟩, ⟨g, g.2, s, hs, .inr rfl⟩]
  · rintro ⟨g, hg, s, hs, rfl | rfl⟩
    exacts [.inl ⟨_, ⟨⟨g, hg⟩, s, hs, rfl⟩, rfl⟩, .inr ⟨_, ⟨⟨g, hg⟩, s, hs, rfl⟩, rfl⟩]
theorem items_nodup : (items x).Nodup :=
  List.nodup_append.2 ⟨(nodup_toList _).map fun _ _ => Item.attempt.inj, (nodup_toList _).map fun _ _ => Item.kit.inj, by simp⟩

theorem made (k : B.key = some key.pub) (new : B.made = ∅) : Leads H key C Cs Q ((items x).map making) B V fun B' V' =>
    ∃ M, B' = { B with made := M } ∧ (∀ y ∈ items x, y ∈ M) ∧ Sure x V' := by
  refine (Leads.loop making (fun rest B' V' => rest.Nodup ∧ (∀ y ∈ rest, y ∈ items x) ∧ ∃ M, B' = { B with made := M } ∧ (∀ y ∈ rest, y ∉ M) ∧
    (∀ y ∈ items x, y ∈ rest ∨ y ∈ M) ∧ ∀ κ, .kit κ ∈ M → (V'.kits κ).coin.2 = 123) ?_ ⟨items_nodup, fun _ => id, B.made, rfl, by simp [new], fun _ => .inl,
      by simp [new]⟩).mono ?_
  · rintro y rest _ V' ⟨nd, sub, M, rfl, a, b, c⟩
    obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
    obtain ⟨hy, sub⟩ := List.forall_mem_cons.1 sub
    obtain ⟨ny, a⟩ := List.forall_mem_cons.1 a
    have next (V'' : Vault p) (c' : ∀ κ, .kit κ ∈ insert y M → (V''.kits κ).coin.2 = 123) : rest.Nodup ∧ (∀ y ∈ rest, y ∈ items x) ∧
        ∃ M', ({ B with made := insert y M } : Book p) = { B with made := M' } ∧ (∀ y ∈ rest, y ∉ M') ∧
        (∀ y ∈ items x, y ∈ rest ∨ y ∈ M') ∧ ∀ κ, .kit κ ∈ M' → (V''.kits κ).coin.2 = 123 :=
      ⟨nd, sub, _, rfl, fun z hz e => e.elim (fun e => new' (e ▸ hz)) (a z hz),
        fun z hz => (b z hz).elim (fun e => (List.mem_cons.1 e).elim (.inr ∘ .inl) .inl) (.inr ∘ .inr), c'⟩
    rw [one_act (k := key.pub) (by exact k)]
    obtain ⟨g, -, s, -, rfl | rfl⟩ := mem_items.1 hy
    · simp only [making, Book.act, if_neg ny]
      obtain ⟨r, hr⟩ := (Vault.answer key (.nonce (nameOf x.attempts g s)) V').support_nonempty
      refine reaches_vault hr (next _ fun κ e => ?_)
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact c κ (e.resolve_left nofun)
    · simp only [making, Book.act, if_neg ny]
      obtain ⟨E, hE, e⟩ := MoulinTables.Witness.top_coin
      refine reaches_vault (r := ((), { V' with kits := update V'.kits (nameOf x.kits g s) ⟨0, 0, E⟩ })) ((PMF.mem_support_map_iff ..).2 ⟨_, ?_, rfl⟩)
        (next _ fun κ h => ?_)
      · simp only [LargeTables.Kit.law, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
        exact ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE, rfl⟩
      · by_cases d : κ = nameOf x.kits g s
        · simp [d, e]
        · simpa only [update_of_ne d] using c κ (h.resolve_left fun h => d (Item.kit.inj h))
  · rintro _ V' ⟨-, -, M, rfl, -, b, c⟩
    refine ⟨M, rfl, fun y hy => (b y hy).resolve_left List.not_mem_nil, fun κ hκ => c κ ((b _ (mem_items.2 ?_)).resolve_left List.not_mem_nil)⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hκ
    exact ⟨z.1, z.1.2, z.2, mem_range.1 (mem_product.1 hz).2, .inr rfl⟩

theorem held (ok : Setting C Cs Q x) (k : Kind) (b : Name) (hk : B.key = some key.pub) (filed : B.batches k b = some (shape x))
    (all : ∀ g < p.most, ∀ s < x.slots, k.item (nameOf b g s) ∈ B.made) (new : ∀ a, (a, k, b) ∉ B.passed) :
    Leads H key C Cs Q ((x.helpers \ C).toList.map fun a _ => .hold a k b) B V fun B' V' => V' = V ∧ ∃ P S, B' = { B with passed := P, stock := S } ∧
      (∀ z ∈ P, z ∈ B.passed ∨ z.2.1 = k) ∧ (∀ a, B.stock a ⊆ S a) ∧ ∀ a ∈ x.helpers \ C, ∀ g < p.most, (k, b, g) ∈ S a := by
  refine (Leads.loop _ (fun rest B' V' => rest.Nodup ∧ (∀ a ∈ rest, a ∈ x.helpers \ C) ∧ V' = V ∧ ∃ P S, B' = { B with passed := P, stock := S } ∧
    (∀ a ∈ rest, (a, k, b) ∉ P) ∧ (∀ z ∈ P, z ∈ B.passed ∨ z.2.1 = k) ∧ (∀ a, B.stock a ⊆ S a) ∧
    ∀ a ∈ x.helpers \ C, a ∈ rest ∨ ∀ g < p.most, (k, b, g) ∈ S a) ?_ ⟨nodup_toList _, by simp, rfl, _, _, rfl, fun a _ => new a, fun _ => .inl,
      fun _ => subset_rfl, fun a h => .inl (mem_toList.2 h)⟩).mono ?_
  · rintro a rest _ _ ⟨nd, sub, rfl, P, S, rfl, n, c, d, e⟩
    obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
    obtain ⟨ha, sub⟩ := List.forall_mem_cons.1 sub
    obtain ⟨na, n⟩ := List.forall_mem_cons.1 n
    rw [one_act (k := key.pub) (by exact hk)]
    simp only [Book.act]
    rw [if_pos ⟨(mem_sdiff.1 ha).2, na, shape x, filed, (mem_sdiff.1 ha).1, ok.fits.1.2, le_rfl, all⟩]
    refine reaches_pure ⟨nd, sub, rfl, _, _, rfl, fun i hi h => h.elim (fun h => new' (by cases h; exact hi)) (n i hi),
      fun z hz => hz.elim (fun h => .inr (h ▸ rfl)) (c z), fun i => ?_, fun i hi => ?_⟩
    · by_cases h : i = a
      · subst h; rw [update_self]; exact (d i).trans Set.subset_union_left
      · rw [update_of_ne h]; exact d i
    · by_cases h : i = a
      · subst h; exact .inr fun g hg => by rw [update_self]; exact .inr ⟨rfl, rfl, _, filed, hg⟩
      · rw [update_of_ne h]; exact (e i hi).imp_left fun m => (List.mem_cons.1 m).resolve_left h
  · rintro _ _ ⟨-, -, rfl, P, S, rfl, -, c, d, e⟩
    exact ⟨rfl, P, S, rfl, c, d, fun a ha => (e a ha).resolve_left List.not_mem_nil⟩

theorem handed (ok : Setting C Cs Q x) (hk : B.key = some key.pub) (m₁ : B.Matches .attempts x.attempts x) (m₂ : B.Matches .kits x.kits x)
    (full : ∀ a ∈ x.helpers \ C, bundles x ⊆ B.stock a) (new : B.begun = ∅) :
    Leads H key C Cs Q ((x.helpers \ C).toList.map fun a _ => .hand a x) B V fun B' V' => V' = V ∧ ∃ S D G,
      B' = { B with stock := S, handed := D, begun := G } ∧ ∀ a ∈ x.helpers \ C, (a, x) ∈ D := by
  refine (Leads.loop _ (fun rest B' V' => rest.Nodup ∧ V' = V ∧ ∃ S D G, B' = { B with stock := S, handed := D, begun := G } ∧
    (∀ a ∈ rest, bundles x ⊆ S a) ∧ G ⊆ x.allAttempts ∧ ∀ a ∈ x.helpers \ C, a ∈ rest ∨ (a, x) ∈ D) ?_
    ⟨nodup_toList _, rfl, _, _, _, rfl, fun a h => full a (mem_toList.1 h), by simp [new], fun a h => .inl (mem_toList.2 h)⟩).mono ?_
  · rintro a rest _ _ ⟨nd, rfl, S, D, G, rfl, n, c, e⟩
    obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
    obtain ⟨na, n⟩ := List.forall_mem_cons.1 n
    rw [one_act (k := key.pub) (by exact hk)]
    simp only [Book.act]
    rw [if_pos ⟨ok.fits, m₁, m₂, na, by rw [union_eq_right.2 c]; exact ok.cap⟩]
    refine reaches_pure ⟨nd, rfl, _, _, _, rfl, fun i hi => ?_, union_subset c subset_rfl, fun i hi => ?_⟩
    · rw [update_of_ne fun h : i = a => new' (h ▸ hi)]; exact n i hi
    · exact (e i hi).elim (fun m => (List.mem_cons.1 m).elim (fun h => .inr (.inl (h ▸ rfl))) .inl) (.inr ∘ .inr)
  · rintro _ _ ⟨-, rfl, S, D, G, rfl, -, -, e⟩
    exact ⟨rfl, S, D, G, rfl, fun a ha => (e a ha).resolve_left List.not_mem_nil⟩

theorem committed (hk : B.key = some key.pub) (some' : ∃ a, (a, x) ∈ B.handed) (new : B.committed = ∅) (sure : Sure x V) :
    Leads H key C Cs Q (x.allAttempts.toList.map fun a _ => .commit x a ⟨0, 0, 0, 0, 0, 0⟩) B V fun B' V' => Sure x V' ∧ ∃ M,
      B' = { B with committed := M } ∧ ∀ a ∈ x.allAttempts, (x, a) ∈ M := by
  refine (Leads.loop _ (fun rest B' V' => rest.Nodup ∧ (∀ a ∈ rest, a ∈ x.allAttempts) ∧ Sure x V' ∧ ∃ M, B' = { B with committed := M } ∧
    (∀ a ∈ rest, (x, a) ∉ M) ∧ ∀ a ∈ x.allAttempts, a ∈ rest ∨ (x, a) ∈ M) ?_
    ⟨nodup_toList _, by simp, sure, _, rfl, by simp [new], fun a h => .inl (mem_toList.2 h)⟩).mono ?_
  · rintro a rest _ V' ⟨nd, sub, s, M, rfl, n, e⟩
    obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
    obtain ⟨ha, sub⟩ := List.forall_mem_cons.1 sub
    obtain ⟨na, n⟩ := List.forall_mem_cons.1 n
    rw [one_act (k := key.pub) (by exact hk)]
    simp only [Book.act]
    rw [if_pos ⟨some', ha, na⟩]
    obtain ⟨r, hr⟩ := (Vault.answer key (.commit x a (corrupt C x a) (LargeTables.Split.fixed ⟨0, 0, 0, 0, 0, 0⟩ (corrupt C x a) a)) V').support_nonempty
    refine reaches_vault hr ⟨nd, sub, ?_, _, rfl, fun i hi h => h.elim (fun h => new' (by cases h; exact hi)) (n i hi),
      fun i hi => (e i hi).elim (fun m => (List.mem_cons.1 m).elim (fun h => .inr (.inl (h ▸ rfl))) .inl) (.inr ∘ .inr)⟩
    obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]; exact s
  · rintro _ _ ⟨-, -, s, M, rfl, -, e⟩
    exact ⟨s, M, rfl, fun a ha => (e a ha).resolve_left List.not_mem_nil⟩

theorem taken (ok : Setting C Cs Q x) (hk : B.key = some key.pub) (blank : ∀ j, own B j = own {} j) (d : ∀ a ∈ x.helpers \ C, (a, x) ∈ B.handed)
    (m : ∀ a ∈ x.allAttempts, (x, a) ∈ B.committed) :
    Leads H key C Cs Q ((x.signers \ Cs).toList.map (fun j _ => .draw j 2) ++ (x.signers \ Cs).toList.map fun j _ => .take j x 0) B V fun B' V' =>
      V' = V ∧ shared B' = shared B ∧ ∀ j ∈ x.signers \ Cs, own B' j = pool x := by
  let drawn : Own p := ⟨1, some (1, 2), fun _ => .spent, ∅, 0, fun _ => none, ∅⟩
  refine .append ((Leads.signers _ (fun _ => drawn) _ fun j hj B' a b _ _ => ?_).mono fun B₁ V₁ ⟨e, a₁, b₁⟩ =>
    (Leads.signers _ (fun _ => pool x) _ fun j hj B' a b _ _ => ?_).mono fun B' V' ⟨e', a, b⟩ => ⟨e'.trans e, a.trans a₁, fun j hj => by rw [b, if_pos hj]⟩)
  · rw [blank] at b
    simp only [shared, own, Prod.mk.injEq, Own.mk.injEq] at a b
    rw [one_act (k := key.pub) (a.1.trans hk)]
    simp only [Book.act, if_pos (And.intro (mem_sdiff.1 hj).2 ok.coins)]
    exact reaches_pure ⟨rfl, rfl, by simp [own, drawn, b], fun i hi => by simp [own, hi]⟩
  · rw [b₁, if_pos hj] at b
    rw [a₁] at a
    simp only [shared, own, Prod.mk.injEq, Own.mk.injEq, drawn] at a b
    rw [one_act (k := key.pub) (a.1.trans hk)]
    have t : B'.Takes j x := ⟨(mem_sdiff.1 hj).1, ok.fits.1, ⟨_, b.2.1, (ok.salts j hj).symm⟩,
      fun i hi h => a.2.1 ▸ d i (mem_sdiff.2 ⟨h, ok.self j hj i hi⟩)⟩
    have g : B'.Lets C (.take j x 0) := ⟨a.2.1 ▸ d, a.2.2.1 ▸ m⟩
    simp only [Book.act, if_pos t, if_pos g]
    exact reaches_pure ⟨rfl, rfl, by simp [own, pool, Book.setMarks, b]; rfl, fun i hi => by simp [own, Book.setMarks, hi]⟩

theorem stocked (ok : Setting C Cs Q x) (hk : KeyTest key.2) : Leads H key C Cs Q (stock C Cs x) {} {} (Stocked Cs x key) := by
  have honest : (x.helpers \ C).Nonempty := card_pos.1 (by
    have := le_card_sdiff C x.helpers; have := ok.bounded.1.helpers _ _ ok.fits.1.2; have := ok.bounded.2.1; omega)
  refine .cons ?_
  simp only [one, Book.step, if_neg id]
  refine reaches_vault (r := (some key.pub, {})) (by simp only [Vault.answer, if_pos hk]; exact (PMF.mem_support_pure_iff ..).2 rfl) (.append ((made rfl rfl).mono ?_))
  rintro _ V ⟨M, rfl, hM, sure⟩
  refine .cons ?_
  rw [one_act (k := key.pub) rfl]; simp only [Book.act, if_true]
  refine reaches_pure (.cons ?_)
  rw [one_act (k := key.pub) rfl]; simp only [Book.act]
  rw [if_pos (by simp)]
  refine reaches_pure (.append ((held ok .attempts x.attempts rfl (by simp) (fun g hg s hs => hM _ (mem_items.2 ⟨g, hg, s, hs, .inl rfl⟩)) (by simp)).mono ?_))
  rintro _ _ ⟨rfl, P, S, rfl, a, -, b⟩
  refine .append ((held ok .kits x.kits rfl (by simp) (fun g hg s hs => hM _ (mem_items.2 ⟨g, hg, s, hs, .inr rfl⟩))
    fun i h => by simpa using a _ h).mono ?_)
  rintro _ _ ⟨rfl, P', S', rfl, -, c, d⟩
  refine .append ((handed ok rfl ⟨shape x, by simp, rfl, rfl⟩ ⟨shape x, by simp, rfl, rfl⟩ ?_ rfl).mono ?_)
  · rintro i hi _ (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩)
    exacts [c i (b i hi g g.2), d i hi g g.2]
  rintro _ _ ⟨rfl, S'', D, G, rfl, e⟩
  refine .append ((committed rfl ⟨_, e _ honest.choose_spec⟩ rfl sure).mono ?_)
  rintro _ V ⟨sure, M', rfl, f⟩
  refine Leads.mono (taken ok rfl (fun _ => rfl) (by exact e) (by exact f)) ?_
  rintro B _ ⟨rfl, g, h⟩
  simp only [shared, Prod.mk.injEq] at g
  exact ⟨g.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.2, h, sure⟩

end LargeFew.Plays
