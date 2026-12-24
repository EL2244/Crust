import ExactSeeds.SlotRuns.Witness.ControlsHalves
/-! # Views and engines for the controls on covers

The request of a run names its slots. If it puts all test slots into one slot, each bundle of Fetch holds one place beside fill. This file
shows this on the view after any reply to Top, and changes an engine in its packed places and keys alone. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {t₀ : Vec 6 Fq} {u : G.Sight}

/-- If all packed places modulo `p` of a round stand in one slot, each bundle holds one place. -/
theorem bundle_alone (po : ∀ D h, ∀ y ∈ D, (G.pos .short D h y).2 < G.width .short ∧
      ∀ y' ∈ D, h y = h y' → G.pos .short D h y = G.pos .short D h y' → y = y') {s : G.Sl}
    (one : ∀ y ∈ u.packed t₀ .short, u.home .short y = s) {y} (hy : y ∈ u.packed t₀ .short) :
    u.bundle t₀ .short (u.pos t₀ .short y).1 = {y} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hy, rfl⟩, fun y' h' => ?_⟩
  obtain ⟨k, e⟩ := mem_filter.1 h'
  exact (po _ _ y' k).2 _ hy ((one _ k).trans (one _ hy).symm) (Prod.ext e
    ((Nat.lt_one_iff.1 (po _ _ y' k).1).trans (Nat.lt_one_iff.1 (po _ _ _ hy).1).symm))
section After
variable (t₀) (m : G.Mem ρ) (r : RunReq Γ.N) (l : G.Plan) (g : G.Dg) (e : G.Msg) (ch : ℕ → Bytes × Chal) (y : G.Dg × G.Coins)
/-- The view after the reply `e` to Top, with the challenges `ch`. -/
def afterTop : G.Sight := (m.first r l g).next t₀ e ch y
theorem afterTop_step : (afterTop t₀ m r l g e ch y).step t₀ = .shift false ∧ (afterTop t₀ m r l g e ch y).sub = 0 ∧
    (afterTop t₀ m r l g e ch y).view.length = 1 := by
  have z : (m.first r l g).Ends t₀ := trivial
  have v : ((m.first r l g).took t₀ e ch).view = [(m.first r l g).said t₀ e] := if_pos z
  have s : ((m.first r l g).took t₀ e ch).step t₀ = .shift false := by rw [Sight.step, v]; rfl
  have k : ((m.first r l g).took t₀ e ch).skips t₀ = [] := by simp only [Sight.skips, s]
  refine ⟨?_, if_pos z, ?_⟩
  · simp only [afterTop, Sight.step, Sight.next, k, List.append_nil]; exact s
  · simp only [afterTop, Sight.next, k, List.append_nil, v, List.length_singleton]
/-- With folds, this view holds Fetch on the low part of each attempt. -/
theorem afterTop_holds (slow : Γ.fast = false) {a : ℕ} (la : a < r.attempts.length) {x : Seat Γ.σ} (p : x.1 = .low) (h) :
    (afterTop t₀ m r l g e ch y).Holds t₀ a (.plain .short (.fetch x h)) := by
  obtain ⟨s, z, v⟩ := afterTop_step t₀ m r l g e ch y
  exact ⟨⟨la, fun φ k => by rw [List.getElem?_eq_none (by omega)] at k; cases k⟩, by simp [s, slow, z, OnSide, p]⟩
theorem afterTop_seen (a : ℕ) : ((afterTop t₀ m r l g e ch y).seen a).tag = ((m.first r l g).seen a).tag ∧
    ((afterTop t₀ m r l g e ch y).seen a).name = ((m.first r l g).seen a).name ∧ ((afterTop t₀ m r l g e ch y).seen a).c = (ch a).2 :=
  ⟨rfl, rfl, rfl⟩
end After
variable (G) in
/-- Only Fetch is packed modulo `p`, and there is an admitted layout under which, after any reply to Top on a request of one attempt, each
place of Fetch on the low part stands alone in its bundle. -/
def Lone : Prop := (∀ x, G.packs .short x → Packable Γ .short x) ∧ ∃ (a : Fin G.most) (L : G.Lay),
  ∀ (ρ : Rule) t₀ (m : G.Mem ρ) r l g e ch y (x : Seat Γ.σ) h, r.attempts.length = 1 → l.attempts = [L] → x.1 = .low →
    ∃ n, (afterTop t₀ m r l g e ch y).bundle t₀ .short n = {(a, .fetch x h)}
theorem lone (slow : Γ.fast = false) (most : 0 < G.most) (all : ∀ L, G.admits L) (p : ∀ x, G.packs .short x ↔ Packable Γ .short x)
    (po : ∀ D h, ∀ y ∈ D, (G.pos .short D h y).2 < G.width .short ∧
      ∀ y' ∈ D, h y = h y' → G.pos .short D h y = G.pos .short D h y' → y = y') : Lone G := by
  let b := G.base
  refine ⟨fun x => (p x).1, ⟨0, most⟩, ⟨⟨fun _ _ => b, fun _ _ => b, fun _ _ => b, fun _ _ => b, fun _ _ => b, fun _ => b, fun _ => b,
    fun _ => b⟩, all _⟩, fun ρ t₀ m r l g e ch y x h one lay low => ⟨_, bundle_alone po (s := b) ?_
      (mem_filter.2 ⟨mem_univ _, afterTop_holds t₀ m r l g e ch y slow (Nat.one_pos.trans_eq one.symm) low h, (p _).2 trivial⟩)⟩⟩
  rintro ⟨⟨a, ha⟩, x | x⟩ hy
  · obtain rfl : a = 0 := by have : a < r.attempts.length := (mem_filter.1 hy).2.1.1.1; omega
    change (l.attempts.getD 0 _).1.short _ _ = b
    rw [lay]; rfl
  · exact ((p _).1 (mem_filter.1 hy).2.2).elim
variable (G) in
/-- Two disjoint sets of honest parties each complete a bundle of Fetch, after any two replies to Top on one request of one attempt with
the online set `O`. The attempt has one label and one name on both views, and the challenges of the two replies. -/
def Split (C O : Finset G.H) : Prop := ∃ (P P' : Finset G.H) (a : Fin G.most) (L : G.Lay), Disjoint P P' ∧ P ⊆ O \ C ∧ P' ⊆ O \ C ∧
  ∀ (ρ : Rule) t₀ (m : G.Mem ρ) r l g e ch y e' ch' y' (j : Fin (Γ.σ.count .low)) (h : Fin 24),
    r.O = O → r.attempts.length = 1 → l.attempts = [L] →
    let u := afterTop t₀ m r l g e ch y
    let u' := afterTop t₀ m r l g e' ch' y'
    (∃ n n', Half t₀ u n C P a ⟨.low, j⟩ h ∧ Half t₀ u' n' C P' a ⟨.low, j⟩ h) ∧ (u.seen a).tag = (u'.seen a).tag ∧
      (u.seen a).name = (u'.seen a).name ∧ (u.seen a).c = (ch a).2 ∧ (u'.seen a).c = (ch' a).2
theorem split {C O : Finset G.H} (lone : Lone G) (k : G.kappa = Γ.f + 2) (o : #O = 3 * Γ.f + 2) (hC : C ⊆ O) (c : #C = Γ.f) :
    Split G C O := by
  obtain ⟨-, a, L, lone⟩ := lone
  obtain ⟨P, P', dis, hP, hP', room, many, many'⟩ := halves_exist k o hC c
  refine ⟨P, P', a, L, dis, hP, hP', fun ρ t₀ m r l g e ch y e' ch' y' j h o one lay => ?_⟩
  subst o
  obtain ⟨n, b⟩ := lone ρ t₀ m r l g e ch y ⟨.low, j⟩ h one lay rfl
  obtain ⟨n', b'⟩ := lone ρ t₀ m r l g e' ch' y' ⟨.low, j⟩ h one lay rfl
  have s := afterTop_seen t₀ m r l g e ch y a
  have s' := afterTop_seen t₀ m r l g e' ch' y' a
  exact ⟨⟨n, n', ⟨b, union_subset hC (hP.trans sdiff_subset), room, many⟩, ⟨b', union_subset hC (hP'.trans sdiff_subset), room, many'⟩⟩,
    s.1.trans s'.1.symm, s.2.1.trans s'.2.1.symm, s.2.2, s'.2.2⟩

/-- The engine with Fetch packed, no other place packed, and the family `F` of keys for covers. -/
def repack (G : Engine Γ) (F : Finset (Finset G.H)) : Engine Γ := { G with packs := fun c x => c = .short ∧ Packable Γ c x, family := F }
/-- It meets all rules if it meets those for packed places. So the controls below drop one of these rules only. -/
theorem repack_valid (V : G.Valid) (none : ∀ k, ¬ G.packs .long (.low k)) (F) (sp : (repack G F).Spare) : (repack G F).Valid where
  bits := V.bits
  nodes := V.nodes
  cut := V.cut
  weights short k c := by cases c <;> exact V.weights short k _
  joined := V.joined
  folds := V.folds
  tops := V.tops
  lows O k h := ⟨(V.lows O k h).1, fun late S hS e => (V.lows O k h).2 late S hS (by
    rw [if_neg (none k)]; exact (if_neg fun z => nomatch z.1).subst (motive := id) e)⟩
  bands := V.bands
  releases := V.releases
  packs _ _ h := ⟨sp, h.2⟩
  coords := V.coords
  pos c := by cases c <;> exact V.pos _
theorem repack_lone (V : G.Valid) (slow : Γ.fast = false) (most : 0 < G.most) (all : ∀ L, G.admits L) (F) : Lone (repack G F) :=
  lone slow most all (fun _ => and_iff_right rfl) (V.pos .short)
/-- Keys for all sets of `κ + 1` holders meet the rules on keys. -/
theorem keyed_all (h : G.kappa + Γ.f ≤ Γ.M) (e : G.family = powersetCard (G.kappa + 1) univ) : Keyed G := by
  refine ⟨fun B hB => (mem_powersetCard.1 (e ▸ hB)).2, fun A hA => ?_⟩
  obtain ⟨O, a, b⟩ := exists_subset_card_eq (s := A) (n := G.kappa) (by omega)
  exact ⟨O, a, b, fun j hj => e ▸ mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem hj, b]⟩⟩
end ExactSeeds.SlotRuns.Witness
