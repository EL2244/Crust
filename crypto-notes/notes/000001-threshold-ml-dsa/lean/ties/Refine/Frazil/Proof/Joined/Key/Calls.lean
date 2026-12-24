import Refine.Frazil.Proof.Joined.Key.Lays
import Refine.Frazil.Proof.Joined.Plan.Places
/-! # The calls of the script of key generation -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.SeedEngine.Batch.Build (Has readyOf)
open Script (Calls)
open seed_engine.program (Form)
variable {c c' : Program} {i : ℕ} {α β : Type}

/-- The program after i calls, each at a cost of 40,000 at most. -/
def At (c : Program) (i : ℕ) : Prop := St c (10000 + 40000 * i)
theorem At.mono (h : At c i) {j} (e : i ≤ j) : At c j := St.mono h (by omega)
theorem At.next (h : St c (10000 + 40000 * i + 40000)) : At c (i + 1) := St.mono h (by omega)
theorem then_ok {x : Calls α} {f : α → Calls β} {P : α → Program → Prop} {Q : β × Program → Prop}
    (h : x c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → f a d ⦃ r => Q r ⦄) : (x >>= f) c ⦃ r => Q r ⦄ :=
  spec_bind h fun ⟨a, d⟩ p => k a d p
theorem mapM_ok (φ : β → List ℕ) (j : ℕ) (f : α → Calls β) (R : α → β → Program → Prop) (lasts : ∀ {a b c c'}, Goes c c' → R a b c → R a b c') :
    ∀ (l : List α) {c i}, (∀ a ∈ l, ∀ d m, At d m → m + j ≤ 1000 → f a d ⦃ b d' => At d' (m + j) ∧ Go (φ b) d d' ∧ R a b d' ⦄) →
      At c i → i + l.length * j ≤ 1000 →
      l.mapM f c ⦃ out c' => At c' (i + l.length * j) ∧ Go (out.flatMap φ) c c' ∧ List.Forall₂ (fun a b => R a b c') l out ⦄
  | [], c, i, _, h, _ => .ret ⟨by simpa using h, .refl c, .nil⟩
  | a :: l, c, i, hs, h, hn => by
    rw [List.mapM_cons]
    simp only [List.length_cons, Nat.add_mul, one_mul] at hn ⊢
    refine then_ok (hs a (by simp) c i h (by omega)) fun b d ⟨h1, g1, r1⟩ => ?_
    refine then_ok (mapM_ok φ j f R lasts l (fun x hx => hs x (by simp [hx])) h1 (by omega)) fun out d' ⟨h2, g2, r2⟩ => ?_
    exact .ret ⟨h2.mono (by omega), List.flatMap_cons ▸ g1.trans g2, .cons (lasts g2.goes r1) r2⟩

/-- A source, a kept wire of round d at most, and a given wire. -/
def Src (c : Program) (w : Wire) (k : ℕ) : Prop := Live c w .Large k 0 ∧ Sourced c.plan w
def Kpt (c : Program) (w : Wire) (k d : ℕ) : Prop := ∃ r ≤ d, Live c w .Large k r ∧ IsOp c.plan w .Shown
def Giv (c : Program) (ring : Ring) (w : Wire) (k r : ℕ) : Prop := Live c w ring k r ∧ IsOp c.plan w .Given
theorem grows_opened {P P' : Plan} (g : Grows P P') {u r k t} (h : Opened P u r k t) : Opened P' u r k t := by
  obtain ⟨⟨a, b, d⟩, p, hp, e⟩ := h
  obtain ⟨x, y⟩ := prefix_get g.publics a
  obtain ⟨z, v⟩ := prefix_get g.steps hp
  exact ⟨⟨x, by simp only [shown, y]; exact b, by simp only [shown, y]; exact d⟩, p, z, by simp only [step, v]; exact e⟩
theorem Opened.mono {P : Plan} {u r k t t'} (h : Opened P u r k t) (e : t ≤ t') : Opened P u r k t' :=
  let ⟨a, p, b, d, f, g⟩ := h; ⟨a, p, b, d, f.trans e, g⟩
section
variable (g : Goes c c')
include g
theorem Src.later {w k} (h : Src c w k) : Src c' w k := ⟨g.live h.1, g.grows.sourced h.2⟩
theorem Kpt.later {w k d} (h : Kpt c w k d) : Kpt c' w k d := let ⟨r, a, b, e⟩ := h; ⟨r, a, g.live b, g.grows.isOp e⟩
theorem Giv.later {ring w k d} (h : Giv c ring w k d) : Giv c' ring w k d := ⟨g.live h.1, g.grows.isOp h.2⟩
theorem Opened.later {u r k t} (h : Opened c.plan u r k t) : Opened c'.plan u r k t := grows_opened g.grows h
end

/-! ## From the program to the plan -/
section
variable {G : Plan} (K : Build.Keeps c G)
include K
theorem unspent {w : ℕ} (h : Has c w) : ∀ s ∈ G.steps.val, s.out.isSome → s.mask.map (·.val) ≠ some w := by
  intro s hs ho
  obtain ⟨t, ht⟩ := K.lists.2.1
  rcases List.mem_append.1 (ht ▸ hs) with hs | hs
  · exact h.2 s hs ho
  · intro m
    obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 m
    have := (K.later s (by rw [← ht]; simpa using hs)).1 y (by simp [hy])
    have := h.1
    omega
theorem Src.readable {w k} (F : FlowOk G) (h : Src c w k) (d : ℕ) : Readable G w k d := by
  have g := grows_of_keeps K
  obtain ⟨a, r, i, e, -, s⟩ := g.sourced h.2
  exact ⟨g.isWire h.1.2.1, K.fixed.2.2 ▸ h.1.1.1, ⟨a, by rw [(g.wired h.1.2).2]; omega, fun t m => ⟨unspent K h.1.1 t m, not_also F (.inl ⟨r, i, e, s⟩) t m⟩, fun _ _ _ => .inl ⟨r, i, .inl e, s⟩⟩,
    .inl ⟨r, i, e⟩⟩
theorem Kpt.readable {w k d d'} (F : FlowOk G) (h : Kpt c w k d) (e : d ≤ d') : Readable G w k d' := by
  have g := grows_of_keeps K
  obtain ⟨r, a, b, o⟩ := h
  have o' := (g.isOp o).2
  exact ⟨g.isWire b.2.1, K.fixed.2.2 ▸ b.1.1, ⟨(g.isOp o).1, by rw [(g.wired b.2).2]; omega, fun t m => ⟨unspent K b.1 t m, not_also F (.inr o') t m⟩, fun _ _ x => by simp [o'] at x⟩,
    .inr o'⟩
theorem Giv.givable {ring w k r d} (h : Giv c ring w k r) (e : d ≤ r) : Givable G ring w k d :=
  have g := grows_of_keeps K
  ⟨g.isWire h.1.2.1, (g.isOp h.2).2, by rw [(g.wired h.1.2).2]; exact e⟩
end

/-! ## Forms -/
/-- The form names wires of this ring and count, with one product at most and a short star, and all stand after round t. -/
structure Good (c : Program) (f : Form) (ring : Ring) (k t : ℕ) : Prop where
  names : Names c f ring k
  small : f.products.val.length ≤ 1 ∧ ((starWires f).map fun w => (node c.plan w).count.val).sum ≤ 5632
  ready : readyOf c f ≤ t
theorem one_val (x : α) : (Script.vec [x]).val = [x] := by
  have : 1 ≤ Usize.max := by scalar_tac
  simp [Script.vec, this]
theorem nil_val : (Script.vec ([] : List α)).val = [] := by simp [Script.vec]
theorem good_of {f : Form} {ring k t} (h0 : formWires f ≠ []) (h1 : f.products.val.length ≤ 1)
    (h2 : ((starWires f).map fun w => (node c.plan w).count.val).sum ≤ 5632) (h3 : ∀ w ∈ formWires f, IsWire c.plan w ring k)
    (h4 : ∀ w ∈ reads f, Has c w ∧ (node c.plan w).ready.val ≤ t) : Good c f ring k t :=
  ⟨⟨h0, fun w m => (h4 w m).1, h3⟩, ⟨h1, h2⟩, most_le fun x hx => by obtain ⟨w, m, rfl⟩ := List.mem_map.1 hx; exact (h4 w m).2⟩
theorem good_linear {a ring k r} (h : Live c a ring k r) : Good c (Script.linear a) ring k r :=
  good_of (by simp [formWires, Script.linear]) (by simp [Script.linear, nil_val]) (by simp [starWires, Script.linear])
    (by simpa [formWires, Script.linear, nil_val] using h.2.1) (by simpa [reads, starWires, formWires, Script.linear, nil_val] using ⟨h.1, h.2.2.le⟩)
theorem good_product {a b k r s t} (ha : Live c a .Large k r) (hb : Live c b .Large k s) (hr : r ≤ t) (hs : s ≤ t) :
    Good c (Script.product a b) .Large k t :=
  good_of (by simp [formWires, Script.product, one_val]) (by simp [Script.product, one_val]) (by simp [starWires, Script.product])
    (by simpa [formWires, Script.product, one_val] using ⟨ha.2.1, hb.2.1⟩)
    fun w m => by
      simp [reads, starWires, formWires, Script.product, one_val] at m
      rcases m with rfl | rfl
      exacts [⟨ha.1, ha.2.2.trans_le hr⟩, ⟨hb.1, hb.2.2.trans_le hs⟩]
theorem good_three {a b d k t} (ha : Live c a .Large k t) (hb : Live c b .Large k t) (hd : Live c d .Large k t) :
    Good c (Script.product a b (some d)) .Large k t :=
  good_of (by simp [formWires, Script.product, one_val]) (by simp [Script.product, one_val]) (by simp [starWires, Script.product])
    (by simpa [formWires, Script.product, one_val] using ⟨ha.2.1, hb.2.1, hd.2.1⟩)
    fun w m => by
      simp [reads, starWires, formWires, Script.product, one_val] at m
      rcases m with rfl | rfl | rfl
      exacts [⟨ha.1, ha.2.2.le⟩, ⟨hb.1, hb.2.2.le⟩, ⟨hd.1, hd.2.2.le⟩]
theorem good_star {a b d k m t} (ha : Live c a .Large m t) (hb : Live c b .Large m t) (hd : Live c d .Large k t) (hm : m ≤ 2816) :
    Good c (Script.star a b d) .Large k t :=
  good_of (by simp [formWires, Script.star]) (by simp [Script.star, nil_val])
    (by simp [starWires, Script.star, ha.2.1.2.2, hb.2.1.2.2]; omega) (by simpa [formWires, Script.star, nil_val] using hd.2.1)
    fun w m => by
      simp [reads, starWires, formWires, Script.star, nil_val] at m
      rcases m with rfl | rfl | rfl
      exacts [⟨hd.1, hd.2.2.le⟩, ⟨ha.1, ha.2.2.le⟩, ⟨hb.1, hb.2.2.le⟩]
/-- The rings of key generation. -/
def Ours (ring : Ring) : Prop := ring = .Large ∨ ring = .Bit ∨ ring = .Residue
theorem Ours.room {ring} (h : Ours ring) (k : ℕ) : Build.room ring k ≤ k + 1 := by
  rcases h with rfl | rfl | rfl <;> simp only [Build.room] <;> omega
theorem Ours.ok {ring} (h : Ours ring) (L : Larger) : Build.RingOk ring := by
  rcases h with rfl | rfl | rfl
  exacts [L.ring, .inl (.inl rfl), .inl (.inr (.inl rfl))]
theorem Good.price {f ring k t after} (h : Good c f ring k t) (o : Ours ring) (hk : k ≤ 5632) (ha : after ≤ 13) :
    price c f ring k after ≤ 40000 := by
  have := o.room k
  have := h.small
  have : (f.products.val.length + 2) * (k + 1) ≤ 3 * 5633 := Nat.mul_le_mul (by omega) (by omega)
  unfold Joined.price; omega

variable (E : Engine) (L : Larger) (W : Words64) (h : At c i) (hi : i + 1 ≤ 1000)
include E L W h hi
theorem src {ring k} (o : Ours ring) (hk : k ≤ 5632) :
    Script.source ring k c ⦃ w c' => At c' (i + 1) ∧ Go [] c c' ∧ Live c' w ring k 0 ∧ Sourced c'.plan w ⦄ :=
  spec_mono (source_go E W h (K := 40000) (o.ok L) (by have := o.room k; omega) (by omega)) fun ⟨_, _⟩ ⟨a, b⟩ => ⟨.next a, b⟩
theorem giv {ring k r} (o : Ours ring) (hk : k ≤ 5632) (hr : r ≤ 14) :
    Script.given ring k r c ⦃ w c' => At c' (i + 1) ∧ Go [w.val] c c' ∧ Giv c' ring w k r ⦄ :=
  spec_mono (given_go E W h (K := 40000) (o.ok L) (by omega) (by omega) (by omega)) fun ⟨_, _⟩ ⟨a, b⟩ => ⟨.next a, b⟩
omit L
theorem kp {f k t} (U : ℕ) (g : Good c f .Large k t) (hk : k ≤ 5632) :
    Script.keep f U c ⦃ w c' => At c' (i + 1) ∧ Go [] c c' ∧ Kpt c' w k (t + 1) ∧ ∀ w ∈ reads f, Read c'.plan w ⦄ :=
  spec_mono (keep_go E W h g.names U (K := 40000) (g.price (.inl rfl) hk (by omega)) (by omega)) fun ⟨_, _⟩ ⟨a, b, d, e, f⟩ =>
    ⟨.next a, b, ⟨_, Nat.succ_le_succ g.ready, d, e.1⟩, f⟩
theorem opn {f ring k t} (U after : ℕ) (o : Ours ring) (g : Good c f ring k t) (hk : k ≤ 5632) (ha : after ≤ 13) :
    Script.opens f U after c ⦃ u c' => At c' (i + 1) ∧ Go [] c c' ∧ Opened c'.plan u ring k (max t after + 1) ⦄ :=
  spec_mono (opens_go E W h g.names U after (K := 40000) (g.price o hk ha) (by omega)) fun ⟨_, _⟩ ⟨a, b, d, _, e⟩ =>
    ⟨.next a, b, Opened.mono ⟨d.1, e⟩ (by have := g.ready; omega)⟩
theorem opn_read {f ring k t} (U : ℕ) (o : Ours ring) (g : Good c f ring k t) (hk : k ≤ 5632) :
    Script.opens f U 0 c ⦃ u c' => At c' (i + 1) ∧ Go [] c c' ∧ Opened c'.plan u ring k (t + 1) ∧ ∀ w ∈ reads f, Read c'.plan w ⦄ :=
  spec_mono (opens_go E W h g.names U 0 (K := 40000) (g.price o hk (by omega)) (by omega)) fun ⟨_, _⟩ ⟨a, b, d, r, e⟩ =>
    ⟨.next a, b, Opened.mono ⟨d.1, e⟩ (by have := g.ready; omega), r⟩

end Refine.Frazil.Joined.Key
