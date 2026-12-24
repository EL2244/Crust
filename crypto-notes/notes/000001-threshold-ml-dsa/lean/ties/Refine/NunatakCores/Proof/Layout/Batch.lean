import Refine.NunatakCores.Proof.Layout.Upper
import Refine.NunatakCores.Proof.Layout.Fresh
/-! # Algorithm 3 returns, and the layout names the parts of its plan -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable (W : Words64) {p : Profile} {r : Roles} {c : circuit.Builder} {o : items.Order} {terms : seed_engine.keys.Terms} {preparers : U32}

/-- Lays, with its rounds as numbers, up to the terms and the end of the caller's wires. -/
structure Laid (P : Plan) (p : Profile) (o : items.Order) (r : Roles) (L : Layout) (opened last : ℕ) : Prop where
  roles : L.roles = r
  «from» : lists L.from.val = origins o
  rounds : openedAt P L = opened
  slots : L.slots.val.length = p.slots.val ∧ ∀ s (h : s < L.slots.val.length), Lower P p o r s L.slots.val[s] ∧
    Upper P p o (max opened (if p.form = .Exact then sumRound p else opened + 1)) last s L.slots.val[s]
  early : max opened (if p.form = .Exact then sumRound p else opened + 1) < last
  difference : Placed P L.difference.1 (if p.form = .Exact then .Sum else .Cut (cutOf p)) .Residue (attempts o * 1536) r.signers.val
      (if p.form = .Exact then sumRound p else opened + 1) ∧
    Replies P L.difference.2 .Residue (attempts o * 1536) L.difference.1.val ∧ (step P L.difference.1.val).public = some L.difference.2
  voids : (L.voids.isSome ↔ p.form = .Coarse) ∧ (step P L.difference.1.val).voids = L.voids ∧
    ∀ u ∈ L.voids, Replies P u .Bit (attempts o * T p) L.difference.1.val
  tags : L.tags.val.length = T p ∧ ∀ v (h : v < L.tags.val.length),
    Loose P L.tags.val[v].residues .F (attempts o) (signer r v) (tagPanel p r v) last ∧
    Loose P L.tags.val[v].bits .K (attempts o) (signer r v) (tagPanel p r v) last

theorem replies_le {P : Plan} {u ring k x} (h : Replies P u ring k x) : (shown P u.val).ready.val ≤ latest P := by
  rw [h.2.2.2]; exact Batch.Build.le_most (List.mem_map.2 ⟨_, by simp [step, h.2.2.1], rfl⟩)
theorem Grows.laid {P P' : Plan} (g : Grows P P') {L a b} (h : Laid P p o r L a b) : Laid P' p o r L a b := by
  have x := g.step_eq h.difference.1.1
  refine ⟨h.roles, h.from, ?_, ⟨h.slots.1, fun s hs => ⟨g.lower (h.slots.2 s hs).1, g.upper (h.slots.2 s hs).2⟩⟩, h.early,
    ⟨g.placed h.difference.1, g.replies h.difference.2.1, x.2 ▸ h.difference.2.2⟩, ⟨h.voids.1, x.2 ▸ h.voids.2.1, fun u hu => g.replies (h.voids.2.2 u hu)⟩,
    h.tags.1, fun v hv => ⟨g.loose (h.tags.2 v hv).1, g.loose (h.tags.2 v hv).2⟩⟩
  rw [← h.rounds, openedAt, openedAt]
  congr 1
  refine List.map_congr_left fun u hu => ?_
  simp only [List.mem_flatMap, Option.mem_toList] at hu
  obtain ⟨l, hl, z, hz, hu⟩ := hu
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hl
  rw [(g.shown _ (((h.slots.2 s hs).1.nonces.2 z hz).g.2 u hu).choose_spec.1.1.1).2]
theorem setOf'_lt {s : Finset ℕ} (h : ∀ j ∈ s, j < 32) : setOf' s < 2 ^ 32 :=
  (Finset.sum_le_sum_of_subset fun j hj => Finset.mem_range.2 (h j hj)).trans_lt (by decide +kernel : ∑ j ∈ Finset.range 32, 2 ^ j < 2 ^ 32)
theorem tagPanel_lt (p : Profile) (r : Roles) (v : ℕ) : tagPanel p r v < 2 ^ 32 := setOf'_lt fun j hj => by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
  generalize (if k < _ then k else _) = i
  rw [List.getElem!_eq_getElem?_getD]
  cases e : (order r.signers.val r.preparers.val)[i]? with
  | none => simp
  | some x =>
    rcases List.mem_append.1 (List.mem_of_getElem? e) with h | h
    exacts [listed_small (List.mem_of_mem_filter h), listed_small h]
theorem ite_spec' {C α β γ : Type} {q : Prop} [Decidable q] {x : Script C α} {y : Script C γ} {g : γ → Script C α} {f : α → Script C β} {c : C}
    {P : α → C → Prop} {Q : β × C → Prop} (hx : q → x c ⦃ a d => P a d ⦄) (hy : ¬ q → (y >>= g) c ⦃ a d => P a d ⦄)
    (k : ∀ a d, P a d → f a d ⦃ r => Q r ⦄) : (if q then x >>= f else y >>= fun a => g a >>= f) c ⦃ r => Q r ⦄ := by
  rw [← bind_assoc]; exact ite_spec hx hy k

theorem list_okJ {α β : Type} {M n : ℕ} (l : List α) (K : ℕ) (f : α → Build β) (R : α → β → circuit.Builder → Prop) (J : β → ℕ → Prop)
    (h : St M c n) (hn : n + l.length * K < 2 ^ 31) (lasts : ∀ a b c c' J', ExtJ J' c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ d m J', ExtJ J' c d → St M d m → m + K < 2 ^ 31 → f a d ⦃ b c' => St M c' (m + K) ∧ ExtJ (J b) d c' ∧ R a b c' ⦄) :
    l.mapM f c ⦃ out c' => St M c' (n + l.length * K) ∧ ExtJ (fun u => ∃ b ∈ out, J b u) c c' ∧ out.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < out.length), R l[i] out[i] c' ⦄ := by
  refine spec_mono (mapM_spec l f (fun pre out d => St M d (n + pre.length * K) ∧ ExtJ (fun u => ∃ b ∈ out, J b u) c d ∧
    List.Forall₂ (R · · d) pre out) c ⟨by simpa using h, (Ext.refl c).any, .nil⟩ ?_) ?_
  · rintro pre a post out d e ⟨h1, h2, h3⟩
    have : (pre.length + 1) * K ≤ l.length * K := Nat.mul_le_mul_right _ (by simp [e])
    refine spec_mono (hs a (by simp [e]) d _ _ h2 h1 (by rw [Nat.add_mul] at this; omega)) ?_
    rintro ⟨b, c'⟩ ⟨u, v, w⟩
    exact ⟨by simpa [Nat.add_mul, Nat.add_assoc] using u, (h2.weaken fun _ ⟨x, y, z⟩ => ⟨x, by simp [y], z⟩).trans
      (v.weaken fun _ z => ⟨b, by simp, z⟩), List.rel_append (h3.imp fun _ _ => lasts _ _ _ _ _ v) (.cons w .nil)⟩
  · rintro ⟨out, c'⟩ ⟨a, b, d⟩
    obtain ⟨e, g⟩ := List.forall₂_iff_get.1 d
    exact ⟨a, b, e.symm, fun i hi hi' => by simpa using g i hi hi'⟩
theorem foldr_max (l : List ℕ) (a : ℕ) : l.foldr max a = max (Batch.Build.most l) a := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.foldr_cons, ih, Batch.Build.most_cons, max_assoc]

include W
theorem made_ok {side n : ℕ} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (hside : side = 0 ∨ side = 1)
    (ht : c.P.terms = terms) (h : St (room p) c n) (hn : n + p.slots.val * (7001 * room p) < 2 ^ 31) :
    ((List.range p.slots.val).mapM fun s => (if 0 < tally o side false then do turn s; some <$> fresh p r (tally o side false) side s
      else pure none : Build (Option Fresh))) c
      ⦃ out c' => St (room p) c' (n + p.slots.val * (7001 * room p)) ∧ Ext c c' ∧ out.length = p.slots.val ∧ ∀ s (h : s < out.length),
        (out[s].isSome ↔ 0 < tally o side false) ∧ ∀ z ∈ out[s], Makes c'.P p r side s (tally o side false) z ∧ ∀ w ∈ z.kept.val, Live c' w ⦄ := by
  have hp := ha.1
  refine range_ok _ _ _ (fun s (x : Option Fresh) c => (x.isSome ↔ 0 < tally o side false) ∧ ∀ z ∈ x, Makes c.P p r side s (tally o side false) z ∧
    ∀ w ∈ z.kept.val, Live c w) h hn (fun _ _ _ _ e a => ⟨a.1, fun z hz => ⟨e.grows.makes (a.2 z hz).1, fun w hw => e.live ((a.2 z hz).2 w hw)⟩⟩)
    fun s hs d m e a b => ?_
  obtain ⟨hM, -, m0, m1⟩ := hp.room hs
  obtain ⟨t0, t1⟩ := tally_most ha false
  have st := hp.block_eq
  have k : tally o side false ≤ 384 ∧ tally o side false * placesIn p side s ≤ room p := by
    rcases hside with rfl | rfl
    · exact ⟨by omega, le_trans (by gcongr; omega) m0⟩
    · exact ⟨by nlinarith, le_trans (by gcongr; exact t1.trans (by gcongr)) m1⟩
  split
  · refine then_spec (turn_ok W a (by omega) (by rw [e.grows.terms, ht, ha.2.1.2.2]; exact hs)) fun _ d1 ⟨a1, e1⟩ => ?_
    exact map_spec (fresh_ok W hp hr hside hs (by rw [(e.trans e1).grows.terms, ht, ha.2.1.1]) ⟨‹_›, k.1⟩ hM k.2
      (le_trans (Nat.mul_le_mul_left _ (hp.groups_le side hs).2) k.2) a1 (by omega)) fun z d2 u =>
        ⟨u.1.mono (by omega), e1.trans u.2.1, by simpa, by rintro _ ⟨⟩; exact u.2.2⟩
  · exact .ret ⟨a.mono (by omega), .refl _, by simp; omega, by simp⟩

theorem batch_ok (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (ht : c.P.terms = terms) (h : St (room p) c 1) :
    batch p o r c ⦃ L c' => ExtJ (fun u => ∃ l ∈ L.slots.val, u ∈ nats l.j.val) c c' ∧ (∃ n, Whole c'.program n) ∧
      (∀ l ∈ L.slots.val, ∀ w ∈ l.w.val ++ (l.nonces.toList ++ l.blocks.toList).flatMap (·.kept.val), Live c' w) ∧ ∃ a b, Laid c'.P p o r L a b ⦄ := by
  have hp := ha.1
  have sl := hp.slots_le
  have fl := hp.f_le
  obtain ⟨hM, hS, -⟩ := hp.room (s := 0) (by omega)
  have hR : room p ≤ 112128 := Nat.div_le_self ..
  have hT := hp.T_le
  have sr : sumRound p ≤ 2 := by unfold sumRound; split <;> omega
  have mul : ∀ k, p.slots.val * (k * room p) = k * (p.slots.val * room p) := fun k => by ring
  have turn' : ∀ {J d m s}, ExtJ J c d → St (room p) d m → m + 1 < 2 ^ 31 → s < p.slots.val → turn s d ⦃ _a c' => St (room p) c' (m + 1) ∧ Ext d c' ⦄ :=
    fun e a b hs => turn_ok W a b (by rw [e.grows.terms, ht, ha.2.1.2.2]; exact hs)
  unfold batch
  dsimp only
  refine then_spec (made_ok W ha ho hr (.inl rfl) ht h (by rw [mul]; omega)) fun nonces c1 ⟨h1, e1, l1, r1⟩ => ?_
  refine then_spec (made_ok W ha ho hr (.inr rfl) (e1.grows.terms.trans ht) h1 (by rw [mul]; omega)) fun blocks c2 ⟨h2, e2, l2, r2⟩ => ?_
  refine then_spec (range_ok _ (581 * room p) _ (fun s (x : Slot × List ℕ) c => Lower c.P p o r s x.1 ∧ Alive c x.1 ∧
      x.2 = (x.1.nonces.toList.flatMap (·.g.val)).map fun u => (shown c.P u.val).ready.val) h2 (by simp only [mul]; omega)
    (fun _ _ _ _ e a => ⟨e.grows.lower a.1, e.alive a.2.1, a.2.2.trans (List.map_congr_left fun u hu => ?_)⟩) fun s hs d m e a b => ?_)
    fun low c3 ⟨h3, e3, l3, r3⟩ => ?_
  · simp only [List.mem_flatMap, Option.mem_toList] at hu
    obtain ⟨z, hz, hu⟩ := hu
    rw [(e.grows.shown _ ((a.1.nonces.2 z hz).g.2 u hu).choose_spec.1.1.1).2]
  · refine then_spec (turn' (e1.trans (e2.trans e)) a (by omega) hs) fun _ d1 ⟨a1, f1⟩ => ?_
    have x := r1 s (by omega)
    have y := r2 s (by omega)
    have g1 := e2.trans (e.trans f1)
    have g2 := e.trans f1
    refine then_spec (lower_ok W ha ho hr hs a1 (by omega) (x := nonces[s]!) (y := blocks[s]!)
      (by rw [getElem!_pos nonces s (by omega)]; exact ⟨x.1, fun z hz => ⟨g1.grows.makes (x.2 z hz).1, fun w hw => g1.live ((x.2 z hz).2 w hw)⟩⟩)
      (by rw [getElem!_pos blocks s (by omega)]; exact ⟨y.1, fun z hz => ⟨g2.grows.makes (y.2 z hz).1, fun w hw => g2.live ((y.2 z hz).2 w hw)⟩⟩))
      fun l d2 ⟨a2, f2, lo, al⟩ => ?_
    have same : l.nonces.elim [] (·.g.val) = l.nonces.toList.flatMap (·.g.val) := by cases l.nonces <;> simp
    rw [same]
    refine then_spec (mapM_spec _ _ (fun pre out e => e = d2 ∧ out = pre.map fun u : Public => (shown d2.P u.val).ready.val) d2 ⟨rfl, rfl⟩ ?_)
      fun out _ ⟨u, v⟩ => .ret ⟨u ▸ a2.mono (by omega), u ▸ f1.trans f2, u ▸ lo, u ▸ al, u ▸ v⟩
    rintro pre u post out _ e ⟨rfl, rfl⟩
    have hu : u ∈ l.nonces.toList.flatMap (·.g.val) := by simp [e]
    simp only [List.mem_flatMap, Option.mem_toList] at hu
    obtain ⟨z, hz, hu⟩ := hu
    exact spec_mono (ready_public_ok W a2 ((lo.nonces.2 z hz).g.2 u hu).choose_spec.1.1.1) fun ⟨_, _⟩ x => ⟨x.2, by simp [x.1]⟩
  generalize eo : (low.flatMap (·.2)).foldr max 0 = opened
  have ol : opened ≤ latest c3.P := eo ▸ Batch.Build.most_le fun x hx => by
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
    rw [(r3 s hs).2.2] at hx
    simp only [List.mem_map, List.mem_flatMap, Option.mem_toList] at hx
    obtain ⟨u, ⟨z, hz, hu⟩, rfl⟩ := hx
    exact replies_le (((r3 s hs).1.nonces.2 z hz).g.2 u hu).choose_spec.1
  simp only [mul] at h3
  have ob := ol.trans (h3.latest_le hM (by omega))
  refine ite_spec' (P := fun (x : (Place × Public) × Option Public) d => St (room p) d (14583 * (p.slots.val * room p) + 2 ^ 23) ∧ Ext c3 d ∧
      (Placed d.P x.1.1 (if p.form = .Exact then .Sum else .Cut (cutOf p)) .Residue (attempts o * 1536) r.signers.val
        (if p.form = .Exact then sumRound p else opened + 1) ∧ Replies d.P x.1.2 .Residue (attempts o * 1536) x.1.1.val ∧
        (step d.P x.1.1.val).public = some x.1.2) ∧ (x.2.isSome ↔ p.form = .Coarse) ∧ (step d.P x.1.1.val).voids = x.2 ∧
      ∀ u ∈ x.2, Replies d.P u .Bit (attempts o * T p) x.1.1.val) (fun ex => ?_) (fun ex => ?_) fun ⟨df, voids⟩ c4 ⟨h4, e4, d1, d2⟩ => ?_
  · exact map_spec (sum_ok W h3 (by omega) (by omega)) fun x d u =>
      ⟨u.1.mono (by omega), u.2.1, by simpa [ex] using ⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1⟩, by simp [ex], u.2.2.2.2.2, by simp⟩
  · have co : p.form = .Coarse := by cases h : p.form <;> simp_all
    refine then_spec (P := fun a d => a = opened + 1 ∧ d = c3) (by unfold after; rw [if_pos (by omega)]; exact .ret ⟨rfl, rfl⟩) fun _ _ ⟨u, v⟩ => ?_
    subst u v
    refine map_spec (cut_ok W h3 (by omega) (by omega)) fun x d u =>
      ⟨u.1.mono (by omega), u.2.1, by simpa [ex] using ⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1⟩, by simp [co], u.2.2.2.2.2.1, ?_⟩
    rintro _ ⟨⟩
    have := u.2.2.2.2.2.2
    rwa [show max (cutOf p).group.val 1 = 1536 from rfl, Nat.mul_div_cancel _ (by norm_num), hr.1.1] at this
  refine then_spec (ready_public_ok W h4 d1.2.1.1.1) fun _ _ ⟨u, v⟩ => ?_
  rw [u, v]
  have kr : (shown c4.P df.2.val).ready.val = if p.form = .Exact then sumRound p else opened + 1 := by rw [d1.2.1.2.2.2]; exact d1.1.2.2.2.2.2
  have kl : max opened (shown c4.P df.2.val).ready.val ≤ latest c4.P := max_le (ol.trans e4.grows.latest) (replies_le d1.2.1)
  dsimp only
  rw [kr] at kl ⊢
  generalize ek : max opened (if p.form = .Exact then sumRound p else opened + 1) = known at kl ⊢
  have e04 := e1.trans (e2.trans (e3.trans e4))
  have kb := kl.trans (h4.latest_le hM (by omega))
  refine then_spec (P := fun a d => a = known + 1 ∧ d = c4) (by unfold after; rw [if_pos (by omega)]; exact .ret ⟨rfl, rfl⟩) fun _ _ ⟨u, v⟩ => ?_
  rw [u, v]
  refine then_spec (list_okJ low.zipIdx (751 * room p) _ (fun x (y : Slot × ℕ) c => Lower c.P p o r x.2 y.1 ∧
      (y.1.nonces = x.1.1.nonces ∧ Alive c y.1 ∧ ∀ w ∈ y.1.w.val, Live c w) ∧
      y.2 ≤ latest c.P + 1 ∧ ∀ last, y.2 ≤ last → Upper c.P p o known last x.2 y.1) (fun y u => u ∈ nats y.1.j.val) h4
    (by simp only [List.length_zipIdx, l3, mul]; omega) (fun _ _ _ _ _ e a => ⟨e.grows.lower a.1, ⟨a.2.1.1, e.alive a.2.1.2.1,
      fun w hw => e.live (a.2.1.2.2 w hw)⟩, a.2.2.1.trans (by have := e.grows.latest; omega), fun t ht => e.grows.upper (a.2.2.2 t ht)⟩)
    fun x hx d m J e a b => ?_) fun high c5 ⟨h5, e5, l5, r5⟩ => ?_
  · obtain ⟨hs, ex⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
    refine then_spec (turn' (e04.any.trans e) a (by omega) (by omega)) fun _ d1 ⟨a1, f1⟩ => ?_
    have g := e4.any.trans (e.trans f1.any)
    have y := r3 _ hs
    rw [ex] at y
    exact spec_mono (upper_ok W ha ho hr (by omega) (g.grows.lower y.1) (g.alive y.2.1) (kl.trans (e.trans f1.any).grows.latest) a1 (by omega))
      fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), f1.any.trans u.2.1, u.2.2⟩
  simp only [List.length_zipIdx, l3, mul] at h5 l5
  rw [foldr_max]
  generalize el : max (Batch.Build.most (high.map (·.2))) (known + 1) = last
  have ll : last ≤ latest c5.P + 1 := el ▸ max_le (Batch.Build.most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
    exact (r5 s (by simp; omega) hs).2.2.1) (by have := e5.grows.latest; omega)
  have lb := h5.latest_le hM (by omega)
  refine then_spec (turn' (e04.any.trans e5) h5 (by omega) (by omega)) fun _ c6 ⟨h6, e6⟩ => ?_
  have len := hr.signers
  have z : (listed r.signers.val).zipIdx.length * (48 * room p) ≤ 9 * (48 * room p) := Nat.mul_le_mul_right _ (by simp; omega)
  refine then_spec (list_ok _ (48 * room p) _ (fun (v : ℕ × ℕ) (t : layout.Tags) c => Loose c.P t.residues .F (attempts o) v.1 (tagPanel p r v.2) last ∧
      Loose c.P t.bits .K (attempts o) v.1 (tagPanel p r v.2) last) h6 (by omega) (fun _ _ _ _ e a => ⟨e.grows.loose a.1, e.grows.loose a.2⟩)
    fun v hv d m e a b => ?_) fun tags c7 ⟨h7, e7, l7, r7⟩ => ?_
  · have := (e6.trans e).grows.latest
    refine then_spec (loose_ok W a (by omega) (by omega) (.inr rfl) (tagPanel_lt ..)) fun x d1 ⟨a1, f1, g1⟩ => ?_
    have := f1.grows.latest
    exact then_spec (loose_ok W a1 (by omega) (by omega) (.inl rfl) (tagPanel_lt ..)) fun y d2 ⟨a2, f2, g2⟩ =>
      .ret ⟨a2.mono (by omega), f1.trans f2, f2.grows.loose g1, g2⟩
  have v1 := vec_val (l := high.map (·.1)) (by simp; omega)
  have v2 := vec_val (l := tags) (by simp at l7; omega)
  have g5 := (e6.trans e7).grows
  have g4 := (e5.trans (e6.trans e7).any).grows
  have st := g4.step_eq d1.1.1
  refine .ret ⟨(e04.any.trans (e5.trans (e6.trans e7).any)).weaken fun u ⟨y, hy, hu⟩ => ⟨y.1, by rw [v1]; exact List.mem_map_of_mem hy, hu⟩,
    ⟨_, h7.1⟩, fun x hx w hw => ?_, opened, last, rfl, ?_, ?_, ⟨by simp [v1, l5], fun s hs => ?_⟩, by rw [ek, ← el]; omega,
    ⟨g4.placed d1.1, g4.replies d1.2.1, st.2 ▸ d1.2.2⟩, ⟨d2.1, st.2 ▸ d2.2.1, fun u hu => g4.replies (d2.2.2 u hu)⟩, by simp [v2, l7, len], fun v hv => ?_⟩
  · rw [v1] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨-, ⟨-, a, b⟩, -⟩ := r5 s (by simp; omega) hs
    rcases List.mem_append.1 hw with hw | hw
    · exact (e6.trans e7).live (b w hw)
    · obtain ⟨z, hz, hw⟩ := List.mem_flatMap.1 hw
      exact (e6.trans e7).live (a.kept z hz w hw)
  · have lo : (origins o).length ≤ 64 := by simpa [origins, carries, attempts] using ho
    show lists (Batch.Build.vec _).val = _
    rw [vec_val (by simp; omega), lists, List.map_map]
    refine (List.map_congr_left fun a h => vec_val ?_).trans (List.map_id _)
    simp only [origins, List.mem_mapIdx] at h
    obtain ⟨k, hk, rfl⟩ := h
    have : (carries o)[k].length = 1 + p.stages.val := by simpa [carries] using ha.2.2.2.2 _ (List.getElem_mem (by simpa [carries] using hk))
    have := hp.block_eq
    simp; omega
  · rw [← eo, openedAt, v1, List.map_flatMap, List.flatMap_map, List.flatMap_def, List.flatMap_def]
    congr 2
    refine List.ext_getElem (by simp; omega) fun s h1 h2 => ?_
    have hs : s < low.length := by simpa using h2
    have y := r3 s hs
    simp only [List.getElem_map, (r5 s (by simpa) (by simpa using h1)).2.1.1, List.getElem_zipIdx, y.2.2]
    refine List.map_congr_left fun u hu => ?_
    simp only [List.mem_flatMap, Option.mem_toList] at hu
    obtain ⟨z, hz, hu⟩ := hu
    rw [((e4.any.trans (e5.trans (e6.trans e7).any)).grows.shown _ ((y.1.nonces.2 z hz).g.2 u hu).choose_spec.1.1.1).2]
  · have hs' : s < high.length := by simpa [v1] using hs
    have y := r5 s (by simp; omega) hs'
    simp only [List.getElem_zipIdx, Nat.zero_add] at y
    simp only [v1, List.getElem_map, ek]
    exact ⟨g5.lower y.1, g5.upper (y.2.2.2 _ (el ▸ (Batch.Build.le_most (List.mem_map_of_mem (List.getElem_mem _))).trans (le_max_left ..)))⟩
  · have hv' : v < tags.length := by simpa [v2] using hv
    have y := r7 v (l7 ▸ hv') hv'
    simp only [List.getElem_zipIdx, Nat.zero_add, signer_eq] at y
    simpa only [v2] using y

end Refine.NunatakCores.Proof
