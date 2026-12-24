import Refine.NunatakCores.Proof.Layout.Passes.Fresh
import Refine.NunatakCores.Proof.Layout.Passes.Upper
import Refine.NunatakCores.Proof.Layout
import Refine.NunatakCores.Statement.Passes
/-! # The engine takes the program of an admitted order -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Batch.Build (calls_holds closes_holds card)
variable (W : Words64) {p : Profile} {r : Roles} {c : circuit.Builder} {o : items.Order} {terms : seed_engine.keys.Terms} {preparers : U32}

/-- Slot s under a bound on rounds. -/
abbrev at' (k : ℕ) (s : ℕ) : Sl := ⟨s, k + 2, by omega⟩
/-- The state in some slot, where each dealer has b numbers at most. -/
def Any (k : ℕ) (p : Profile) (r : Roles) (b : ℕ) (c : circuit.Builder) (n : ℕ) : Prop := ∃ s, @St (at' k s) ⟨p, r, 0, fun _ => b⟩ (room p) c n
theorem Any.mono {k k' b b' n n'} (h : Any k p r b c n) (ek : k ≤ k') (eb : b ≤ b') (en : n ≤ n') : Any k' p r b' c n' := by
  obtain ⟨s, a, f⟩ := h
  letI := at' k s
  exact ⟨s, a.mono en, @Fine.mk (at' k' s) _ _ f.row f.ok f.terms f.sets f.clear f.ties (fun j => (f.load j).trans eb) f.slot
    (f.deep.mono (by show k + 2 ≤ k' + 2; omega)) f.plain f.packs f.early f.bundled⟩
theorem each_ok {α β : Type} {k b n : ℕ} (J : ℕ → Prop) (l : List α) (K t : ℕ) (f : α → Build β) (R : α → β → circuit.Builder → Prop)
    (h : Any k p r b c n) (hn : n + l.length * K < 2 ^ 31) (lasts : ∀ a b c c', ExtJ J c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ d m b', ExtJ J c d → Any k p r b' d m → m + K < 2 ^ 31 →
      f a d ⦃ x c' => Any k p r (b' + t) c' (m + K) ∧ ExtJ J d c' ∧ R a x c' ⦄) :
    l.mapM f c ⦃ out c' => Any k p r (b + l.length * t) c' (n + l.length * K) ∧ ExtJ J c c' ∧ out.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < out.length), R l[i] out[i] c' ⦄ := by
  refine spec_mono (mapM_spec l f (fun pre out d => Any k p r (b + pre.length * t) d (n + pre.length * K) ∧ ExtJ J c d ∧
    List.Forall₂ (R · · d) pre out) c ⟨by simpa using h, (Ext.refl c).any, .nil⟩ ?_) ?_
  · rintro pre a post out d e ⟨h1, h2, h3⟩
    have : (pre.length + 1) * K ≤ l.length * K := Nat.mul_le_mul_right _ (by simp [e])
    refine spec_mono (hs a (by simp [e]) d _ _ h2 h1 (by rw [Nat.add_mul] at this; omega)) ?_
    rintro ⟨x, c'⟩ ⟨u, v, w⟩
    exact ⟨by simpa [Nat.add_mul, Nat.add_assoc] using u, h2.trans v, List.rel_append (h3.imp fun _ _ => lasts _ _ _ _ v) (.cons w .nil)⟩
  · rintro ⟨out, c'⟩ ⟨a, b, d⟩
    obtain ⟨e, g⟩ := List.forall₂_iff_get.1 d
    exact ⟨a, b, e.symm, fun i hi hi' => by simpa using g i hi hi'⟩
include W
theorem turn_any {k b n s : ℕ} (h : Any k p r b c n) (hn : n + 1 < 2 ^ 31) (hs : s < p.slots.val) :
    turn s c ⦃ _a c' => @St (at' k s) ⟨p, r, 0, fun _ => b⟩ (room p) c' (n + 1) ∧ Ext c c' ⦄ := by
  obtain ⟨s', h⟩ := h
  letI := at' k s'
  letI := dpA
  exact turn_ok W h hn hs
theorem made_ok {side b n : ℕ} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (hside : side = 0 ∨ side = 1)
    (h : Any 218 p r b c n) (hn : n + p.slots.val * (7001 * room p) < 2 ^ 31) :
    ((List.range p.slots.val).mapM fun s => (if 0 < tally o side false then do turn s; some <$> fresh p r (tally o side false) side s
      else pure none : Build (Option Fresh))) c
      ⦃ out c' => Any 218 p r (b + p.slots.val * room p) c' (n + p.slots.val * (7001 * room p)) ∧ Ext c c' ∧ out.length = p.slots.val ∧
        ∀ s (h : s < out.length), (out[s].isSome ↔ 0 < tally o side false) ∧ ∀ z ∈ out[s], Makes c'.P p r side s (tally o side false) z ∧
          ∀ w ∈ z.kept.val, @LiveAt (at' 218 s) 218 c' w ⦄ := by
  have hp := ha.1
  refine weaken (each_ok _ _ (7001 * room p) (room p) _ (fun s (x : Option Fresh) c => (x.isSome ↔ 0 < tally o side false) ∧
    ∀ z ∈ x, Makes c.P p r side s (tally o side false) z ∧ ∀ w ∈ z.kept.val, @LiveAt (at' 218 s) 218 c w) h (by simpa using hn)
    (fun s _ _ _ e a => ⟨a.1, fun z hz => ⟨e.grows.makes (a.2 z hz).1, fun w hw => letI := at' 218 s; e.live ((a.2 z hz).2 w hw)⟩⟩)
    fun s hs d m b' e a hm => ?_) fun out d ⟨u, v, w, x⟩ => ⟨by simpa using u, v, by simpa using w, fun s hs => by
      have := x s (by rw [← w]; exact hs) hs
      rwa [List.getElem_range] at this⟩
  have hs := List.mem_range.1 hs
  obtain ⟨hM, -, m0, m1⟩ := hp.room hs
  obtain ⟨t0, t1⟩ := tally_most ha false
  have st := hp.block_eq
  have k : tally o side false ≤ 384 ∧ tally o side false * placesIn p side s ≤ room p := by
    rcases hside with rfl | rfl
    · exact ⟨by omega, le_trans (by gcongr; omega) m0⟩
    · exact ⟨by nlinarith, le_trans (by gcongr; exact t1.trans (by gcongr)) m1⟩
  have k2 := le_trans (Nat.mul_le_mul_left _ (hp.groups_le side hs).2) k.2
  split
  · refine then_spec (turn_any W a (by omega) hs) fun _ d1 ⟨a1, e1⟩ => ?_
    letI := at' 218 s
    exact map_spec (fresh_ok W hp hr hside hs a1.2.terms.2.1 ⟨‹_›, k.1⟩ hM k.2 k2 a1 (by omega) (by show 218 ≤ 218 + 2; omega)) fun z d2 u =>
      ⟨⟨s, (St.more u.1 le_rfl fun _ => Nat.add_le_add_left k2 _).mono (by omega)⟩, e1.trans u.2.1, by simpa, by rintro _ ⟨⟩; exact u.2.2⟩
  · exact .ret ⟨a.mono le_rfl (by omega) (by omega), (Ext.refl _).any, by simp; omega, by simp⟩

theorem batch_ok (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (h : Any 218 p r 0 c 1) :
    batch p o r c ⦃ _L c' => (∃ n, Any 238 p r (2 ^ 20) c' n) ∧ ExtJ (fun _ => True) c c' ∧ c'.P.lines.val ≠ [] ⦄ := by
  have hp := ha.1
  have sl := hp.slots_le
  obtain ⟨hM, hS, -⟩ := hp.room (s := 0) (by omega)
  have hR : room p ≤ 112128 := Nat.div_le_self ..
  have hT := hp.T_le
  have a0 := ha.2.2.1
  have sr : 0 < sumRound p ∧ sumRound p ≤ 2 := by unfold sumRound; split <;> omega
  have mul : ∀ k, p.slots.val * (k * room p) = k * (p.slots.val * room p) := fun k => by ring
  unfold batch
  dsimp only
  refine then_spec (made_ok W ha ho hr (.inl rfl) h (by rw [mul]; omega)) fun nonces c1 ⟨h1, e1, l1, r1⟩ => ?_
  refine then_spec (made_ok W ha ho hr (.inr rfl) h1 (by rw [mul]; omega)) fun blocks c2 ⟨h2, e2, l2, r2⟩ => ?_
  refine then_spec (each_ok (fun _ => False) _ (581 * room p) 0 _ (fun s (x : Slot × List ℕ) c => Lower c.P p o r s x.1 ∧ @Alive (at' 218 s) dpC c x.1 ∧
      x.2 = (x.1.nonces.toList.flatMap (·.g.val)).map fun u => (shown c.P u.val).ready.val) h2 (by simp only [List.length_range, mul]; omega)
    (fun s _ _ _ e a => ⟨e.grows.lower a.1, (letI := at' 218 s; letI := dpC; e.alive a.2.1), a.2.2.trans (List.map_congr_left fun u hu => ?_)⟩)
    fun s hs d m b' e a b => ?_) fun low c3 ⟨h3, e3, l3, r3⟩ => ?_
  · simp only [List.mem_flatMap, Option.mem_toList] at hu
    obtain ⟨z, hz, hu⟩ := hu
    rw [(e.grows.shown _ ((a.1.nonces.2 z hz).g.2 u hu).choose_spec.1.1.1).2]
  · have hs := List.mem_range.1 hs
    refine then_spec (turn_any W a (by omega) hs) fun _ d1 ⟨a1, f1⟩ => ?_
    letI := at' 218 s
    letI := dpC
    have x := r1 s (by omega)
    have y := r2 s (by omega)
    have g1 := e2.trans (Ext.trans e f1)
    have g2 := Ext.trans e f1
    refine then_spec (lower_ok W ha ho hr hs a1 (by omega) (x := nonces[s]!) (y := blocks[s]!)
      (by rw [getElem!_pos nonces s (by omega)]; exact ⟨x.1, fun z hz => ⟨g1.grows.makes (x.2 z hz).1, fun w hw => g1.live ((x.2 z hz).2 w hw)⟩⟩)
      (by rw [getElem!_pos blocks s (by omega)]; exact ⟨y.1, fun z hz => ⟨g2.grows.makes (y.2 z hz).1, fun w hw => g2.live ((y.2 z hz).2 w hw)⟩⟩))
      fun l d2 ⟨a2, f2, lo, al⟩ => ?_
    have same : l.nonces.elim [] (·.g.val) = l.nonces.toList.flatMap (·.g.val) := by cases l.nonces <;> simp
    rw [same]
    refine then_spec (mapM_spec _ _ (fun pre out e => e = d2 ∧ out = pre.map fun u : Public => (shown d2.P u.val).ready.val) d2 ⟨rfl, rfl⟩ ?_)
      fun out _ ⟨u, v⟩ => .ret ⟨u ▸ ⟨s, a2.mono (by omega)⟩, u ▸ f1.trans f2, u ▸ lo, u ▸ al, u ▸ v⟩
    rintro pre u post out _ e ⟨rfl, rfl⟩
    have hu : u ∈ l.nonces.toList.flatMap (·.g.val) := by simp [e]
    simp only [List.mem_flatMap, Option.mem_toList] at hu
    obtain ⟨z, hz, hu⟩ := hu
    exact spec_mono (ready_public_ok W a2 ((lo.nonces.2 z hz).g.2 u hu).choose_spec.1.1.1) fun ⟨_, _⟩ x => ⟨x.2, by simp [x.1]⟩
  simp only [List.length_range] at h3 l3 r3
  replace r3 : ∀ s (h : s < low.length), Lower c3.P p o r s low[s].1 ∧ @Alive (at' 218 s) dpC c3 low[s].1 ∧
      low[s].2 = (low[s].1.nonces.toList.flatMap (·.g.val)).map fun u => (shown c3.P u.val).ready.val := fun s hs => by
    have := r3 s (l3 ▸ hs) hs
    rwa [List.getElem_range] at this
  generalize eo : (low.flatMap (·.2)).foldr max 0 = opened
  have ol : opened ≤ latest c3.P := eo ▸ Batch.Build.most_le fun x hx => by
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
    rw [(r3 s hs).2.2] at hx
    simp only [List.mem_map, List.mem_flatMap, Option.mem_toList] at hx
    obtain ⟨u, ⟨z, hz, hu⟩, rfl⟩ := hx
    exact replies_le (((r3 s hs).1.nonces.2 z hz).g.2 u hu).choose_spec.1
  simp only [mul] at h3
  have ob : latest c3.P ≤ 220 := let ⟨s, a⟩ := h3; (letI := at' 218 s; a.latest_cap)
  obtain ⟨s3, h3⟩ := h3.mono (k' := 219) (b' := 2 * 112128) (n' := 14583 * 112128 + 1) (by omega) (by omega) (by omega)
  refine ite_spec' (P := fun (x : (Place × Public) × Option Public) d => Any 219 p r (2 * 112128) d
    (14583 * 112128 + 1 + 2 ^ 23) ∧ Ext c3 d ∧ Replies d.P x.1.2 .Residue (attempts o * 1536) x.1.1.val) (fun ex => ?_) (fun ex => ?_)
    fun ⟨df, voids⟩ c4 ⟨h4, e4, d1⟩ => ?_
  · letI := at' 219 s3
    letI := dpA
    exact map_spec (sum_ok W h3 (by show _ ≤ 219 + 2; omega) (by omega) sr.1 rfl (by omega) (by omega)) fun x d u =>
      ⟨⟨s3, u.1.mono (by omega)⟩, u.2.1, u.2.2.2.1⟩
  · letI := at' 219 s3
    letI := dpA
    have co := hp.coarse (by cases h : p.form <;> simp_all)
    have dg := hp.digits
    refine then_spec (P := fun a d => a = opened + 1 ∧ d = c3) (by unfold after; rw [if_pos (by omega)]; exact .ret ⟨rfl, rfl⟩) fun _ _ ⟨u, v⟩ => ?_
    rw [u, v]
    have pw : 2 ^ (p.cell_bits.val - 5) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have v1 : (cutOf p).kept.val = p.middle.val + 4 := word_val (by omega)
    have v2 : (cutOf p).offset.val = _ := set_val (by omega)
    exact map_spec (cut_ok W h3 (by show _ ≤ 219 + 2; omega) (by omega) (by omega) rfl ⟨by simp [cutOf], Dvd.intro_left _ rfl, by omega, v1 ▸ co.2.1,
      by show p.cell_bits.val ≤ 13; omega, by omega⟩ (by omega) (by omega)) fun x d u => ⟨⟨s3, u.1.mono (by omega)⟩, u.2.1, u.2.2.2.1⟩
  refine then_spec (let ⟨s, a⟩ := h4; (letI := at' 219 s; letI := dpA; ready_public_ok W a d1.1.1)) fun _ _ ⟨u, v⟩ => ?_
  rw [u, v]
  have kl : max opened (shown c4.P df.2.val).ready.val ≤ latest c4.P := max_le (ol.trans e4.grows.latest) (replies_le d1)
  dsimp only
  generalize max opened (shown c4.P df.2.val).ready.val = known at kl ⊢
  have e04 := e1.trans (e2.trans (Ext.trans e3 e4))
  have kb : known ≤ 221 := kl.trans (let ⟨s, a⟩ := h4; (letI := at' 219 s; a.latest_cap))
  refine then_spec (P := fun a d => a = known + 1 ∧ d = c4) (by unfold after; rw [if_pos (by omega)]; exact .ret ⟨rfl, rfl⟩) fun _ _ ⟨u, v⟩ => ?_
  rw [u, v]
  have zl : low.zipIdx.length = p.slots.val := by simp [l3]
  refine then_spec (each_ok (fun _ => True) low.zipIdx (751 * room p) (2 * room p) _
    (fun _ (y : Slot × ℕ) d => (y.2 ≤ latest d.P + 1 ∧ y.2 ≤ 234) ∧ d.P.lines.val ≠ []) (h4.mono (k' := 238) (by omega) le_rfl le_rfl)
    (by rw [zl, mul]; omega) (fun _ _ _ _ e a => ⟨⟨a.1.1.trans (Nat.succ_le_succ e.grows.latest), a.1.2⟩, e.lined a.2⟩)
    fun x hx d m b' e a b => ?_) fun high c5 ⟨h5, e5, l5, r5⟩ => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < low.length := by simpa using hi
    rw [List.getElem_zipIdx, Nat.zero_add]
    have y := r3 i hi'
    refine then_spec (turn_any W a (by omega) (by omega)) fun _ d1 ⟨a1, f1⟩ => ?_
    letI := at' 238 i
    letI : Dp := ⟨221, by omega⟩
    have al : Alive c3 low[i].1 := by
      have u : ∀ {w}, @LiveAt (at' 218 i) 218 c3 w → LiveAt 221 c3 w := fun a => LiveAt.up (t := 218) a (by omega)
      letI := at' 218 i
      letI := dpC
      exact @Alive.mk (at' 238 i) ⟨221, by omega⟩ _ _ (fun x a w b => u (y.2.1.kept x a w b)) (fun x a w b => u (y.2.1.carried x a w b))
        (fun w b => u (y.2.1.dithers w b)) fun m a x b w d => u (y.2.1.pieces m a x b w d)
    have e' := e4.any.trans (e.trans f1.any)
    exact weaken (upper_ok W ha ho hr (by omega) (e'.grows.lower y.1) (e'.alive al) (kl.trans (e.trans f1.any).grows.latest) kb
      (by show 221 + 12 ≤ 238 + 2; omega) a1 (by omega)) fun _ _ u => ⟨⟨i, u.1.mono (by omega)⟩, f1.any.trans u.2.1, u.2.2⟩
  rw [zl] at h5 l5
  rw [mul, mul] at h5
  have all : ∀ y ∈ high, (y.2 ≤ latest c5.P + 1 ∧ y.2 ≤ 234) ∧ c5.P.lines.val ≠ [] := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact r5 i (by omega) hi
  have q5 := (all _ (List.getElem_mem (show 0 < high.length by omega))).2
  rw [foldr_max]
  generalize el : max (Batch.Build.most (high.map (·.2))) (known + 1) = last
  have l0 : 0 < last := by omega
  have ll : last ≤ latest c5.P + 1 := el ▸ max_le (Batch.Build.most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (all y hy).1.1) (by have := e5.grows.latest; omega)
  have lb : last ≤ 234 := el ▸ max_le (Batch.Build.most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (all y hy).1.2) (by omega)
  refine then_spec (turn_any W h5 (by omega) (by omega)) fun _ c6 ⟨h6, e6⟩ => ?_
  letI := at' 238 0
  letI := dpA
  have len := hr.signers
  have z : (listed r.signers.val).zipIdx.length * (48 * room p) ≤ 9 * (48 * room p) := Nat.mul_le_mul_right _ (by simp; omega)
  refine then_spec (list_ok _ (48 * room p) _ (fun _ _ _ => True) h6 (by omega) (fun _ _ _ _ _ _ => trivial) fun v hv d m e a b => ?_)
    fun tags c7 ⟨h7, e7, _⟩ => .ret ⟨⟨_, Any.mono ⟨0, h7⟩ le_rfl (by omega) le_rfl⟩, e04.any.trans (e5.trans (e6.trans e7).any),
      ExtJ.lined (e6.trans e7) q5⟩
  have := (e6.trans e).grows.latest
  have pv := a.2.signer (List.fst_mem_of_mem_zipIdx hv)
  refine then_spec (loose_ok W a (by show _ ≤ 238 + 2; omega) rfl (by omega) (by omega) (.inr rfl) (tagPanel_lt ..) a0 l0 pv (a.2.tagPanel hr _))
    fun x d1 ⟨a1, f1, _⟩ => ?_
  have := f1.grows.latest
  exact then_spec (loose_ok W a1 (by show _ ≤ 238 + 2; omega) rfl (by omega) (by omega) (.inl rfl) (tagPanel_lt ..) a0 l0 pv (a.2.tagPanel hr _))
    fun y d2 ⟨a2, f2, _⟩ => .ret ⟨a2.mono (by omega), f1.trans f2, trivial⟩

omit W in
theorem passes_holds : Passes := fun W p terms preparers o h ho => by
  have hr := accepts_roles h
  set r : Roles := ⟨o.signers, preparers, vec ((order o.signers.val preparers.val).map word)⟩
  obtain ⟨a, b, d, lt⟩ := h.2.2.2.1
  obtain ⟨tn, tf, ts⟩ := h.2.1
  have sl := h.1.slots
  have s1 := h.1.slots_le
  have cp : card preparers = preparing p := b
  set U := setOf' (if p.slots.val = 1 then narrow o.signers.val preparers.val p.f.val else panel o.signers.val preparers.val (p.f.val + 1) 0) with hU
  have seat : Seated ⟨p, r, 0, fun _ => 0⟩ U p.f.val := by
    rw [hU]; split
    exacts [seated_narrow h.1 hr ‹_› p.f.val, seated_panel h.1 hr]
  have v := set_val seat.1
  have sg : Batch.Build.Within o.signers preparers ∧ p.f.val < card o.signers := ⟨within_of d, by rw [card, a]; exact Nat.lt_succ_self _⟩
  have few : Batch.Build.Within (if p.sealed then o.signers else word32 U) preparers ∧ p.f.val < card (if p.sealed then o.signers else word32 U) := by
    split
    exacts [sg, ⟨within_of (by rw [v]; exact seat.2.1), by rw [card, v]; exact seat.2.2⟩]
  set P₀ : seed_engine.program.Parties := ⟨preparers, 0#u32, preparers, if p.sealed then o.signers else word32 U, p.slots.val = 1⟩
  have ok : (Batch.Build.new terms P₀).refused = false := by
    simp only [Batch.Build.new, Bool.not_eq_false', decide_eq_true_iff, P₀]
    rw [cp, tf, tn, ts, preparing]
    exact ⟨by simpa using lt, by simp, Nat.and_self _, few.1, by split <;> omega, few.2, by split <;> omega, by split <;> omega⟩
  obtain ⟨⟨L, c⟩, e, ⟨n, s, st⟩, ex, l⟩ := spec_imp_exists (batch_ok W (c := ⟨begun p.sealed terms P₀ o.signers, preparers⟩) h ho hr
    ⟨0, ⟨⟨⟨1, le_rfl, begun_built (accepts_valid h) (accepts_one h)⟩, by simp [begun, Batch.Build.new]⟩, by simp [latest, begun, Batch.Build.new]⟩,
      @Fine.mk (at' 218 0) _ _ ⟨.inl h.1, crew_of h.1 hr, s1.1⟩ (begun_ok ok fun _ => tf ▸ sg) ⟨ts, tn, tf⟩ ⟨rfl, rfl, rfl⟩
        (by simp [begun, Batch.Build.new]) (by simp [begun, Batch.Build.new]) (by simp [load, begun, Batch.Build.new]) rfl
        (((Deep.new terms P₀).mono (Nat.zero_le _)).of rfl rfl rfl rfl) (by simp [begun, Batch.Build.new]) rfl
        ⟨by simp [begun, Batch.Build.new], by simp [begun, Batch.Build.new]⟩ (by simp [Bundled, begun, Batch.Build.new])⟩)
  letI := at' 238 s
  obtain ⟨k, -, bt⟩ := st.1.1.1
  have fo : c.program.plan.parties.folds = decide (p.slots.val = 1) := by rw [ex.1.fixed.2]; rfl
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (finish_all bt st.2.ok (by
      by_cases one : p.slots.val = 1
      · exact .inl ⟨by rw [show c.program.plan.terms.slots = _ from st.2.terms.1]; exact one, st.2.deep.mono (by show 238 + 2 ≤ _; omega)⟩
      · exact .inr ⟨by rw [fo]; simpa using one, st.2.deep⟩) ⟨st.2.ties.2, fun x => by
    have := st.2.ties.1; rw [show c.P.numbers.val = [] from x] at this; exact List.length_eq_zero_iff.1 (by simpa using this)⟩ l st.2.load st.2.plain (st.2.bundled.unmixed bt.sound st.2.early))
  refine ⟨L, P, ?_⟩
  unfold program
  simp only [← hU, (calls_holds W).1 _ _ (accepts_valid h), bind_tc_ok, begun_runs]
  refine (congrArg (· >>= _) e).trans ?_
  rw [bind_tc_ok]
  refine (congrArg (· >>= _) (closes_holds W _ k bt).1).trans ?_
  rw [bind_tc_ok, hP]; rfl

omit W in
/-- Layout::new gives them. -/
theorem new_passes (W : Words64) (h : Accepts p terms preparers o) (ho : attempts o ≤ 64) :
    ∃ a, layout.Layout.new p terms preparers o = ok (.Ok a) := by
  obtain ⟨L, P, e⟩ := passes_holds W p terms preparers o h ho
  obtain ⟨x, a, b⟩ := spec_imp_exists (laysOut_holds W p terms preparers o ho)
  rw [if_pos h] at b
  exact ⟨(L, P), a.trans (congrArg ok (Result.ok_injective (b.1.symm.trans e)))⟩

end Refine.NunatakCores.Proof.Pass
