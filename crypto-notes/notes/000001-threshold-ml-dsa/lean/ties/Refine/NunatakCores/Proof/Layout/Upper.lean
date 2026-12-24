import Refine.NunatakCores.Proof.Layout.Lower
import Refine.NunatakCores.Proof.Circuit.Total
/-! # The ties, the carry and the top of a slot -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable (W : Words64) {p : Profile} {r : Roles} {n s : ℕ} {c : circuit.Builder} {o : items.Order} {terms : seed_engine.keys.Terms} {preparers : U32} {l : Slot}

theorem forM_ok {α : Type} {M : ℕ} (l : List α) (K : ℕ) (f : α → Build Unit) (h : St M c n) (hn : n + l.length * K < 2 ^ 31)
    (hs : ∀ a ∈ l, ∀ d m, Ext c d → St M d m → m + K < 2 ^ 31 → f a d ⦃ _b c' => St M c' (m + K) ∧ Ext d c' ⦄) :
    l.forM f c ⦃ _b c' => St M c' (n + l.length * K) ∧ Ext c c' ⦄ := by
  induction l generalizing c n with
  | nil => exact .ret ⟨by simpa using h, .refl _⟩
  | cons a l ih =>
    simp only [List.length_cons, Nat.add_mul] at *
    refine then_spec (hs a (by simp) c n (.refl _) h (by omega)) fun _ d ⟨x, y⟩ => ?_
    refine spec_mono (ih x (by omega) fun b hb e m u => hs b (by simp [hb]) e m (y.trans u)) fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), y.trans u.2⟩
theorem word_le (k : ℕ) : (word k).val ≤ k := by
  show (BitVec.ofNat _ k).toNat ≤ k
  rw [BitVec.toNat_ofNat]; exact Nat.mod_le ..
theorem entries_le (l : List (List Bool)) (h : ∀ a ∈ l, a.length ≤ 7) : (entries l).length ≤ l.length * 7 := by
  induction l with
  | nil => simp [entries]
  | cons a l ih =>
    have := ih fun a ha => h a (by simp [ha])
    have := h a (by simp)
    simp only [entries, List.flatMap_cons, List.length_append, List.length_mapIdx, List.length_cons] at *; omega
/-- The parts of one side. -/
def sideOf (o : items.Order) (side : ℕ) : List Origin := (origins o).flatMap fun a => if side = 0 then a.take 1 else a.drop 1
def Counts (o : items.Order) (side : ℕ) : Origin → Prop
  | .New x => 0 < tally o side false ∧ x.val ≤ 448
  | .Carried x _ => 0 < tally o side true ∧ x.val ≤ 448
theorem sideOf_length (ha : Accepts p terms preparers o) (side : ℕ) : (sideOf o side).length = attempts o * if side = 0 then 1 else p.stages.val := by
  rw [sideOf, List.length_flatMap, List.sum_eq_card_nsmul _ (if side = 0 then 1 else p.stages.val)]
  · simp [origins, carries, attempts]
  · intro x hx
    simp only [origins, List.mem_map, List.mem_mapIdx] at hx
    obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := hx
    have : (carries o)[k].length = 1 + p.stages.val := by simpa [carries] using ha.2.2.2.2 _ (List.getElem_mem (by simpa [carries] using hk))
    split <;> simp [this]
theorem sideOf_mem (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) {side : ℕ} (hs : side = 0 ∨ side = 1) {y} (hy : y ∈ sideOf o side) :
    Counts o side y := by
  obtain ⟨k, hk, i, hi, e, rfl⟩ : ∃ k, ∃ hk : k < (carries o).length, ∃ i < (carries o)[k].length, min i 1 = side ∧ y = origin o k i := by
    simp only [sideOf, origins, List.mem_flatMap, List.mem_mapIdx] at hy
    obtain ⟨_, ⟨k, hk, rfl⟩, hy⟩ := hy
    refine ⟨k, hk, ?_⟩
    split at hy
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp at hi; exact ⟨i, by omega, by omega, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp at hi; exact ⟨1 + i, by omega, by omega, by simp [Nat.add_comm]⟩
  have all : ∀ a ∈ carries o, a.length ≤ 7 := by
    have := ha.1.block_eq
    intro a h; simp only [carries, List.mem_map] at h; obtain ⟨a, h, rfl⟩ := h; have := ha.2.2.2.2 a h; simp; omega
  have len : (carries o).length ≤ 64 := by simpa [carries, attempts] using ho
  have b := entries_le ((carries o).take k ++ [(carries o)[k]!.take i]) (by
    intro a h; simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact all a (List.mem_of_mem_take h)
    · have := all _ (List.getElem_mem hk); simp [hk]; omega)
  have m : (side, ((carries o)[k]!)[i]!) ∈ entries (carries o) := by
    simp only [entries, List.mem_flatMap, List.mem_mapIdx]
    exact ⟨_, List.getElem_mem hk, i, hi, by simp [e, hk, hi]⟩
  have z : ∀ q, (word ((entries ((carries o).take k ++ [(carries o)[k]!.take i])).count q)).val ≤ 448 := fun q =>
    (word_le _).trans (List.count_le_length.trans (b.trans (by simp; omega)))
  unfold origin
  dsimp only
  split
  · rename_i h; rw [h] at m; exact ⟨List.count_pos_iff.2 m, z _⟩
  · rename_i h; rw [Bool.not_eq_true] at h; rw [h] at m; exact ⟨List.count_pos_iff.2 m, z _⟩
theorem weight_le {α : Type} (l : List (List α)) (k : ℕ) (h : ∀ x ∈ l, x.length ≤ k) : weight l ≤ l.length * k := by
  simpa [weight] using List.sum_le_card_nsmul (l.map List.length) k (by simpa using h)

include W
theorem ofAttempts_ok {side i : ℕ} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hs : s < p.slots.val) (hside : side = 0 ∨ side = 1)
    (hi : if side = 0 then i < 3 * T p ∧ p.form = .Exact else i < keeps p) (hl : Lower c.P p o r s l) (al : Alive c l) (h : St (room p) c n)
    (hn : n + (room p + 385) < 2 ^ 31) :
    ofAttempts o l side i c ⦃ w c' => St (room p) c' (n + (room p + 385)) ∧ Ext c c' ∧ Bits (lanes p o side s) c' w ⦄ := by
  have hp := ha.1
  have k : (nats l.counts.val)[side]! = placesIn p side s := by rw [hl.runs.2]; rcases hside with rfl | rfl <;> simp
  have kb : placesIn p side s ≤ 1536 := (inSlot_length ..).trans (by have := hp.block_eq; unfold size; split <;> omega)
  have len := sideOf_length ha side
  have lb : (sideOf o side).length ≤ 384 := by 
    have := hp.block_eq
    have : (if side = 0 then 1 else p.stages.val) ≤ 6 := by split <;> omega
    exact len.trans_le (Nat.mul_le_mul ho this)
  have ln : lanes p o side s ≤ room p := by have := lanes_le hp ho hs; rcases hside with rfl | rfl; exacts [this.1, this.2]
  obtain ⟨a, b, c1, c2, c3, c4, c5⟩ := hl.carried
  unfold ofAttempts
  simp only [k]
  refine then_spec (list_ok (sideOf o side) 0 _ (fun _ (x : Wire × ℕ × ℕ) c => ((∃ m, Bits m c x.1) ∧ x.2.1 < 2 ^ 32) ∧ x.2.2 = placesIn p side s)
    h (by omega) (fun _ _ _ _ e ⟨⟨⟨m, u⟩, v⟩, w⟩ => ⟨⟨⟨m, e.bits u⟩, v⟩, w⟩) fun y hy d m e h1 _ => ?_) fun parts d ⟨h1, e1, l1, r1⟩ => ?_
  · have := sideOf_mem ha ho hside hy
    cases y with
    | New x =>
      obtain ⟨z, hz, mk, lv⟩ : ∃ z, (if side = 0 then l.nonces else l.blocks) = some z ∧ Makes c.P p r side s (tally o side false) z ∧
          ∀ w ∈ z.kept.val, Live c w := by
        rcases hside with rfl | rfl
        · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hl.nonces.1.2 this.1)
          exact ⟨z, hz, hl.nonces.2 z hz, al.kept z (by simp [hz])⟩
        · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hl.blocks.1.2 this.1)
          exact ⟨z, hz, hl.blocks.2 z hz, al.kept z (by simp [hz])⟩
      have hi' : i < z.kept.val.length := by rw [mk.kept.1]; split at hi <;> simp [*]
      simp only [hz, Option.elim]
      refine then_spec (item_here d hi') fun _ _ ⟨u, v⟩ => ?_
      have out := mk.kept.2 _ (List.getElem_mem hi')
      subst u v
      exact .ret ⟨h1, .refl _, ⟨⟨_, e.bits ⟨lv _ (List.getElem_mem hi'), out.1, out.2.2⟩⟩, by nlinarith [this.2]⟩, rfl⟩
    | Carried x y =>
      obtain ⟨z, hz, hi', q, gv, lv⟩ : ∃ z, (lists l.carried.val)[side]! = z ∧ ∃ hi' : i < z.length, ∃ q, (∃ U, Given c.P z[i] .Bit q 0 U) ∧ Live c z[i] := by
        have live : ∀ z ∈ lists l.carried.val, ∀ w ∈ z, Live c w := fun z hz => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz; exact al.carried v hv
        rw [c1] at live ⊢
        rcases hside with rfl | rfl
        · have hi' : i < a.length := by simp only [if_true] at hi; rw [c2, if_pos ⟨this.1, hi.2⟩]; exact hi.1
          exact ⟨a, rfl, hi', _, ⟨_, c3 i hi'⟩, live a (by simp) _ (List.getElem_mem _)⟩
        · have hi' : i < b.length := by rw [c4, if_pos this.1]; simpa using hi
          exact ⟨b, rfl, hi', _, ⟨_, c5 _ (List.getElem_mem _)⟩, live b (by simp) _ (List.getElem_mem _)⟩
      simp only [hz]
      refine then_spec (item_here d hi') fun _ _ ⟨u, v⟩ => ?_
      obtain ⟨U, gv⟩ := gv
      subst u v
      exact .ret ⟨h1, .refl _, ⟨⟨_, e.bits ⟨lv, gv.1.1, gv.1.2.1.trans_le (Nat.zero_le _)⟩⟩, by nlinarith [this.2]⟩, rfl⟩
  have all : ∀ x ∈ parts, ((∃ m, Bits m d x.1) ∧ x.2.1 < 2 ^ 32) ∧ x.2.2 = placesIn p side s := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact r1 j (l1 ▸ hj) hj
  have sum : (parts.map (·.2.2)).sum = lanes p o side s := by
    rw [List.sum_eq_card_nsmul _ (placesIn p side s) (by simpa using fun a b c h => (all _ h).2)]; simp [l1, len, lanes]
  exact spec_mono (concat_ok W h1 sum (by omega) fun x hx => (all x hx).1) fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), e1.trans u.2.1, u.2.2.1⟩

omit W in
theorem weighed_facts {P j w k a} {x : Piece} (h : Pieced P j w k x) (hw : w ∈ [288, 180, 126, 72, 144, 18, 27, 9]) :
    (weighed x a).length ≤ 11 ∧ ∀ y ∈ weighed x a, y.1 ∈ pieceWires x := by
  obtain ⟨w1, w2, -⟩ := widths w hw
  refine ⟨by have := h.random.1; have := h.inputs.1; rw [h.odd] at this; simp [weighed]; omega, fun y hy => ?_⟩
  simp only [weighed, pieceWires, List.mem_append, List.mem_mapIdx] at hy ⊢
  rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> simp

theorem ties_ok {m : Masks} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (hs : s < p.slots.val)
    (hl : Lower c.P p o r s l) (al : Alive c l) (hm : l.masks = some m) (h : St (room p) c n) (hn : n + 40 * room p < 2 ^ 31) :
    ties p o r s l m c ⦃ t c' => St (room p) c' (n + 40 * room p) ∧ Ext c c' ∧ Given c'.P t.side .Residue (lanes p o 1 s) (sumRound p) 0 ∧
      t.tie.val < c'.P.ties.val.length ∧ sides c'.P t.tie.val = [t.side.val] ∧
      ∃ k, t.factors = .Given k ∧ (nats c'.P.factors.val)[k.val]? = some (lanes p o 0 s) ⦄ := by
  have hp := ha.1
  have ex : p.form = .Exact := hl.masks.1.1 (by simp [hm])
  obtain ⟨-, w0, -, w2, -⟩ := hp.exact ex
  obtain ⟨hM, -⟩ := hp.room hs
  obtain ⟨n0, n1⟩ := lanes_le hp ho hs
  obtain ⟨m1, m2, -⟩ := hl.masks.2 m hm
  have hT := hp.T_le
  have len := hr.signers
  have d0 := hl.dithers.1
  have sr : sumRound p ≤ 2 := by unfold sumRound; split <;> omega
  have z : (listed r.signers.val).zipIdx.length * (4 * room p) ≤ 9 * (4 * room p) := by gcongr; simp; omega
  unfold ties
  refine then_spec (item_here c (by omega)) fun _ _ ⟨u, v⟩ => ?_
  subst u v
  refine then_spec (count_ok W h (hl.dithers.2 0 (by omega)).1.1) fun _ _ ⟨u, v⟩ => ?_
  subst u v
  refine then_spec (given_ok W h (by omega) (.inr (.inl rfl)) (by norm_num)) fun side c1 ⟨h1, e1, l1, g1⟩ => ?_
  refine then_spec (tie_ok W h1 (by omega) l1) fun tie c2 ⟨h2, e2, t1, t2⟩ => ?_
  refine then_spec (factors_ok W h2 (by omega)) fun f c3 ⟨h3, e3, k, f1, f2⟩ => ?_
  have e := e1.trans (e2.trans e3)
  refine then_spec (forM_ok _ (4 * room p) _ h3 (by omega) fun j hj d q ed h4 hq => ?_) fun _ c4 ⟨h4, e4⟩ =>
    .ret ⟨h4.mono (by omega), e.trans e4, (e2.trans (e3.trans e4)).grows.given g1, ((e3.trans e4).grows.tie _ t1).1,
      ((e3.trans e4).grows.tie _ t1).2.trans t2, k, f1, e4.grows.factor f2⟩
  have hj' : j.2 < T p := by have := List.snd_lt_of_mem_zipIdx hj; omega
  have e' := e.trans ed
  refine then_spec (range_ok 3 (room p + 385) _ (fun _ (x : Wire × ℕ) c => Live c x.1) h4 (by omega) (fun _ _ _ _ e a => e.live a)
    fun i hi d1 q1 e1 h5 hq1 => then_spec (ofAttempts_ok W ha ho hs (.inl rfl) (by simp [ex]; omega) ((e'.trans e1).grows.lower hl)
      ((e'.trans e1).alive al) h5 hq1) fun w d2 a => .ret ⟨a.1, a.2.1, a.2.2.1⟩) fun u d1 ⟨h5, e5, l5, r5⟩ => ?_
  refine then_spec (range_ok 4 0 _ (fun _ (x : Wire × ℕ) c => Live c x.1) h5 (by omega) (fun _ _ _ _ e a => e.live a)
    fun i hi d2 q1 e1 h6 _ => then_spec (item_here d2 (by omega)) fun w d3 a => .ret ⟨a.2 ▸ h6, a.2 ▸ .refl _,
      a.1 ▸ a.2 ▸ (e'.trans (e5.trans e1)).live (al.dithers _ (List.getElem_mem _))⟩) fun u' d2 ⟨h6, e6, l6, r6⟩ => ?_
  refine then_spec (item_here d2 (by omega)) fun x _ ⟨a, b⟩ => ?_
  subst a b
  obtain ⟨p1, p2⟩ := m2 j.2 (by omega)
  obtain ⟨a1, b1⟩ := weighed_facts (a := 8) p1 (by simp at w0 ⊢; omega)
  obtain ⟨a2, b2⟩ := weighed_facts (a := 16) p2 (by simp at w2 ⊢; omega)
  have lv := (e'.trans (e5.trans e6)).alive al |>.pieces m hm _ (List.getElem_mem (by omega : j.2 < m.pieces.val.length))
  have mem : ∀ {l : List (Wire × ℕ)} {Q : Wire × ℕ → Prop}, (∀ i (h : i < l.length), Q l[i]) → ∀ x ∈ l, Q x := fun h x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact h i hi
  refine then_spec (numbers_ok W h6 (by simp; omega) (fun y hy => (List.mem_append.1 hy).elim (fun a => e6.live (mem (Q := fun x => Live d1 x.1) r5 y a))
    fun a => lv _ (List.mem_append_left _ (b1 y a))) (by
      subst f1; have := (List.getElem?_eq_some_iff.1 ((ed.trans (e5.trans e6)).grows.factor f2)).1; simpa [nats, Factored] using this))
    fun _ d3 ⟨h7, e7⟩ => ?_
  exact spec_mono (numbers_ok W h7 (by simp; omega) (fun y hy => e7.live ((List.mem_append.1 hy).elim (mem (Q := fun x => Live _ x.1) r6 y)
    fun a => lv _ (List.mem_append_right _ (b2 y a)))) ((e3.trans (ed.trans (e5.trans (e6.trans e7)))).grows.tie _ t1).1)
    fun ⟨_, _⟩ u => ⟨u.1.mono (by simp; omega), e5.trans (e6.trans (e7.trans u.2))⟩

theorem upper_ok {known : ℕ} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (hs : s < p.slots.val)
    (hl : Lower c.P p o r s l) (al : Alive c l) (hk : known ≤ latest c.P) (h : St (room p) c n) (hn : n + 750 * room p < 2 ^ 31) :
    upper p o r known s l c ⦃ x c' => St (room p) c' (n + 750 * room p) ∧ ExtJ (· ∈ nats x.1.j.val) c c' ∧ Lower c'.P p o r s x.1 ∧
      (x.1.nonces = l.nonces ∧ Alive c' x.1 ∧ ∀ w ∈ x.1.w.val, Live c' w) ∧
      x.2 ≤ latest c'.P + 1 ∧ ∀ last, x.2 ≤ last → Upper c'.P p o known last s x.1 ⦄ := by
  have hp := ha.1
  obtain ⟨hM, -⟩ := hp.room hs
  obtain ⟨n0, n1⟩ := lanes_le hp ho hs
  have hT := hp.T_le
  have hd := hp.digits
  have d0 := hl.dithers.1
  have kn := hk.trans (h.latest_le hM (by omega))
  have S := steady W n1
  have kp : keeps p ≤ 28 ∧ keeps p = 4 + p.middle.val + p.middle.val / 2 := by unfold keeps; omega
  unfold upper
  refine then_spec (P := fun (x : Option Ties) d => St (room p) d (n + 40 * room p) ∧ Ext c d ∧ (x.isSome ↔ p.form = .Exact) ∧ ∀ t ∈ x,
    Given d.P t.side .Residue (lanes p o 1 s) (sumRound p) 0 ∧ t.tie.val < d.P.ties.val.length ∧ sides d.P t.tie.val = [t.side.val] ∧
      ∃ k, t.factors = .Given k ∧ (nats d.P.factors.val)[k.val]? = some (lanes p o 0 s)) ?_ fun t c1 ⟨h1, e1, t1, t2⟩ => ?_
  · have := hl.masks.1
    cases hm : l.masks with
    | none => exact .ret ⟨h.mono (by omega), .refl _, by simpa [hm] using this, by simp⟩
    | some m =>
      simp only [Option.mapM_some]
      exact map_spec (ties_ok W ha ho hr hs hl al hm h (by omega)) fun t d u => ⟨u.1, u.2.1, by simpa [hm] using this, by rintro _ ⟨⟩; exact u.2.2⟩
  refine then_spec (item_here c1 (by omega)) fun _ _ ⟨u, v⟩ => ?_
  subst u v
  refine then_spec (count_ok W h1 (e1.grows.isWire (hl.dithers.2 0 (by omega)).1.1)) fun _ _ ⟨u, v⟩ => ?_
  subst u v
  have : p.middle.val * (24 * room p) ≤ 16 * (24 * room p) := by gcongr; omega
  refine then_spec (times_each _ (24 * room p) _ (fun (u : Public) c => IsShown c.P u.val .Bit (lanes p o 1 s) ∧ (shown c.P u.val).given = true ∧
    (shown c.P u.val).ready.val = known) h1 (by omega) (fun _ _ _ e a => ⟨e.grows.isShown a.1, (e.grows.shown _ a.1.1).2 ▸ a.2⟩) fun d m _ a b =>
      spec_mono (given_public_ok W a (by omega)) fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), u.2⟩) fun j c2 ⟨h2, e2, l2, r2⟩ => ?_
  have : keeps p * (room p + 385) ≤ 28 * (room p + 385) := by gcongr; omega
  refine then_spec (range_ok _ (room p + 385) _ (fun _ w c => Bits (lanes p o 1 s) c w) h2 (by omega) (fun _ _ _ _ e a => e.bits a)
    fun i hi d q e a b => ofAttempts_ok W ha ho hs (.inr rfl) (by simpa) ((e1.trans (e2.trans e)).grows.lower hl)
      ((e1.trans (e2.trans e)).alive al) a b) fun core c3 ⟨h3, e3, l3, r3⟩ => ?_
  have cb : ∀ w ∈ core, Bits (lanes p o 1 s) c3 w := fun w hw => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact r3 i hi
  have yl : ((core.drop 4).take p.middle.val).length = p.middle.val := by simp; omega
  have : 4 * p.middle.val * (room p + 8 + 2) ≤ 4 * 16 * (room p + 8 + 2) := by gcongr; omega
  refine then_spec (carry_total (steadyJ W (· ∈ nats j) n1) _ _ j h3 (by rw [yl]; omega) (List.ne_nil_of_length_pos (by omega)) (by rw [yl]; simp; omega) (by omega)
    (fun w hw => cb w ((List.mem_append.1 hw).elim (fun a => List.mem_of_mem_drop (List.mem_of_mem_take a)) List.mem_of_mem_drop))
    fun u hu => ⟨ExtJ.pubs e3 ⟨(r2 u hu).1, (r2 u hu).2.2.trans_le (hk.trans (e1.trans e2).grows.latest)⟩, List.mem_map_of_mem hu⟩) fun carry c4 ⟨h4, e4, r4⟩ => ?_
  rw [yl] at h4
  have e := (e1.trans (e2.trans e3)).any.trans e4
  refine then_spec (range_ok 4 0 _ (fun _ (x : List Wire) c => x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, Bits (lanes p o 1 s) c w) h4 (by omega)
    (fun _ _ _ _ e a => ⟨a.1, a.2.1, fun w hw => e.bits (a.2.2 w hw)⟩) fun i hi d q ed a _ => ?_) fun columns c5 ⟨h5, e5, l5, r5⟩ => ?_
  · refine then_spec (item_here d (by omega)) fun x _ ⟨u, v⟩ => ?_
    subst u v
    refine then_spec (range_ok (T p) 0 _ (fun _ w c => Bits (lanes p o 1 s) c w) a (by omega) (fun _ _ _ _ e a => e.bits a)
      fun k hk d2 q1 e1 h6 _ => spec_mono (item_here d2 (by omega)) fun ⟨w, d3⟩ a => ⟨a.2 ▸ h6, a.2 ▸ .refl _, a.1 ▸ a.2 ▸
        (e.trans (ed.trans e1).any).bits (Source.bits (al.dithers _ (List.getElem_mem _)) (hl.dithers.2 _ _))⟩) fun us d2 ⟨h6, e6, l6, r6⟩ => ?_
    refine .ret ⟨h6.mono (by omega), e6, by simp; split <;> simp <;> omega, by simp, fun w hw => ?_⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact (e4.trans (ed.trans e6).any).bits (r3 _ _)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact r6 i hi
    · split at hw <;> simp at hw; exact hw ▸ (ed.trans e6).bits r4
  have all : ∀ x ∈ columns, x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, Bits (lanes p o 1 s) c5 w := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact r5 i hi
  have : 5 * weight columns * (room p + 8 + 1) ≤ 5 * 44 * (room p + 8 + 1) := by
    have := weight_le columns 11 fun x hx => (all x hx).1
    gcongr; omega
  refine then_spec (add_total S columns h5 (by omega) (by omega) fun x hx => (all x hx).2) fun w c6 ⟨h6, e6, l6, r6⟩ => ?_
  refine then_spec (range_ok 4 1 _ (fun i t c => ∃ h : i < w.length, Output c.P w[i] (lanes p o 1 s) ∧ t = (node c.P w[i].val).ready.val + 1) h6
    (by omega) (fun _ _ _ _ e ⟨a, b, d⟩ => ⟨a, e.grows.output b, e.grows.ready b.1.1 ▸ d⟩) fun i hi d q ed a b => ?_)
    fun ready c7 ⟨h7, e7, l7, r7⟩ => ?_
  · refine then_spec (item_here d (by omega)) fun x _ ⟨u, v⟩ => ?_
    subst u v
    refine then_spec (output_ok W a b (ed.bits (r6 _ (List.getElem_mem _)))) fun _ d2 ⟨a2, e2, o2⟩ => ?_
    refine then_spec (ready_ok W a2 o2.1.1) fun _ _ ⟨u, v⟩ => ?_
    subst u v
    have := o2.2.2.trans (a2.latest_le hM b)
    have : room p ≤ 112128 := Nat.div_le_self ..
    unfold after; rw [if_pos (by omega)]
    exact .ret ⟨a2, e2, by omega, o2, rfl⟩
  have e' := e.trans (e5.trans (e6.trans e7)).any
  have lw := e'.grows.lower hl
  have v1 := vec_val (l := j) (by omega)
  have v2 := vec_val (l := w) (by omega)
  have et := (e2.trans e3).any.trans (e4.trans (e5.trans (e6.trans e7)).any)
  have al' := e'.alive al
  refine .ret ⟨h7.mono (by omega), by simpa only [v1] using e', ⟨lw.runs, lw.nonces, lw.blocks, lw.carried, lw.dithers, lw.masks⟩,
    ⟨rfl, ⟨al'.kept, al'.carried, al'.dithers, al'.pieces⟩, fun x hx => e7.live (r6 x (v2 ▸ hx)).1⟩, Batch.Build.most_le fun x hx => ?_,
    fun last hl => ⟨⟨t1, fun t ht => ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, a, b⟩ := r7 i hi; have := a.2.2; omega
  · obtain ⟨a, b, d, k, f, g⟩ := t2 t ht
    exact ⟨et.grows.given a, (et.grows.tie _ b).1, (et.grows.tie _ b).2.trans d, k, f, et.grows.factor g⟩
  · have g := (e3.any.trans (e4.trans (e5.trans (e6.trans e7)).any)).grows
    simp only [v1]; exact ⟨l2, fun u hu => ⟨g.isShown (r2 u hu).1, (g.shown _ (r2 u hu).1.1).2 ▸ (r2 u hu).2⟩⟩
  · simp only [v2]
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, a, b⟩ := r7 i (by omega)
    exact ⟨a, (b ▸ Batch.Build.le_most (List.getElem_mem _) : _ + 1 ≤ _).trans hl⟩

end Refine.NunatakCores.Proof
