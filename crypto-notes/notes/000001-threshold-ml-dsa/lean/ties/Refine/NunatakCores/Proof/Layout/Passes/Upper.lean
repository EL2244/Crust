import Refine.NunatakCores.Proof.Layout.Passes.Lower
/-! # The ties, the carry and the top are not refused -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable (W : Words64) {p : Profile} {r : Roles} {n s j₀ : ℕ} {B : ℕ → ℕ} {c : circuit.Builder} {o : items.Order} {terms : seed_engine.keys.Terms} {preparers : U32} {l : Slot}

theorem forM_eq {α C : Type} (l : List α) (f : α → Script C Unit) : l.forM f = l.mapM f >>= fun _ => pure () := by
  induction l with
  | nil => simp
  | cons a l ih => show f a >>= (fun _ => l.forM f) = _; simp [ih]
/-- The number of an item is below the count of its kind. -/
def Below (o : items.Order) (side : ℕ) : Origin → Prop
  | .New x => x.val < tally o side false
  | .Carried x _ => x.val < tally o side true
theorem sideOf_below {side : ℕ} (hs : side = 0 ∨ side = 1) {y} (hy : y ∈ sideOf o side) : Below o side y := by
  obtain ⟨k, hk, i, hi, e, rfl⟩ : ∃ k, ∃ hk : k < (carries o).length, ∃ i < (carries o)[k].length, min i 1 = side ∧ y = origin o k i := by
    simp only [sideOf, origins, List.mem_flatMap, List.mem_mapIdx] at hy
    obtain ⟨_, ⟨k, hk, rfl⟩, hy⟩ := hy
    refine ⟨k, hk, ?_⟩
    split at hy
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp at hi; exact ⟨i, by omega, by omega, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp at hi; exact ⟨1 + i, by omega, by omega, by simp [Nat.add_comm]⟩
  have sub : (entries ((carries o).take k ++ [(carries o)[k]!.take i]) ++ [(side, ((carries o)[k]!)[i]!)]).Sublist (entries (carries o)) := by
    conv_rhs => rw [← List.take_append_drop k (carries o), List.drop_eq_getElem_cons hk]
    rw [getElem!_pos (carries o) k hk, getElem!_pos (carries o)[k] i hi]
    simp only [entries, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    refine (List.Sublist.refl _).append (List.Sublist.trans ?_ (List.sublist_append_left ..))
    have : ((carries o)[k].take i).mapIdx (fun i b => (min i 1, b)) ++ [(side, (carries o)[k][i])] =
        ((carries o)[k].mapIdx fun i b => (min i 1, b)).take (i + 1) := by
      refine List.ext_getElem (by simp; omega) fun t h1 h2 => ?_
      by_cases x : t < i
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · have : t = i := by simp at h1; omega
        subst this; rw [List.getElem_append_right (by simp)]; simp [e]
    rw [this]; exact List.take_sublist ..
  have := sub.count_le (side, ((carries o)[k]!)[i]!)
  rw [List.count_append, List.count_singleton_self] at this
  unfold origin
  dsimp only
  split
  · rename_i h; rw [h] at this; exact (word_le _).trans_lt (e ▸ this)
  · rename_i h; rw [Bool.not_eq_true] at h; rw [h] at this; exact (word_le _).trans_lt (e ▸ this)
theorem weighed_more {P j w k a} {x : Piece} (h : Pieced P j w k x) (hw : w ∈ [288, 180, 126, 72, 144, 18, 27, 9]) (ha : a ≤ 16) :
    ∀ y ∈ weighed x a, y.2 ≤ 2 ^ 15 ∧ (Source P y.1 .Bit k (own j) ∨ Input P y.1 j k) := by
  obtain ⟨w1, w2, w3⟩ := widths w hw
  have o := h.odd
  intro y hy
  simp only [weighed, List.mem_append, List.mem_mapIdx] at hy
  rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by have := h.inputs.1; rw [o] at this; omega)
    exact ⟨(Nat.mul_le_mul ha (show _ ≤ 64 by split; exacts [this, (Nat.sub_le ..).trans (by omega)])).trans (by norm_num), .inr (h.inputs.2 _ (List.getElem_mem _))⟩
  · have : 2 ^ i ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by have := h.random.1; omega)
    exact ⟨(Nat.mul_le_mul ha (Nat.mul_le_mul (show _ ≤ 64 by omega) this)).trans (by norm_num), .inl (h.random.2 _ (List.getElem_mem _))⟩
theorem small_sum {l : List (Wire × ℕ)} (h : ∀ y ∈ l, y.2 ≤ 2 ^ 15) (hl : l.length ≤ 15) : (l.map (·.2)).sum < 2 ^ 23 := by
  have := List.sum_le_card_nsmul (l.map (·.2)) (2 ^ 15) (by simpa using fun a b x => h _ x)
  simp only [List.length_map, smul_eq_mul] at this; omega

theorem lanes_pos (ha : Accepts p terms preparers o) (hs : s < p.slots.val) (side : ℕ) : 0 < lanes p o side s := by
  have := ha.1.groups_le side hs; have := ha.1.block_eq
  exact Nat.mul_pos (Nat.mul_pos ha.2.2.1 (by split <;> omega)) (by omega)

variable [Sl] [Dp]
include W
theorem ofAttempts_ok {side i : ℕ} (ha : Accepts p terms preparers o) (hr : IsRoles p r) (ho : attempts o ≤ 64) (hs : s < p.slots.val) (hside : side = 0 ∨ side = 1)
    (hi : if side = 0 then i < 3 * T p ∧ p.form = .Exact else i < keeps p) (hl : Lower c.P p o r s l) (al : Alive c l) (h : St ⟨p, r, j₀, B⟩ (room p) c n)
    (hn : n + (room p + 385) < 2 ^ 31) :
    ofAttempts o l side i c ⦃ w c' => St ⟨p, r, j₀, B⟩ (room p) c' (n + (room p + 385)) ∧ Ext c c' ∧ Bits (lanes p o side s) c' w ∧
      (side = 0 → Owned (signer r (i / 3)) c' w) ⦄ := by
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
  refine then_spec (list_ok (sideOf o side) 0 _ (fun _ (x : Wire × ℕ × ℕ) c => ((∃ m, Bits m c x.1) ∧ x.2.1 < 2 ^ 32) ∧ x.2.2 = placesIn p side s ∧
      ∃ m t U, Wired c.P x.1 .Bit m t U ∧ x.2.1 + x.2.2 ≤ m ∧ (side = 0 → t = 0 ∧ U = 2 ^ signer r (i / 3)))
    h (by omega) (fun _ _ _ _ e ⟨⟨⟨m, u⟩, v⟩, w, m', t, U, x, y⟩ => ⟨⟨⟨m, e.bits u⟩, v⟩, w, m', t, U, e.grows.wired x, y⟩) fun y hy d m e h1 _ => ?_) fun parts d ⟨h1, e1, l1, r1⟩ => ?_
  · have := sideOf_mem ha ho hside hy
    have bl := sideOf_below hside hy
    have fit : ∀ {x t : ℕ}, x < t → x * placesIn p side s + placesIn p side s ≤ t * placesIn p side s := fun h =>
      (Nat.succ_mul ..).symm.trans_le (Nat.mul_le_mul_right _ h)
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
      exact .ret ⟨h1, .refl _, ⟨⟨_, e.bits ⟨lv _ (List.getElem_mem hi'), out.1, out.2.2⟩⟩, by nlinarith [this.2]⟩, rfl,
        _, _, _, e.grows.wired ⟨out.1, rfl, rfl⟩, fit bl, fun z => (mk.dithers z i hi').1.2⟩
    | Carried x y =>
      obtain ⟨z, hz, hi', gv, lv⟩ : ∃ z, (lists l.carried.val)[side]! = z ∧ ∃ hi' : i < z.length,
          (∃ U, Given c.P z[i] .Bit (tally o side true * placesIn p side s) 0 U ∧ (side = 0 → U = 2 ^ signer r (i / 3))) ∧ Live c z[i] := by
        have live : ∀ z ∈ lists l.carried.val, ∀ w ∈ z, Live c w := fun z hz => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz; exact al.carried v hv
        rw [c1] at live ⊢
        rcases hside with rfl | rfl
        · have hi' : i < a.length := by simp only [if_true] at hi; rw [c2, if_pos ⟨this.1, hi.2⟩]; exact hi.1
          exact ⟨a, rfl, hi', ⟨_, c3 i hi', fun _ => rfl⟩, live a (by simp) _ (List.getElem_mem _)⟩
        · have hi' : i < b.length := by rw [c4, if_pos this.1]; simpa using hi
          exact ⟨b, rfl, hi', ⟨_, c5 _ (List.getElem_mem _), by simp⟩, live b (by simp) _ (List.getElem_mem _)⟩
      simp only [hz]
      refine then_spec (item_here d hi') fun _ _ ⟨u, v⟩ => ?_
      obtain ⟨U, gv, eU⟩ := gv
      subst u v
      exact .ret ⟨h1, .refl _, ⟨⟨_, e.bits ⟨lv, gv.1.1, gv.1.2.1.trans_le (Nat.zero_le _)⟩⟩, by nlinarith [this.2]⟩, rfl,
        _, _, _, e.grows.wired gv.1, fit bl, fun z => ⟨rfl, eU z⟩⟩
  have all : ∀ x ∈ parts, ((∃ m, Bits m d x.1) ∧ x.2.1 < 2 ^ 32) ∧ x.2.2 = placesIn p side s ∧
      ∃ m t U, Wired d.P x.1 .Bit m t U ∧ x.2.1 + x.2.2 ≤ m ∧ (side = 0 → t = 0 ∧ U = 2 ^ signer r (i / 3)) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact r1 j (l1 ▸ hj) hj
  have sum : (parts.map (·.2.2)).sum = lanes p o side s := by
    rw [List.sum_eq_card_nsmul _ (placesIn p side s) (by simpa using fun a b c h => (all _ h).2.1)]; simp [l1, len, lanes]
  have k0 := lanes_pos ha hs side
  refine spec_mono (concat_ok W h1 sum (by omega) (fun x hx => (all x hx).1) k0 fun x hx => let ⟨_, _, _, a, b, _⟩ := (all x hx).2.2; a.1.2.2 ▸ b)
    fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), e1.trans u.2.1, u.2.2.1, fun z => owned_of (u.2.2.2.2 _ (hr.signer_lt (by simp [z] at hi; omega))
      (by rintro rfl; simp at sum; omega) fun x hx => ?_)⟩
  obtain ⟨_, _, _, a, -, b⟩ := (all x hx).2.2
  exact ⟨a.2.1.trans (b z).1, a.2.2.trans (b z).2⟩

theorem ties_ok {m : Masks} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (hs : s < p.slots.val)
    (hl : Lower c.P p o r s l) (al : Alive c l) (hm : l.masks = some m) (h : St ⟨p, r, j₀, B⟩ (room p) c n) (hn : n + 40 * room p < 2 ^ 31) :
    ties p o r s l m c ⦃ _t c' => St ⟨p, r, j₀, fun j => B j + 2 * room p⟩ (room p) c' (n + 40 * room p) ∧ Ext c c' ⦄ := by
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
  rw [u, v]
  refine then_spec (count_ok W h (hl.dithers.2 0 (by omega)).1.1) fun _ _ ⟨u, v⟩ => ?_
  rw [u, v]
  refine then_spec (given_ok W h (by omega) (.inr (.inl rfl)) (by norm_num) (lanes_pos ha hs 1)) fun side c1 ⟨h1, e1, l1, g1⟩ => ?_
  refine then_spec (tie_ok W h1 (by omega) l1 g1.1.1) fun tie c2 ⟨h2, e2, t1, t2⟩ => ?_
  refine then_spec (factors_ok W h2 (by omega)) fun f c3 ⟨h3, e3, k, f1, f2⟩ => ?_
  have e := e1.trans (e2.trans e3)
  have sv : Serve c3 (lanes p o 0 s) f := f1 ▸ ⟨List.ne_nil_of_length_pos ((Nat.zero_le _).trans_lt (e3.grows.tie _ t1.1).1), f2⟩
  rw [forM_eq, bind_assoc]
  refine then_spec (owners_ok _ (·.1) (4 * room p) (2 * room p) j₀ _ (fun _ _ _ => True) h3 (by omega)
    (by simpa [listed] using List.nodup_range.filter _) (fun x => by rw [List.zipIdx_eq_nil_iff] at x; simp [x] at len; omega) (fun _ _ _ _ _ _ => trivial)
    fun j hj d q j₁ B' hj₁ ed h4 hq => ?_) fun _ c4 ⟨h4, e4, _⟩ => by rw [pure_bind]; exact .ret ⟨h4.mono (by omega), e.trans e4⟩
  have hj' : j.2 < T p := by have := List.snd_lt_of_mem_zipIdx hj; omega
  have sj : j.1 = signer r j.2 := by
    obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hj); rw [← b, signer_eq]
  have pj : Prep ⟨p, r, j₀, B⟩ j.1 := h.2.signer (List.fst_mem_of_mem_zipIdx hj)
  have j32 := hr.signer_lt hj'
  have e' := e.trans ed
  have stays : ∀ {k d d'} {x : Wire × ℕ}, Ext d d' → ((Live d x.1 ∧ IsWire d.P x.1.val .Bit k) ∧ Owned j.1 d x.1) ∧ x.2 ≤ 2 ^ 15 →
      ((Live d' x.1 ∧ IsWire d'.P x.1.val .Bit k) ∧ Owned j.1 d' x.1) ∧ x.2 ≤ 2 ^ 15 :=
    fun e a => ⟨⟨⟨e.live a.1.1.1, e.grows.isWire a.1.1.2⟩, ExtJ.owned e a.1.2⟩, a.2⟩
  refine then_spec (range_ok 3 (room p + 385) _ (fun _ (x : Wire × ℕ) c => ((Live c x.1 ∧ IsWire c.P x.1.val .Bit (lanes p o 0 s)) ∧ Owned j.1 c x.1) ∧
    x.2 ≤ 2 ^ 15) h4 (by omega) (fun _ _ _ _ => stays) fun i hi d1 q1 e1 h5 hq1 => then_spec (ofAttempts_ok W ha hr ho hs (.inl rfl)
      (by simp [ex]; omega) ((e'.trans e1).grows.lower hl) ((e'.trans e1).alive al) h5 hq1) fun w d2 a => .ret ⟨a.1, a.2.1,
        ⟨⟨a.2.2.1.1, a.2.2.1.2.1⟩, by have := a.2.2.2 rfl; rwa [show (3 * j.2 + i) / 3 = j.2 by omega, ← sj] at this⟩,
        Nat.pow_le_pow_right (by norm_num) (by omega)⟩) fun u d1 ⟨h5, e5, l5, r5⟩ => ?_
  refine then_spec (range_ok 4 0 _ (fun _ (x : Wire × ℕ) c => ((Live c x.1 ∧ IsWire c.P x.1.val .Bit (lanes p o 1 s)) ∧ Owned j.1 c x.1) ∧
    x.2 ≤ 2 ^ 15) h5 (by omega) (fun _ _ _ _ => stays) fun i hi d2 q1 e1 h6 _ => then_spec (item_here d2 (by omega)) fun w d3 a => ?_)
    fun u' d2 ⟨h6, e6, l6, r6⟩ => ?_
  · obtain ⟨rfl, rfl⟩ := a
    have x := hl.dithers.2 (4 * j.2 + i) (by omega)
    rw [show (4 * j.2 + i) / 4 = j.2 by omega] at x
    exact .ret ⟨h6, .refl _, stays (e'.trans (e5.trans e1)) ⟨⟨⟨al.dithers _ (List.getElem_mem _), x.1.1⟩, sj ▸ owned_source j32 x⟩,
      Nat.pow_le_pow_right (by norm_num) (by omega)⟩⟩
  refine then_spec (item_here d2 (by omega)) fun x _ ⟨a, b⟩ => ?_
  rw [a, b]
  obtain ⟨p1, p2⟩ := m2 j.2 (by omega)
  obtain ⟨a1, b1⟩ := weighed_facts (a := 8) p1 (by simp at w0 ⊢; omega)
  obtain ⟨a2, b2⟩ := weighed_facts (a := 16) p2 (by simp at w2 ⊢; omega)
  have lv := al.pieces m hm _ (List.getElem_mem (by omega : j.2 < m.pieces.val.length))
  have of : ∀ {k} {y : Wire × ℕ}, Live c y.1 → y.2 ≤ 2 ^ 15 ∧ (Source c.P y.1 .Bit k (own (signer r j.2)) ∨ Input c.P y.1 (signer r j.2) k) →
      ((Live c y.1 ∧ IsWire c.P y.1.val .Bit k) ∧ Owned j.1 c y.1) ∧ y.2 ≤ 2 ^ 15 := fun l a =>
    ⟨⟨⟨l, a.2.elim (·.1.1) (·.1.1)⟩, sj ▸ a.2.elim (owned_source j32) (owned_of ·.1)⟩, a.1⟩
  have mem : ∀ {l : List (Wire × ℕ)} {Q : Wire × ℕ → Prop}, (∀ i (h : i < l.length), Q l[i]) → ∀ x ∈ l, Q x := fun h x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact h i hi
  have hjm : j.2 < m.pieces.val.length := by omega
  have r5' := mem (Q := fun x => ((Live d1 x.1 ∧ IsWire d1.P x.1.val .Bit (lanes p o 0 s)) ∧ Owned j.1 d1 x.1) ∧ x.2 ≤ 2 ^ 15) r5
  have r6' := mem (Q := fun x => ((Live d2 x.1 ∧ IsWire d2.P x.1.val .Bit (lanes p o 1 s)) ∧ Owned j.1 d2 x.1) ∧ x.2 ≤ 2 ^ 15) r6
  have all1 : ∀ y ∈ u ++ weighed (m.pieces.val[j.2]'hjm).1 8, ((Live d2 y.1 ∧ IsWire d2.P y.1.val .Bit (lanes p o 0 s)) ∧ Owned j.1 d2 y.1) ∧ y.2 ≤ 2 ^ 15 :=
    fun y hy => (List.mem_append.1 hy).elim (fun a => stays e6 (r5' y a))
    fun a => stays (e'.trans (e5.trans e6)) (of (lv _ (List.mem_append_left _ (b1 y a))) (weighed_more p1 (by simp at w0 ⊢; omega) (by omega) y a))
  have all2 : ∀ y ∈ u' ++ weighed (m.pieces.val[j.2]'hjm).2 16, ((Live d2 y.1 ∧ IsWire d2.P y.1.val .Bit (lanes p o 1 s)) ∧ Owned j.1 d2 y.1) ∧ y.2 ≤ 2 ^ 15 :=
    fun y hy => (List.mem_append.1 hy).elim (r6' y)
    fun a => stays (e'.trans (e5.trans e6)) (of (lv _ (List.mem_append_right _ (b2 y a))) (weighed_more p2 (by simp at w2 ⊢; omega) (by omega) y a))
  refine then_spec (numbers_ok W h6 (by simp; omega) (fun y hy => (all1 y hy).1) (ExtJ.serve (ed.trans (e5.trans e6)) sv) pj
    (small_sum (fun y hy => (all1 y hy).2) (by simp; omega))) fun _ d3 ⟨h7, e7⟩ => ?_
  refine spec_mono (numbers_ok W h7 (by simp; omega) (fun y hy => (stays e7 (all2 y hy)).1)
    (ExtJ.serve (e3.trans (ed.trans (e5.trans (e6.trans e7)))) (t2 _ (by decide))) pj (small_sum (fun y hy => (all2 y hy).2) (by simp; omega)))
    fun ⟨_, _⟩ u => ⟨(St.more u.1 (by dsimp only at hj₁ ⊢; omega) fun i => ?_).mono (by simp; omega), e5.trans (e6.trans (e7.trans u.2)), trivial⟩
  by_cases x : i = j.1
  · subst x; simp; omega
  · simp [x]

theorem upper_ok {known : ℕ} (ha : Accepts p terms preparers o) (ho : attempts o ≤ 64) (hr : IsRoles p r) (hs : s < p.slots.val)
    (hl : Lower c.P p o r s l) (al : Alive c l) (hk : known ≤ latest c.P) (kt : known ≤ Dp.t) (tc : Dp.t + 12 ≤ Sl.cap)
    (h : St ⟨p, r, j₀, B⟩ (room p) c n) (hn : n + 750 * room p < 2 ^ 31) :
    upper p o r known s l c ⦃ x c' => St ⟨p, r, j₀, fun j => B j + 2 * room p⟩ (room p) c' (n + 750 * room p) ∧ ExtJ (fun _ => True) c c' ∧
      (x.2 ≤ latest c'.P + 1 ∧ x.2 ≤ Dp.t + 13) ∧ c'.P.lines.val ≠ [] ⦄ := by
  have hp := ha.1
  obtain ⟨hM, -⟩ := hp.room hs
  obtain ⟨n0, n1⟩ := lanes_le hp ho hs
  have hT := hp.T_le
  have hd := hp.digits
  have d0 := hl.dithers.1
  have kn := hk.trans (h.latest_le hM (by omega))
  have k0 := lanes_pos ha hs 1
  have S := steady (g := ⟨p, r, j₀, fun j => B j + 2 * room p⟩) W n1 k0
  have kp : keeps p ≤ 28 ∧ keeps p = 4 + p.middle.val + p.middle.val / 2 := by unfold keeps; omega
  unfold upper
  refine then_spec (P := fun (_ : Option Ties) d => St ⟨p, r, j₀, fun j => B j + 2 * room p⟩ (room p) d (n + 40 * room p) ∧ Ext c d) ?_
    fun t c1 ⟨h1, e1⟩ => ?_
  · cases hm : l.masks with
    | none => exact .ret ⟨(St.more h le_rfl fun _ => Nat.le_add_right ..).mono (by omega), .refl _⟩
    | some m =>
      simp only [Option.mapM_some]
      exact map_spec (ties_ok W ha ho hr hs hl al hm h (by omega)) fun t d u => u
  refine then_spec (item_here c1 (by omega)) fun _ _ ⟨u, v⟩ => ?_
  subst u v
  refine then_spec (count_ok W h1 (e1.grows.isWire (hl.dithers.2 0 (by omega)).1.1)) fun _ _ ⟨u, v⟩ => ?_
  subst u v
  have : p.middle.val * (24 * room p) ≤ 16 * (24 * room p) := by gcongr; omega
  refine then_spec (times_each _ (24 * room p) _ (fun (u : Public) c => IsShown c.P u.val .Bit (lanes p o 1 s) ∧ (shown c.P u.val).given = true ∧
    (shown c.P u.val).ready.val = known) h1 (by omega) (fun _ _ _ e a => ⟨e.grows.isShown a.1, (e.grows.shown _ a.1.1).2 ▸ a.2⟩) fun d m _ a b =>
      spec_mono (given_public_ok W a (by omega) (by omega)) fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), u.2⟩) fun j c2 ⟨h2, e2, l2, r2⟩ => ?_
  have : keeps p * (room p + 385) ≤ 28 * (room p + 385) := by gcongr; omega
  refine then_spec (range_ok _ (room p + 385) _ (fun _ w c => Bits (lanes p o 1 s) c w) h2 (by omega) (fun _ _ _ _ e a => e.bits a)
    fun i hi d q e a b => weaken (ofAttempts_ok W ha hr ho hs (.inr rfl) (by simpa) ((e1.trans (e2.trans e)).grows.lower hl)
      ((e1.trans (e2.trans e)).alive al) a b) fun _ _ u => ⟨u.1, u.2.1, u.2.2.1⟩) fun core c3 ⟨h3, e3, l3, r3⟩ => ?_
  have cb : ∀ w ∈ core, Bits (lanes p o 1 s) c3 w := fun w hw => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact r3 i hi
  have yl : ((core.drop 4).take p.middle.val).length = p.middle.val := by simp; omega
  have : 4 * p.middle.val * (room p + 8 + 2) ≤ 4 * 16 * (room p + 8 + 2) := by gcongr; omega
  refine then_spec (carry_half (gradedJ W (fun _ => True) n1 k0) (·.P.lines.val ≠ []) (fun t a b x y z => weaken (keep_ok W n1 k0 t a (by simpa using b)
    (by simp) (by simpa using ⟨x, y⟩) (by simpa using z)) fun _ _ u => u.2.2.2) _ _ j h3 (by rw [yl]; omega) (by omega) (t := Dp.t) (by rw [yl]; omega)
    (by rw [yl]; simp; omega) (by omega)
    (fun w hw => cb w ((List.mem_append.1 hw).elim (fun a => List.mem_of_mem_drop (List.mem_of_mem_take a)) List.mem_of_mem_drop))
    fun u hu => ⟨⟨Proof.ExtJ.pubs e3 ⟨(r2 u hu).1, (r2 u hu).2.2.trans_le (hk.trans (e1.trans e2).grows.latest)⟩,
      by rw [(e3.grows.shown _ (r2 u hu).1.1).2, (r2 u hu).2.2]; exact kt⟩, trivial⟩) fun carry c4 ⟨h4, e4, r4, q4⟩ => ?_
  rw [yl] at h4 r4
  replace r4 := r4.up (u := Dp.t + 8) (by omega)
  have e := (e1.trans (e2.trans e3)).any.trans e4
  refine then_spec (range_ok 4 0 _ (fun _ (x : List Wire) c => x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, BitsAt (Dp.t + 8) (lanes p o 1 s) c w) h4 (by omega)
    (fun _ _ _ _ e a => ⟨a.1, a.2.1, fun w hw => e.bits (a.2.2 w hw)⟩) fun i hi d q ed a _ => ?_) fun columns c5 ⟨h5, e5, l5, r5⟩ => ?_
  · refine then_spec (item_here d (by omega)) fun x _ ⟨u, v⟩ => ?_
    subst u v
    refine then_spec (range_ok (T p) 0 _ (fun _ w c => Bits (lanes p o 1 s) c w) a (by omega) (fun _ _ _ _ e a => e.bits a)
      fun k hk d2 q1 e1 h6 _ => spec_mono (item_here d2 (by omega)) fun ⟨w, d3⟩ a => ⟨a.2 ▸ h6, a.2 ▸ .refl _, a.1 ▸ a.2 ▸
        (e.trans (ed.trans e1).any).bits (Source.bits (al.dithers _ (List.getElem_mem _)) (hl.dithers.2 _ _))⟩) fun us d2 ⟨h6, e6, l6, r6⟩ => ?_
    refine .ret ⟨h6.mono (by omega), e6, by simp; split <;> simp <;> omega, by simp, fun w hw => ?_⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact ((e4.trans (ed.trans e6).any).bits (r3 _ _)).up (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (r6 i hi).up (by omega)
    · split at hw <;> simp at hw; exact hw ▸ (ed.trans e6).bits r4
  have all : ∀ x ∈ columns, x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, BitsAt (Dp.t + 8) (lanes p o 1 s) c5 w := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact r5 i hi
  have : 5 * weight columns * (room p + 8 + 1) ≤ 5 * 44 * (room p + 8 + 1) := by
    have := weight_le columns 11 fun x hx => (all x hx).1
    gcongr; omega
  refine then_spec (add_graded S columns h5 (by omega) (by omega) (by omega) fun x hx => (all x hx).2) fun w c6 ⟨h6, e6, l6, r6⟩ => ?_
  rw [l5] at r6
  refine then_spec (range_ok 4 1 _ (fun i t c => ∃ h : i < w.length, Output c.P w[i] (lanes p o 1 s) ∧ t = (node c.P w[i].val).ready.val + 1 ∧ t ≤ Dp.t + 13) h6
    (by omega) (fun _ _ _ _ e ⟨a, b, d⟩ => ⟨a, e.grows.output b, e.grows.ready b.1.1 ▸ d⟩) fun i hi d q ed a b => ?_)
    fun ready c7 ⟨h7, e7, l7, r7⟩ => ?_
  · refine then_spec (item_here d (by omega)) fun x _ ⟨u, v⟩ => ?_
    subst u v
    refine then_spec (letI : Dp := ⟨Dp.t + 8 + 4, by omega⟩; output_ok W a b (ed.bits (r6 _ (List.getElem_mem _)))) fun _ d2 ⟨a2, e2, o2⟩ => ?_
    refine then_spec (ready_ok W a2 o2.1.1) fun _ _ ⟨u, v⟩ => ?_
    subst u v
    have := o2.2.2.trans (a2.latest_le hM b)
    have : room p ≤ 112128 := Nat.div_le_self ..
    unfold after; rw [if_pos (by omega)]
    exact .ret ⟨a2, e2, by omega, o2, rfl, Nat.succ_le_succ ((ed.trans e2).bits (r6 _ (List.getElem_mem _))).ready⟩
  refine .ret ⟨h7.mono (by omega), e.trans (e5.trans (e6.trans e7)).any, ⟨Batch.Build.most_le fun x hx => ?_, Batch.Build.most_le fun x hx => ?_⟩, ExtJ.lined (e5.trans (e6.trans e7)) q4⟩ <;>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx <;> obtain ⟨_, a, b⟩ := r7 i hi <;> have := a.2.2 <;> omega

end Refine.NunatakCores.Proof.Pass
