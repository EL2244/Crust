import Refine.Serac.Statement.Passes
import Refine.Serac.Proof.Passes.Blocks
import Refine.Serac.Proof.Joined.AttemptsPlan
/-! # The engine takes the program of attempts -/
noncomputable section
namespace Refine.Serac.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open Refine.SeedEngine.Batch.Build (word vec word_val card calls_holds closes_holds)
open Refine.NunatakCores (Serves lists keeps placesIn latest word32 setOf' panelIn signer)
open Refine.NunatakCores.Proof (mapM_spec then_spec map_spec weaken plain_own signer_eq item_here replies_le foldr_max setOf'_lt begun begun_built begun_ok)
open Refine.NunatakCores.Proof.Pass
open Refine.Serac.Proof.Joined (lanesRoom room_facts cutFor rolesFor)
open Refine.Serac.Attempts (lanes carries)
open nunatak_cores.circuit (Builder)
open nunatak_cores.layout (Slot)
open nunatak_cores.profile (Roles)
variable {p : profile.Profile} {r : Roles} {l : List Bool} {c : Builder} {n count : ℕ}

/-- Slot s, with no round after 200. -/
abbrev slotAt (s : ℕ) : Sl := ⟨s, 200, by omega⟩
/-- The state in some slot, where each dealer has b numbers at most. -/
def Some (p : profile.Profile) (r : Roles) (b : ℕ) (c : Builder) (n : ℕ) : Prop := ∃ s, @St (slotAt s) ⟨p.cores, r, 0, fun _ => b⟩ (lanesRoom p) c n
theorem Some.mono {b b' n'} (h : Some p r b c n) (eb : b ≤ b') (en : n ≤ n') : Some p r b' c n' :=
  let ⟨s, a⟩ := h; ⟨s, letI := slotAt s; (a.more le_rfl fun _ => eb).mono en⟩
theorem slots_ok {α β : Type} {b : ℕ} (J : ℕ → Prop) (l : List α) (K t : ℕ) (f : α → NunatakCores.Build β) (R : α → β → Builder → Prop)
    (h : Some p r b c n) (hn : n + l.length * K < 2 ^ 31) (lasts : ∀ a b c c', ExtJ J c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ d m b', ExtJ J c d → Some p r b' d m → m + K < 2 ^ 31 → f a d ⦃ x c' => Some p r (b' + t) c' (m + K) ∧ ExtJ J d c' ∧ R a x c' ⦄) :
    l.mapM f c ⦃ out c' => Some p r (b + l.length * t) c' (n + l.length * K) ∧ ExtJ J c c' ∧ List.Forall₂ (R · · c') l out ⦄ := by
  refine mapM_spec l f (fun pre out d => Some p r (b + pre.length * t) d (n + pre.length * K) ∧ ExtJ J c d ∧
    List.Forall₂ (R · · d) pre out) c ⟨by simpa using h, (Ext.refl c).any, .nil⟩ ?_
  rintro pre a post out d e ⟨h1, h2, h3⟩
  have : (pre.length + 1) * K ≤ l.length * K := Nat.mul_le_mul_right _ (by simp [e])
  refine spec_mono (hs a (by simp [e]) d _ _ h2 h1 (by rw [Nat.add_mul] at this; omega)) ?_
  rintro ⟨x, c'⟩ ⟨u, v, w⟩
  exact ⟨by simpa [Nat.add_mul, Nat.add_assoc] using u, h2.trans v, List.rel_append (h3.imp fun _ _ => lasts _ _ _ _ v) (.cons w .nil)⟩
theorem turn_some (W : Words64) {b s : ℕ} (h : Some p r b c n) (hn : n + 1 < 2 ^ 31) (hs : s < slots p) :
    NunatakCores.Build.turn s c ⦃ _a c' => @St (slotAt s) ⟨p.cores, r, 0, fun _ => b⟩ (lanesRoom p) c' (n + 1) ∧ Ext c c' ⦄ := by
  obtain ⟨s', h⟩ := h
  letI := slotAt s'
  letI : Dp := ⟨1, le_rfl⟩
  exact turn_ok W h hn hs
/-- The wires of slot s before the cut. -/
def Stocked (c : Builder) (p : profile.Profile) (l : List Bool) (s : ℕ) (x : Slot) : Prop := letI := slotAt s; Att.Low p l s x ∧
  (∀ y ∈ Attempts.origins l, Fills c p.cores x (placesIn p.cores 1 s) y) ∧ ∀ w ∈ x.dithers.val, BitsAt 94 (lanes p.cores l s) c w
theorem Stocked.later {J c' s x} (h : Stocked c p l s x) (e : ExtJ J c c') : Stocked c' p l s x :=
  letI := slotAt s; ⟨h.1, fun y m => (h.2.1 y m).later e, fun w m => e.bits (h.2.2 w m)⟩
variable (W : Words64) (h : Row p) (hc : 1 ≤ count ∧ count ≤ 128 ∧ l.length = count * stages p)
include W h hc
theorem lower_passes {b s} (hs : s < slots p) (hS : Chosen p r.signers.val) (a : Some p r b c n) (hn : n + 7090 * lanesRoom p < 2 ^ 31) :
    Attempts.lower p.cores r l s c ⦃ x c' => Some p r (b + lanesRoom p) c' (n + 7090 * lanesRoom p) ∧ Ext c c' ∧ Stocked c' p l s x ⦄ := by
  letI := slotAt s
  letI : Dp := ⟨94, by omega⟩
  have z := h.sizes
  have σ := h.stages
  have hl : l.length ≤ 128 * stages p := hc.2.2 ▸ Nat.mul_le_mul_right _ hc.2.1
  have big : l.length ≤ 384 := hl.trans (Nat.mul_le_mul_left _ σ.2)
  obtain ⟨hM, -, hk, g0, g1⟩ := room_facts h hs hl
  have kp := (Att.keeps_facts h).2
  have k0 : ∀ b, l.count b * placesIn p.cores 1 s ≤ lanesRoom p := fun b => (Nat.mul_le_mul_right _ List.count_le_length).trans hk
  have pos : 0 < lanes p.cores l s := Nat.mul_pos (hc.2.2 ▸ Nat.mul_pos hc.1 σ.1) (by omega)
  suffices m : Attempts.lower p.cores r l s c ⦃ x c' => St ⟨p.cores, r, 0, fun _ => b + lanesRoom p⟩ (lanesRoom p) c' (n + 7090 * lanesRoom p) ∧
      Ext c c' ∧ (∀ y ∈ x.blocks, keeps p.cores ≤ y.kept.val.length ∧ ∀ w ∈ y.kept.val, BitsAt 94 (l.count false * placesIn p.cores 1 s) c' w) ∧
      (∀ w ∈ (lists x.carried.val)[1]!, BitsAt 94 (l.count true * placesIn p.cores 1 s) c' w) ∧ ∀ w ∈ x.dithers.val, BitsAt 94 (lanes p.cores l s) c' w ⦄ by
    obtain ⟨⟨x, c'⟩, e, u1, u2, u3, u4, u5⟩ := spec_imp_exists m
    have lo := Att.lower_low h hs e
    refine NunatakCores.Proof.spec_of_eq e ⟨⟨s, u1⟩, u2, lo, ?_, u5⟩
    rintro (y | ⟨y, z⟩) hy
    · have lt := Att.new_lt (by omega) hy
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (lo.2.2.2.1.2 (by omega))
      exact ⟨z, hz, (u3 z hz).1, _, lt, (u3 z hz).2⟩
    · have lt := Att.carried_lt (by omega) hy
      exact ⟨by rw [lo.2.2.2.2.2.1, if_pos (by omega)], _, lt, u4⟩
  set M := lanesRoom p
  unfold Attempts.lower
  refine then_spec (turn_some W a (by omega) hs) fun _ c1 ⟨a1, e1⟩ => ?_
  refine then_spec (P := fun (x : Option nunatak_cores.layout.Fresh) d => St ⟨p.cores, r, 0, fun _ => b + M⟩ M d (n + 1 + 7000 * M) ∧ Ext c1 d ∧
    ∀ y ∈ x, keeps p.cores ≤ y.kept.val.length ∧ ∀ w ∈ y.kept.val, BitsAt 94 (l.count false * placesIn p.cores 1 s) d w) ?_
    fun blocks c2 ⟨a2, e2, r2⟩ => ?_
  · split
    · exact map_spec (fresh_passes W a1 hM hs (by show 94 ≤ 200; omega) ⟨‹_›, List.count_le_length.trans big⟩ ⟨g0, g1⟩ (k0 _) (by omega))
        fun y d u => ⟨u.1, u.2.1, by rintro _ ⟨⟩; exact ⟨u.2.2.1.ge, u.2.2.2⟩⟩
    · exact .ret ⟨(a1.more le_rfl fun _ => Nat.le_add_right ..).mono (by omega), .refl _, by simp⟩
  have := k0 true
  refine then_spec (P := fun (x : List seed_engine.program.Wire) d => St ⟨p.cores, r, 0, fun _ => b + M⟩ M d (n + 7015 * M) ∧ Ext c2 d ∧
    x.length ≤ 13 ∧ ∀ w ∈ x, BitsAt 94 (l.count true * placesIn p.cores 1 s) d w) ?_ fun old c3 ⟨a3, e3, l3, r3⟩ => ?_
  · split
    · exact weaken (times_ok _ _ (fun w c => BitsAt 94 (l.count true * placesIn p.cores 1 s) c w) (M + 1) 13 (14 * M) a2 kp (by omega) (by omega)
        (fun _ _ _ e a => e.bits a) fun d m _ a b => weaken (given_ok W a (by omega) (.inl rfl) (by norm_num) (Nat.mul_pos ‹_› (by omega)))
          fun _ _ u => ⟨u.1.mono (by omega), u.2.1, u.2.2.1, u.2.2.2.1.1, by rw [u.2.2.2.1.2.1]; omega⟩) fun _ _ u => ⟨u.1.mono (by omega), u.2.1, by omega, u.2.2.2⟩
    · exact .ret ⟨a2.mono (by omega), .refl _, by simp, by simp⟩
  have : 4 * (p.cores.f.val + 1) * (2 * lanes p.cores l s + 3) ≤ 36 * (2 * M + 3) := Nat.mul_le_mul (by simp only [f] at z; omega) (by omega)
  refine then_spec (range_ok _ (2 * lanes p.cores l s + 3) _ (fun _ w c => BitsAt 94 (lanes p.cores l s) c w) a3 (by omega) (fun _ _ _ _ e a => e.bits a) fun i hi d m _ a b => ?_)
    fun u c4 ⟨a4, e4, l4, r4⟩ => ?_
  · have : i / 4 < (listed r.signers.val).length := by rw [hS.length]; simp only [f] at z; omega
    have m : signer r (i / 4) ∈ listed r.signers.val := signer_eq this ▸ List.getElem_mem _
    exact weaken (source_ok W a b (.inl rfl) (plain_own (NunatakCores.Proof.listed_small m)) pos (a.2.own (a.2.signer m)))
      fun _ _ u => ⟨u.1, u.2.1, Source.bits u.2.2.1 u.2.2.2⟩
  have v1 := NunatakCores.Proof.vec_val (l := old) (by omega)
  refine .ret ⟨a4.mono (by omega), e1.trans (e2.trans (e3.trans e4)), fun y hy => ⟨(r2 y hy).1, fun w hw => (e3.trans e4).bits ((r2 y hy).2 w hw)⟩,
    fun w hw => e4.bits (r3 w (by simpa [lists, v1] using hw)), fun w hw => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (NunatakCores.Proof.mem_vec hw)
  exact r4 i hi
theorem upper_passes {x : Slot} {b s} (hs : s < slots p) (a : Some p r b c n) (lo : Stocked c p l s x) (hk : Joined.cutAt l ≤ latest c.P)
    (hn : n + 731 * lanesRoom p < 2 ^ 31) : Attempts.upper p.cores (Attempts.parts p count l) (Joined.cutAt l) s x c ⦃ y c' =>
      Some p r (b + 0) c' (n + 731 * lanesRoom p) ∧ ExtJ (fun _ => True) c c' ∧ c'.P.lines.val ≠ [] ∧ y.2 ≤ latest c'.P + 1 ∧ y.2 ≤ 107 ⦄ := by
  letI := slotAt s
  letI : Dp := ⟨106, by omega⟩
  have ca : Joined.cutAt l ≤ 2 := by unfold Joined.cutAt; split <;> omega
  have z := h.sizes
  have σ := h.stages
  obtain ⟨hM, -, hk', g0, g1⟩ := room_facts (l := l) h hs (hc.2.2 ▸ Nat.mul_le_mul_right _ hc.2.1)
  have pl := Att.placesIn_le p s
  have bf := Att.block_facts h
  have fl : (Attempts.parts p count l).flatMap (·.drop 1) = Attempts.origins l := by
    rw [List.flatMap_map]; exact Att.chunks_flat _ _ _ (by rw [Att.origins_length, hc.2.2])
  obtain ⟨⟨-, c0, -, -, -, -, d0⟩, fills, dith⟩ := lo
  set M := lanesRoom p
  unfold Attempts.upper
  refine then_spec (turn_some W a (by omega) hs) fun _ c1 ⟨a1, e1⟩ => ?_
  refine then_spec (top_passes W a1 hM (Att.numbered h hc.2.1 hc.2.2) (places := placesIn p.cores 1 s) (k := lanes p.cores l s)
    ⟨by simp [c0, NunatakCores.bare, nats, word_val (show placesIn p.cores 1 s < 2 ^ 32 by omega)], by omega, by omega⟩
    ⟨by rw [fl, Att.origins_length]; rfl, hk'⟩ (Nat.mul_pos (hc.2.2 ▸ Nat.mul_pos hc.1 σ.1) (by omega)) (fun y hy => (fills y (fl ▸ hy)).later e1)
    ⟨d0, fun w hw => e1.bits (dith w hw)⟩ (hk.trans e1.grows.latest) (by omega) (by show 106 ≤ 200; omega) (by omega)) fun y c2 ⟨a2, e2, q2, lw, rw'⟩ => ?_
  refine then_spec (range_ok 4 1 _ (fun _ t c => t ≤ latest c.P + 1 ∧ t ≤ 107) a2 (by omega) (fun _ _ _ _ e a => ⟨a.1.trans (Nat.succ_le_succ e.grows.latest), a.2⟩)
    fun i hi d q ed a b => ?_) fun ready c3 ⟨a3, e3, l3, r3⟩ => .ret ⟨⟨s, a3.mono (by omega)⟩, e1.any.trans (e2.trans e3.any), ExtJ.lined e3 q2,
      Batch.Build.most_le fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (r3 i hi).1,
      Batch.Build.most_le fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (r3 i hi).2⟩
  refine then_spec (item_here d (by omega)) fun x _ ⟨u, v⟩ => ?_
  subst u v
  refine then_spec (output_ok W a b (ed.bits (rw' _ (List.getElem_mem _)))) fun _ d2 ⟨a2, e2, o2⟩ => ?_
  refine then_spec (ready_ok W a2 o2.1.1) fun _ _ ⟨u, v⟩ => ?_
  subst u v
  have := o2.2.2.trans (a2.latest_le hM b)
  have : M ≤ 207360 := Nat.div_le_self ..
  unfold NunatakCores.Build.after; rw [if_pos (by omega)]
  exact .ret ⟨a2, e2, Nat.succ_le_succ o2.2.2, Nat.succ_le_succ ((ed.trans e2).bits (rw' _ (List.getElem_mem _))).ready⟩
theorem calls_passes (hS : Chosen p r.signers.val) (a : Some p r 0 c 1) : Attempts.calls p r count l c ⦃ _L c' =>
    (∃ n, Some p r (2 ^ 20) c' n) ∧ ExtJ (fun _ => True) c c' ∧ c'.P.lines.val ≠ [] ⦄ := by
  have z := h.sizes
  have zf := h.fields
  obtain ⟨hM, hκ, -⟩ := room_facts (l := l) (s := 0) h (by omega) (hc.2.2 ▸ Nat.mul_le_mul_right _ hc.2.1)
  have hR : lanesRoom p ≤ 207360 := Nat.div_le_self ..
  have mul : ∀ k, slots p * (k * lanesRoom p) = k * (slots p * lanesRoom p) := fun k => by ring
  have ca : 0 < Joined.cutAt l ∧ Joined.cutAt l ≤ 2 := by unfold Joined.cutAt; split <;> omega
  letI : Dp := ⟨1, le_rfl⟩
  unfold Attempts.calls
  dsimp only
  refine then_spec (slots_ok (fun _ => False) _ (7090 * lanesRoom p) (lanesRoom p) _ (fun s x c => Stocked c p l s x) a (by rw [List.length_range, mul]; omega)
    (fun _ _ _ _ e a => a.later e) fun s hs d m b _ a hm => lower_passes W h hc (List.mem_range.1 hs) hS a hm) fun low c1 ⟨a1, e1, r1⟩ => ?_
  rw [List.length_range, mul] at a1
  have l1 : low.length = slots p := by simpa using r1.length_eq.symm
  have pw : 2 ^ (p.cores.cell_bits.val - 5) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have v1 : (cutFor p).kept.val = kept p := word_val (by omega)
  have v2 : (cutFor p).offset.val = _ := Batch.Build.set_val (by omega)
  obtain ⟨s1, a1⟩ := a1.mono (b' := 207360) (n' := 7090 * 207360 + 1) (by omega) (by omega)
  refine then_spec (letI := slotAt s1; cut_ok W a1 (t := Joined.cutAt l) (y := cutFor p) (by show _ ≤ 200; omega) (by omega) ca.1 rfl ⟨by simp [cutFor],
    Dvd.intro_left _ rfl, by omega, v1 ▸ z.2.2.2.2.2.2.2.2.2.2.2.1, by show p.cores.cell_bits.val ≤ 13; omega, by omega⟩ (by omega) (by omega))
    fun df c2 ⟨a2, e2, d1, d2, _⟩ => ?_
  have kl : Joined.cutAt l ≤ latest c2.P := by have := replies_le d2; rwa [d2.2.2.2, d1.2.2.2.2.2] at this
  refine then_spec (slots_ok (fun _ => True) low.zipIdx (731 * lanesRoom p) 0 _ (fun _ (y : Slot × ℕ) d => d.P.lines.val ≠ [] ∧ y.2 ≤ latest d.P + 1 ∧ y.2 ≤ 107)
    ⟨s1, a2⟩ (by rw [List.length_zipIdx, l1, mul]; omega) (fun _ _ _ _ e a => ⟨e.lined a.1, a.2.1.trans (Nat.succ_le_succ e.grows.latest), a.2.2⟩)
    fun x hx d m b e a hm => ?_) fun high c3 ⟨a3, e3, r3⟩ => ?_
  · obtain ⟨hs, ex⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
    have y := (List.forall₂_iff_get.1 r1).2 x.2 (by simpa using l1 ▸ hs) hs
    simp only [List.get_eq_getElem, List.getElem_range, ex] at y
    exact upper_passes W h hc (l1 ▸ hs) a (y.later (e2.any.trans e)) (kl.trans e.grows.latest) hm
  rw [List.length_zipIdx, l1, mul] at a3
  have l3 : 0 < high.length := by have := r3.length_eq; simp at this; omega
  replace r3 := NunatakCores.Proof.forall₂_out (Q := fun y : Slot × ℕ => c3.P.lines.val ≠ [] ∧ y.2 ≤ latest c3.P + 1 ∧ y.2 ≤ 107) r3 fun _ _ a => a
  rw [foldr_max]
  generalize el : max (Batch.Build.most (high.map (·.2))) _ = last
  have l0 : 0 < last := el ▸ Nat.lt_of_lt_of_le (Nat.succ_pos _) (le_max_right ..)
  have ll : last ≤ latest c3.P + 1 := el ▸ max_le (Batch.Build.most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (r3 y hy).2.1) (Nat.succ_le_succ (kl.trans e3.grows.latest))
  have lb : last ≤ 107 := el ▸ max_le (Batch.Build.most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (r3 y hy).2.2) (Nat.succ_le_succ (ca.2.trans (by norm_num)))
  refine then_spec (turn_some W a3 (by omega) (by omega)) fun _ c4 ⟨a4, e4⟩ => ?_
  letI := slotAt 0
  refine then_spec (P := fun g e => g = c4 ∧ e = c4) (.ret ⟨rfl, rfl⟩) fun _ _ ⟨u, v⟩ => ?_
  rw [u, v, show c4.wide = word32 r.preparers.val from a4.2.sets.2.1.trans (Batch.Build.set_eq rfl)]
  generalize eu : (if p.kind = .First then listed r.signers.val else []) = all
  have la : all.length ≤ 5 ∧ ∀ v ∈ all, v ∈ listed r.signers.val := by
    subst eu; split
    · exact ⟨hS.length ▸ (h.first ‹_›).2.2.2, fun _ => id⟩
    · simp
  have : all.length * (48 * lanesRoom p) ≤ 5 * (48 * lanesRoom p) := Nat.mul_le_mul_right _ la.1
  refine then_spec (list_ok _ (48 * lanesRoom p) _ (fun _ _ _ => True) a4 (by omega) (fun _ _ _ _ _ _ => trivial) fun v hv d m e a b => ?_)
    fun tags c5 ⟨a5, e5, _⟩ => .ret ⟨⟨_, Some.mono ⟨0, a5⟩ (by omega) le_rfl⟩, (Ext.trans e1 e2).any.trans (e3.trans (e4.trans e5).any),
      ExtJ.lined (e4.trans e5) (r3 _ (List.getElem_mem l3)).1⟩
  have := (e4.trans e).grows.latest
  have pv := a.2.signer (la.2 v hv)
  refine then_spec (loose_ok W a (by show _ ≤ 200; omega) rfl (by omega) (by omega) (.inr rfl) a.2.all.1 hc.1 l0 pv a.2.all) fun x d1 ⟨a1, f1, _⟩ => ?_
  have := f1.grows.latest
  exact then_spec (loose_ok W a1 (by show _ ≤ 200; omega) rfl (by omega) (by omega) (.inl rfl) a.2.all.1 hc.1 l0 pv a.2.all) fun y d2 ⟨a2, f2, _⟩ =>
    .ret ⟨a2.mono (by omega), f1.trans f2, trivial⟩

omit W h hc
/-- A panel from a list without repeats has its size. -/
theorem panelIn_card {o : List ℕ} (nd : o.Nodup) {t size : ℕ} (i : ℕ) (ht : 0 < t ∧ t ≤ o.length) (hs : size ≤ o.length) :
    (panelIn o t size i).card = size ∧ ∀ j ∈ panelIn o t size i, j ∈ o := by
  have idx : ∀ k, (if k < o.length - t then k else o.length - t + (k - (o.length - t) + i) % t) < o.length := fun k => by
    have := Nat.mod_lt (k - (o.length - t) + i) ht.1
    split <;> omega
  refine ⟨?_, fun j hj => ?_⟩
  · rw [panelIn, Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy e
    dsimp only at e
    rw [getElem!_pos o _ (idx _), getElem!_pos o _ (idx _)] at e
    have e := nd.getElem_inj_iff.1 e
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    split at e <;> split at e <;> try omega
    have := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' i (show _ ≡ _ [MOD t] from Nat.add_left_cancel e))
      (show _ < t by omega) (show _ < t by omega)
    omega
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    rw [getElem!_pos o _ (idx k)]; exact List.getElem_mem _

theorem attempts_passes (W : Words64) {p t} (hp : Row p) (ht : Valid t) (hv : Serves t p.cores) {S A : U32} (hS : Chosen p S.val)
    (hA : A.val = everyone p) {τ names} (hτ : τ < T p) (h0 : names.val ≠ []) (hn : Attempts.Sized p names) :
    ∃ a, Attempts.program p t S A τ (lists names.val) = .ok (.Ok a) := by
  have z := hp.sizes
  have big : slots p = 1 ∨ 3 * f p < N p := (by decide : ∀ l ∈ allRows, l[3]! = 1 ∨ 3 * l[2]! < l[1]!) _ hp.mem
  obtain ⟨ol, om⟩ := Att.order_facts hp hS τ
  have nd : (order p S.val τ).Nodup := List.nodup_append.2 ⟨List.nodup_range.filter _, List.nodup_rotate.2 (listed_nodup _), fun a ha b hb e => by
    subst e
    have := (List.mem_filter.1 ha).2; have := (List.mem_filter.1 (List.mem_rotate.1 hb)).2; simp_all⟩
  have no : nats (rolesFor p S A τ).order.val = order p S.val τ := by
    rw [show (rolesFor p S A τ).order.val = (order p S.val τ).map word from NunatakCores.Proof.vec_val (by simp; omega), nats, List.map_map]
    exact (List.map_congr_left fun j hj => word_val (by have := om j hj; omega)).trans (List.map_id _)
  have mA : members A.val = Finset.range (N p) := Finset.ext fun j => by simp [mem_members, hA, everyone]; omega
  have lt : A.val < 2 ^ N p := by have := Nat.two_pow_pos (N p); rw [hA, everyone]; omega
  have cp : card A = N p := by rw [card, mA, Finset.card_range]
  have crew : Crew p.cores (rolesFor p S A τ) := ⟨by show 2 * f p < card A; omega,
    ⟨ne_zero_of (by show 0 < (members S.val).card; rw [hS.1]; omega), fun j hj => by show j ∈ members A.val; rw [mA, Finset.mem_range]; exact hS.lt hj⟩,
    ⟨no ▸ nd, fun j hj => by show j ∈ members A.val; rw [mA, Finset.mem_range]; exact om j (no ▸ hj)⟩,
    Att.deals hp (by rw [← nats_length, no, ol]) fun j hj => om _ (no ▸ List.mem_map_of_mem hj)⟩
  obtain ⟨pc, pm⟩ := panelIn_card nd (t := T p) (size := f p + 1) (f p) (by omega) (by omega)
  have small : ∀ j ∈ panelIn (order p S.val τ) (T p) (f p + 1) (f p), j < 32 := fun j hj => by have := om j (pm j hj); omega
  have v := Batch.Build.set_val (setOf'_lt small)
  obtain ⟨tn, tf, ts⟩ := hv
  have ln : (lists names.val).length = names.val.length := by simp [lists]
  have e1 : t.f.val = f p := congrArg (·.val) tf
  have sg : Batch.Build.Within S A ∧ t.f.val < card S := ⟨within_of crew.signers.2, by rw [card, hS.1]; omega⟩
  set P₀ := Serac.Proof.crew p A (word32 (setOf' (panelIn (order p S.val τ) (T p) (f p + 1) (f p)))) S with hP₀
  have ok : (Batch.Build.new t P₀).refused = false := by
    simp only [Batch.Build.new, Bool.not_eq_false', decide_eq_true_iff, P₀]
    have e2 : t.slots.val = slots p := congrArg (·.val) ts
    refine ⟨by simpa [tn] using lt, by simp, Nat.and_self _, ?_, by omega, ?_, by omega, by by_cases o : slots p = 1 <;> simp [o, e2, cp, show t.n.val = N p from congrArg (·.val) tn]⟩
    · split
      · exact sg.1
      refine within_of ?_
      rw [v, members_setOf small, mA]; exact fun j hj => Finset.mem_range.2 (om j (pm j hj))
    · split
      · exact sg.2
      rw [card, v, members_setOf small, pc]; omega
  obtain ⟨⟨L, c⟩, e, ⟨n, s, st⟩, ex, q⟩ := spec_imp_exists (calls_passes W hp (r := rolesFor p S A τ) (l := carries (lists names.val))
    (c := ⟨begun p.sealed t P₀ S, A⟩) ⟨List.length_pos_iff.2 h0, hn.1, (Att.carries_at hn).1⟩ hS
    ⟨0, ⟨⟨⟨1, le_rfl, begun_built ht (one_slot ts ..)⟩, by simp [begun, Batch.Build.new]⟩, by simp [latest, begun, Batch.Build.new]⟩,
      @Fine.mk (slotAt 0) _ _ ⟨hp.cores, crew, z.2.2.2.2.2.2.2.1⟩ (begun_ok ok fun _ => sg) ⟨ts, tn, tf⟩ ⟨rfl, rfl, rfl⟩
        (by simp [begun, Batch.Build.new]) (by simp [begun, Batch.Build.new]) (by simp [load, begun, Batch.Build.new]) rfl
        (((Deep.new t P₀).mono (Nat.zero_le _)).of rfl rfl rfl rfl) (by simp [begun, Batch.Build.new]) rfl
        ⟨by simp [begun, Batch.Build.new], by simp [begun, Batch.Build.new]⟩ (by simp [Bundled, begun, Batch.Build.new])⟩)
  letI := slotAt s
  obtain ⟨k, -, bt⟩ := st.1.1.1
  have fo : c.program.plan.parties.folds = decide (slots p = 1) := by rw [ex.1.fixed.2]; rfl
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (finish_all bt st.2.ok (by
      by_cases one : slots p = 1
      · exact .inl ⟨by rw [show c.program.plan.terms.slots = _ from st.2.terms.1]; exact one, st.2.deep.mono (by show 200 ≤ _; omega)⟩
      · exact .inr ⟨by rw [fo]; simpa using one, st.2.deep.mono (by show 200 ≤ 240; omega)⟩) ⟨st.2.ties.2, fun x => by
    have := st.2.ties.1; rw [show c.P.numbers.val = [] from x] at this; exact List.length_eq_zero_iff.1 (by simpa using this)⟩ q st.2.load st.2.plain (st.2.bundled.unmixed bt.sound st.2.early))
  refine ⟨(L, P), ?_⟩
  rw [Attempts.program, if_pos ⟨hS, hA, hτ, ⟨tn, tf, ts⟩, by rw [← List.length_pos_iff, ln]; exact List.length_pos_iff.2 h0⟩]
  simp only [blank_eq W p ht, ← hP₀, bind_tc_ok, ln]
  refine (congrArg (· >>= _) e).trans ?_
  rw [bind_tc_ok]
  refine (congrArg (· >>= _) (closes_holds W _ k bt).1).trans ?_
  rw [bind_tc_ok, hP]; rfl

end Refine.Serac.Proof.Pass
