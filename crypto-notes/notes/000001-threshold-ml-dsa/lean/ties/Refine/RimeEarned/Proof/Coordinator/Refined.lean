import Refine.RimeEarned.Proof.Coordinator.Base
import Refine.RimeEarned.Proof.Pack
/-! # Refined -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

def keptOf (ρ : Row) (b : Bytes) : Option (List Bool) := takeBits ρ.K (b.take (bitsLen ρ.K))
def valuesOf (ρ : Row) (b : Bytes) (j : ℕ) : Option (List ℕ) :=
  ρ.decB (part b (bitsLen ρ.K + ρ.lenB * (((keptOf ρ b).getD []).take j).count true) ρ.lenB)
def added (ρ : Row) (v : List ℕ) (a : Attempt) : Attempt :=
  { a with S' := (List.range ρ.nR).map fun i => (a.S'[i]! + v[i]!) % ρ.L'' }
def after (ρ : Row) (f : ℕ → Option Attempt) (b : Bytes) (j : ℕ) : Option Attempt :=
  if ((keptOf ρ b).getD [])[j]! then (f j).map (added ρ ((valuesOf ρ b j).getD [])) else none

theorem add_refined_spec (h : IsGroup gx g) (b : Slice U8) (hb : b.val.length = g.ρ.lenB) {o a} (r : Option.Rel (IsAttempt φ g.ρ) o a) :
    coordinator.add_refined gx b o ⦃ z => (z.1 = true ↔ (g.ρ.decB (bytes b.val)).isSome) ∧ ∃ a', Option.Rel (IsAttempt φ g.ρ) z.2 a' ∧
      (z.1 = true → a' = a.map (added g.ρ ((g.ρ.decB (bytes b.val)).getD []))) ⦄ := by
  have := h.row.sizes.L''; have hf := h.row.fine
  unfold coordinator.add_refined
  refine spec_bind (take_fine_spec h.row b hb) fun y hy => ?_
  rcases gives_must hy with ⟨v, S, rfl, e, hv⟩ | ⟨_, rfl, e⟩ <;> rw [e]
  · cases r with
    | none => exact (spec_ok _).2 ⟨by simp, _, .none, fun _ => rfl⟩
    | @some p a r =>
      have lv : v.val.length = g.ρ.nR := by rw [← nats_length, hv, (of_decode e).1.1]
      have lp : p.sum.val.length = g.ρ.nR := by rw [← nats_length, r.sum.1, r.sum.2.1]
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine spec_bind (add_mod_spec v.deref gx.row.fine p.sum.slice (by show p.sum.val.length ≤ _; simp [lv, lp]) (by omega)) fun z ⟨z1, z2⟩ =>
        (spec_ok _).2 ⟨by simp, some (added g.ρ S a), .some ⟨r.index, r.offset, r.places, ⟨?_, by simp [added], fun e he => ?_⟩, r.pick⟩, fun _ => rfl⟩
      · refine nats_ext (z1.trans lp) fun i hi => (z2 i (lp ▸ hi)).trans ?_
        rw [hf, ← hv, ← r.sum.1, nats_get _ (by omega), nats_get _ (by omega), deref_val]; rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
        exact Nat.mod_lt _ (by omega)
  · exact (spec_ok _).2 ⟨by simp, _, r, by simp⟩

theorem count_take (l : List Bool) {k : ℕ} (h : k < l.length) : (l.take (k + 1)).count true = (l.take k).count true + if l[k]! then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append, getElem!_pos l k h]
  cases l[k] <;> simp
theorem take_refined_spec (h : IsGroup gx g) (u : coordinator.Session) {f} (hu : Plays φ g.ρ u.attempts.val f) (named : Slice Bool)
    (hn : named.val.length = g.ρ.K) (b : Slice U8) : coordinator.Session.take_refined u gx named b ⦃ z =>
      z.2 = { u with attempts := z.2.attempts } ∧ (z.1 = true ↔ ∃ y ∈ keptOf g.ρ (bytes b.val),
        b.val.length = bitsLen g.ρ.K + g.ρ.lenB * y.count true ∧ ∀ j < g.ρ.K, y[j]! → named.val[j]! ∧ (valuesOf g.ρ (bytes b.val) j).isSome) ∧
      ∃ f', Plays φ g.ρ z.2.attempts.val f' ∧ (z.1 = true → ∀ j < g.ρ.K, f' j = after g.ρ f (bytes b.val) j) ⦄ := by
  have big := usize_big; have sz := h.row.sizes; have ⟨_, _⟩ := sz.K; have ⟨_, _⟩ := sz.len; have hk := h.row.k
  unfold coordinator.Session.take_refined
  refine spec_bind (fine_len_spec h.row) fun len hlen => spec_bind (bits_len_spec _) fun n hn' => ?_
  rw [hk] at hn'
  step as ⟨head, hh⟩
  have hh : head.val = min n.val b.val.length := by rw [hh]; simp [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  refine spec_bind (slice_to b head (by omega)) fun s hs => spec_bind (take_bits_spec s _) fun r hr => ?_
  have es : bytes s.val = (bytes b.val).take (bitsLen g.ρ.K) := by rw [hs, hh, hn', ← List.take_take, List.take_length, bytes_take]
  rw [es, hk] at hr
  rcases gives_must hr with ⟨kept, y, rfl, e, rfl⟩ | ⟨_, rfl, e⟩
  swap
  · exact (spec_ok _).2 ⟨rfl, by simp [keptOf, e], f, hu, by simp⟩
  replace e : keptOf g.ρ (bytes b.val) = some kept.val := e
  have ⟨lk, lb⟩ := takeBits_length e
  have eh : head.val = bitsLen g.ρ.K := by simp at lb; omega
  have b43 : bitsLen g.ρ.K ≤ 43 := by unfold bitsLen; omega
  refine spec_bind (ones_spec _) fun c hc => ?_
  rw [deref_val] at hc
  have cle : kept.val.count true ≤ g.ρ.K := lk ▸ List.count_le_length
  have : g.ρ.lenB * kept.val.count true ≤ 256 * 129 := Nat.mul_le_mul ‹_› (by omega)
  refine spec_bind (Usize.mul_spec (x := len) (y := c) (by rw [hlen, hc]; omega)) fun i4 h4 => ?_
  refine spec_bind (Usize.add_spec (x := head) (y := i4) (by rw [h4, hlen, hc]; omega)) fun i5 h5 => ?_
  rw [h4, hlen, hc, eh] at h5
  split <;> rename_i d
  · exact (spec_ok _).2 ⟨rfl, by simp only [e, Option.mem_def, Option.some.injEq, exists_eq_left', Bool.false_eq_true, false_iff]; exact fun z => bne_val.1 d (by rw [slen, h5, z.1]),
      f, hu, by simp⟩
  have lb : b.val.length = bitsLen g.ρ.K + g.ρ.lenB * kept.val.count true := by rw [← h5, ← slen]; exact not_not.1 (mt bne_val.2 d)
  simp only [e, Option.mem_def, Option.some.injEq, exists_eq_left', lb, true_and]
  unfold coordinator.Session.take_refined_loop
  refine index_loop _ (fun k (s : coordinator.Session × Usize × Bool) => s.1 = { u with attempts := s.1.attempts } ∧
    s.2.1.val = bitsLen g.ρ.K + g.ρ.lenB * (kept.val.take k).count true ∧
    (s.2.2 = true ↔ ∀ j < k, kept.val[j]! → named.val[j]! ∧ (valuesOf g.ρ (bytes b.val) j).isSome) ∧
    ∃ f', Plays φ g.ρ s.1.attempts.val f' ∧ (∀ j, k ≤ j → f' j = f j) ∧ (s.2.2 = true → ∀ j < k, f' j = after g.ρ f (bytes b.val) j))
    _ _ _ _ (by simp) ⟨rfl, by simpa using eh, by simp, f, hu, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨w, pos, fine⟩ hj e' ⟨i1, i2, i3, f', i4, i5, i6⟩
    dsimp only at i1 i2 i3 i4 i6
    have ct := count_take kept.val (show j.val < kept.val.length by omega)
    have cl : (kept.val.take (j.val + 1)).count true ≤ kept.val.count true := (List.take_sublist _ _).count_le _
    have lw := i4.1
    have more {Q : ℕ → Prop} : (∀ i < j.val + 1, Q i) ↔ (∀ i < j.val, Q i) ∧ Q j.val := Nat.forall_lt_succ_right
    have upd (a : Option Attempt) {p : Prop} (hp : p → fine = true ∧ a = after g.ρ f (bytes b.val) j.val) :
        (∀ i, j.val + 1 ≤ i → Function.update f' j.val a i = f i) ∧
        (p → ∀ i < j.val + 1, Function.update f' j.val a i = after g.ρ f (bytes b.val) i) :=
      ⟨fun i hi => by rw [Function.update_of_ne (by omega), i5 i (by omega)], fun c => more.2
        ⟨fun i hi => by rw [Function.update_of_ne (by omega), i6 (hp c).1 i hi], by rw [Function.update_self, (hp c).2]⟩⟩
    unfold coordinator.Session.take_refined_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (vec_index kept j (by omega)) fun k hk' => ?_
    rw [← hk'] at ct
    split <;> rename_i d
    · rw [if_pos d] at ct
      have le : g.ρ.lenB * (kept.val.take (j.val + 1)).count true ≤ g.ρ.lenB * kept.val.count true := Nat.mul_le_mul_left _ cl
      rw [ct, Nat.mul_succ] at le
      refine spec_bind (slice_index named j (by omega)) fun nm hnm => ?_
      have fin (w' : coordinator.Session) (b3 : Bool) (j1 : w' = { u with attempts := w'.attempts })
          (j2 : b3 = true ↔ named.val[j.val]! ∧ (valuesOf g.ρ (bytes b.val) j.val).isSome) (a : Option Attempt)
          (j3 : Plays φ g.ρ w'.attempts.val (Function.update f' j.val a)) (j4 : b3 = true → a = after g.ρ f (bytes b.val) j.val) :
          (do let at1 ← pos + len; ok (cont (it', w', at1, fine && b3)) : Result (ControlFlow (Span × coordinator.Session × Usize × Bool)
            (Bool × coordinator.Session))) ⦃ r => ∃ s : coordinator.Session × Usize × Bool, r = cont (it', s) ∧ s.1 = { u with attempts := s.1.attempts } ∧
            s.2.1.val = bitsLen g.ρ.K + g.ρ.lenB * (kept.val.take (j.val + 1)).count true ∧
            (s.2.2 = true ↔ ∀ i < j.val + 1, kept.val[i]! → named.val[i]! ∧ (valuesOf g.ρ (bytes b.val) i).isSome) ∧
            ∃ f'', Plays φ g.ρ s.1.attempts.val f'' ∧ (∀ i, j.val + 1 ≤ i → f'' i = f i) ∧
              (s.2.2 = true → ∀ i < j.val + 1, f'' i = after g.ρ f (bytes b.val) i) ⦄ :=
        spec_bind (Usize.add_spec (x := pos) (y := len) (by omega)) fun at1 h1 => (spec_ok _).2 ⟨_, rfl, j1, by rw [ct]; dsimp only; rw [h1, i2, hlen]; ring,
          by rw [more, ← i3, ← hk', Bool.and_eq_true, j2]; simp [d], _, j3,
          upd a fun c => by rw [Bool.and_eq_true] at c; exact ⟨c.1, j4 c.2⟩⟩
      split <;> rename_i d'
      · simp only [bind_assoc]
        refine spec_bind (Usize.add_spec (x := pos) (y := len) (by omega)) fun i37 h37 => ?_
        refine spec_bind (slice_part b pos i37 g.ρ.lenB (by omega) (by omega)) fun s hs => ?_
        have ev : g.ρ.decB (bytes s.val) = valuesOf g.ρ (bytes b.val) j.val := by rw [hs, bytes_part, valuesOf, e, i2]; rfl
        refine spec_bind (vec_index_mut w.attempts j (by omega)) ?_
        rintro ⟨o, back⟩ ⟨ho, hb⟩
        simp only [uncurry_apply_pair, bind_assoc]
        refine spec_bind (add_refined_spec h s (by rw [hs, part_length _ _ _ (by omega)]) (ho ▸ i4.2 j.val (by omega))) ?_
        rintro ⟨b4, o2⟩ ⟨k1, a', k2, k3⟩
        simp only [uncurry_apply_pair, bind_tc_ok]
        rw [ev] at k1 k3
        refine fin _ _ (by rw [i1]) (by rw [← hnm, k1]; simp [d']) a' (by show Plays _ _ (back o2).val _; rw [hb]; exact i4.set (by omega) k2) fun c => ?_
        rw [k3 c, after, e, Option.getD_some, ← hk', if_pos d, i5 _ le_rfl]
      · simp only [bind_tc_ok, uncurry_apply_pair]
        exact fin w false i1 (by rw [← hnm]; simp [d']) (f' j.val) (by simpa using i4) (by simp)
    · rw [if_neg d] at ct
      refine spec_bind (vec_index_mut w.attempts j (by omega)) ?_
      rintro ⟨o, back⟩ ⟨-, hb⟩
      refine (spec_ok _).2 ⟨_, rfl, by rw [i1], by rw [ct]; exact i2, by rw [more, ← i3, ← hk']; simp [d], _,
        by show Plays _ _ (back none).val _; rw [hb]; exact i4.set (by omega) .none, upd none fun c => ⟨c, ?_⟩⟩
      rw [after, e, Option.getD_some, ← hk', if_neg d]
  · rintro it it' ⟨w, pos, fine⟩ e' ⟨i1, -, i3, f', i4, -, i6⟩
    unfold coordinator.Session.take_refined_loop.body
    simp only [e', bind_tc_ok]
    rw [hk] at i3 i6
    exact (spec_ok _).2 ⟨_, rfl, i1, i3, f', i4, i6⟩

/-- The attempts after the replies l. -/
def sofar (ρ : Row) (f : ℕ → Option Attempt) (l : List Bytes) (j : ℕ) : Option Attempt :=
  if ∀ b ∈ l, ((keptOf ρ b).getD [])[j]! then (f j).map fun a =>
    { a with S' := (List.range ρ.nR).map fun i => (l.map fun b => ((valuesOf ρ b j).getD [])[i]!).sum % ρ.L'' } else none
theorem sofar_concat (f : ℕ → Option Attempt) (l : List Bytes) (b : Bytes) (j : ℕ) : sofar ρ f (l ++ [b]) j = after ρ (sofar ρ f l) b j := by
  unfold after sofar
  simp only [List.forall_mem_append, List.forall_mem_singleton]
  by_cases c : ((keptOf ρ b).getD [])[j]! = true
  · by_cases d : ∀ b ∈ l, ((keptOf ρ b).getD [])[j]! = true
    · rw [if_pos ⟨d, c⟩, if_pos c, if_pos d, Option.map_map]
      congr 1; funext a
      simp only [Function.comp, added, Attempt.mk.injEq, true_and, and_true]
      refine List.map_congr_left fun i hi => ?_
      rw [getElem!_pos (List.map _ _) i (by simpa using hi)]; simp
    · rw [if_neg fun z => d z.1, if_pos c, if_neg d]; rfl
  · rw [if_neg fun z => c z.2, if_neg c]

theorem refined_spec (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (v) :
    coordinator.Session.refined u y v ⦃ (Gives (IsDesk φ s F) · (t.refined s (owned v.val))) ⦄ := by
  have ⟨_, _⟩ := h.row.sizes.T
  unfold coordinator.Session.refined Desk.refined
  simp only [takes_eq, owned_length]
  refine spec_bind (advance_at h hu .Refine .Ready v.len (st := .refine) (m := v.val.length) rfl (by simp)) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro _ _ - ⟨⟨st, lv⟩, rfl⟩
  have rk : t.stage.rank = 2 := by rw [st]; rfl
  refine bodies_bind hu v lv (fun _ => passed_on _) fun o lo => ?_
  have pl := hu.attempts rk.ge
  refine spec_bind (playing_spec _) fun named hn => ?_
  replace hn := hn.trans pl.playing
  let P (l : ℕ) : Prop := ∃ y ∈ keptOf s.ρ (owned o.val)[l - 1]!, (owned o.val)[l - 1]!.length = bitsLen s.ρ.K + s.ρ.lenB * y.count true ∧
    ∀ j < s.ρ.K, y[j]! → (t.attempts j).isSome ∧ (valuesOf s.ρ (owned o.val)[l - 1]! j).isSome
  let I (k : ℕ) (z : coordinator.Session × Usize) : Prop := z.1 = { u with stage := .Ready, attempts := z.1.attempts } ∧ z.2.val = least P k ∧
    ∃ f, Plays φ s.ρ z.1.attempts.val f ∧ (z.2.val = 0 → ∀ j < s.ρ.K, f j = sofar s.ρ t.attempts ((owned o.val).take k) j)
  refine spec_bind (Pₘ := I s.ρ.T) ?_ ?_
  · unfold coordinator.Session.refined_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, rfl, _, pl, fun _ j _ => ?_⟩ ?_ ?_
    · have z := hu.zero st j
      simp only [sofar]
      cases e : t.attempts j with
      | none => simp
      | some a => have := z a e; cases a; simp_all
    · rintro l it it' ⟨w, f⟩ hl e ⟨i1, i2, f', i3, i4⟩
      have hl : l.val < o.val.length := by simpa using hl
      dsimp only at i1 i2 i3 i4
      unfold coordinator.Session.refined_loop.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (vec_index o l hl) fun c hc => ?_
      have ec : (owned o.val)[l.val]! = bytes c.val := by rw [owned_get _ hl, hc]
      refine spec_bind (take_refined_spec h.group w i3 named.deref (by simp [hn]) c.deref) ?_
      rintro ⟨fine, w'⟩ ⟨j1, j2, f'', j3, j4⟩
      simp only [uncurry_apply_pair]
      dsimp only at j1 j2 j3 j4
      have k1 : w' = { u with stage := .Ready, attempts := w'.attempts } := by rw [j1, i1]
      have k2 : fine = true ↔ P (l.val + 1) := by
        simp only [P, Nat.add_sub_cancel, ec, j2, deref_val, bytes_length]
        refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j hj => ?_
        rw [hn, getElem!_pos (List.map _ _) j (by simpa using hj)]; simp
      split <;> rename_i d
      · refine (spec_ok _).2 ⟨_, rfl, k1, least_keep i2 (.inr (k2.1 d)), f'', j3, fun z j hj => ?_⟩
        rw [List.take_succ_eq_append_getElem (by rwa [owned_length]), sofar_concat, j4 d j hj, ← getElem!_pos (owned o.val) _ (by rwa [owned_length]),
          ec, deref_val, after, after, i4 z j hj]
      split <;> rename_i d'
      · refine note_spec l (by omega) i2 d' (fun z => d (k2.2 z)) (fun f => cont (it', w', f)) fun f hf => ⟨_, rfl, k1, hf, f'', j3, fun z => ?_⟩
        exact absurd (k2.2 (least_eq_zero.1 (hf ▸ z) _ (by omega) le_rfl)) d
      · exact (spec_ok _).2 ⟨_, rfl, k1, least_keep i2 (.inl d'), f'', j3, fun z => absurd (zero_of z) d'⟩
    · rintro it it' z e hI
      unfold coordinator.Session.refined_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lo] using hI⟩
  rintro ⟨w, f⟩ ⟨i1, i2, f', i3, i4⟩
  simp only [uncurry_apply_pair]
  dsimp only at i1 i2 i3 i4
  refine fits_bind _ (by rw [i1]; exact hu.party) f i2 (fun _ => passed_on _) fun all _ => (spec_ok _).2 ?_
  rw [List.take_of_length_le (by rw [owned_length, lo])] at i4
  rw [i1]
  have rd := hu.rounds.2
  exact ⟨hu.fd, rfl, hu.set, hu.signers, hu.seed, ⟨hu.rounds.1, by simp [Stage.rank, st] at rd ⊢; omega⟩, hu.asks, hu.echoes,
    ⟨hu.commits.1, fun _ => hu.commits.2 (by omega)⟩, ⟨hu.list.1, hu.listed (by omega)⟩, hu.vw, ⟨hu.sums.1, fun _ => hu.sums.2 (by omega)⟩,
    ⟨hu.low.1, fun _ => hu.low.2 rk.ge⟩, ⟨hu.high.1, by simp [Stage.rank]⟩, by simp [Stage.rank], fun _ => i3.congr (i4 all), hu.ctx, hu.msg,
    hu.asked, ⟨hu.last.1, hu.last.2.1, hu.last.2.2.1, by simp [Stage.Asking]⟩, by simp⟩
end Refine.RimeEarned.Co
