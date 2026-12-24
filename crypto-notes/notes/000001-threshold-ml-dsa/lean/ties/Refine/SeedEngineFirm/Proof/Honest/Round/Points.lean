import Refine.SeedEngineFirm.Proof.Honest.Round.Plane
import Refine.SeedEngineFirm.Proof.Honest.Round.Summed
/-! # Bundles, bare places and places on bits of a run -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngineFirm.Proof hiding mem_members
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
variable {aes : Cipher} {P : Plan} {k : ℕ → keys.Keys} {r i a c s U d p : ℕ} {setup g label : Bytes} {seed : ℕ → Bytes} {z : ℕ → Member}
  {ws : ℕ → List Vec} {l : Load} {e : ℕ → Vec} {ring : Batch.Ring} {R : Type} [CommRing R] {y : ℕ → Vec} {v : Vec}

theorem Lens.curve (L : Lens P ring R) (hv : v.Has ring c) (a : Shared P ring c s U d y v) (i : ℕ) :
    Batch.OnCurve L.pt (L.sl s) U d (fun j => L.at' (y j) i) (L.at' v i) := by
  obtain ⟨a1, a2⟩ := L.shared _ _ _ _ _ _ a
  by_cases hi : i < c
  · exact a2 i hi
  · exact (OnCurve.zero ..).congr (fun j hj => (List.getD_eq_default _ _ ((a1 j hj).1.trans_le (not_lt.1 hi))).symm)
      (List.getD_eq_default _ _ (((L.has ..).1 hv).2.trans_le (not_lt.1 hi))).symm
theorem Lens.indicator (L : Lens P ring R) {σ : ℕ × ℕ} (hσ : σ.1 + σ.2 ≤ P.terms.slots.val) {a u : ℕ} (ha : a ∈ Ico σ.1 (σ.1 + σ.2))
    (hu : u ∈ Ico σ.1 (σ.1 + σ.2)) : Batch.OnCurve L.pt (L.sl u) U (σ.2 - 1) (fun j => L.ρ (indicatorAt P.terms σ j a)) (if a = u then 1 else 0) := by
  have none : members 0 = ∅ := by ext; simp [mem_members]
  have I : (Ico σ.1 (σ.1 + σ.2)).filter (some · ≠ some a) = (Ico σ.1 (σ.1 + σ.2)).erase a := by ext; simp [and_comm]
  have := (OnCurve.prod ((Ico σ.1 (σ.1 + σ.2)).erase a) fun t _ => OnCurve.line L.pt (L.sl u) U (L.sl t) 1).mul_right
    (Ring.inverse (∏ t ∈ (Ico σ.1 (σ.1 + σ.2)).erase a, (L.sl a - L.sl t)))
  rw [card_erase_of_mem ha, Nat.card_Ico, Nat.add_sub_cancel_left] at this
  refine this.congr (fun j _ => by simp only [indicatorAt, L.mul, L.inv, L.zeros, none, prod_empty, mul_one, I]; rfl) ?_
  simp only [mul_one]
  split
  · subst u
    exact Ring.mul_inverse_cancel _ (IsUnit.prod_iff.2 fun t ht => L.slots _ ((mem_Ico.1 ha).2.trans_le hσ) _
      ((mem_Ico.1 (mem_of_mem_erase ht)).2.trans_le hσ) (ne_of_mem_erase ht).symm)
  · rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm ‹_›, hu⟩) (sub_self _), zero_mul]
theorem Lens.indicator_in (L : Lens P ring R) (σ j a) : L.ρ (indicatorAt P.terms σ j a) ∈ L.S := by
  obtain ⟨x, y, w⟩ := L.mem
  simp only [indicatorAt, L.mul, L.inv, L.zeros]
  exact mul_mem (mul_mem (prod_mem fun _ _ => sub_mem (x _) (y _)) (prod_mem fun _ _ => sub_mem (x _) (x _)))
    (w _ (mul_mem (prod_mem fun _ _ => sub_mem (y _) (y _)) (prod_mem fun _ _ => sub_mem (y _) (x _))))
theorem lanes_at {S : List (ℕ × ℕ × ℕ)} {f : ℕ × ℕ × ℕ → List R} (hf : ∀ a ∈ S, (f a).length = (step P a.1).count.val) {n : ℕ} (hn : n < S.length)
    {t : ℕ} (ht : t < (step P S[n].1).count.val) :
    ((S.filter (·.2.1 = S[n].2.1)).flatMap f).getD (Vectors.lanesOf P (S.take n) S[n].2.1 + t) 0 = (f S[n]).getD t 0 := by
  have cut : S = S.take n ++ S[n] :: S.drop (n + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  have len : (((S.take n).filter (·.2.1 = S[n].2.1)).flatMap f).length = Vectors.lanesOf P (S.take n) S[n].2.1 := by
    rw [List.length_flatMap, Vectors.lanesOf]
    exact congrArg _ (List.map_congr_left fun a ha => hf a (List.mem_of_mem_take (List.mem_of_mem_filter ha)))
  have own := hf _ (List.getElem_mem hn)
  generalize S[n] = x at *
  conv_lhs => enter [1, 2, 2]; rw [cut]
  rw [List.filter_append, List.filter_cons_of_pos (by simp), List.flatMap_append, List.flatMap_cons, List.getD_append_right _ _ _ _ (by omega), len,
    Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (own ▸ ht)]
theorem masked_form {x : ℕ → Vec} {t : Step} (h : t.form.isSome) (u : Vec) : masked x t u = masked x t .none := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 h
  simp only [masked, e, Option.elim_some]
theorem worth_lone (kind : (step P p).kind = .Kept ∨ (step P p).kind = .Open) (form : (step P p).form.isSome) (parts : (step P p).parts.val = [])
    (w : Worth P z p v) : Shared P (step P p).ring (step P p).count.val (step P p).slot.val (step P p).senders.val (decoded P (step P p))
      (fun j => masked (z j).mem.points (step P p) .none) v := by
  simp only [Worth, if_pos kind, parts, List.foldl_nil, masked_form form] at w
  obtain ⟨_, _, a, -, rfl⟩ := w
  exact a
theorem Plane.opens (L : Plane P ring R) {n a : ℕ} {u : Vec} {f : ℕ → R} (hu : u.Has ring n) (val : ∀ i, L.Val (f i))
    (sum : ∀ i < c, L.at' v i = ∑ b ∈ range L.D, L.z ^ b * f (b * c + i)) (le : a + n ≤ L.D * c) (at' : ∀ t < n, f (a + t) = L.at' u t) :
    SeedEngineFirm.unlaid (deg P) ring c a n v = u := by
  rw [L.unlaid c a n v f val sum le]
  exact L.ext (L.wrap_has (by simp)) hu fun t ht => by rw [Lens.at', L.back, List.range'_eq_map_range, List.map_map, Bridge.getD_range _ ht]; exact at' t ht
theorem Plane.val_at (L : Plane P ring R) {x : List R} (h : ∀ y ∈ x, L.Val y) (i : ℕ) : L.Val (x.getD i 0) := by
  by_cases c : i < x.length
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · rw [List.getD_eq_default _ _ (not_lt.1 c)]; exact L.basis.2.1
theorem Plane.laid_in (L : Plane P ring R) (h : ∀ y ∈ L.val v, y ∈ L.S) (hi : i < c) : L.at' (SeedEngineFirm.laid (deg P) ring c v) i ∈ L.S := by
  rw [Lens.at', L.laid c v i hi]
  exact sum_mem fun _ _ => mul_mem (pow_mem L.basis.1 _) (L.at_in h _)

/-- The senders of the vector l send the points y, from which its places read the values e. -/
def Opens (P : Plan) (z : ℕ → Member) (ws : ℕ → List Vec) (r i : ℕ) (l : Load) (e : ℕ → Vec) : Prop := ∃ y : ℕ → Vec,
  (∀ j ∈ members l.senders, (z j).vector (ws j) (loads P r) i = putPoints (deg P) l.ring (y j) ∧ (putPoints (deg P) l.ring (y j)).length = l.bytes ∧
    takeBundle (deg P) l (putPoints (deg P) l.ring (y j)) = some (y j)) ∧
  ∀ a ∈ l.places P, unlaid (deg P) l.ring l.count a.2.2 (step P a.1).count.val
    (combine l.ring l.count (members l.senders) (fun j => if l.Plain then 1 else weightsAt P.terms l.senders j a.2.1) y) = e a.1

variable (C : Crowd aes P k r setup seed g label z ws) (hi : i < (loads P r).length) (el : (loads P r)[i]! = l)
include C hi el
/-- The cover or word on a bundle. -/
theorem Crowd.hides (L : Plane P l.ring R) (pk : l.Packed) (T : ∀ j ∈ members (preparers P), (termOf P (z j).mem.points l j).Has l.ring l.count) :
    ∃ μ : ℕ → ℕ → R, (∀ j ∈ members (preparers P), ((z j).hidden (ws j) (loads P r) i).Has l.ring l.count ∧ ∀ t < l.count, μ j t ∈ L.S ∧
      L.at' ((z j).hidden (ws j) (loads P r) i) t = L.at' (termOf P (z j).mem.points l j) t + μ j t) ∧
      ∀ s ∈ Ico l.slots.1 (l.slots.1 + l.slots.2), ∀ t < l.count, ∑ j ∈ members (preparers P), L.ρ (weightsAt P.terms (preparers P) j s) * μ j t = 0 := by
  have mem : l ∈ loads P r := el ▸ Desk.load_mem hi
  cases ew : l.word with
  | some a =>
    obtain ⟨-, has, ask, zero⟩ := C.worded mem ew
    refine ⟨fun j t => L.at' (ws j)[a]! t, fun j hj => ?_, fun s hs t ht => L.word_zero _ _ _ _ C.keys.1 (zero s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2) t ht⟩
    obtain ⟨a1, a2⟩ := L.word_add _ _ _ (T j hj) (has j hj).1
    have len := ((L.has ..).1 (T j hj)).2
    have : (z j).hidden (ws j) (loads P r) i = (termOf P (z j).mem.points l j).add ((ws j)[a]!.scale 1) := by
      obtain ⟨_, ec⟩ := pk
      simp only [Member.hidden, el, ew, Option.elim_some, (C.ready j hj).plan, (C.ready j hj).me]
      rw [if_neg fun ⟨_, c⟩ => nomatch ec.symm.trans c]
    rw [this, a1]
    refine ⟨L.wrap_has (by rw [List.length_zipWith, len, a2, min_self]), fun t _ => ⟨L.at_in ((has j hj).2 ▸ L.word_in _ _ _ _ _ _ _ (C.keys.2 j hj).2.1 ask) t, ?_⟩⟩
    rw [Lens.at', L.back, getD_zip _ (add_zero _) (len.trans a2.symm)]
  | none =>
    rcases C.crews with n | ⟨kid, n⟩
    · refine ⟨fun _ _ => 0, fun j hj => ?_, by simp⟩
      simp only [Member.hidden, el, ew, Option.elim_none, n j hj, (C.ready j hj).plan, (C.ready j hj).me]
      exact ⟨T j hj, fun _ _ => ⟨zero_mem _, (add_zero _).symm⟩⟩
    obtain ⟨j0, h0⟩ := card_pos.1 (show 0 < #(members (preparers P)) by have := C.plan.toFramed.preparers_card; omega)
    have : Nonempty firm.crew.Crew := ⟨(n j0 h0).choose⟩
    choose! crew c1 c2 using n
    have := C.plan.toFramed.preparers_card
    refine ⟨fun j t => L.at' (coverOf P (crew j) setup r g l (coverAt (deg P) (loads P r) i) j) t, fun j hj => ?_, fun s hs t ht =>
      L.interp C.keys.1 (cover_curve C.plan C.keys c2 L.toLens (Plans.load_slots C.plan C.round.1 C.round.2 mem).2.2.2 _ (mem_Ico.1 hs).1
        (mem_Ico.1 hs).2 ht) (by omega)⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := C.ready j hj
    simp only [Member.hidden, el, ew, Option.elim_none, Option.mem_def.1 (c1 j hj), Option.elim_some, a1, a2, a3, a4, a5]
    refine ⟨(T j hj).add (L.comb_has ..), fun t ht => ⟨?_, L.at_add (T j hj) (L.comb_has ..) t⟩⟩
    rw [coverOf, Lens.at', L.lane ht]
    refine sum_mem fun _ _ => mul_mem ?_ (L.at_in (L.row l rfl _ _) _)
    rw [L.zeros]
    exact mul_mem (prod_mem fun _ _ => sub_mem (L.mem.1 _) (L.mem.2.1 _)) (prod_mem fun _ _ => sub_mem (L.mem.1 _) (L.mem.1 _))
theorem Crowd.packed (pk : l.Packed) (w : ∀ a ∈ l.places P, Worth P z a.1 (e a.1)) : Opens P z ws r i l e := by
  have h := C.plan
  have hm := h.toFramed.degree
  obtain ⟨h1, h2⟩ := C.round
  have mem : l ∈ loads P r := el ▸ Desk.load_mem hi
  obtain ⟨S, most, B⟩ := Vectors.packed_is (Vectors.spaced h.laid) h1 h2 mem pk
  obtain ⟨R, _, ⟨L⟩⟩ := exists_plane (P := P) h.terms (B.ring.imp_right fun ⟨n, c, p, _⟩ => ⟨n, c, p, Message.narrow h h1 h2 mem c⟩)
  have places : l.places P = S := by rw [Load.places, B.carry]
  rw [places] at w
  have one (a) (ha : a ∈ S) : Wide.Told (deg P) l.ring (step P a.1).count.val (e a.1) ∧ Shared P l.ring (step P a.1).count.val a.2.1 (preparers P)
      (2 * P.terms.f.val) (fun j => masked (z j).mem.points (step P a.1) .none) (e a.1) := by
    obtain ⟨lp, er, pk, -⟩ := B.places a ha
    obtain ⟨u, hu, eu⟩ := Option.map_eq_some_iff.1 pk
    have st := (h.steps _ lp).2.2.2.2.2.2.2.2.2.2
    obtain ⟨b1, -, b2, b3, -, b4⟩ := st.2.2.2.2.2.2.1 u hu
    have := worth_lone b4 b3 (List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa [hu] using (st.1.2 x hx).2.1) (w a ha)
    rw [decoded, hu, Option.isSome_some, if_pos rfl, b2, ← b1, eu, er] at this
    exact ⟨er ▸ worth_told h lp (w a ha), this⟩
  let V (u : ℕ) := (S.filter (·.2.1 = u)).flatMap fun a => L.val (e a.1)
  let X (j u : ℕ) := (S.filter (·.2.1 = u)).flatMap fun a => L.val (masked (z j).mem.points (step P a.1) .none)
  have term (j) : (termOf P (z j).mem.points l j).Has l.ring l.count ∧ ∀ t < l.count, L.at' (termOf P (z j).mem.points l j) t =
      ∑ u ∈ Ico l.slots.1 (l.slots.1 + l.slots.2), L.ρ (indicatorAt P.terms l.slots j u) * ∑ b ∈ range L.D, L.z ^ b * (X j u).getD (b * l.count + t) 0 := by
    simp only [termOf, B.carry]
    exact ⟨L.comb_has .., fun t ht => by simp only [Lens.at', L.lane ht, L.laid _ _ t ht, L.joined, List.flatMap_map, X]⟩
  obtain ⟨μ, m1, m2⟩ := C.hides hi el L pk fun j _ => (term j).1
  have sl := Plans.load_slots h h1 h2 mem
  have cd : span P + 2 * P.terms.f.val = #(members (preparers P)) := h.senders.2.2.2.2.1
  refine ⟨fun j => (z j).hidden (ws j) (loads P r) i, fun j hj => ?_, fun a ha => ?_⟩
  · rw [B.senders] at hj
    refine ⟨?_, L.take l rfl (B.pointed (by have := h.toFramed.deg_bounds; omega)) _ (m1 j hj).1 (L.in_of (m1 j hj).1 fun t ht => ?_)⟩
    · simp only [Member.vector, el, (C.ready j hj).plan, (C.ready j hj).me, B.senders, (mem_members.1 hj).2, if_true, B.carry]
    · rw [((m1 j hj).2 t ht).2, (term j).2 t ht]
      refine add_mem (sum_mem fun u _ => mul_mem (L.indicator_in ..) (sum_mem fun b _ => mul_mem (pow_mem L.basis.1 _) (Pair.getD_in _ (fun y hy => ?_) _)))
        ((m1 j hj).2 t ht).1
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      exact ((L.shared _ _ _ _ _ _ (one a (List.mem_of_mem_filter ha)).2).1 j hj).2 y hy
  rw [places] at ha
  obtain ⟨-, -, -, s1, s2, room⟩ := B.places a ha
  have hs := mem_Ico.2 ⟨s1, s2⟩
  have np : ¬ l.Plain := fun ⟨_, c⟩ => nomatch B.carry.symm.trans c
  refine L.opens ((one a ha).1.has hm) (f := ((V a.2.1).getD · 0)) (L.val_at fun y hy => ?_) (fun t ht => ?_) ?_ fun t ht => ?_
  · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
    exact L.told _ _ (one a (List.mem_of_mem_filter ha)).1 y hy
  · have curve := OnCurve.sum (x := L.pt) (a := L.sl a.2.1) (S := preparers P) (d := l.slots.2 - 1 + 2 * P.terms.f.val) (Ico l.slots.1 (l.slots.1 + l.slots.2))
      (f := fun u j => L.ρ (indicatorAt P.terms l.slots j u) * ∑ b ∈ range L.D, L.z ^ b * (X j u).getD (b * l.count + t) 0)
      (e := fun u => if u = a.2.1 then ∑ b ∈ range L.D, L.z ^ b * (V a.2.1).getD (b * l.count + t) 0 else 0) fun u hu => by
        have flat := OnCurve.sum (range L.D) fun b _ => (OnCurve.flat (x := L.pt) (a := L.sl u) (S := preparers P) (d := 2 * P.terms.f.val)
          (S.filter (·.2.1 = u)) (f := fun j a => L.val (masked (z j).mem.points (step P a.1) .none)) (e := fun a => L.val (e a.1)) (fun a ha => by
            replace ha : a ∈ S ∧ a.2.1 = u := by simpa using ha
            obtain ⟨ha, rfl⟩ := ha
            have has := (one a ha).1.has hm
            exact ⟨fun j hj => ((L.shared _ _ _ _ _ _ (one a ha).2).1 j hj).1.trans ((L.has ..).1 has).2.symm, L.curve has (one a ha).2⟩)
          (b * l.count + t)).mul_left (L.z ^ b)
        have ind := L.indicator (U := preparers P) sl.2.2.1 hu hs
        split
        · subst u
          simpa using ind.mul flat
        · obtain ⟨_, other⟩ := flat.elsewhere (L.sl a.2.1)
          simpa [*] using ind.mul other
    rw [sum_ite_eq', if_pos hs] at curve
    rw [Lens.at', L.lane ht, B.senders]
    refine Eq.trans (sum_congr rfl fun j hj => ?_) (sum_add_distrib.trans ((congrArg₂ _ (L.interp C.keys.1 curve (by omega)) (m2 _ hs t ht)).trans (add_zero _)))
    rw [if_neg np, ← mul_add, ← (term j).2 t ht, ← ((m1 j hj).2 t ht).2]
  · have := (B.room (by have := h.toFramed.deg_bounds; omega)).2
    rw [L.basis.2.2]
    split at this <;> rename_i c
    · rw [if_pos c]; omega
    · rw [if_neg c]; omega
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    rw [B.lanes n hn]
    exact lanes_at (fun a ha => ((L.has ..).1 ((one a ha).1.has hm)).2) hn ht

end Refine.SeedEngineFirm.Honest.Round
