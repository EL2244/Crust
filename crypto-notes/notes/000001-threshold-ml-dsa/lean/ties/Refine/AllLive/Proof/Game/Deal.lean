import Refine.AllLive.Proof.Game.Session
import Refine.AllLive.Proof.Params
/-! # Deal and Load, on the code and behind the front -/
noncomputable section
namespace AllLive.Tie
open Classical Function Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer Stage State Req Ora Room answer shown merged rows deal encapsulate load commit reveal flag
  respond)
variable {Y : Setup} [X : all_live.Ext] {O : Oracles} {R : (r : Row) → Links r} (M : Claims Y.φ O R) (hr : Y.r ∈ rows)
  {g : Y.Tables} (hg : ∀ z, Encodable z → oracle O z = g z) (seeds : Y.r.Party → Dig) (raw : Dig) (coins : Coins Y)

omit X in
theorem u16_val {n : ℕ} (h : n < 2 ^ 16) : (u16 n).val = n := Nat.mod_eq_of_lt h
omit X in
theorem each_ok {α : Type} : ∀ {n : ℕ} {f : Fin n → Result α} {P : Fin n → α → Prop}, (∀ i, ∃ v, f i = ok v ∧ P i v) →
    ∃ w, Common.each n f = ok w ∧ ∀ i, P i (w i)
  | 0, _, _, _ => ⟨Fin.elim0, rfl, fun i => i.elim0⟩
  | n + 1, f, P, h => by
    obtain ⟨v, e, hv⟩ := h 0
    obtain ⟨w, e', hw⟩ := each_ok (f := fun i => f i.succ) (P := fun i => P i.succ) fun i => h i.succ
    exact ⟨Fin.cons v w, by simp only [Common.each, e, e', bind_tc_ok]; rfl, Fin.cases hv hw⟩
include M

theorem enrolled_ok : ∃ own, enrolled seeds = ok own ∧ ∀ i, bytes (own i).val = bs (ekOf seeds i) := by
  refine each_ok (P := fun i (v : alloc.vec.Vec U8) => bytes v.val = bs (ekOf seeds i)) fun i => ?_
  obtain ⟨v, e, k⟩ := WP.spec_imp_exists (M.enrol (arr 64#usize (seeds i)))
  rw [dig_arr] at k
  exact ⟨v, e, k⟩
include hr
theorem find_ok : ∃ x, params.Row.find (pieces Y.r) (u16 Y.r.T) (u16 Y.r.N) = ok (some x) ∧ IsRow x Y.r := by
  obtain ⟨c1, c2, -⟩ := castable hr
  obtain ⟨o, e, k⟩ := WP.spec_imp_exists (M.find (pieces Y.r) (u16 Y.r.T) (u16 Y.r.N))
  rw [u16_val (by omega), u16_val (by omega)] at k
  cases o with
  | none => exact absurd ⟨rfl, rfl, rfl⟩ (k _ hr)
  | some x =>
    obtain ⟨r', hr', k1, k2, k3, k4⟩ := k
    have kind : r'.kind = .narrow ↔ Y.r.kind = .narrow := by
      unfold pieces at k1; split_ifs at k1 <;> simp [*]
    obtain rfl : r' = Y.r := rowName_inj hr' hr (by simp only [rowName, k2, k3, kind])
    exact ⟨x, e, k4⟩
include hg

omit X M hr hg in
theorem load_gid {rec : Record Y.r} {i dk p a} (h : run (κ := Y.φ) O (load rec i dk p) = some a) :
    a.g.gid = oracle O (.inr (.group rec) : Ora Y.r Y.φ.kem) := by
  unfold load at h
  simp only [run, value_bind, value_ite] at h
  split_ifs at h
  · rw [value_map] at h; cases h; rfl
  all_goals cases h

theorem follows_load (i : Y.r.Party) (parcel : Slice U8) : Follows (R Y.r) g seeds raw coins (.load i parcel) := by
  refine follows_of fun s t m h => ?_
  have hd := h.dealt
  have ht := h.title
  rcases e1 : s.record with _ | b <;> rcases e2 : m.dealt with _ | d <;> rw [e1, e2] at hd <;> rw [e2] at ht
  · exact ⟨.away, s, t, m, by simp only [front, ht, Option.map_none]; rfl, fun _ => by simp only [serve, e1], h⟩
  · cases hd
  · cases hd
  rw [Option.map_some] at ht
  obtain ⟨hb, fits⟩ := Option.rel_some_some.1 hd
  have free : s.signers i = none ↔ m.signers i = none := by
    have := h.signers i
    generalize s.signers i = u, m.signers i = w at this
    cases this <;> simp
  have ld : t.loaded i = false ↔ s.signers i = none := by rw [h.loaded]; simp
  by_cases c : i ∉ Y.C ∧ s.signers i = none
  swap
  · exact ⟨.away, s, t, m, by simp only [front, ht, ld, if_neg c]; rfl, fun _ => by simp only [serve, e1, if_neg c], h⟩
  have lt := i.isLt
  have iv : (u16 (i.val + 1)).val = i.val + 1 := u16_val (by have := (castable hr).2.1; omega)
  obtain ⟨res, er, -, k⟩ := WP.spec_imp_exists (M.load (arr 64#usize (seeds i)) (u16 (i.val + 1)) b.deref parcel)
  have k := k _ hr d.record fits (by rw [deref_val, hb])
  rw [dif_neg (by omega)] at k
  split at k
  · next len =>
    obtain ⟨_, rfl, w⟩ := k
    exact ⟨.refused .malformed, s, t, m, by simp only [front, ht, ld, if_pos c, if_pos len]; rfl,
      fun _ => by simp only [serve, e1, if_pos c, er, bind_tc_ok, w], h⟩
  next len =>
  simp only [iv, Nat.add_sub_cancel, Fin.eta, dig_arr] at k
  obtain ⟨law, place⟩ := (tidy_load fits i (seeds i) (parcelOf Y.r (bytes parcel.val))).law hg
  have step : Common.fixed g (ans seeds coins (.load i (parcelOf Y.r (bytes parcel.val))) m) =
      let o := run (κ := Y.φ) O (load d.record i (seeds i) (parcelOf Y.r (bytes parcel.val)))
      PMF.pure (o.isSome, { m with signers := update m.signers i o }) := by
    simp only [ans, answer, e2, if_pos (⟨c.1, free.1 c.2⟩ : i ∉ Y.C ∧ m.signers i = none), Hop.fixed_map, law, PMF.pure_map]
  split at k
  · next eo =>
    obtain ⟨err, rfl, w⟩ := k
    rw [eo] at step
    dsimp only at step
    rw [show update m.signers i none = m.signers from free.1 c.2 ▸ update_eq_self i _] at step
    refine ⟨.refused (why err), s, t, m, ?_, fun _ => by simp only [serve, e1, if_pos c, er, bind_tc_ok], h⟩
    simp only [front, ht, ld, if_pos c, if_neg len]
    rw [below_then, step, PMF.pure_bind]
    refine (below_look g _ _ _).trans ?_
    rw [w, ← hg (.inr (.parcel _)) trivial]; rfl
  · next a eo =>
    obtain ⟨x, rfl, hx, -⟩ := k
    have ha : Named t.dealt a := ⟨_, by rw [ht, load_gid eo, hg (.inr (.group _)) fits]⟩
    rw [eo] at step
    refine ⟨.gave [], { s with signers := update s.signers i x }, { t with loaded := update t.loaded i true },
      { m with signers := update m.signers i a }, ?_, fun _ => by simp only [serve, e1, if_pos c, er, bind_tc_ok],
      h.sound, h.asked, h.early, h.bound, h.noted, h.dealt, h.title, fun j => ?_, fun j => ?_, h.length, h.marks, h.states⟩
    · simp only [front, ht, ld, if_pos c, if_neg len]
      rw [below_then, step, PMF.pure_bind, ← ht]; rfl
    · show Option.Rel _ (update s.signers i x j) (update m.signers i a j)
      by_cases e : j = i
      · subst e; rw [update_self, update_self]; exact .some ⟨hx, place a eo, ha⟩
      · rw [update_of_ne e, update_of_ne e]; exact h.signers j
    · show update t.loaded i true j = (update s.signers i x j).isSome
      by_cases e : j = i
      · subst e; rw [update_self, update_self]; rfl
      · rw [update_of_ne e, update_of_ne e]; exact h.loaded j

theorem follows_deal (hc : coins = seedFor O Y.r raw) (keys : Y.r.Party → alloc.vec.Vec U8) : Follows (R Y.r) g seeds raw coins (.deal keys) := by
  refine follows_of fun s t m h => ?_
  by_cases c : s.asked = true
  · exact ⟨.away, s, t, m, by simp only [front, ← h.asked, if_pos c]; rfl, fun _ => by simp only [serve, if_pos c], h⟩
  obtain ⟨own, eo, ho⟩ := enrolled_ok M seeds
  obtain ⟨x, ex, hx⟩ := find_ok M hr
  let all (i : Y.r.Party) := if i ∈ Y.C then keys i else own i
  have fit : (List.ofFn all).length ≤ Usize.max := by
    have := (castable hr).2.1; have := usize_big; rw [List.length_ofFn]; omega
  obtain ⟨res, er, k⟩ := WP.spec_imp_exists (M.deal _ hr x hx (.from (List.ofFn all) fit) (arr 64#usize raw))
  have own_all : owned (Slice.from (List.ofFn all) fit).val = List.ofFn fun i => bytes (all i).val := by
    simp [owned, List.map_ofFn, comp_def]
  rw [if_neg (by simp), own_all, dig_arr] at k
  have seen : (fun i => if i ∈ Y.C then bytes (keys i).val else (shown (G := Y.G) (ekOf seeds) i).elim [] bs) =
      fun i => bytes (all i).val := funext fun i => by
    by_cases ci : i ∈ Y.C
    · simp only [all, if_pos ci]
    · simp only [all, if_neg ci, AllLive.shown, ho, Option.elim_some]
  have list : listed (List.ofFn fun i => if i ∈ Y.C then keys i else own i) = ok (.from (List.ofFn all) fit) := dif_pos fit
  obtain ⟨fresh, empty⟩ := h.early (by simpa using c)
  have bare : m.dealt = none := by have := h.dealt; rw [empty] at this; generalize m.dealt = d at this; cases this; rfl
  have blank : t.dealt = none := by rw [h.title, bare]; rfl
  have none_named (a : Signer Y.r) : ¬ Named t.dealt a := fun ⟨_, e⟩ => by rw [blank] at e; cases e
  split at k
  · next j ej =>
    obtain ⟨_, rfl, w⟩ := k
    exact ⟨.refused (keyWhy Y.φ (List.ofFn fun i => bytes (all i).val) j), { s with asked := true }, { t with asked := true }, m,
      by simp only [front, ← h.asked, if_neg c, seen, ej]; rfl,
      fun _ => by simp only [serve, if_neg c, eo, ex, list, er, bind_tc_ok, Option.elim_some, w],
      h.sound, rfl, nofun, h.bound, h.noted, h.dealt, h.title, h.signers, h.loaded, h.length, h.marks, h.states⟩
  next ej =>
  let ek := merged (G := Y.G) (ekOf seeds) fun i => fixed 1568 (keys i).val
  have same : (fun i : Y.r.Party => fix 1568 ((List.ofFn fun i => bytes (all i).val).getD i.val [])) = ek := funext fun i => by
    rw [show (List.ofFn fun i => bytes (all i).val).getD i.val [] = bytes (all i).val by simp [List.getD_eq_getElem?_getD]]
    by_cases ci : i ∈ Y.C
    · simp only [all, ek, merged, if_pos ci]; rfl
    · simp only [all, ek, merged, if_neg ci, ho]; exact fix_ofFn _
  dsimp only at k
  rw [same, ← hc] at k
  obtain ⟨law, fits⟩ := (tidy_deal (coins ek) ek).law hg
  have step : Common.fixed g (ans seeds coins (.deal fun i => fixed 1568 (keys i).val) m) =
      let o := run (κ := Y.φ) O (deal (dealt Y.φ Y.r (coins ek)) (encapsulate (dealt Y.φ Y.r (coins ek)) ek) ek)
      PMF.pure (o.map fun d => (d.record, d.parcels), { m with asked := true, dealt := o }) := by
    simp only [ans, answer, fresh, Bool.false_eq_true, if_false, Hop.fixed_map]
    rw [law, PMF.pure_map]
  split at k
  · next e =>
    obtain ⟨_, rfl, w⟩ := k
    rw [e] at step
    refine ⟨.refused .nobody, { s with asked := true }, { t with asked := true }, { m with asked := true, dealt := none }, ?_,
      fun _ => by simp only [serve, if_neg c, eo, ex, list, er, bind_tc_ok, Option.elim_some, w],
      h.sound, rfl, nofun, h.bound, h.noted, empty ▸ .none, blank, h.signers, h.loaded, h.length, h.marks, h.states⟩
    simp only [front, ← h.asked, if_neg c, seen, ej]
    rw [below_then, step, PMF.pure_bind]; rfl
  · next d e =>
    obtain ⟨⟨record, parcels⟩, rfl, k1, k2⟩ := k
    have fd := fits d e
    rw [e] at step
    refine ⟨.gave (bytes record.val :: owned parcels.val), { s with asked := true, record := record },
      { t with asked := true, dealt := some (g (.inr (.group d.record)), d.record.digests) }, { m with asked := true, dealt := d }, ?_,
      fun _ => by simp only [serve, if_neg c, eo, ex, list, er, bind_tc_ok, Option.elim_some],
      h.sound, rfl, nofun, h.bound, h.noted, .some ⟨k1, fd⟩, rfl, fun i => ?_, h.loaded, h.length, h.marks, fun n => ?_⟩
    · simp only [front, ← h.asked, if_neg c, seen, ej]
      rw [below_then, step, PMF.pure_bind, k1, k2]
      exact below_look g _ _ _
    · have := h.signers i
      show Option.Rel _ (s.signers i) (m.signers i)
      generalize s.signers i = u, m.signers i = w at this
      cases this with
      | none => exact .none
      | some z => exact absurd z.2.2 (none_named _)
    · have := h.states n
      show Entry _ _ s.states[n]? t.states[n]? m.states[n]?
      generalize s.states[n]? = u, t.states[n]? = k, m.states[n]? = w at this
      rcases u with _ | u <;> rcases k with _ | k <;> rcases w with _ | w <;>
        first | exact this | exact absurd this.2.2.2.1 (none_named _)
end AllLive.Tie
