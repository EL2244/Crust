import Refine.Serac.Proof.Book.Values
/-! # The acts of a signer after the message, one by one -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand out block atCore)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {m m' : Memory Flying} {w : Option (ℕ × order.Order)} {i : ℕ} {a : Opened Flying} {x x' : Flying}

theorem same_refl : Still B B := ⟨rfl, rfl, rfl, rfl⟩
theorem InBook.flies (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x) :
    Flies η sh j B (nameOf η a.key) x := by
  have := (r.attempts a (List.mem_of_getElem? e)).phase
  rwa [hx] at this
theorem last_le (p : profile.Profile) : stages p + 1 ≤ lastStep p ∧ lastStep p ≤ stages p + 2 := by unfold lastStep; split_ifs <;> omega

/-- Top. -/
theorem takes_top (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = none) {M h μ d : Bytes} {J}
    (ap : Approves sh M h μ) : Takes C N [.act (η.batch a.key.1) (.top a.key.2 j M)] B (InBook η sh j id
      (flown m i ⟨h, opening sh.group.profile a.signers J μ, d, 0, true, .replicate 1536 0, none, 0, 0, []⟩) w) := by
  obtain ⟨k, q, -, -, -, st⟩ := r.act (C := C) (N := N) (List.mem_of_getElem? e)
  have ph := (r.attempts a (List.mem_of_getElem? e)).phase
  rw [hx] at ph
  have ends (B' : Book π) (s : Still B B') (h1 : B'.phase = (B.setPhase j (nameOf η a.key) (some (.topped, { msg := M }))).phase)
      (h2 : B'.releases = B.releases) (h3 : B'.held = B.held) : InBook η sh j id
      (flown m i ⟨h, opening sh.group.profile a.signers J μ, d, 0, true, .replicate 1536 0, none, 0, 0, []⟩) w B' := by
    refine r.flyStill f e s (fun y hy => by simp [h1, Book.setPhase, hy]) h2 h3 ⟨?_, List.length_replicate, M, ap, ?_⟩ (by simp [hx])
    · have := last_le sh.group.profile; simp only; omega
    · rw [if_neg (by simp), view_start]; simp [h1, Book.setPhase, phase]
  rw [takes_one, st]
  simp only [nameOf] at ph
  simp only [Book.act, ph, Option.map_some, if_true, always_map]
  split_ifs <;> simp only [always_map, Accepted, Option.isSome_some, true_and] <;>
    exact fun _ => ends _ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- The reply to the top. -/
theorem takes_hear (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x)
    (h0 : x.sent = 0) (hw : x.waits = true) {b s d M} (t : take sh.group.profile x.view 0 b = .ok (s, true)) :
    let x' : Flying := { x with view := s, d := d, waits := false }
    Takes C N [.act (η.batch a.key.1) (.hear a.key.2 j (view η sh M x').top)] B (InBook η sh j id (flown m i x') w) := by
  intro x'
  obtain ⟨k, q, pk, -, -, st⟩ := r.act (C := C) (N := N) (List.mem_of_getElem? e)
  obtain ⟨hs, hl, M', ap, ph⟩ := r.flies e hx
  obtain ⟨⟨top, rfl⟩, ad⟩ := take_top t
  have st1 := f.share.group.row.stages.1
  rw [if_neg (by omega)] at ph
  simp only [phase, hw, h0, if_true, nameOf] at ph
  have mu : Common.take 64 (Fips204.real.out (Common.take 64 (Fips204.real.out k.pk.encode) ++ M')) = x.view.mu := by
    rw [Fips204.take_out _ (by omega), Fips204.take_out _ (by omega), pk, ← f.share.group.tr, ap.2]
  have hc := afterTop_chal sh.group.profile x.view top
  rw [takes_one, st]
  simp only [Book.act, ph, Common.challengeOf, Common.digest, always_bind, always_hash, always_pure, Accepted, Option.isSome_some, true_and]
  simp only [view, x', mu, hc, ad, if_true]
  refine r.flyStill f e ⟨rfl, rfl, rfl, rfl⟩ (fun y hy => by simp [Book.setPhase, show y ≠ (η.batch a.key.1, a.key.2) from hy]) rfl rfl
    ⟨hs, hl, M', ap, ?_⟩ (by simp [hx, h0])
  rw [if_neg (by simp only; omega)]
  have d0 : (afterTop sh.group.profile x.view top).d = x.view.d := rfl
  simp [Book.setPhase, nameOf, phase, view, told, h0, hw, d0, show 0 < stages sh.group.profile from st1]

/-- The reply to a stage. -/
theorem takes_tell (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x) {k : ℕ}
    (h0 : x.sent = k + 1) (hw : x.waits = true) {b s d M} (t : take sh.group.profile x.view (k + 1) b = .ok (s, true)) :
    let x' : Flying := { x with view := s, d := d, waits := false }
    Takes C N [.act (η.batch a.key.1) (.tell a.key.2 j (view η sh M x').low (view η sh M x').mask)] B (InBook η sh j id (flown m i x') w) := by
  intro x'
  obtain ⟨_, q, -, -, -, st⟩ := r.act (C := C) (N := N) (List.mem_of_getElem? e)
  obtain ⟨hs, hl, M', ap, ph⟩ := r.flies e hx
  obtain ⟨hk, ⟨sums, D, len, hD, hs'⟩, win⟩ := take_stage t
  obtain ⟨bs, b0⟩ := block_stages f.share.group.row
  have last := f.last.1
  rw [if_neg (by omega)] at ph
  simp only [phase, hw, h0, if_true, nameOf, k.succ_ne_zero, if_false, Nat.add_sub_cancel] at ph
  have told' : told sh x' = k + 1 := by simp only [told, x', h0]; simp; omega
  have told0 : told sh x = k := by simp only [told, hw, h0]; simp; omega
  have inside' : ∀ l, π.stage (π.slot l) = k → π.Inside l ((view η sh M x').low l) := fun l hl => by
    rw [f.stage] at hl
    simp only [view, told', hl, Nat.lt_succ_self, if_true]
    exact inside f s l (win _ (by rw [← hl]; exact Nat.div_mul_le_self ..) (by rw [← hl]; exact (Nat.div_lt_iff_lt_mul b0).1 (Nat.lt_succ_self _)))
  have room : (k + 1) * block sh.group.profile.cores ≤ 1536 := by rw [← bs, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk
  have low : (fun l => if π.stage (π.slot l) = k then (view η sh M x').low l else (view η sh M' x).low l) = (view η sh M' x').low := by
    funext l
    rw [f.stage]
    split_ifs with c
    · rfl
    · simp only [view, told', told0]
      by_cases c' : l.val / block sh.group.profile.cores < k
      · have : l.val < k * block sh.group.profile.cores := (Nat.div_lt_iff_lt_mul b0).1 c'
        rw [if_pos c', if_pos (by omega)]
        have hle : k * block sh.group.profile.cores ≤ x.view.low.length := by rw [hl]; rw [Nat.succ_mul] at room; omega
        simp only [x', hs', lowPart, List.append_assoc, getElem!_def, List.getElem?_append_left (by simpa [hle] using this :
          l.val < (x.view.low.take (k * block sh.group.profile.cores)).length), List.getElem?_take_of_lt this]
      · rw [if_neg c', if_neg (by omega)]
  rw [takes_one, st]
  simp only [Book.act, ph, always_pure, Accepted, Option.isSome_some, true_and, if_pos inside', low]
  refine r.flyStill f e ⟨rfl, rfl, rfl, rfl⟩ (fun y hy => by simp [Book.setPhase, show y ≠ (η.batch a.key.1, a.key.2) from hy]) rfl rfl
    ⟨hs, ?_, M', by simpa [x', hs'] using ap, ?_⟩ (by simp [hx, x'])
  · simp only [x', hs', List.length_append, List.length_take, List.length_drop, hl, len]
    rw [Nat.succ_mul] at room ⊢; omega
  rw [if_neg (by simp only [x']; omega)]
  by_cases c : k = π.last
  · simp [Book.setPhase, nameOf, phase, c, x', h0, show ¬ π.last + 1 < stages sh.group.profile by omega, view, hs']
  · simp [Book.setPhase, nameOf, phase, c, x', h0, show k + 1 < stages sh.group.profile by omega, view, hs', hD (by omega)]

/-- The reply to Open needs no call. -/
theorem keeps_opened (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x)
    (h : stages sh.group.profile < x.sent) (b : Bytes) : InBook η sh j id (flown m i { x with opened := b, waits := false }) w B := by
  obtain ⟨hs, hl, M', ap, ph⟩ := r.flies e hx
  refine r.flyStill f e same_refl (fun _ _ => rfl) rfl rfl ⟨hs, hl, M', ap, ?_⟩ (by simp [hx])
  rw [if_pos h] at ph ⊢
  have : told sh { x with opened := b, waits := false } = told sh x := by simp only [told]; split_ifs <;> first | omega | simp_all
  simpa only [view, this] using ph

end Refine.Serac.Model
