import Refine.RimeEarned.Proof.Groups.Deal.Shares
import Refine.RimeEarned.Proof.Groups.Base
/-! # The guard of a deal -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Deal
/-- x has taken the label of a guard and some bytes. -/
def Guarding (x : mldsa.keccak.Xof) : Prop := ∃ l, IsHk x "guard" l
theorem Guarding.absorb {x} (h : Guarding x) (y : Slice U8) : mldsa.keccak.Xof.absorb x y ⦃ Guarding ⦄ :=
  h.elim fun _ e => spec_mono (e.absorb y) fun _ q => ⟨_, q⟩
theorem Guarding.with {x} (h : Guarding x) (y : Slice U8) : mldsa.keccak.Xof.with x y ⦃ Guarding ⦄ :=
  h.elim fun _ e => spec_mono (e.with y) fun _ q => ⟨_, q⟩
theorem Guarding.secret {x} (h : Guarding x) (N : Usize) : groups.public.secret N x ⦃ _ => True ⦄ := by
  obtain ⟨l, e⟩ := h
  unfold groups.public.secret
  step as ⟨o, ho⟩
  exact spec_bind e.finish fun s hs => spec_mono (squeeze_array hs o) fun _ _ => trivial
theorem guard_start : groups.draw.hk (Array.make 5#usize [103#u8, 117#u8, 97#u8, 114#u8, 100#u8]).to_slice ⦃ Guarding ⦄ :=
  spec_mono (hk_spec _ "guard" (by rw [Array.val_to_slice]; decide) (by simp)) fun _ q => ⟨_, q⟩
/-- A loop whose turns take further bytes. -/
theorem guard_loop (body : Span × mldsa.keccak.Xof → Result (ControlFlow (Span × mldsa.keccak.Xof) mldsa.keccak.Xof)) (b : Usize) {x}
    (h : Guarding x) (hs : ∀ (i : Usize) it it' y, i.val < b.val → nextOf it = ok (some i, it') → Guarding y →
      body (it, y) ⦃ r => ∃ z, r = cont (it', z) ∧ Guarding z ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (done y)) : loop body (⟨0#usize, b⟩, x) ⦃ Guarding ⦄ :=
  index_loop body (fun _ => Guarding) _ _ b x (by simp) h hs fun it it' y e q => by rw [hd it it' y e]; exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem absorb_body {x} (h : Guarding x) (b : groups.store.Body) (hb : b.share.val.length = 7) : groups.deal.absorb x b ⦃ Guarding ⦄ := by
  have := @usize_big
  unfold groups.deal.absorb
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind (h.absorb _) fun x1 h1 => spec_bind (guard_loop _ _ h1 ?_ ?_) fun x2 h2 => ?_
  · intro i it it' y hi en q
    simp only [groups.deal.absorb_loop0.body, en, bind_tc_ok, lift]
    step as ⟨a, _⟩
    exact spec_bind (q.absorb _) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y en
    simp only [groups.deal.absorb_loop0.body, en, bind_tc_ok]; rfl
  step as ⟨e, he⟩
  have he : e.val = 1792 := by simpa [hb] using he
  refine spec_bind (guard_loop _ _ h2 ?_ ?_) fun x3 h3 => guard_loop _ _ h3 ?_ ?_
  · intro i it it' y hi en q
    simp only [groups.deal.absorb_loop1.body, en, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    refine spec_bind (vec_index _ j (by omega)) fun a _ => ?_
    step as ⟨c, hc⟩
    refine spec_bind (array_index a c (by show _ < 256; omega)) fun u _ => ?_
    exact spec_bind (q.absorb _) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y en
    simp only [groups.deal.absorb_loop1.body, en, bind_tc_ok]; rfl
  · intro i it it' y hi en q
    simp only [groups.deal.absorb_loop2.body, en, bind_tc_ok, lift]
    step as ⟨a, _⟩
    exact spec_bind (q.absorb _) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y en
    simp only [groups.deal.absorb_loop2.body, en, bind_tc_ok]; rfl
theorem waiting_ends (x : groups.deal.Deal) (h : ∀ i < x.bodies.val.length, (x.bodies.val[i]!).share.val.length = 7) :
    groups.deal.waiting x ⦃ r => groups.deal.waiting x = ok r ⦄ := by
  suffices h : groups.deal.waiting x ⦃ _ => True ⦄ by
    obtain ⟨r, e, -⟩ := spec_imp_exists h
    rw [e]; exact (spec_ok _).2 rfl
  unfold groups.deal.waiting
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind guard_start fun x0 h0 => spec_bind (guard_loop _ _ h0 ?_ ?_) fun x1 h1 => spec_bind (guard_loop _ _ h1 ?_ ?_) fun x2 h2 =>
    spec_bind (h2.absorb _) fun x3 h3 => spec_bind (h3.absorb _) fun x4 h4 => spec_bind (h4.absorb _) fun x5 h5 =>
    spec_bind (h5.absorb _) fun x6 h6 => spec_bind (h6.with _) fun x7 h7 => spec_bind (h7.with _) fun x8 h8 => h8.secret _
  · intro i it it' y hi en q
    have hi : i.val < x.bodies.val.length := by simpa using hi
    simp only [groups.deal.waiting_loop0.body, en, bind_tc_ok]
    exact spec_bind (vec_index _ i hi) fun b hb => spec_bind (absorb_body q b (hb ▸ h _ hi)) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y en
    simp only [groups.deal.waiting_loop0.body, en, bind_tc_ok]; rfl
  · intro i it it' y hi en q
    simp only [groups.deal.waiting_loop1.body, en, bind_tc_ok]
    step as ⟨a, _⟩
    exact spec_bind (q.absorb _) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y en
    simp only [groups.deal.waiting_loop1.body, en, bind_tc_ok]; rfl
end Deal
end Refine.RimeEarned.Groups
