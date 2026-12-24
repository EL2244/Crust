import Refine.Gyre.Proof.Calls
import Refine.Gyre.Proof.Transport
/-! # Rust values for the values of the specification -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre Classical

theorem held_array (N : Usize) (b : Bytes) (h : b.length = N.val) : ∃ a : Array U8 N, bytes a.val = b :=
  ⟨arr N (fix _ b), by rw [bytes_arr, ofFn_fix _ _ h]⟩
theorem held_vec (b : Bytes) (h : b.length ≤ Usize.max) : ∃ v : alloc.vec.Vec U8, bytes v.val = b :=
  let ⟨v, _, e⟩ := spec_imp_exists (vec_spec b h); ⟨v, e⟩
theorem held_slice (b : Bytes) (h : b.length ≤ Usize.max) : ∃ s : Slice U8, bytes s.val = b :=
  let ⟨v, e⟩ := held_vec b h; ⟨v.deref, by rwa [deref_val]⟩
theorem held_usize (n : ℕ) (h : n < 2 ^ 32) : ∃ x : Usize, x.val = n :=
  ⟨Usize.ofNatCore n (by have := @usize_big; have := @Usize.max_def; scalar_tac), by simp⟩
theorem held_u32 (n : ℕ) (h : n < 2 ^ 32) : ∃ x : U32, x.val = n := ⟨U32.ofNatCore n (by simpa using h), by simp⟩
theorem held_strings (l : List Bytes) (h : l.length ≤ Usize.max) (hb : ∀ b ∈ l, b.length ≤ Usize.max) :
    ∃ v : alloc.vec.Vec (alloc.vec.Vec U8), strings v = l := by
  have : ∃ w : List (alloc.vec.Vec U8), w.map (bytes ·.val) = l := by
    clear h
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons b l ih =>
      obtain ⟨v, e⟩ := held_vec b (hb b List.mem_cons_self)
      obtain ⟨w, e'⟩ := ih fun c hc => hb c (List.mem_cons_of_mem _ hc)
      exact ⟨v :: w, by rw [List.map_cons, e, e']⟩
  obtain ⟨w, e⟩ := this
  exact ⟨.from w (by rw [← e, List.length_map] at h; exact h), by simpa [strings] using e⟩
theorem held_values (w : List Fq) (h : w.length ≤ Usize.max) : ∃ v : alloc.vec.Vec U32, Holds v.val w :=
  let ⟨v, _, e⟩ := spec_imp_exists (words_spec .U32 (w.map ZMod.val) (by simpa) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact (ZMod.val_lt y).trans (by decide))
  ⟨v, e⟩
theorem held_identity (me : Party.Identity) (h1 : me.vk.length < 2 ^ 32) (h2 : me.sk.length < 2 ^ 32) (h3 : me.coins.length = 32) :
    ∃ x, identity x me.fresh = me := by
  have := @usize_big
  obtain ⟨a, ea⟩ := held_vec me.vk (by omega)
  obtain ⟨b, eb⟩ := held_vec me.sk (by omega)
  obtain ⟨c, ec⟩ := held_array 32#usize me.coins h3
  exact ⟨⟨a, b, c⟩, by simp only [identity, ea, eb, ec]⟩
variable [Ext]
theorem held_committee {O : Party.Oracles} (c : Party.Committee) (hv : c.Valid O) (h1 : c.label.length = 32) (h2 : c.origin.length = 64 ∧ c.parent.length = 64) :
    ∃ x, committee x = c ∧ Small x := by
  have := @usize_big
  obtain ⟨f1, f2, f3, f4, f5, -, -, f6⟩ := hv
  have each {l : List Bytes} {n : ℕ} (hl : l.length = c.keys.length) (h : ∀ i ∈ c.all, (l.getD (i - 1) []).length = n) :
      ∀ b ∈ l, b.length = n := fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
    have := h (k + 1) (by simp only [Party.Committee.all, Party.upTo, List.mem_range'_1]; omega)
    rwa [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hk] at this
  have k1 := each rfl fun i hi => (f6 i hi).1
  have k2 := each f5 fun i hi => (f6 i hi).2.1
  obtain ⟨f, ef⟩ := held_usize c.f (by omega)
  obtain ⟨t, et⟩ := held_usize c.T (by omega)
  obtain ⟨a, ea⟩ := held_array 32#usize c.label h1
  obtain ⟨o, eo⟩ := held_array 64#usize c.origin h2.1
  obtain ⟨pa, epa⟩ := held_array 64#usize c.parent h2.2
  obtain ⟨k, ek⟩ := held_strings c.keys (by omega) fun b hb => by rw [k1 b hb]; omega
  obtain ⟨l, el⟩ := held_strings c.links (by omega) fun b hb => by rw [k2 b hb]; unfold Party.kemBytes Party.sigBytes; omega
  have lk : k.val.length = c.keys.length := by rw [← ek]; simp [strings]
  refine ⟨⟨f, t, a, o, pa, k, l⟩, by simp only [committee, ef, et, ea, eo, epa, ek, el], by show k.val.length < _; omega, ?_⟩
  show (strings k).flatten.length < _
  rw [ek, flatten_length k1]; omega
theorem held_sharing (s : Party.Sharing) (he : Ends s.rho) (hn : s.name.length = 64) : ∃ x, SharingIs x s := by
  have := @usize_big
  obtain ⟨t, et⟩ := held_values (List.ofFn s.t) (by rw [List.length_ofFn]; omega)
  obtain ⟨n, en⟩ := held_array 64#usize s.name hn
  obtain ⟨k, -, k1, k2⟩ := spec_imp_exists (expands.2 (arr 32#usize s.rho) t.deref)
  have e : fixed 32 (arr 32#usize s.rho).val = s.rho := fixed_arr 32#usize s.rho
  rw [e, deref_val] at k1 k2
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (k1.2 ⟨he, _, et⟩)
  exact ⟨⟨k, n⟩, k2 k rfl _ et, en⟩
/-- Each share whose key expands is held by a Rust value. -/
theorem held_share (s : Party.Share) (he : Ends s.sharing.rho) (hn : s.sharing.name.length = 64) (hc : s.committee.length = 64)
    (hp : s.party < 2 ^ 32) (hl : s.link.length = 64) : ∃ x, ShareIs x s := by
  have := @usize_big
  obtain ⟨g, eg⟩ := held_sharing s.sharing he hn
  obtain ⟨c, ec⟩ := held_array 64#usize s.committee hc
  obtain ⟨l, el⟩ := held_array 64#usize s.link hl
  obtain ⟨p, ep⟩ := held_u32 s.party hp
  obtain ⟨v, ev⟩ := held_values (List.ofFn s.s1) (by rw [List.length_ofFn]; omega)
  exact ⟨⟨g, c, p, if s.wide then .Wide else .Short, v, ⟨l⟩⟩, eg, ec, ep, by cases s.wide <;> simp, ev, el⟩
/-- Each valid task is held by a Rust value, given one for its sharing. -/
theorem held_task {O : Party.Oracles} (m : Party.Task) (hv : m.Valid O) 
    (h1 : m.who.label.length = 32 ∧ m.who.origin.length = 64 ∧ m.who.parent.length = 64)
    (h2 : ∀ c ∈ m.target, c.label.length = 32 ∧ c.origin.length = 64 ∧ c.parent.length = 64) (h3 : m.attempts < 2 ^ 32 ∧ m.atOnce < 2 ^ 32)
    (g : Option task.Sharing) (hg : Option.Rel SharingIs g m.sharing) : ∃ x, TaskIs x m ∧ x.sharing = g := by
  obtain ⟨c, ec, sc⟩ := held_committee m.who hv.1 h1.1 h1.2
  obtain ⟨a, ea⟩ := held_usize _ h3.1
  obtain ⟨w, ew⟩ := held_usize _ h3.2
  obtain ⟨t, et, st⟩ : ∃ t : Option task.Committee, m.target = t.map committee ∧ ∀ c ∈ t, Small c := by
    cases ht : m.target with
    | none => exact ⟨none, rfl, nofun⟩
    | some n =>
      obtain ⟨x, ex, sx⟩ := held_committee n (hv.2.2.1 n ht).1 (h2 n ht).1 (h2 n ht).2
      exact ⟨some x, by rw [← ex]; rfl, fun y hy => Option.some.inj hy ▸ sx⟩
  exact ⟨⟨match m.kind with | .keygen => .Keygen | .sign => .Sign | .reshare => .Reshare, c, g, a, w,
    if m.wide then .Wide else .Short, t⟩, ⟨by cases m.kind <;> rfl, ec.symm, hg, ea.symm, ew.symm, by cases m.wide <;> simp, et, sc, st⟩, rfl⟩
end Refine.Gyre
