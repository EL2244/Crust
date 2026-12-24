import Refine.Nunatak.Proof.Keygen.Bind.Sid
import Refine.Nunatak.Proof.Keygen.Bind.Names
/-! # The calls of Listed -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem namesJob : NamesJob := ⟨fun ρ => ⟨(roleByte_range ρ).1, (roleByte_range ρ).2, fun _ => roleByte_inj⟩,
  fun seed seed' b b' p p' keys keys' l hb hb' k e => by
  simp only [ownInput, Honest.flat3, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨e₀, e⟩ := List.append_inj e l
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨eb, ep, e⟩ := e
  obtain ⟨k₀, e⟩ := sized_inj (k 0).1 (k 0).2 e
  obtain ⟨k₁, e⟩ := sized_inj (k 1).1 (k 1).2 e
  obtain ⟨k₂, -⟩ := sized_inj (s := []) (t := []) (k 2).1 (k 2).2 (by simpa using e)
  have vb := congrArg Fin.val eb
  have vp := congrArg Fin.val ep
  have := p.2; have := p'.2
  simp only [Fin.val_ofNat] at vb vp
  refine ⟨e₀, by omega, Fin.ext (by omega), funext fun j => ?_⟩
  fin_cases j; exacts [k₀, k₁, k₂]⟩

variable [nunatak.Ext]
theorem listed_bind (x keys z) : nunatak.keygen.Listed.bind ⟨x, keys⟩ z = nunatak.keygen.Keygen.bind x keys z := rfl
theorem listed_round (y : nunatak.keygen.Listed) (z r) : nunatak.keygen.Keygen.round y.state z = ok r →
    nunatak.keygen.Listed.round y z = ok (match r with
      | .Ok z => .Ok (⟨z.1, y.keys⟩, z.2)
      | .Err e => .Err e) := fun e => by
  unfold nunatak.keygen.Listed.round
  rw [e, bind_tc_ok]
  rcases r with ⟨s, v⟩ | a
  · simp only [branch_ok, bind_tc_ok]; rfl
  · simp only [branch_err, residual_err, bind_tc_ok]
omit [nunatak.Ext] in
theorem copy_of_spec (keys : Std.Array (alloc.vec.Vec U8) 3#usize) : nunatak.keygen.copy_of keys ⦃ r => r = keys ⦄ := by
  unfold nunatak.keygen.copy_of
  step as ⟨a, ha⟩
  refine spec_bind (to_vec_spec _) fun a' ea => ?_
  step as ⟨b, hb⟩
  refine spec_bind (to_vec_spec _) fun b' eb => ?_
  step as ⟨c, hc⟩
  refine spec_bind (to_vec_spec _) fun c' ec => (spec_ok _).2 ?_
  rw [deref_val] at ea eb ec
  obtain rfl : a' = a := alloc.vec.Vec.ext _ _ ea
  obtain rfl : b' = b := alloc.vec.Vec.ext _ _ eb
  obtain rfl : c' = c := alloc.vec.Vec.ext _ _ ec
  obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 (show keys.val.length = 3 by simp)
  refine Std.Array.ext _ _ ?_
  simp only [e] at ha hb hc
  rw [e, ha, hb, hc]; rfl
section Seed
variable (keys : Std.Array (alloc.vec.Vec U8) 3#usize) (short : ∀ p, (identityKeys keys p).length < 2 ^ 30)
include short
theorem own_seed_of {D : Bytes → Bytes → Bytes}
    (hd : ∀ k d, nunatak.hash.digest k d ⦃ r => bytes r.val = D (bytes k.val) (bytes d.val) ⦄)
    (b : U8) (party : Usize) (seed identity : Std.Array U8 32#usize) : nunatak.keygen.own_seed b party keys seed identity ⦃ r =>
      bytes r.val = (D (bytes identity.val) (label "identity" ++ bytes seed.val ++ [.ofNat 256 b.val, .ofNat 256 party.val] ++
        (List.finRange 3).flatMap fun j => le 8 (identityKeys keys j).length ++ identityKeys keys j)).take 32 ⦄ := by
  have big := usize_big
  have short' (j : ℕ) (h : j < 3) : (keys.val[j]!).val.length < 2 ^ 30 := by simpa [identityKeys] using short ⟨j, h⟩
  have s0 := short' 0 (by decide)
  have s1 := short' 1 (by decide)
  have s2 := short' 2 (by decide)
  unfold nunatak.keygen.own_seed
  step as ⟨v0, f0⟩
  rw [bang _ rfl] at f0
  step as ⟨i3, e3⟩
  step as ⟨v1, f1⟩
  rw [bang _ rfl] at f1
  step as ⟨i5, e5⟩
  step as ⟨v2, f2⟩
  rw [bang _ rfl] at f2
  step as ⟨i7, e7⟩
  step as ⟨s, es⟩
  have hs : bytes s.val = label "identity" := by rw [es]; decide
  have ls : s.val.length = 23 := by rw [es]; simp
  refine spec_bind (extend_spec _ s (by simp)) fun d1 h1 => ?_
  step as ⟨s1, es1⟩
  have e1 : s1.val = seed.val := by rw [es1]; simp
  refine spec_bind (extend_spec _ s1 (by simp [h1, e1]; omega)) fun d2 h2 => ?_
  have l2 : d2.val.length = 55 := by simp [h2, h1, ls, e1]
  step as ⟨d3, h3⟩
  step as ⟨c, hc⟩
  have l3 : d3.val.length = 56 := by simp [h3, l2]
  step as ⟨w, hw⟩
  have lw : w.val.length = 57 := by simp [hw, l3]
  have one : nunatak.keygen.own_seed_loop ⟨0#usize, 3#usize⟩ keys w ⦃ z => z.val.length ≤ 57 + 3 * (2 ^ 30 + 8) ∧
      bytes z.val = bytes w.val ++ (List.range 3).flatMap fun j => le 8 (keys.val[j]!).val.length ++ bytes (keys.val[j]!).val ⦄ := by
    unfold nunatak.keygen.own_seed_loop
    refine index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.keygen.own_seed_loop.body keys y.1 y.2)
      (fun k z => z.val.length ≤ 57 + k * (2 ^ 30 + 8) ∧ bytes z.val = bytes w.val ++
        (List.range k).flatMap fun j => le 8 (keys.val[j]!).val.length ++ bytes (keys.val[j]!).val) _ _ _ _ (by simp)
      (by simp [lw]) ?_ ?_
    · intro k it it' z hk en ⟨lz, hz⟩
      have hk : k.val < 3 := hk
      simp only [nunatak.keygen.own_seed_loop.body, en, bind_tc_ok]
      step as ⟨y, hy⟩
      rw [bang _ rfl] at hy
      have ly := short' _ hk
      rw [← hy] at ly
      step as ⟨n, hn⟩
      step as ⟨a, ha⟩
      step as ⟨s, hs⟩
      have ls : s.val.length = 8 := by simp [hs]
      have room : z.val.length + 8 + 2 ^ 30 ≤ 57 + (k.val + 1) * (2 ^ 30 + 8) := by omega
      have top : 57 + (k.val + 1) * (2 ^ 30 + 8) ≤ 2 ^ 32 - 1 := by omega
      have : z.val.length + s.val.length ≤ Usize.max := by omega
      step as ⟨u, hu⟩
      step as ⟨y1, hy1⟩
      rw [bang _ rfl, ← hy] at hy1
      have lu : u.val.length = z.val.length + 8 := by rw [hu, List.length_append, ls]
      have : u.val.length + y1.deref.val.length ≤ Usize.max := by rw [deref_val, hy1]; omega
      step as ⟨t, ht⟩
      refine ⟨_, rfl, by rw [ht, List.length_append, deref_val, hy1]; omega, ?_⟩
      have en : n.val = y.val.length := by scalar_tac
      have ea : bytes a.val = le 8 n.val := by rw [ha]; exact toLE_bytes 8 n.bv
      rw [ht, bytes_append, hu, bytes_append, hz, List.range_succ, List.flatMap_append, deref_val, hy1, hs, Array.val_to_slice, ea,
        en, hy]
      simp
    · intro it it' z en hz
      simp only [nunatak.keygen.own_seed_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hz⟩
  step with one as ⟨z, lz, hz⟩
  step as ⟨s2, back, es2, eb⟩
  refine spec_bind (hd _ _) fun a ha => ?_
  step as ⟨s4, h4, l4⟩
  · simp
  step as ⟨s5, h5⟩
  · simp only [Slice.length] at l4 ⊢; rw [es2]; simpa using l4.symm
  step
  have cb : byte b = .ofNat 256 b.val := Fin.ext (by simp [byte])
  have cc : byte c = .ofNat 256 party.val := Fin.ext (by rw [hc]; simp [byte, UScalar.cast_val_eq])
  have ew : bytes w.val = label "identity" ++ bytes seed.val ++ [.ofNat 256 b.val, .ofNat 256 party.val] := by
    rw [hw, h3, h2, h1, with_capacity_val, ← hs, e1, ← cb, ← cc]; simp [bytes]
  rw [eb, Array.from_slice_val _ _ (by rw [h5]; simpa using l4), h5, h4]
  rw [deref_val, hz, ew, ← finRange_flatMap] at ha
  simp only [identityKeys, bytes_length]
  rw [← ha, ← bytes_take]; simp [List.slice]
end Seed
omit [nunatak.Ext] in
theorem valid_roles (r : nunatak.Roles) : nunatak.Roles.valid r ⦃ b => (b = true ↔ ∃ ρ, IsRoles r ρ) ⦄ := by
  obtain ⟨o, e, h⟩ := spec_imp_exists (roles_new r)
  unfold nunatak.Roles.new at e
  obtain ⟨b, eb, e⟩ := bind_inv e
  rw [show nunatak.Roles.valid r = ok b from eb, spec_ok]
  cases b <;> cases Result.ok_injective e <;> simpa using h
omit [nunatak.Ext] in
theorem byte_spec {r : nunatak.Roles} {ρ : Roles} (h : IsRoles r ρ) : nunatak.Roles.byte r ⦃ b => b.val = roleByte ρ ⦄ := by
  obtain ⟨a, b, -⟩ := h
  have := (ρ 0).2; have := (ρ 1).2
  unfold nunatak.Roles.byte roleByte
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  scalar_tac
variable {H : Hashes} (R : Runs H)
include R
theorem lists : Lists H where
  new party roles keys seed identity clock short := by
    unfold nunatak.keygen.Listed.new
    refine spec_bind (valid_roles roles) fun v hv => ?_
    split
    swap; · exact (spec_ok _).2 fun a => ‹¬ _› (hv.2 a.2)
    obtain ⟨σ, hσ⟩ := hv.1 ‹_›
    refine spec_bind (byte_spec hσ) fun b hb => spec_bind (own_seed_of keys short R.digest b party seed identity) fun mine hm => ?_
    refine spec_bind (calls_new R party roles mine clock) fun o ho => ?_
    step
    rcases o with _ | x
    · exact (spec_ok _).2 ho
    obtain ⟨p, ρ, e, hρ, h⟩ := ho
    refine spec_bind (copy_of_spec keys) fun a ea => (spec_ok _).2 ⟨p, ρ, e, hρ, ea, ?_⟩
    have : roleByte σ = roleByte ρ := by unfold roleByte; rw [← hσ.1, ← hσ.2.1, hρ.1, hρ.2.1]
    rwa [hm, hb, e, this] at h
  start party dealt keys seed identity clock short := by
    unfold nunatak.keygen.Listed.import
    refine spec_bind (own_seed_of keys short R.digest _ party seed identity) fun mine hm => ?_
    refine spec_bind (start_spec R party dealt mine clock) fun o ho => ?_
    step
    rcases o with x | a
    swap; · simpa only [branch_err, residual_err, bind_tc_ok, spec_ok] using ho
    obtain ⟨p, K, e, hK, h⟩ := ho
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (copy_of_spec keys) fun a ea => (spec_ok _).2 ⟨p, K, e, hK, ea, ?_⟩
    rwa [hm, e] at h
  round := listed_round
  bind _ _ := rfl
omit R [nunatak.Ext] in
theorem listing : Listing := ⟨fun _ _ _ R => lists R, namesJob⟩

end Refine.Nunatak.Keygen
