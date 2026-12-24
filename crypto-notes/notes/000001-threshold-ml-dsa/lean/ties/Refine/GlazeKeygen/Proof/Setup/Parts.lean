import Refine.GlazeKeygen.Proof.Class
/-! # The text of (G0), the keys of a description, and enrol -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)


open Refine.Pingo (run_bind run_take run_orElse run_need run_pure run_within run_map take need orElse within take_reads array_reads take_length
  branch_ok branch_err residual_err)
open Refine.Pingo.Kg (bind_ok shared_ne)
open ControlFlow

/-- What (G0) reads. -/
def parse (desc : Bytes) : P Setup := do
  let start := (← take 3).map (·.val)
  let rows ← take start[2]!
  let count := number (← take 4)
  let sets ← take (4 * count)
  let c ← orElse .Refused (classOf (rows.map (·.val)) ((range count).map fun x => number (slice sets 4 x)))
  need (start[1]! = 192 ∨ start[1]! = 228) .Refused
  let _ ← take 64
  pure (⟨c, start[1]!, desc, ← take (4160 * c.N)⟩ : Setup)
/-- What (G0) tests. -/
def Valid (C : Crypto) (s : Setup) : Prop := ∀ j < s.c.N, C.valid (s.kem j) ∧ ∀ l < j, s.kem j ≠ s.kem l ∧ s.identity j ≠ s.identity l
theorem setup_run (C desc m) : (setup C desc m).run = (parse desc desc).run >>= fun
    | .ok v => some (if v.2 = [] then if desc = v.1.c.head v.1.level ++ v.1.keys ∧ Valid C v.1 then .ok (v.1, m) else .error .Refused else .error .Malformed)
    | .error e => some (.error e) := by
  show ((within desc (parse desc) >>= fun s => need (desc = s.c.head s.level ++ s.keys ∧ Valid C s) .Refused >>= fun _ => pure s) m).run = _
  rw [run_bind, run_within]
  rcases (parse desc desc).run with _ | _ | v
  · rfl
  · rfl
  · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    by_cases a : v.2 = []
    · simp only [if_pos a, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
      by_cases b : desc = v.1.c.head v.1.level ++ v.1.keys ∧ Valid C v.1
      · simp only [if_pos b]; rfl
      · simp only [if_neg b]
    · simp only [if_neg a]
theorem parse_ok {desc b s b'} (h : (parse desc b).run = some (.ok (s, b'))) : s.desc = desc ∧ (∃ rows sets, classOf rows sets = some s.c) ∧
    (s.level = 192 ∨ s.level = 228) ∧ s.keys.length = 4160 * s.c.N := by
  unfold parse at h
  obtain ⟨v1, -, h⟩ := bind_ok h
  obtain ⟨v2, -, h⟩ := bind_ok h
  obtain ⟨v3, -, h⟩ := bind_ok h
  obtain ⟨v4, -, h⟩ := bind_ok h
  obtain ⟨v5, e5, h⟩ := bind_ok h
  obtain ⟨v6, e6, h⟩ := bind_ok h
  obtain ⟨v7, -, h⟩ := bind_ok h
  obtain ⟨v8, e8, h⟩ := bind_ok h
  cases h
  rw [run_need] at e6
  rw [run_orElse] at e5
  refine ⟨rfl, ⟨v2.1.map (·.val), (range (number v3.1)).map fun x => number (slice v4.1 4 x), ?_⟩, by_contra fun c => ?_,
    (take_length (v := v8.1) (s' := v8.2) e8).1⟩
  swap; · rw [if_neg c] at e6; cases e6
  generalize classOf _ _ = o at e5 ⊢
  cases o <;> cases e5
  rfl
/-- What a description that passes (G0) gives. -/
theorem setup_ok {C desc m s m'} (h : (setup C desc m).run = some (.ok (s, m'))) : m' = m ∧ s.desc = desc ∧ (∃ rows sets, classOf rows sets = some s.c) ∧
    (s.level = 192 ∨ s.level = 228) ∧ s.keys.length = 4160 * s.c.N ∧ desc = s.c.head s.level ++ s.keys ∧
    (∀ j < s.c.N, C.valid (s.kem j) ∧ ∀ l < j, s.kem j ≠ s.kem l ∧ s.identity j ≠ s.identity l) ∧ ∀ t, (setup C desc t).run = some (.ok (s, t)) := by
  rw [setup_run] at h
  obtain ⟨_ | ⟨s', r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  · cases h
  dsimp only at h
  split_ifs at h with a b <;> cases h
  obtain ⟨p1, p2, p3, p4⟩ := parse_ok e
  refine ⟨rfl, p1, p2, p3, p4, b.1, b.2, fun t => ?_⟩
  rw [setup_run, e]
  simp only [Option.bind_eq_bind, Option.bind_some, if_pos a, if_pos b]
/-- A read, then the rest of the text k, then g. -/
theorem reading_then {α β γ δ ε : Type} {R : α → β → Prop} {x r p s} (h : Reading R x r p s) {f : core.result.Result α Abort × _ → Result γ} {k : β → P δ}
    {g : Except Abort (δ × Bytes) → Option ε} {Q : γ → ε → Prop}
    (ok : ∀ u r' v s', r'.b = r.b → R u v → Left r' s' → (p s).run = some (.ok (v, s')) → Runs (f (.Ok u, r')) ((k v s').run >>= g) Q)
    (err : ∀ e r', Runs (f (.Err e, r')) (g (.error e)) Q) : Runs (x >>= f) (((p >>= k) s).run >>= g) Q := by
  rw [run_bind, bind_assoc]
  exact h.bind ok fun e r' _ => err e r'
variable [pingo.Keys]

theorem keys_eq : store.KEYS = ok 4160#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show store.KEYS ⦃ r => r.val = 4160 ⦄ by
    unfold store.KEYS pingo.ext.IDENTITY pingo.ext.KEM; step*)
  rw [e]; congr 1; scalar_tac
section
variable {x s} (h : IsSetup x s)
include h
theorem IsSetup.both (j : Usize) (hj : j.val < s.c.N) : x.both j ⦃ r => bytes r.val = s.both j.val ⦄ := by
  have := h.cls.facts.sizes
  have l : x.keys.val.length = 4160 * s.c.N := by rw [← h.keys.2, ← h.keys.1, text, bytes_length]
  have : 4160 * (j.val + 1) ≤ 4160 * s.c.N := Nat.mul_le_mul_left _ hj
  have := usize_big
  unfold store.Setup.both
  simp only [keys_eq, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr, _⟩
  rw [hr, Setup.both, ← h.keys.1, Pingo.Kg.cut_slice _ 4160 j.val _ _ ha (by omega), text]
theorem IsSetup.both_length {j} (hj : j < s.c.N) : (s.both j).length = 4160 := by
  have : 4160 * (j + 1) ≤ 4160 * s.c.N := Nat.mul_le_mul_left _ hj
  simp only [Setup.both, slice, List.length_take, List.length_drop, h.keys.2]; omega
theorem IsSetup.kem (j : Usize) (hj : j.val < s.c.N) : x.kem j ⦃ r => bytes r.val = s.kem j.val ⦄ := by
  unfold store.Setup.kem pingo.ext.IDENTITY
  step with h.both j hj as ⟨b, hb⟩
  have : b.val.length = 4160 := by rw [← h.both_length hj, ← hb, bytes_length]
  step as ⟨r, hr, _⟩
  rw [hr, bytes_drop, hb, Setup.kem]
theorem IsSetup.identity (j : Usize) (hj : j.val < s.c.N) : x.identity j ⦃ r => bytes r.val = s.identity j.val ⦄ := by
  unfold store.Setup.identity pingo.ext.IDENTITY
  step with h.both j hj as ⟨b, hb⟩
  have : b.val.length = 4160 := by rw [← h.both_length hj, ← hb, bytes_length]
  step as ⟨r, hr, _⟩
  rw [hr, Setup.identity, ← hb, ← bytes_take]; simp [List.slice]
theorem IsSetup.opened : x.opened ⦃ r => r.val = s.c.centred + s.c.par.k ⦄ := by
  have := h.cls.facts.sizes
  have := usize_big
  have c : core.option.Option.is_some x.class.centre = true ↔ s.c.Recentred := by
    have := congrArg Option.isSome h.cls.centre
    rw [Option.isSome_map] at this
    by_cases r : s.c.Recentred <;> simp [r] at this ⊢ <;> simp [this]
  unfold store.Setup.opened
  refine spec_bind h.cls.parts ?_
  rintro ⟨l, k⟩ ⟨-, hk⟩
  dsimp only at hk
  simp only [uncurry_apply_pair]
  by_cases r : s.c.Recentred
  · rw [if_pos (c.2 r)]
    step with IsClass.polys h.cls as ⟨p, hp⟩
    have : p.val ≤ 15 := by rw [hp, Class.polys]; omega
    have : k.val ≤ 8 := by omega
    refine spec_mono (show (k + p : Result Usize) ⦃ y => y.val = k.val + p.val ⦄ by step*) fun y hy => ?_
    rw [hy, hk, hp, Class.centred, if_pos r, add_comm]
  · rw [if_neg fun a => r (c.1 a), bind_tc_ok]
    refine spec_mono (show (k + 0#usize : Result Usize) ⦃ y => y.val = k.val ⦄ by step*) fun y hy => ?_
    rw [hy, hk, Class.centred, if_neg r]; simp
theorem IsSetup.body (i : Usize) (hi : i.val < s.c.N) (hw : Words64) : x.body i ⦃ r => r.val = s.c.body i.val ∧ r.val < 2 ^ 45 ⦄ := by
  have F := h.cls.facts
  have := F.sizes
  have big := Pingo.Words64.max hw
  have hm : 1 ≤ s.c.m := by unfold Class.m; omega
  have ch := F.counts.1 (s.c.m - 1) (by omega)
  have ls : x.class.list.sets.val = [] ↔ s.c.sets = [] := by rw [← h.cls.names.2]; simp [nats]
  have lm : (s.c.mine i.val).length ≤ 2 ^ 25 := (List.length_filter_le ..).trans F.counts.2.2.1
  have : s.c.polys ≤ 15 := by unfold Class.polys; omega
  unfold store.Setup.body store.PACKED
  simp only [glaze.list.List.impl.sets, bind_tc_ok]
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun y : Usize => y.val = if s.c.sets = [] then (s.c.N - 1).choose (s.c.m - 1) + 1 else 0) ?_ fun y hy => ?_
  · by_cases e : s.c.sets = []
    · rw [if_pos (by simp [hb, ls.2 e]), if_pos e]
      step with IsClass.n h.cls as ⟨n, hn⟩
      step as ⟨n', hn'⟩
      step with IsClass.m h.cls as ⟨m, hm⟩
      step as ⟨m', hm'⟩
      step with choose_spec n' m' (by omega) (by omega) as ⟨c, hc⟩
      rw [hn', hm', hn, hm] at hc
      step as ⟨z, hz⟩
      rw [hz, hc]
    · rw [if_neg (by simpa [hb] using fun a => e (ls.1 a)), if_neg e]; simp
  have y20 : y.val ≤ 2 ^ 20 + 1 := by rw [hy]; split <;> omega
  step with IsClass.n h.cls as ⟨n, hn⟩
  step as ⟨n', hn'⟩
  step as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step as ⟨d, hd⟩
  step with IsClass.polys h.cls as ⟨p, hp⟩
  have : d.val * p.val ≤ 1472 * 15 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨u, hu⟩
  step with IsClass.own_sets h.cls i hi as ⟨v, hv⟩
  have lv : v.val.length = (s.c.mine i.val).length := by rw [← hv]; simp
  have : u.val * v.val.length ≤ 1472 * 15 * 2 ^ 25 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨w, hw'⟩
  have hw' : w.val = u.val * v.val.length := by simpa using hw'
  step as ⟨z, hz⟩
  refine ⟨?_, by omega⟩
  rw [hz, ha', ha, hn', hn, hy, hw', hu, hd, hp, lv, Class.body]
  by_cases e : s.c.sets = []
  · simp [e, Class.mine]; ring
  · simp [e]
theorem IsSetup.valid {C} (hC : Obeys C) : x.valid ⦃ r => (r = true ↔ Valid C s) ⦄ := by
  have fine (j : Usize) (hj : j.val < s.c.N) : x.fine j ⦃ r => (r = true ↔ C.valid (s.kem j.val) ∧
      ∀ l < j.val, s.kem j.val ≠ s.kem l ∧ s.identity j.val ≠ s.identity l) ⦄ := by
    unfold store.Setup.fine store.Setup.fine_loop
    step with h.kem j hj as ⟨k, hk⟩
    rw [hC.valid, hk, bind_tc_ok]
    refine spec_mono (all_loop _ (fun l => s.kem j.val ≠ s.kem l ∧ s.identity j.val ≠ s.identity l) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
    · intro l it it' b _ hl e
      simp only [store.Setup.fine_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      have : x.apart j l ⦃ r => (r = true ↔ s.kem j.val ≠ s.kem l.val ∧ s.identity j.val ≠ s.identity l.val) ⦄ := by
        unfold store.Setup.apart
        step with h.kem j hj as ⟨u, hu⟩
        step with h.kem l (by omega) as ⟨v, hv⟩
        rw [shared_ne, bind_tc_ok, hu, hv]
        split
        · step with h.identity j hj as ⟨x, hx⟩
          step with h.identity l (by omega) as ⟨y, hy⟩
          rw [shared_ne, hx, hy]; simp_all
        · simp_all
      step with this as ⟨r, hr⟩
      exact ⟨_, rfl, by rw [Bool.and_eq_true, hr]⟩
    · intro it it' b e; simp [store.Setup.fine_loop.body, e]
  unfold store.Setup.valid store.Setup.valid_loop
  step with IsClass.n h.cls as ⟨n, hn⟩
  refine spec_mono (all_loop _ (fun j => C.valid (s.kem j) ∧ ∀ l < j, s.kem j ≠ s.kem l ∧ s.identity j ≠ s.identity l) _ _ _ (by simp) ?_ ?_)
    fun r hr => by simpa [Valid, hn] using hr
  · intro j it it' b _ hj e
    simp only [store.Setup.valid_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with fine j (by omega) as ⟨r, hr⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, hr]⟩
  · intro it it' b e; simp [store.Setup.valid_loop.body, e]
end
theorem kem_seed_spec (seed : Digest) : store.kem_seed seed ⦃ r => bytes r.val.val = hashed "glaze/enrol-kem" (bytes seed.val) 64 ⦄ := by
  unfold store.kem_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hash_spec "glaze/enrol-kem" _ (labels _ (by decide)) _) fun x hx => ?_
  simpa using secret_spec hx 64#usize
theorem identity_seed_spec (seed : Digest) : store.identity_seed seed ⦃ r => bytes r.val.val = hashed "glaze/enrol-identity" (bytes seed.val) 32 ⦄ := by
  unfold store.identity_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hash_spec "glaze/enrol-identity" _ (labels _ (by decide)) _) fun x hx => ?_
  simpa using secret_spec hx 32#usize
variable {C} (hC : Obeys C)
include hC
theorem enrol_spec (seed) : store.enrol seed ⦃ r => text r = enrolled C (bytes seed.val) ⦄ := by
  unfold store.enrol
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, keys_eq]
  step with same_spec seed.to_slice (Array.repeat 64#usize 0#u8).to_slice (by simp) as ⟨b, hb⟩
  have z : bytes (Array.repeat 64#usize 0#u8).to_slice.val = .replicate 64 0 := by decide +kernel
  rw [z, to_slice_val] at hb
  split
  · next c => rw [enrolled, if_pos (hb.1 c)]; simp [text]
  · next c =>
    step with identity_seed_spec seed as ⟨y, hy⟩
    step with hC.identity y.val as ⟨o, ho, lo⟩
    step with kem_seed_spec seed as ⟨w, hw⟩
    step with hC.kemKey w.val as ⟨v, hv, lv⟩
    refine spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity, deref_val])) fun u hu => ?_
    have hu : u.val = o.val := by simpa [alloc.vec.Vec.with_capacity, deref_val] using hu
    refine spec_mono (extend_spec _ _ (by rw [hu]; simp at lo lv ⊢; scalar_tac)) fun r hr => ?_
    rw [text, hr, hu, bytes_append, ho, deref_val, hv, hy, hw, enrolled, if_neg fun a => c (hb.2 a)]
theorem enrolled_spec (seed) (keys : Slice U8) : store.enrolled seed keys ⦃ b => (b = true ↔ bytes keys.val = enrolled C (bytes seed.val)) ⦄ := by
  unfold store.enrolled
  step with enrol_spec hC seed as ⟨v, hv⟩
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, slice_eq,
    show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice from rfl, spec_ok, decide_eq_true_iff]
  rw [← hv, text, bytes_inj]
  rfl

end Refine.GlazeKeygen
