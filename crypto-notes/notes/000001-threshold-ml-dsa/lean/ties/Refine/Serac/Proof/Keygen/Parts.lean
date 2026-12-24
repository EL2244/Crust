import Refine.Serac.Proof.Keygen.Masks
import Refine.Serac.Proof.Keygen.Polys
import Refine.Serac.Proof.Keygen.Planes
import Refine.Serac.Proof.Keygen.Turns
/-! # The turns that make the key -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
open Refine.NunatakCores.Keygen (polys image nats_res digits_length)
open Refine.NunatakCores (scaledF)
open Refine.Mldsa (vq AllRed used IsMatrix)
open Fips204 (Rq ml65 real expandA ntt)
open Refine.SeedEngine.Batch.Build (vec)
variable {r r' : run.Run} {g : keygen.Keygen} {y : State}

/-- The code answers as the turn from r does. -/
def Gave {α : Type} (r : run.Run) (z : Except Abort α × run.Run) (a : core.result.Result Unit Abort) (r' : run.Run) (P : α → Prop) : Prop :=
  match z.1 with
  | .ok v => a = .Ok () ∧ r' = z.2 ∧ Moved r r' ∧ P v
  | .error e => a = .Err e
/-- g' holds y, and differs from g in what it computes alone. -/
def Now (g g' : keygen.Keygen) (y : State) : Prop := Holds g' y ∧ ∃ bits nodes s1 s2, g' = { g with bits, nodes, s1, s2 }
theorem matches_ok {α β : Type} {R : α → β → Prop} {a b} (h : Matches R a (.ok b)) : ∃ v, a = .Ok v ∧ R v b := by
  cases a with
  | Ok v => exact ⟨v, rfl, h⟩
  | Err _ => exact h.elim
theorem matches_err {α β : Type} {R : α → β → Prop} {a e} (h : Matches R a (.error e : Except Abort β)) : a = .Err e := by
  cases a with
  | Ok v => exact h.elim
  | Err _ => exact congrArg _ h

theorem candidates_spec {z} (H : Holds g y) (e : candidates g.layout y r = some z) :
    keygen.Keygen.candidates g r ⦃ a g' => Gave r z a r (Now g g') ⦄ := by
  have cs := consts
  obtain ⟨s, a, e1, h1, -, -, e⟩ := wide_bind e
  obtain ⟨s1, b, e2, h2, -, -, e⟩ := told_bind e
  obtain ⟨⟨la, lb⟩, e⟩ := need_bind e
  have := h1.length; have := h2.length
  unfold keygen.Keygen.candidates
  simp only [Std.uncurry, e1, e2, bind_tc_ok]
  refine spec_bind Scripts.OnKeys.bits_spec fun n hn => spec_bind (bitsP' s s1 n (by omega) (by omega) (by omega) h1.1) fun o ho => ?_
  rw [hn, ← nats_resP h1.1, ← nats_resP h2.1, h1.2, h2.2] at ho
  rcases refuses_bind e with ⟨err, c, rfl⟩ | ⟨bits, c, e⟩ <;> rw [c] at ho
  · simp only [matches_err ho, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
  obtain ⟨v, rfl, hv⟩ := matches_ok ho
  have hv := holdsP_nats hv
  have lv := digitsP_length c
  have := hv.length
  cases pure_some e
  simp only [Roots.branch_ok, bind_tc_ok, zread]
  step as ⟨i, hi⟩
  have hi : i.val = 108 := by simp [hi, cs]
  step as ⟨s2, h3, l3⟩
  simp only [lift, bind_tc_ok]
  have ht : HoldsP s2.val (bits.take 108) := by
    rw [h3, hi, ← hv.2]
    exact ⟨fun x hx => hv.1 x (List.mem_of_mem_take (by simpa [List.slice] using hx)), by simp [List.slice]⟩
  refine spec_bind (leaves_spec s2 _ (n := 9) ht (by simp) (by rw [ht.length]; simp [lv]) (by norm_num)) fun nd hn => (spec_ok _).2 ?_
  rw [show nats _ = List.replicate 12 329 by simp [nats, cs]] at hn
  exact ⟨rfl, rfl, .refl _, ⟨H.fixed, hv, hn, H.s₁, H.s₂⟩, _, _, _, _, rfl⟩

theorem holdsP_words {x : List Fp} (h : x.length < 2 ^ 32) : HoldsP (vec (x.map fun y => u64 y.val)).val x := by
  have _ : NeZero wideP := ⟨wideP_pos.ne'⟩
  rw [NunatakCores.Proof.vec_val (by simpa)]
  refine holdsP_nats ?_
  rw [nats, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  have : y.val < 2 ^ 64 := (ZMod.val_lt y).trans (by decide)
  show (BitVec.ofNat 64 y.val).toNat = _
  rw [BitVec.toNat_ofNat]; omega
theorem moves_loop (t : Wire × Wire × alloc.vec.Vec Wire) (v : alloc.vec.Vec (Wire × Public)) (w : Wire) {x₁ x₂ : store.Data × ℕ} {v₁ v₂ a b z}
    (p1 : point w r = some (.ok x₁, r)) (p2 : point t.1 r = some (.ok x₂, r)) (d1 : x₁.1 = .Wide v₁) (d2 : x₂.1 = .Wide v₂) (h1 : HoldsP v₁.val a)
    (h2 : HoldsP v₂.val b) (la : a.length = 1280) (lb : b.length = 1280) (n1 : w ∉ v.val.map (·.1)) (n2 : t.1 ∉ v.val.map (·.1))
    (e : inRuns v.val (List.zipWith (· + ·) a b) givePrimes r = some z) :
    keygen.Keygen.first_part_loop1 ⟨0#usize, v.len⟩ r t v w 0#usize ⦃ r' => z = (.ok (), r') ∧ Moved r r' ⦄ := by
  have := @usize_big
  obtain ⟨u, s, e0, e'⟩ := (Calm.foldlM (fun _ _ => (reads_point _).calm.then fun _ => (reads_need _).calm.then fun _ =>
    (calm_givePrimes _ _).then fun _ => (reads_pure _).calm) _).bind e
  cases pure_some e'
  unfold keygen.Keygen.first_part_loop1
  refine loop_calm _ _ _ (fun _ (x : run.Run × Usize) rest c => x.1 = c ∧ Moved r c ∧ point w c = some (.ok x₁, c) ∧ point t.1 c = some (.ok x₂, c) ∧
    x.2.val ≤ 1280 ∧ rest = (List.zipWith (· + ·) a b).drop x.2.val) _ _ _ _ (by simp) e0 ⟨rfl, .refl _, p1, p2, by simp, rfl⟩ ?_ ?_
  · rintro i k it it' ⟨c, j⟩ _ _ x t₁ c₁ hi hx en ⟨rfl, m, q1, q2, hj, rfl⟩ e
    obtain rfl : k = i.val := by simpa using hi.symm
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨p, e1, e⟩ := read_point e
    obtain ⟨n, e⟩ := need_bind e
    obtain ⟨c', e2, m', gv, e⟩ := primes_bind e
    cases pure_some e
    obtain ⟨cnt, e3, hc⟩ := count_eq e1
    dsimp only at hj
    simp only [List.length_drop, List.length_zipWith, la, lb] at n
    simp only [keygen.Keygen.first_part_loop1.body, en, bind_tc_ok, Std.uncurry, wide_eq q1 d1, wide_eq q2 d2, run.Run.impl.plan, vec_at v i hk, e3]
    refine spec_bind (added_spec _ _ j cnt (by simpa using h1) (by simpa using h2) (by omega) (by omega)) fun o ho => ?_
    have lo : o.val.length = p.2 := by rw [ho.length]; simp; omega
    step as ⟨j', hj'⟩
    rw [gv o (hc ▸ ho), bind_tc_ok]
    obtain rfl : c₁ = setPoint c _ _ := (Prod.mk.inj (give_some e2).1).2
    have mem : v.val[i.val].1 ∈ v.val.map (·.1) := List.mem_map_of_mem (List.getElem_mem hk)
    have k1 : w ≠ v.val[i.val].1 := fun c => n1 (c ▸ mem)
    have k2 : t.1 ≠ v.val[i.val].1 := fun c => n2 (c ▸ mem)
    refine (spec_ok _).2 ⟨_, rfl, rfl, m.trans m', by rw [point_setPoint _ k1, q1]; rfl,
      by rw [point_setPoint _ k2, q2]; rfl, by simp at hj' ⊢; omega, ?_⟩
    simp only [List.drop_drop]; congr 1; simp at hj' ⊢; omega
  · rintro it it' ⟨c, j⟩ en ⟨rfl, m, -⟩
    simp only [keygen.Keygen.first_part_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, m⟩
theorem in_runs_spec (runs : Slice (Wire × Public)) (v : Slice U32) {z} (rv : Red v.val) (lv : v.val.length ≤ 4096)
    (e : inRuns runs.val (v.val.map res) giveResidues r = some z) : keygen.in_runs r runs v ⦃ r' => z = (.ok (), r') ∧ Moved r r' ⦄ := by
  have := @usize_big
  obtain ⟨u, s, e0, e'⟩ := (Calm.foldlM (fun _ _ => (reads_point _).calm.then fun _ => (reads_need _).calm.then fun _ =>
    (calm_giveResidues _ _).then fun _ => (reads_pure _).calm) _).bind e
  cases pure_some e'
  unfold keygen.in_runs keygen.in_runs_loop
  refine loop_calm _ _ _ (fun _ (x : run.Run × Usize) rest c => x.1 = c ∧ Moved r c ∧ x.2.val ≤ v.val.length ∧ rest = (v.val.map res).drop x.2.val)
    _ _ _ _ (by simp) e0 ⟨rfl, .refl _, by simp, rfl⟩ ?_ ?_
  · rintro i k it it' ⟨c, j⟩ _ _ x t₁ c₁ hi hx en ⟨rfl, m, hj, rfl⟩ e
    obtain rfl : k = i.val := by simpa using hi.symm
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨p, e1, e⟩ := read_point e
    obtain ⟨n, e⟩ := need_bind e
    obtain ⟨_, c', e2, e⟩ := (calm_giveResidues _ _).bind e
    cases pure_some e
    obtain ⟨cnt, e3, hc⟩ := count_eq e1
    dsimp only at hj
    simp only [List.length_drop, List.length_map] at n
    simp only [keygen.in_runs_loop.body, en, bind_tc_ok, Std.uncurry, run.Run.impl.plan, slice_at runs i hk, e3]
    step as ⟨j1, h1⟩
    step as ⟨s, hs, ls⟩
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun o ho => ?_
    rw [give_residues_eq e2 o (fun x hx => rv x (by rw [ho, hs] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      (by rw [ho, hs, List.slice, h1, ← hc, List.map_take, List.map_drop]; congr 1; omega), bind_tc_ok]
    step as ⟨j2, h2⟩
    exact ⟨_, rfl, rfl, m.trans (give_moved e2).2, by dsimp only; omega, by simp only [List.drop_drop]; congr 1; omega⟩
  · rintro it it' ⟨c, j⟩ en ⟨rfl, m, -⟩
    simp only [keygen.in_runs_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, m⟩

theorem joinedP {α β : Type} {l : List α} {f : α → Turn (store.Data × ℕ)} {call n z} {k : List ℕ → Turn β} (hf : ∀ a, Reads (f a))
    (hc : ∀ a x v, f a r = some (.ok x, r) → x.1 = .Wide v → call a = ok v.deref)
    (e : (joined l (fun x => do (·.map ZMod.val) <$> primes (← f x)) n >>= k) r = some z) :
    ∃ all, Cat call l all ∧ RedP all ∧ all.length = n ∧ k (nats all) r = some z := by
  have rd (a) : Reads (do (·.map ZMod.val) <$> primes (← f a) : Turn (List ℕ)) := (hf a).then fun _ => (reads_primes _).map _
  obtain ⟨ys, e1, e⟩ := (reads_joined rd).bind e
  obtain ⟨all, c, h, n⟩ := joined_cat (call := call) (good := (·.val < wideP)) (g := (·.val)) rd (fun a y h => by
    obtain ⟨x, h1, h⟩ := (hf a).bind h
    obtain ⟨u, h2, rfl⟩ := map_value h
    obtain ⟨v, b, -, -, -, d, rfl⟩ := primes_some h2
    exact ⟨_, hc a x v h1 b, by rw [deref_val]; exact ⟨d, (nats_resP d).symm⟩⟩) e1
  exact ⟨all, c, h.1, n, by rwa [← h.2] at e⟩
theorem joinedQ {α β : Type} {l : List α} {f : α → Turn (store.Data × ℕ)} {call n z} {k : List ℕ → Turn β} (hf : ∀ a, Reads (f a))
    (hc : ∀ a x v, f a r = some (.ok x, r) → x.1 = .Residues v → call a = ok v.deref)
    (e : (joined l (fun x => do (·.map ZMod.val) <$> residues (← f x)) n >>= k) r = some z) :
    ∃ all, Cat call l all ∧ Red all ∧ all.length = n ∧ k (nats all) r = some z := by
  have rd (a) : Reads (do (·.map ZMod.val) <$> residues (← f a) : Turn (List ℕ)) := (hf a).then fun _ => (reads_residues _).map _
  obtain ⟨ys, e1, e⟩ := (reads_joined rd).bind e
  obtain ⟨all, c, h, n⟩ := joined_cat (call := call) (good := (·.val < q)) (g := (·.val)) rd (fun a y h => by
    obtain ⟨x, h1, h⟩ := (hf a).bind h
    obtain ⟨u, h2, rfl⟩ := map_value h
    obtain ⟨v, b, -, -, d, rfl⟩ := residues_some h2
    exact ⟨_, hc a x v h1 b, by rw [deref_val]; exact ⟨d, (nats_res d).symm⟩⟩) e1
  exact ⟨all, c, h.1, n, by rwa [← h.2] at e⟩

/-- The part of keyParts on s₂. -/
def secondPart (L : keygen.program.Layout) (y : State) : Turn State := do
  let read (g : Wire × Wire × Public → Turn (store.Data × ℕ)) := joined L.trits_q.val (fun x => do (·.map ZMod.val) <$> residues (← g x)) 3080
  let s₂ := paired 1536 (← refuses (SeedEngine.trits (← read (point ·.1)) (← read (point ·.2.1)) (← read (told ·.2.2)) 3072))
  let s₂ := (polys 6 s₂).map ntt
  L.factor.forM fun w => giveF w ((List.range 256).map (scaledF (polys 5 []) s₂))
  pure { y with s₂ }
theorem first_spec {z} (e : keyParts g.layout y r = some z) : keygen.Keygen.first_part g r ⦃ a r' =>
    (∃ err, a = .Err err ∧ z.1 = .error err) ∨ a = .Ok () ∧ Moved r r' ∧ secondPart g.layout y r' = some z ⦄ := by
  have := nonce_val; have := @usize_big
  obtain ⟨a, c1, r1, l1, e⟩ := joinedP (fun _ => reads_point _) (fun _ _ _ a b => wide_eq a b) e
  obtain ⟨b, c2, r2, l2, e⟩ := joinedP (fun _ => reads_point _) (fun _ _ _ a b => wide_eq a b) e
  obtain ⟨c, c3, r3, l3, e⟩ := joinedP (fun _ => reads_told _) (fun _ _ _ a b => public_wide_eq a b) e
  unfold keygen.Keygen.first_part
  refine spec_bind (runs_p_spec (a := a) (b := b) (c := c) _ (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val])
    ⟨by omega, by omega, by omega⟩) fun ⟨x1, x2, x3⟩ ⟨h1, h2, h3⟩ => ?_
  simp only [Std.uncurry_apply_pair, zread, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (tritsP' _ _ _ i (by simp [h3, l3]) (by simp [h3, l3]; omega) (by simp [h1, h3, l1, l3]) (by simpa [h1]) (by simp [h2, h3, l2, l3])
    (by simpa [h2])) fun o ho => ?_
  simp only [deref_val, h1, h2, h3, show i.val = 2560 by omega] at ho
  rcases refuses_bind e with ⟨err, d, rfl⟩ | ⟨t, d, e⟩ <;> rw [d] at ho
  · simp only [matches_err ho, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; exact .inl ⟨_, rfl, rfl⟩
  obtain ⟨v, rfl, hv⟩ := matches_ok ho
  obtain ⟨s, g1, m1, gv, e⟩ := primes_bind e
  obtain ⟨x, p2, e⟩ := read_point e
  obtain ⟨u, e2, e⟩ := (reads_primes _).bind e
  obtain ⟨⟨lu, n2, n1⟩, e⟩ := need_bind e
  obtain ⟨w, d2, -, -, -, rw', rfl⟩ := primes_some e2
  simp only [Roots.branch_ok, bind_tc_ok]
  refine spec_bind (zeros_spec _) fun s4 h4 => spec_bind (paired_spec v s4 (holdsP_nats hv) (digitsP_length d) (by rw [h4, List.length_replicate, nonce_val])) fun s5 h5 => ?_
  rw [gv s5 h5, bind_tc_ok]
  have calm : Calm (inRuns g.layout.moves.val (List.zipWith (· + ·) (paired 1280 t) (w.val.map resP)) givePrimes) :=
    (Calm.foldlM (fun _ _ => (reads_point _).calm.then fun _ => (reads_need _).calm.then fun _ =>
      (calm_givePrimes _ _).then fun _ => (reads_pure _).calm) _).then fun _ => (reads_pure _).calm
  obtain ⟨_, s', e3, e⟩ := calm.bind e
  refine spec_bind (moves_loop _ _ _ (point_setPoint_same g1) p2 rfl d2 (holdsP_words (by simp [paired])) ⟨rw', rfl⟩ (by simp [paired]) lu n1
    (fun c => n2 (List.mem_cons_of_mem _ c)) e3) fun r2 ⟨h, m2⟩ => (spec_ok _).2 (.inr ⟨rfl, m1.trans m2, ?_⟩)
  cases h; exact e
theorem second_spec {z} (H : Holds g y) (e : secondPart g.layout y r = some z) :
    keygen.Keygen.second_part g r ⦃ a g' r' => Gave r z a r' (Now g g') ⦄ := by
  have := core_val; have := @usize_big
  obtain ⟨a, c1, r1, l1, e⟩ := joinedQ (fun _ => reads_point _) (fun _ _ _ a b => residues_eq a b) e
  obtain ⟨b, c2, r2, l2, e⟩ := joinedQ (fun _ => reads_point _) (fun _ _ _ a b => residues_eq a b) e
  obtain ⟨c, c3, r3, l3, e⟩ := joinedQ (fun _ => reads_told _) (fun _ _ _ a b => public_residues_eq a b) e
  unfold keygen.Keygen.second_part
  refine spec_bind (runs_q_spec (a := a) (b := b) (c := c) _ (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val])
    ⟨by omega, by omega, by omega⟩) fun ⟨x1, x2, x3⟩ ⟨h1, h2, h3⟩ => ?_
  simp only [Std.uncurry_apply_pair, zread, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (Roots.trits_spec _ _ _ i (by simp [h3, l3]) (by simp [h3, l3]; omega) (by simp [h1, h3, l1, l3]) (by simpa [h1])
    (by simp [h2, h3, l2, l3]) (by simpa [h2])) fun o ho => ?_
  simp only [deref_val, h1, h2, h3, show i.val = 3072 by omega] at ho
  rcases refuses_bind e with ⟨err, d, rfl⟩ | ⟨t, d, e⟩ <;> rw [d] at ho
  · simp only [matches_err ho, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
  obtain ⟨v, rfl, hv⟩ := matches_ok ho
  simp only [Roots.branch_ok, bind_tc_ok]
  refine spec_bind (second_loop _ v H.s₂.1 hv (digits_length d)) fun v2 ⟨a1, a2, a3⟩ => ?_
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Mldsa.vector_ntt_spec _ 6#usize a2) fun s5 ⟨d1, d2, d3⟩ => ?_
  have d2 : vq s5.val 6 = (polys 6 (paired 1536 t)).map ntt := by rw [← a3]; exact d2
  have now : Now g { g with s2 := ⟨s5⟩ } { y with s₂ := (polys 6 (paired 1536 t)).map ntt } :=
    ⟨⟨H.fixed, H.bits, H.nodes, H.s₁, d3.1.trans a1, d1, d2⟩, _, _, _, _, rfl⟩
  dsimp only at e
  cases hf : g.layout.factor with
  | none =>
    rw [hf] at e
    cases pure_some e
    exact (spec_ok _).2 ⟨rfl, rfl, .refl _, now⟩
  | some w =>
    rw [hf] at e
    obtain ⟨_, s, e1, e⟩ := (calm_giveF _ _).bind e
    cases pure_some e
    refine spec_bind (factor_spec _ (by simpa using d1)) fun v4 ⟨f1, f2⟩ => ?_
    rw [give_f_eq e1 v4 f1 (by rw [f2, deref_val]; exact congrArg (fun x => List.map (scaledF _ x) _) d2), bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, (give_moved e1).2, now⟩

end Refine.Serac.Proof.Keygen
