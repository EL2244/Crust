import Refine.GyreHelpedBatch.Proof.KeyPrograms
/-! # Batch 2 of key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open keycircuit

theorem slots_elem (c : Fin 11 → Fq) : slots.elt c = elem c := by
  simp only [Key.Slots.elt, Module.Basis.equivFun_ofEquivFun]; rfl
theorem slots_coords (y : F11) : slots.coords y = coords y := by
  simp only [Key.Slots.coords, Module.Basis.equivFun_ofEquivFun]; rfl
theorem slots_basis (a : Fin 11) : slots.basis a = AdjoinRoot.root modulus ^ (a : ℕ) := by
  have := slots_elem (Pi.single a 1)
  rw [Key.Slots.elt, Module.Basis.equivFun_symm_apply, Finset.sum_eq_single a (fun b _ h => by simp [h]) (by simp)] at this
  rw [Pi.single_eq_same, one_smul] at this
  rw [this, elem, Finset.sum_eq_single a (fun b _ h => by simp [h]) (by simp)]
  simp
theorem coords_pow (k : Fin 11) : coords (AdjoinRoot.root modulus ^ (k : ℕ)) = Pi.single k 1 := by
  rw [← coords_elem (Pi.single k 1), elem, Finset.sum_eq_single k (fun b _ h => by simp [h]) (by simp)]
  simp
theorem mulCoef_eq (a b c : Fin 11) : slots.mulCoef a b c = if a.val + b.val = c.val then 1 else if a.val + b.val = c.val + 11 then 2 else 0 := by
  have e : slots.mulCoef a b c = coords (AdjoinRoot.root modulus ^ (a.val + b.val)) c := by
    rw [pow_add, ← slots_basis, ← slots_basis, ← slots_coords]; rfl
  have := a.2; have := b.2; have := c.2
  rw [e]
  by_cases h : a.val + b.val < 11
  · rw [coords_pow ⟨_, h⟩, Pi.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · rw [show a.val + b.val = 11 + (a.val + b.val - 11) by omega, pow_add, root_pow,
      show (2 : F11) * _ = (2 : Fq) • AdjoinRoot.root modulus ^ (a.val + b.val - 11) by rw [two_smul, two_mul], coords_smul,
      coords_pow ⟨_, by omega⟩, Pi.smul_apply, Pi.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp
theorem mul_row (y : Fin 11 → Fq) (a c : Fin 11) : ∑ b, slots.mulCoef a b c • y b =
    (if c.val < a.val then 2 else 1) * y ⟨(c.val + 11 - a.val) % 11, Nat.mod_lt _ (by decide)⟩ := by
  have := a.2; have := c.2
  rw [Finset.sum_eq_single ⟨(c.val + 11 - a.val) % 11, Nat.mod_lt _ (by decide)⟩ (fun b _ h => ?_) (by simp), mulCoef_eq, smul_eq_mul]
  · show (if a.val + (c.val + 11 - a.val) % 11 = c.val then 1 else if a.val + (c.val + 11 - a.val) % 11 = c.val + 11 then 2 else 0 : Fq) * _ = _
    split_ifs <;> first | rfl | omega
  · have hb : b.val < 11 := b.2
    have hn : b.val ≠ (c.val + 11 - a.val) % 11 := fun e => h (Fin.ext e)
    clear h
    rw [mulCoef_eq a b c, if_neg (show ¬ a.val + b.val = c.val by omega), if_neg (show ¬ a.val + b.val = c.val + 11 by omega), zero_smul]

variable [Wide]
theorem product_spec {x y : Fin 11 → Fq} (a b : extension.Ext 11#usize) (ha : IsF a (elem x)) (hb : IsF b (elem y))
    (out : alloc.vec.Vec shows.Show) (ho : out.val.length < 2 ^ 50) : product_shows a b out ⦃ r => ∃ l, r.val = out.val ++ l ∧ l.length = 11 ∧
      ∀ c : Fin 11, IsShow l[c.val]! (slots.mulShow x y 0 c) ∧ l[c.val]!.kind = .Keep ⦄ := by
  have := Wide.max
  rw [IsF, coords_elem] at ha hb
  have inner (c : Usize) (hc : c.val < 11) (s : shows.Show) (h1 : IsShow s ⟨[], 0⟩) (h2 : s.kind = .Keep) :
      product_shows_loop0_loop0 ⟨0#usize, 11#usize⟩ a b c s ⦃ a' b' s' => a' = a ∧ b' = b ∧
        IsShow s' (slots.mulShow x y 0 ⟨c.val, hc⟩) ∧ s'.kind = .Keep ⦄ := by
    unfold product_shows_loop0_loop0
    refine index_loop _ (fun k (u : _ × _ × shows.Show) => u.1 = a ∧ u.2.1 = b ∧
      IsShow u.2.2 ⟨(slots.mulShow x y 0 ⟨c.val, hc⟩).pairs.take k, 0⟩ ∧ u.2.2.kind = .Keep) _ _ _ _ (by simp) ⟨rfl, rfl, h1, h2⟩ ?_ ?_
    · rintro i it it' ⟨a', b', s⟩ hi e ⟨ea, eb, g1, g2⟩
      obtain rfl : a = a' := ea.symm
      obtain rfl : b = b' := eb.symm
      have hi : i.val < 11 := hi
      simp only [product_shows_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2, _⟩
      step as ⟨j, ej⟩
      have jl : j.val < 11 := by omega
      have bj := hb.ofFn_get ⟨j.val, jl⟩
      have : (if i > c then do
          let i3 ← extension.tail 11#usize
          let i4 ← Array.index_usize b j
          mldsa.ring.mul i3 i4 else Array.index_usize b j) ⦃ r => Is r ((if c.val < i.val then 2 else 1) * y ⟨j.val, jl⟩) ⦄ := by
        split
        · rw [if_pos (by scalar_tac), show extension.tail 11#usize = ok 2#u32 by simp [extension.tail], bind_tc_ok]
          step with array_get b j jl as ⟨z, hz⟩
          exact mul_is (show Is 2#u32 2 from rfl) (hz ▸ bj)
        · rw [if_neg (by scalar_tac), one_mul]
          exact spec_mono (array_get b j jl) fun z hz => hz ▸ bj
      step with this as ⟨z, hz⟩
      step with array_get a i hi as ⟨v, hv⟩
      step with show_pair g1 (by rw [GyreHelped.Small, List.length_take]; omega) (hv ▸ ha.ofFn_get ⟨i.val, hi⟩) hz as ⟨s', k1, k2⟩
      refine ⟨_, rfl, rfl, rfl, ?_, k2.trans g2⟩
      rw [List.take_add_one, Key.Slots.mulShow, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi), List.getElem_finRange]
      convert k1 using 2
      simp only [Option.map_some, Option.toList_some, Fin.cast_mk, mul_row]
      rw [show (⟨j.val, jl⟩ : Fin 11) = ⟨(c.val + 11 - i.val) % 11, Nat.mod_lt _ (by decide)⟩ from Fin.ext (show j.val = (c.val + 11 - i.val) % 11 by omega)]
      exact congrArg (fun z => _ ++ [(x ⟨i.val, hi⟩, z)]) (mul_row y ⟨i.val, hi⟩ ⟨c.val, hc⟩)
    · rintro it it' ⟨a', b', s⟩ e ⟨ea, eb, g1, g2⟩
      obtain rfl : a = a' := ea.symm
      obtain rfl : b = b' := eb.symm
      simp only [product_shows_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_, g2⟩
      rw [List.take_of_length_le (by simp [Key.Slots.mulShow])] at g1
      exact ⟨g1.left, g1.right, g1.lin.trans (by simp [Key.Slots.mulShow])⟩
  unfold product_shows product_shows_loop0
  refine spec_mono (append_loop' _ (fun x => (a, b, x)) id (fun c s => ∀ hc : c < 11, IsShow s (slots.mulShow x y 0 ⟨c, hc⟩) ∧ s.kind = .Keep)
    _ out ?_ ?_) ?_
  · intro c it it' x hc e hx
    have hc : c.val < 11 := hc
    simp only [product_shows_loop0.body, e, bind_tc_ok]
    step with show_sized as ⟨s, h1, h2⟩
    step with inner c hc s h1 h2 as ⟨a', b', s', g1, g2, g3, g4⟩
    step as ⟨x', hx'⟩
    exact ⟨s', x', fun _ => ⟨g3, g4⟩, hx', by rw [g1, g2]⟩
  · intro it it' x e
    simp [product_shows_loop0.body, e]
  · rintro _ ⟨x, l, rfl, g1, g2, g3⟩
    exact ⟨l, g1, g2, fun c => g3 c c.2 c.2⟩

theorem BySlot.get {N : ℕ} {l} {x : Fin N → Fin 256 → Fin 11 → Fq} (h : BySlot l x) :
    l.length = N ∧ ∀ i : Fin N, HoldsF l[i.val]!.val (ofFn fun p => elem (x i p)) := forall₂_finRange.1 h
theorem place_split (u : ℕ) : Key.prodPlace 11 (u / 2816) (u % 2816 / 11) (u % 2816 % 11) = u := by unfold Key.prodPlace; omega

theorem sigmas_runs {N : ℕ} (t : Fq) (K : Fin N → Fin 284 → Fin 11 → Fq) (base : Fin 256 → Fin 11 → Fq) (k sigma : alloc.vec.Vec _)
    (h1 : 1 ≤ N) (hN : N ≤ 1024) (hk : BySlot k.val fun i p => K i (slotOf p)) (hs : HoldsF sigma.val (ofFn fun p => elem (base p)))
    (τ : ℕ → Fq) (f : shows.Fresh) (h0 : f.next.val = 0) :
    Runs (At 1 t) Sigmas.Insts.Gyre_helpedShowsProgram (productSizes N) (fun p x => p.sigmas ⦃ s => BySlot s.val x ⦄) τ
      (Key.products (At 1 t) slots N K base τ) ⟨0#usize, k, sigma, .new _⟩ f 0 0 := by
  have := Wide.max
  obtain ⟨kl, kg⟩ := hk.get
  have sl := hs.len
  have within (p : Sigmas) : Within Sigmas.Insts.Gyre_helpedShowsProgram (productSizes N) p f := ⟨h0.le, (spec_ok _).2 rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Show Fq, ∀ u, x u = (Key.prodShows slots N K base).getD u ⟨[], 0⟩ := ⟨_, fun _ => rfl⟩
  have row (i : Usize) (hi : i.val < N) (out : alloc.vec.Vec shows.Show) (ho : out.val.length < 2 ^ 40) :
      Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0 ⟨0#usize, 256#usize⟩ k sigma out i ⦃ r => ∃ l, r.val = out.val ++ l ∧
        l.length = 2816 ∧ ∀ j < 2816, IsShow l[j]! (x (2816 * i.val + j)) ∧ l[j]!.kind = .Keep ⦄ := by
    unfold Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0
    refine spec_mono (rows_loop _ 11 (fun p c s => IsShow s (x (Key.prodPlace 11 i.val p c)) ∧ s.kind = .Keep) _ out ?_ ?_) ?_
    · intro p it it' y hp e hy
      have hp : p.val < 256 := hp
      have g := kg ⟨i.val, hi⟩
      simp only [Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_get k i (by omega) as ⟨v, hv⟩
      subst hv
      step with vec_get _ p (by rw [g.len]; exact hp) as ⟨a, ha⟩
      step with vec_get sigma p (by omega) as ⟨b, hb⟩
      step with product_spec a b (ha ▸ g.ofFn_get ⟨p.val, hp⟩) (hb ▸ hs.ofFn_get ⟨p.val, hp⟩) y (by omega) as ⟨l, y', e1, e2, e3⟩
      refine ⟨l, y', e2, fun c hc => ?_, e1, rfl⟩
      have := Key.getD_prodShows slots N K base ⟨i.val, hi⟩ ⟨p.val, hp⟩ ⟨c, hc⟩ ⟨[], 0⟩
      exact (show x (Key.prodPlace 11 i.val p.val c) = _ from (hx _).trans this) ▸ e3 ⟨c, hc⟩
    · intro it it' y e
      simp [Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0.body, e]
    · rintro r ⟨l, e1, e2, e3⟩
      refine ⟨l, e1, e2, fun j hj => ?_⟩
      have := e3 (j / 11) (show j / 11 < 256 by omega) (j % 11) (by omega)
      rwa [Nat.div_add_mod, show Key.prodPlace 11 i.val (j / 11) (j % 11) = 2816 * i.val + j by unfold Key.prodPlace; omega] at this
  have xl := Key.length_prodShows slots N K base
  replace xl : (Key.prodShows slots N K base).length = N * 256 * 11 := xl
  unfold Key.products Circ.bind Runs
  show Sigmas.Insts.Gyre_helpedShowsProgram.ask _ _ ⦃ _ ⦄
  unfold Sigmas.Insts.Gyre_helpedShowsProgram.ask
  step as ⟨i, hi⟩
  rw [if_neg (by simp; scalar_tac)]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have all (out : alloc.vec.Vec shows.Show) (ho : out.val = []) : Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0 ⟨0#usize, k.len⟩ k sigma out ⦃ r =>
      Round r.val 0 (N * 256 * 11) x ⦄ := by
    unfold Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0
    refine spec_mono (rows_loop _ 2816 (fun i j s => IsShow s (x (2816 * i + j)) ∧ s.kind = .Keep) _ out ?_ ?_) ?_
    · intro i it it' y hi e hy
      rw [vec_len_val] at hi
      rw [ho, List.length_nil] at hy
      simp only [Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0.body, e, bind_tc_ok]
      step with row i (by omega) y (by omega) as ⟨l, y', e1, e2, e3⟩
      exact ⟨l, y', e2, e3, e1, rfl⟩
    · intro it it' y e
      simp [Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0.body, e]
    · rintro r ⟨l, e1, e2, e3⟩
      rw [vec_len_val] at e2 e3
      rw [ho, List.nil_append] at e1
      refine ⟨by rw [e1]; omega, fun u hu => ?_⟩
      have := e3 (u / 2816) (by omega) (u % 2816) (by omega)
      rwa [Nat.div_add_mod, ← e1] at this
  step with all _ (with_capacity_val _) as ⟨v, hv⟩
  have yl : ((Key.prodShows slots N K base).mapIdx fun u x => (⟨x.pairs, x.lin - τ u⟩ : Show Fq)).length = N * 256 * 11 := by
    rw [List.length_mapIdx, xl]
  refine ⟨List.ne_nil_of_length_pos (by omega), within _, hv.asks τ _ yl fun u hu => ?_, by rw [hv.kept_all]; simp [productSizes, Sizes.randoms],
    by rw [yl]; simp [productSizes, Sizes.covers], fun o outs ho hA => ?_⟩
  · have e : x u = (Key.prodShows slots N K base)[u]'(by omega) := (hx u).trans (List.getD_eq_getElem _ _ _)
    rw [List.getElem_mapIdx, e, if_neg (by omega)]
    refine ⟨rfl, ?_, by simp⟩
    rw [← e, ← place_split u, show x _ = _ from (hx _).trans (Key.getD_prodShows slots N K base ⟨u / 2816, by omega⟩
      ⟨u % 2816 / 11, by omega⟩ ⟨u % 2816 % 11, Nat.mod_lt _ (by decide)⟩ ⟨[], 0⟩)]
    simp [GyreHelped.Small, Key.Slots.mulShow]
  obtain ⟨ol, hA⟩ := hv.answers (ho.trans yl) hA
  simp only [Nat.not_lt_zero, if_false, zero_add, Nat.sub_zero] at hA
  let w (u : ℕ) : Fq := kept (At 1 t) (τ u) (o.getD u 0)
  have cell (i p : Usize) (hi : i.val < N) (hp : p.val < 256) :
      Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0 ⟨0#usize, 11#usize⟩ outs i p (Array.repeat 11#usize 0#u32) ⦃ e =>
        IsF e (elem fun c => w (Key.prodPlace 11 i.val p.val c)) ⦄ := by
    unfold Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0
    refine spec_mono (fill_loop _ (fun c a => Is a (w (Key.prodPlace 11 i.val p.val c))) _ _ _ (by simp) (by simp) ?_ ?_)
      fun r h => isF_slot fun c => h.1 c (by simp) c.2
    · intro c it it' z _ hc e _ _
      have hc : c.val < 11 := hc
      simp only [Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      have e5 : i4.val = Key.prodPlace 11 i.val p.val c.val := by unfold Key.prodPlace; omega
      obtain ⟨q, g1, g2⟩ := hA i4.val (by omega)
      step with slice_get outs i4 (by omega) as ⟨y, hy⟩
      rw [hy, g1]
      simp only [shows.Out.point, bind_tc_ok]
      step as ⟨z', hz⟩
      exact ⟨q, e5 ▸ g2, by rw [hz]⟩
    · intro it it' z e
      simp [Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0.body, e]
  have line (i : Usize) (hi : i.val < N) (r : alloc.vec.Vec _) (hr : r.val = []) :
      Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0 ⟨0#usize, 256#usize⟩ outs i r ⦃ r =>
        HoldsF r.val (ofFn fun p : Fin 256 => elem fun c => w (Key.prodPlace 11 i.val p c)) ⦄ := by
    unfold Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0
    refine spec_mono (push_loop _ (fun p e => IsF e (elem fun c => w (Key.prodPlace 11 i.val p c))) _ r hr ?_ ?_)
      fun r h => holdsF_ofFn h.1 fun p => h.2 p p.2
    · intro p it it' z hp e hz
      have hp : p.val < 256 := hp
      simp only [Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0.body, e, bind_tc_ok]
      step with cell i p hi hp as ⟨a, ha⟩
      step as ⟨z', hz'⟩
      exact ⟨a, z', ha, hz', rfl⟩
    · intro it it' z e
      simp [Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0.body, e]
  have lines (r : alloc.vec.Vec _) (hr : r.val = []) : Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0 ⟨0#usize, k.len⟩ r outs ⦃ r =>
      BySlot r.val fun (i : Fin N) p c => w (Key.prodPlace 11 i p c) ⦄ := by
    unfold Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0
    refine spec_mono (push_loop _ (fun i (e : alloc.vec.Vec _) => HoldsF e.val (ofFn fun p : Fin 256 => elem fun c => w (Key.prodPlace 11 i p c)))
      _ r hr ?_ ?_) fun r h => forall₂_finRange.2 ⟨h.1.trans kl, fun i => h.2 i (by rw [vec_len_val, kl]; exact i.2)⟩
    · intro i it it' z hi e hz
      rw [vec_len_val] at hi
      simp only [Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0.body, e, bind_tc_ok]
      step with line i (by omega) _ (with_capacity_val _) as ⟨a, ha⟩
      step as ⟨z', hz'⟩
      exact ⟨a, z', ha, hz', rfl⟩
    · intro it it' z e
      simp [Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0.body, e]
  show Sigmas.Insts.Gyre_helpedShowsProgram.take _ _ ⦃ _ ⦄
  unfold Sigmas.Insts.Gyre_helpedShowsProgram.take
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [if_neg (by simp; scalar_tac)]
  step with lines _ (with_capacity_val _) as ⟨r, hr⟩
  unfold Circ.bind Runs
  show Sigmas.Insts.Gyre_helpedShowsProgram.ask _ _ ⦃ _ ⦄
  unfold Sigmas.Insts.Gyre_helpedShowsProgram.ask
  step as ⟨j, hj⟩
  rw [if_pos (by simp; scalar_tac)]
  refine (spec_ok _).2 ⟨rfl, within _, (spec_ok _).2 ?_⟩
  rw [deref_val]
  convert hr using 4 with i p c
  have := i.2; have := p.2; have := c.2
  have lt : Key.prodPlace 11 i p c < o.length := by rw [ho, yl]; unfold Key.prodPlace; omega
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_mapIdx]), List.getElem_mapIdx, ← List.getD_eq_getElem o 0 lt]

theorem keyPrograms' : ∀ t : Fq, KeyCircuit.new ⦃ p =>
    Implements (At 1 t) KeyCircuit.Insts.Gyre_helpedShowsProgram keySizes Drew p (Key.circuit (At 1 t)) ⦄ ∧
  ∀ N (K : Fin N → Fin 284 → Fin 11 → Fq) (base : Fin 256 → Fin 11 → Fq) (k sigma : alloc.vec.Vec _), 1 ≤ N → N ≤ 1024 →
    BySlot k.val (fun i p => K i (slotOf p)) → HoldsF sigma.val (ofFn fun p => elem (base p)) →
    Sigmas.new k sigma ⦃ p => Implements (At 1 t) Sigmas.Insts.Gyre_helpedShowsProgram (productSizes N)
      (fun p x => p.sigmas ⦃ s => BySlot s.val x ⦄) p (Key.products (At 1 t) slots N K base) ⦄ := by
  refine fun t => ⟨key_circuit t, fun N K base k sigma h1 hN hk hs => (spec_ok _).2 ⟨(spec_ok _).2 rfl, ?_,
    by simp only [productSizes, Sizes.randoms, Sizes.covers]; omega, fun _ τ f _ h0 => sigmas_runs t K base k sigma h1 hN hk hs τ f h0⟩⟩
  have := Wide.max
  have kl := hk.get.1
  dsimp only
  unfold Sigmas.Insts.Gyre_helpedShowsProgram.shows
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp only [made, nats, List.map_cons, List.map_nil, productSizes, show b.val = N * 256 * 11 by scalar_tac]
  rfl
end Refine.GyreHelpedBatch
