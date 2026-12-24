import Sylvanite.Proof.Impl.ReduceForgerSteps
import Sylvanite.Proof.Leak.Bounds.ForgerSharp
/-! A finer price for hash calls: only a string in the format of H2 leads to a test. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme Comp Leak Leak.Bound Trie Table Hash Hashes
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {u : U128} {α : Type}

/-- The weight above that pays for the weight `w` below. -/
def aboveS (w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ) (a v₀ v₁ ℓ : ℕ) (ρ wc : ℕ → ℕ) : (timed.E ⊕ Bytes) ⊕ Srv → ℕ
  | .inl (.inr b) => a * (2 ^ 15 + 139 + 143 * b.length) + (v₀ + v₁ * b.length) +
      if two b then a * (2 ^ 24 + 2 ^ 17 + 2800 * b.length) + wc b.length else 0
  | q => above w a ℓ ρ wc q

theorem aboveS_tick (w a v₀ v₁ ℓ ρ wc x) :
    aboveS w a v₀ v₁ ℓ ρ wc (.inl (.inl x)) = above w a ℓ ρ wc (.inl (.inl x)) := by
  simp only [aboveS]
theorem aboveS_call (w a v₀ v₁ ℓ ρ wc q) : aboveS w a v₀ v₁ ℓ ρ wc (.inr q) = above w a ℓ ρ wc (.inr q) := by
  simp only [aboveS]

theorem first_takes {c t} (wf : StWf K c t) {x : RMsg} {b} (e : ofMsg x = [b]) (O w) :
    Takes cx u O (.Ready t) 1#u8 x w (2 ^ 15 + 142 * b.length) 1 b.length := by
  letI := Wt.steps
  letI := Hasher.oracle O
  have hb := HB.oracle O
  have hl : Fields x b.length := fields_of (by simp [e])
  obtain ⟨ks, bk, cl, fn, _ | f⟩ := t
  · exact .of (plain1_b _ hb u w _ _ _ _ x hl (all_vals wf.keys.ok.2.1 fun b v e =>
      (wf.keys.names b v e).le) fun b => WP.spec_mono (K.parse b) fun _ h => h.2) (by dsimp only; omega)
  · exact .of (Bounds.Forger.forged1 _ hb cx u ⟨ks, bk, cl, fn, none⟩ _ _ _ _ f 0#u8 x w _ hl)
      (by dsimp only; omega)

theorem at_b [Wt] (m : RMsg) (j : Usize) :
    B (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) m j)
      (Prim.alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) m j)
      (fun v => v.val.length = ((ofMsg m).getD j.val []).length) Bound.one :=
  B.ofV (fun v e => by
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at e
    split at e
    · exact absurd e fail_not_ok
    · cases Result.ok_injective e
      rename_i h
      simp only [ofMsg, List.getD_eq_getElem?_getD, List.getElem?_map, show m.val[j.val]? = some v from h,
        Option.map_some, Option.getD_some, len_bytesV]) (W.see _)

theorem checked_b [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (s) {m : RMsg} (ans) {i g x y v l}
    (e : ofMsg m = [i, g, x, y, v]) (li : i.length = 16) (ll : g.length + x.length ≤ l) (ly : y.length = num(digestBytes))
    (lv : v.length = 136) (hl : l < 2 ^ 31) :
    B (forger.checked cx s m ans) (Of.sylvanite_reduce.forger.checked.tr cx s m ans) (fun _ => True)
      ⟨2100 * l + 99000, 4 * l + 2 ^ 11, 0, 0⟩ := by
  have um := umax
  have hm : Fields m (l + 136) := fields_of (by simp only [e, List.forall_mem_cons]; simp; omega)
  have cl := fun {β} {k : alloc.vec.Vec U8 → Result β} {t : alloc.vec.Vec U8 → Trace} {c} (h : ∀ a, B (k a) (t a) (fun _ => True) c) =>
    B.bind (at_b m 4#usize) fun a x => B.bind (clone_b a (n := 136) (by rw [x, e]; exact lv.le)) fun a _ => h a
  have fin := cl fun a => B.bind (Bounds.Forger.one d hb a).call fun a _ => (Bounds.Forger.done d hb s a).call
  have fg := (Bounds.Forger.forge d hb s m _ hm).call
  unfold forger.checked Of.sylvanite_reduce.forger.checked.tr
  refine (B.bind (Bounds.Forger.has d hb ans _).call fun b _ => B.ite (fun _ => B.arm 0 (B.bind (at_b m 1#usize)
    fun t ht => B.bind (B.any _ W.op) fun i1 _ => B.ite (fun _ => fin.arm 0) fun _ => B.arm 1
      (B.bind (at_b m 2#usize) fun z hz => B.ite (fun _ => fin.arm 0) fun _ => B.arm 1
        (B.bind (at_b m 0#usize) (d := ⟨2100 * l + 98000, 4 * l + 2 ^ 11, 0, 0⟩) fun j hj => ?_))))
      fun _ => fin.arm 1).cost (by simp only [Bound.Cost.Le, Bound.Cost.add, Bound.Cost.max, Bound.one, Nat.max]; omega)
  rw [e] at ht hz hj
  replace ht : t.deref.val.length = g.length := by rw [dval]; exact ht
  replace hz : z.deref.val.length = x.length := by rw [dval]; exact hz
  replace hj : j.deref.val.length = 16 := by rw [dval]; exact hj.trans li
  refine (B.bind (Bounds.Forger.isLive d hb s _).call fun _ _ => B.ite (fun _ => B.arm 0
    (B.bind (and_spec (Bounds.Forger.pair d hb _ _) (pair_spec _ _ (by omega))).call
      (d := ⟨2091 * g.length + 698 * x.length + 2 * l + 90000, 4 * l + 2 ^ 11, 0, 0⟩) fun p hp => ?_))
    fun _ => fg.arm 1).cost (by simp only [Bound.Cost.Le, Bound.Cost.add, Bound.Cost.max, Bound.one, Nat.max]; omega)
  have hp : p.deref.val.length = 32 + g.length := by rw [dval, hp.2.2]; omega
  refine (B.bind (and_spec (Bounds.Forger.join d hb _ _) (join_spec _ _ (by omega))).call
    (d := ⟨2090 * g.length + 697 * x.length + 2 * l + 89000, 4 * l + 2 ^ 11, 0, 0⟩) fun k hk => ?_).cost
    (by simp only [Bound.Cost.Le, Bound.Cost.add, Bound.Cost.max, Bound.one, Nat.max]; omega)
  have hk : k.deref.val.length = 32 + g.length + x.length := by rw [dval, hk.2, List.length_append]; omega
  have hp' : p.val.length = 32 + g.length := by rw [← hp, dval]
  exact (B.bind (Bounds.Forger.member d hb _ _).call fun _ _ => B.ite (fun _ => (cl fun _ => B.bind (B.any _ W.op) fun _ _ => B.any _ W.op).arm 0)
    fun _ => B.arm 1 (B.bind (Bounds.Forger.member d hb _ _).call fun _ _ =>
      B.ite (fun _ => (cl fun _ => B.bind (B.any _ W.op) fun _ _ => B.any _ W.op).arm 0) fun _ => B.arm 1
        (B.bind (Bounds.Forger.count d hb _ _).call fun n _ => B.bind (Bounds.Forger.count d hb _ _).call fun _ _ =>
          B.bind (B.any _ W.op) fun _ _ => B.bind (B.any _ W.op) fun _ _ => B.ite
            (fun _ => B.arm 0 (B.bind (Bounds.Forger.pay d hb _ p _ n m _ hm).call fun _ _ =>
              cl fun _ => B.bind (B.any _ W.op) fun _ _ => B.any _ W.op)) fun _ => fg.arm 1))).cost
    (by simp only [Bound.Cost.Le, Bound.Cost.add, Bound.Cost.max, Bound.one, Nat.max]; omega)

theorem checked_takes {t} {m : RMsg} {i g x y v l} (e : ofMsg m = [i, g, x, y, v]) (li : i.length = 16)
    (ll : g.length + x.length ≤ l) (ly : y.length = num(digestBytes)) (lv : v.length = 136) (hl : l < 2 ^ 31) (O op z w) :
    Takes cx u O (.Checked t m) op z w (100000 + 2100 * l) 0 0 := by
  letI := Wt.steps
  letI := Hasher.oracle O
  refine .of (P := fun _ => True) (c := ⟨100000 + 2100 * l, 4 * l + 2 ^ 11, 0, 0⟩) ?_ ⟨le_rfl, le_rfl, le_rfl⟩
  unfold forger.step Of.sylvanite_reduce.forger.step.tr
  exact (B.arm _ (checked_b _ (HB.oracle O) t _ e li ll ly lv hl).call).cost
    (by simp only [Bound.Cost.Le, Bound.Cost.add, Bound.one, Nat.max]; omega)

theorem patch_takes {c t k v} (wf : Wf K u c (.Patch t k v)) (O op z) {w : alloc.vec.Vec U64} (hw : w.length = num(digestWords)) :
    Takes cx u O (.Patch t k v) op z w (700 + 696 * k.val.length) 0 0 := by
  letI := Wt.steps
  letI := Hasher.oracle O
  exact .of (Bounds.Forger.patch _ (HB.oracle O) cx u t k v op z w 0
    (all_vals wf.1.ok.2.2.2.2.2.1 fun b v e => (wf.1.table b v e).le) wf.2.1.le hw.le) (by dsimp only; omega)

variable {n : Nums} (hS : StepBounds K u n) (hK : ∀ s op, Keeps K u s op)
  {w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ} {a v₀ v₁ : ℕ} (ha : ∀ k : ℕ, w (.inl (.inl k)) ≤ a * k)
  (hv : ∀ b : Bytes, b.length < 2 ^ 31 → w (.inl (.inr b)) ≤ v₀ + v₁ * b.length)
include hS hK ha hv

/-- One step of `go` that is not routed. -/
theorem go_takes {c s op ms ws m v σ h l k Φ post} (hc : c < 2 ^ 111) (wf : Wf K u c s) (hi : In op m v s)
    (hm : toMsg ms = some m) (hw : toVec (u64s ws) = some v) (t : ∀ O, Takes cx u O s op m v σ h l)
    {p : forger.ForgerPhase × act.Act → Prop}
    (hp : ∀ O, @forger.step (Hasher.oracle O) cx u s op m v ⦃ o => p o ⦄)
    (hn : ∀ o, p o → Wf K u (c + bump op s) o.1 →
      ((layerEnv (forgerProgram cx u) srvBelow).next (forgerProgram cx u) k o).Bound w Φ post) :
    ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) (k + 1) s false (op, ms) ws).Bound w
      (a * (size ms + ws.length) + (a * σ + (v₀ * h + v₁ * l) + Φ)) post := by
  erw [Env.go_succ _ (forgerProgram cx u) (m := (op, ms)) hm hw]
  refine Bound.bind ((Bound.ask _).mono (ha _) fun _ h => h) (fun _ _ => ?_) le_rfl
  refine (Cost.run_bound _ _ ha (fun _ => le_rfl) (fine hS.few (hK s op) hc wf hi)
    (Q := fun r => ∃ o, r = some o ∧ p o ∧ Wf K u (c + bump op s) o.1) (fun O => ?_) fun O => ?_).bind ?_ le_rfl
  · obtain ⟨o, e, -⟩ := WP.spec_imp_exists (hp O)
    obtain ⟨t1, t2, t3⟩ := t O o e
    refine add_le_add (Nat.mul_le_mul_left a t1) ((List.sum_le_sum fun b x =>
      hv b ((hS.2 c s op m v O hc wf hi).2.2.2 b x)).trans ?_)
    rw [sum_affine]
    exact add_le_add (Nat.mul_le_mul_left _ t2) (Nat.mul_le_mul_left _ t3)
  · obtain ⟨o, e, x⟩ := WP.spec_imp_exists (hp O)
    exact ⟨o, code_val e, x, (of_spec (hK s op c m v O hc wf hi) e).1⟩
  · rintro _ ⟨o, rfl, x, y⟩; exact hn o x y

omit hS hK hv in
theorem ret_bound {k t r c} (h : StWf K c t) (hr : size (ofMsg r) ≤ 137) :
    ((layerEnv (forgerProgram cx u) srvBelow).next (forgerProgram cx u) k (.Ready t, .Return r)).Bound w (a * 137)
      fun o => ∃ t r, o = some (.Ready t, r) ∧ StWf K c t :=
  (((Bound.ask _).mono ((ha _).trans (Nat.mul_le_mul_left _ hr)) fun _ h => h)).map _ fun _ _ => ⟨t, _, rfl, h⟩

theorem hash_bound {wc : ℕ → ℕ} (hw : ∀ i t x y n, n < 2 ^ 30 → i < 2 ^ 128 → t.length + x.length ≤ n →
      y.length = num(digestBytes) → w (.inr (.check i t x y)) ≤ wc n) {b : Bytes} (lb : b.length < 2 ^ 30) {c t} (hc : c < 2 ^ 111)
    (wf : StWf K c t) {ℓ ρ k} (hk : 3 ≤ k) :
    ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) k (.Ready t) false (1#u8, [b]) []).Bound w
      (aboveS w a v₀ v₁ ℓ ρ wc (.inl (.inr b))) fun o => ∃ t r, o = some (.Ready t, r) ∧ StWf K c t := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 + 1 + 1 := ⟨k - 3, by omega⟩
  obtain ⟨m, hm, em⟩ := toMsg_some (m := [b]) ⟨by simp, by simp; omega⟩
  obtain ⟨z, hz, -⟩ := toVec_some (l := u64s []) (by simp)
  obtain ⟨z₀, hz₀, -⟩ := toMsg_some (m := []) (by simp [Cost.Short])
  have one : ∀ {r : RMsg} {v : Bytes}, ofMsg r = [v] → v.length = 136 → size (ofMsg r) ≤ 137 := fun e l => by
    simp [e, size, l]
  refine (go_takes hS hK ha hv hc (s := .Ready t) wf (.inl ⟨.inl b, lb, by rw [em]; rfl⟩) hm hz
    (first_takes wf em · z)
    (p := fun o => (∃ r, o = (.Ready t, .Return r) ∧ size (ofMsg r) ≤ 137) ∨ two b ∧ ∃ i g x y v m' q,
      o = (.Checked t m', .Ask q) ∧ ofMsg m' = [i, g, x, y, v] ∧ ofMsg q = [[7], i, g, x, y] ∧ i.length = 16 ∧
      g.length + x.length ≤ b.length ∧ y.length = num(digestBytes) ∧ v.length = 136) (fun O => ?_)
    (Φ := a * 137 + if two b then a * (2 ^ 24 + 2 ^ 17 + 2800 * b.length) + wc b.length else 0) ?_).mono
      (by simp only [aboveS, size, List.map, List.sum_cons, List.sum_nil, List.length_nil]; ring_nf; omega)
      fun _ h => h
  · cases hf : t.forgery with
    | some f =>
      refine WP.spec_mono (step_forged O u hf _ m z (by decide) fun _ => ⟨b, em⟩) ?_
      rintro _ ⟨r, rfl, e⟩; exact .inl ⟨r, rfl, one e (length_blk _)⟩
    | none =>
      refine WP.spec_mono (step_hash K O u hf wf.keys.names m z em) ?_
      rintro _ (⟨⟨r, rfl, e⟩, -⟩ | ⟨nm, g, x, i, m', q, e, hn, l, rfl, h1, h2⟩)
      · exact .inl ⟨r, rfl, one e (length_blk _)⟩
      · exact .inr ⟨by_contra fun c => (by rw [K.parse_two b c] at e; cases e), _, _, _, _, _, _, _, rfl, h1, h2,
          by simpa using wf.keys.names _ _ hn, l, by simp [length_blk], length_blk _⟩
  rintro _ (⟨r, rfl, e⟩ | ⟨tw, i, g, x, y, v, m', q, rfl, e1, e2, li, ll, ly, lv⟩) wf'
  · exact (ret_bound ha wf e).mono (Nat.le_add_right ..) fun _ h => h
  rw [if_pos tw]
  have hq : (layerEnv (forgerProgram cx u) srvBelow).ask (ofMsg q) =
      (fun r => some (clip (srvBelow.enc (.check (unnum i) g x y) r))) <$> Model.call (Srv.check (unnum i) g x y) := by
    rw [e2]; rfl
  have cw := hw _ g x y _ lb (num_unnum li).1 ll ly
  have sq : size (ofMsg q) ≤ b.length + num(digestBytes + 22) := by
    simp only [e2, size, List.map, List.sum_cons, List.sum_nil, List.length_singleton, li, ly]; omega
  simp only [Env.next]
  refine Bound.bind (n := a * (b.length + num(digestBytes + 22))) (m := wc b.length + (a * (2 ^ 24 + 8) +
    (a * (100000 + 2100 * b.length) + (a * num(2 * digestWords) + a * (700 + 696 * (32 + b.length)) + a * 137))))
    ((Bound.ask _).mono ((ha _).trans (Nat.mul_le_mul_left _ sq)) fun _ h => h) (fun _ _ => ?_)
    (by ring_nf; omega)
  rw [Env.andThen, hq]
  refine ⟨cw.trans (Nat.le_add_right ..), fun r => ?_⟩
  obtain ⟨h3, h4⟩ := size_clip4 (r.1.map (BitVec.ofNat 8)) [flag false, flag false, flag false, flag r.2] [] [] rfl
  obtain ⟨an, han, ean⟩ := toMsg_some h3.1
  refine (go_takes hS hK ha hv (by simpa [bump] using hc) wf' (op := 0#u8) (ean ▸ h3) han hz
    (checked_takes e1 li ll ly lv (by omega) · _ _ _)
    (p := fun o => (∃ t r, o = (.Ready t, .Return r) ∧ size (ofMsg r) ≤ 137) ∨ ∃ t k v,
      o = (.Patch t k v, .Draw num(digestWords)#usize false) ∧ k.val.length ≤ 32 + b.length)
    (fun O => WP.spec_mono (step_checked K O u wf hc m' an _ z e1 li (ean ▸ h3)) fun o h => ?_)
    (Φ := a * num(2 * digestWords) + a * (700 + 696 * (32 + b.length)) + a * 137) ?_).mono ?_ fun _ h => h
  · have lk : ∀ {k : alloc.vec.Vec U8}, bv k = i ++ num g.length ++ g ++ x → k.val.length ≤ 32 + b.length :=
      fun h => by have := congrArg List.length h; simp [li] at this; omega
    cases h with
    | no _ h => obtain ⟨r, rfl, e⟩ := h; exact .inl ⟨_, r, rfl, one e lv⟩
    | forge _ _ _ _ h => obtain ⟨r, rfl, e⟩ := h; exact .inl ⟨_, r, rfl, one e lv⟩
    | free _ _ _ h => exact .inr ⟨_, _, _, rfl, lk h⟩
    | pay _ _ _ _ _ _ h => exact .inr ⟨_, _, _, rfl, lk h⟩
  · rintro _ (⟨t', r, rfl, e⟩ | ⟨t', k', v', rfl, lk⟩) wf₂
    · exact (ret_bound ha wf₂ e).mono (Nat.le_add_left ..) fun _ h => h
    refine (words_bound _ _ ha num(digestWords)).bind (m := a * num(digestWords) + (a * (700 + 696 * (32 + b.length)) + a * 137))
      (fun l hl => ?_) (by omega)
    obtain ⟨y', hy, ey⟩ := toVec_some (l := u64s l) (by simp; omega)
    have l6 : y'.length = num(digestWords) := by simp [ey, hl]
    refine (go_takes hS hK ha hv (by simpa [bump] using hc) wf₂ (op := 0#u8) l6 hz₀ hy
      (patch_takes wf₂ · _ _ l6) (p := fun o => ∃ t r, o = (.Ready t, .Return r) ∧ size (ofMsg r) ≤ 137)
      (fun O => WP.spec_mono (step_patch K O u wf₂.1 k' v' wf₂.2.1 _ z₀ y' l6) ?_) (Φ := a * 137) ?_).mono ?_
      fun _ h => h
    · rintro _ ⟨_, y, ly, -, -, r, rfl, e⟩
      exact ⟨_, r, rfl, one e (by simp [ly, show v'.val.length = 136 from wf₂.2.1])⟩
    · rintro _ ⟨_, r, rfl, e⟩ wf₃; exact ret_bound ha wf₃ e
    · have : a * (700 + 696 * k'.val.length) ≤ a * (700 + 696 * (32 + b.length)) := by gcongr
      simp only [hl, show size [] = 0 from rfl, Nat.zero_add, Nat.mul_zero]
      omega
  · have := Nat.mul_le_mul_left a h4
    change _ ≤ _ - w (.inr (.check (unnum i) g x y))
    simp only [List.length_nil, Nat.min_zero, Nat.add_zero, Nat.mul_zero] at this ⊢
    omega

theorem serve_hash {wc : ℕ → ℕ} (hw : ∀ i t x y n, n < 2 ^ 30 → i < 2 ^ 128 → t.length + x.length ≤ n →
      y.length = num(digestBytes) → w (.inr (.check i t x y)) ≤ wc n) {b : Bytes} (hq : large (.inl (.inr b)) = 0) {c t}
    (hc : c < 2 ^ 111) (wf : StWf K c t) {ℓ ρ} :
    ((layerEnv (forgerProgram cx u) srvBelow).answer (forgerProgram cx u) (srvCodec false) (.inl b)
      (some (.Ready t))).Bound w (aboveS w a v₀ v₁ ℓ ρ wc (.inl (.inr b)))
      fun o => ∃ t', o.2 = some (.Ready t') ∧ StWf K c t' := by
  have sm : Small (.inl b) := by simpa [large] using hq
  refine (hash_bound hS hK ha hv hw sm hc wf (k := Env.fuel) (by simp only [Env.fuel]; norm_num)).map _ ?_
  rintro _ ⟨t', r, rfl, h⟩; exact ⟨t', rfl, h⟩

theorem serve_sharp {ρ ℓ} (hr : Runs K u w ρ ℓ) {wc : ℕ → ℕ}
    (hw : ∀ i t x y n, n < 2 ^ 30 → i < 2 ^ 128 → t.length + x.length ≤ n →
      y.length = num(digestBytes) → w (.inr (.check i t x y)) ≤ wc n) {c m k t} (hm : m < 2 ^ 111) (q) (hq : large q = 0)
    (h : StWf K c t) (hc : c + (uses q + k) ≤ m) :
    ((layerEnv (forgerProgram cx u) srvBelow).serve (forgerProgram cx u) (srvCodec false) q
      (some (.Ready t))).Bound w (aboveS w a v₀ v₁ ℓ ρ wc q)
      fun o => ∃ s, o.2 = some s ∧ ∃ t c, s = .Ready t ∧ StWf K c t ∧ c + k ≤ m := by
  rcases q with (x | b) | q
  · rw [aboveS_tick]; exact serve_bound hr ha hw hm _ hq h hc
  · generalize e : aboveS w a v₀ v₁ ℓ ρ wc (.inl (.inr b)) = z
    refine (serve_hash hS hK ha hv hw hq (by omega) h (ℓ := ℓ) (ρ := ρ)).mono e.le ?_
    rintro _ ⟨t', e, h'⟩; exact ⟨_, e, t', c, rfl, h', by simpa [uses] using hc⟩
  · rw [aboveS_call]; exact serve_bound hr ha hw hm _ hq h hc

/-- **The forger layer**, with the finer price of hash calls. -/
theorem run_sharp {d : ℕ} (hR : (forgerProgram cx u).Routes notCoins d) {wc : ℕ → ℕ}
    (hw : ∀ i t x y l, l < 2 ^ 30 → i < 2 ^ 128 → t.length + x.length ≤ l →
      y.length = num(digestBytes) → w (.inr (.check i t x y)) ≤ wc l) (hu : u.val < 2 ^ 63)
    {A : Unit → timed.Adv Srv (Srv.Ans ℕ) (Option α)} {t m : ℕ} (hm : m < 2 ^ 111)
    (hA : (A ()).Bound (aboveS w a v₀ v₁ (a * n.per + v₁) (n.weight d a v₀ v₁) wc) t fun o => o.isSome)
    (hc : (A ()).Cost uses m) (hl : (A ()).Cost large 0) :
    ((forgerLayer cx u α).run A ()).Bound w
      ((u.val + 2) * (n.weight d a v₀ v₁ 0 + num(2 * digestWords) * a) + a * 2 ^ 27 +
        u.val * (a * (2 ^ 26 + 2) + w (.inr (.key none))) + t +
        (n.weight d a v₀ v₁ 255 + n.weight d a v₀ v₁ 24 + (1024 * m + 1) * n.weight d a v₀ v₁ 25 +
          (1024 * m + 3) * (a * 2 ^ 17)))
      fun o => ∃ f, o = some f ∧ Output m f := by
  have hr := runs hS hK hR ha hv
  refine (forgerLayer cx u α).run_bound (fun k s => ∃ t c, s = .Ready t ∧ StWf K c t ∧ c + k ≤ m)
    (Pa := fun _ => True) ?_ ((start_bound hr ha hu).mono le_rfl ?_) ?_ ?_
    (fun _ => hA.mono le_rfl fun o h => ?_) (fun _ => hc) fun _ => hl
  · rintro k k' _ e ⟨t, c, rfl, h, h'⟩; exact ⟨t, c, rfl, h, by omega⟩
  · rintro _ ⟨t, r, rfl, h⟩; exact ⟨_, _, rfl, t, 0, rfl, h, by omega⟩
  · rintro q _ k hq ⟨t, c, rfl, h, hc⟩
    exact serve_sharp hS hK ha hv hr hw hm q hq h hc
  · rintro _ _ - ⟨t, c, rfl, h, hc⟩
    exact finish_ready hr ha hm (h.le (by omega)) (by omega) rfl
  · obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 h; exact ⟨x, rfl, trivial⟩

end Sylvanite.Impl.Forger
