import Refine.SeedEngineFirm.Proof.Fit.Weights
import Refine.SeedEngine.Proof.Lam
import Refine.SeedEngine.Proof.K
/-! # Sums of points times weights -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
variable {σ β T B : Type} {t : keys.Terms} {n : ℕ}

/-- The list holds n items, which read as u. -/
def Cells [Inhabited T] (Is : T → B → Prop) (l : List T) (n : ℕ) (u : ℕ → B) : Prop := l.length = n ∧ ∀ i < n, Is l[i]! (u i)
theorem Cells.fill [Inhabited T] {Is : T → B → Prop} {a y} (h : Is a y) (n : ℕ) : Cells Is (List.replicate n a) n fun _ => y :=
  ⟨by simp, fun i hi => by simpa [hi] using h⟩
theorem cells_loop [Inhabited T] {C : Type} {Is : T → B → Prop} {Is' : T → C → Prop} {u : ℕ → B} (g : ℕ → C) (view : σ → List T) (J : ℕ → σ → Prop)
    (post : β → Prop) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (b : Usize) (s : σ) (hb : b.val = n) (h0 : Cells Is (view s) n u) (hJ : J 0 s)
    (hs : ∀ (i : Usize) it it' x, i.val < n → nextOf it = ok (some i, it') → (view x).length = n → Is (view x)[i.val]! (u i.val) → J i.val x →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ view x' = (view x).set i.val v ∧ Is' v (g i.val) ∧ J (i.val + 1) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → Cells Is' (view x) n g → J n x → body (it, x) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k x => (view x).length = n ∧ J k x ∧ ∀ j < n, (j < k → Is' (view x)[j]! (g j)) ∧ (k ≤ j → Is (view x)[j]! (u j))) post _ b s
    (by simp) ⟨h0.1, hJ, fun j hj => ⟨by simp, fun _ => h0.2 j hj⟩⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    refine spec_mono (hs i it it' x (by omega) e h1 ((h3 _ (by omega)).2 le_rfl) h2) ?_
    rintro _ ⟨x', v, rfl, e', hv, hj⟩
    refine ⟨_, rfl, by simp [e', h1], hj, fun j lt => ?_⟩
    by_cases c : j = i.val
    · subst c
      rw [e', getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
      exact ⟨fun _ => hv, fun _ => by omega⟩
    · have : (view x')[j]! = (view x)[j]! := by rw [e']; simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
      rw [this]
      exact ⟨fun _ => (h3 j lt).1 (by omega), fun _ => (h3 j lt).2 (by omega)⟩
  · rintro it it' x e ⟨h1, h2, h3⟩
    exact hd it it' x e ⟨h1, fun j hj => (h3 j hj).1 (by omega)⟩ (hb ▸ h2)
/-- A loop that adds the points of the members of a panel, each times its weight. -/
theorem sum_loop [CommRing B] (Has : σ → (ℕ → B) → Prop) (w : ℕ → B) (v : ℕ → ℕ → B) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    {H part : ℕ} {all : List Usize} (ha : nats all = listed H) (hp : members part ⊆ members H) (b : Usize) (hb : b.val = all.length) (s : σ)
    (h0 : Has s fun _ => 0)
    (hs : ∀ (i : Usize) it it' x u, i.val < all.length → (all[i.val]!).val = (listed H)[i.val]! → i.val < (listed H).length →
      (all[i.val]!).val ∈ members H → nextOf it = ok (some i, it') → Has x u → body (it, x) ⦃ r => if part.testBit (all[i.val]!).val then
        ∃ x', r = cont (it', x') ∧ Has x' fun p => u p + w (all[i.val]!).val * v (all[i.val]!).val p else r = cont (it', x) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => Has r fun p => ∑ l ∈ members part, w l * v l p ⦄ := by
  refine part_loop body (fun L x => Has x fun p => (L.map fun l => w l * v l p).sum) _ ha hp b hb s h0 ?_ ?_
  · intro i it it' x L h1 h2 h3 h4 _ e h
    simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using hs i it it' x _ h1 h2 h3 h4 e h
  · intro it it' x e h
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [sum_listed] using h⟩

/-- What the sums read: valid terms, a point, the holders H with their vectors, and a panel among them. -/
structure Setting (t : keys.Terms) (far : Prop) (a : At) (H U : ℕ) : Prop where
  valid : Valid t
  reads : Reads t far a
  holders : H < 2 ^ t.n.val
  panel : members U ⊆ members H
  word : U < 2 ^ 32
theorem Setting.lt {far a H U} (s : Setting t far a H U) : U < 2 ^ t.n.val := lt_of_members s.word (s.panel.trans (members_range s.holders))
variable {far : Prop} {a : At} {H : ℕ} {U : U32} (S : Setting t far a H U.val) (all : Slice Usize) (ha : nats all.val = listed H) (d : Slice store.Data)
include S ha

/-- m planes of w words whose lanes read as u. -/
def Lanes (m w : ℕ) (l : List U64) (u : ℕ → K) : Prop := l.length = m * w ∧ ∀ i < 64 * w, lane m w l i = u i
theorem through_bits_spec (near : ¬ far) (W : Words64) (count : Usize) (hc : count.val < cap) {v : ℕ → ℕ → K}
    (hd : List.Forall₂ (fun x l => Lanes (degreeOf t) ((count.val + 63) / 64) (wordsOf x) (v l)) d.val (listed H)) :
    firm.fit.through_bits t count all d U a ⦃ r => Lanes (degreeOf t) ((count.val + 63) / 64) r.val
      fun i => lagr (pointE (degreeOf t)) (members U.val) (pointAt t a).k (v · i) ⦄ := by
  unfold firm.fit.through_bits firm.fit.through_bits_loop
  have := umax W
  have := cap_eq
  step with small_spec t S.valid as ⟨e, he⟩
  have := he.1.bounds
  have em := he.2.1
  step as ⟨w, hw⟩
  have hw : w.val = (count.val + 63) / 64 := by simpa using hw
  step with Usize.mul_spec (x := e.m) (y := w) (by rw [em]; nlinarith [Nat.div_le_self (count.val + 63) 64]) as ⟨c, ec⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl c as ⟨s, hs⟩
  refine sum_loop (fun (x : alloc.vec.Vec U64) => Lanes (degreeOf t) ((count.val + 63) / 64) x.val) _ v _ ha S.panel _ (by simp) s
    ⟨by simp [hs, ec, em, hw], fun i _ => sum_eq_zero fun c _ => ?_⟩ ?_ fun it it' x e => by simp [firm.fit.through_bits_loop.body, e]
  · rw [bit_eq, hs, Residue.replicate_zero rfl]; simp
  · intro i it it' x u h1 h2 h3 m nx hx
    have q := along_at hd h3
    simp only [firm.fit.through_bits_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at all i h1, slice_at d i (hd.length_eq ▸ h3),
      alloc.vec.Vec.deref_mut, lift.eq_1 (_ : Slice _ × _)]
    generalize all.val[i.val]! = l at h2 m ⊢
    refine part_turn U _ (mem_members.1 m).1 fun _ => ?_
    step as ⟨p, hp⟩
    step as ⟨w', hw'⟩
    have hw' : w'.val = (count.val + 63) / 64 := by simpa using hw'
    step with weight_spec S.valid U _ a S.reads S.lt (members_lt S.holders m) as ⟨y, _, _, hy, _, _⟩
    step with add_scaled_spec e x.slice p w' y he (hy (S.reads.near near)) (hw' ▸ hx.1) (by rw [hw', hp]; exact q.1) as ⟨r, r1, r2⟩
    rw [hw', hp] at r2
    exact ⟨_, rfl, hw' ▸ r1, fun i hi => by simp only [← hx.2 i hi, ← (h2 ▸ q).2 i hi]; exact r2 i hi⟩
theorem through_k_spec (near : ¬ far) (count : Usize) {v : ℕ → ℕ → K} (hd : List.Forall₂ (fun x l => Cells (elK · = ·) (ksOf x) count.val (v l)) d.val (listed H)) :
    firm.fit.through_k t count all d U a ⦃ r => Cells (elK · = ·) r.val count.val
      fun i => lagr (pointE (degreeOf t)) (members U.val) (pointAt t a).k (v · i) ⦄ := by
  unfold firm.fit.through_k firm.fit.through_k_loop
  step with small_spec t S.valid as ⟨e, he⟩
  step with fromElem_spec k.K.Insts.CoreCloneClone k.K.ZERO rfl count as ⟨s, hs⟩
  refine sum_loop (fun (x : alloc.vec.Vec k.K) => Cells (elK · = ·) x.val count.val) _ v _ ha S.panel _ (by simp) s
    (hs ▸ Cells.fill (Is := (elK · = ·)) elK_zero _) ?_ fun it it' x e => by simp [firm.fit.through_k_loop.body, e]
  intro i it it' x u h1 h2 h3 m nx hx
  have q := along_at hd h3
  simp only [firm.fit.through_k_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at all i h1, slice_at d i (hd.length_eq ▸ h3),
    alloc.vec.Vec.deref_mut, lift.eq_1 (_ : Slice _ × _)]
  generalize all.val[i.val]! = l at h2 m ⊢
  refine part_turn U _ (mem_members.1 m).1 fun _ => ?_
  step as ⟨p, hp⟩
  step with weight_spec S.valid U _ a S.reads S.lt (members_lt S.holders m) as ⟨y, _, _, hy, _, _⟩
  step with embedK_spec e y he (hy (S.reads.near near)) as ⟨w, hw⟩
  rw [← hp, ← h2] at q
  have add : firm.fit.add_k x.slice p w ⦃ r => Cells (elK · = ·) r.val count.val fun j => u j + elK w * v l.val j ⦄ := by
    unfold firm.fit.add_k firm.fit.add_k_loop
    refine cells_loop _ (·.val) (fun _ _ => True) _ _ _ _ hx.1 hx trivial ?_ fun it it' x e h _ => by
      simpa [firm.fit.add_k_loop.body, e] using h
    intro j it it' z hj e lz hz _
    simp only [firm.fit.add_k_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at z j (by omega), slice_at p j (by rw [q.1]; omega)]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp only [slice_put z j c (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, c, rfl, Slice.set_val_eq .., by rw [hc, hb, hz, q.2 _ hj, mul_comm]⟩
  step with add as ⟨r, hr⟩
  exact ⟨_, rfl, hw ▸ hr⟩
theorem through_values_spec [CommRing B] {Is : U32 → B → Prop} (short : Bool) (len : Usize) (pick : U8 × U32 × U32 → U32) (w : ℕ → B) (h0 : Is 0#u32 0)
    (hw : ∀ j : Usize, j.val < t.n.val → firm.fit.weight t U j a ⦃ x => Is (pick x) (w j.val) ⦄)
    (step : ∀ x a b y z c, Is (pick x) c → Is a y → Is b z → (if short then (do let (i, j, k) := x; let p ← fp.mul k b; let s ← fp.add a p; ok (i, j, k, s))
      else (do let (i, j, k) := x; let p ← mldsa.ring.mul j b; let s ← mldsa.ring.add a p; ok (i, j, k, s))) ⦃ i j k s => (i, j, k) = x ∧ Is s (y + c * z) ⦄)
    {v : ℕ → ℕ → B} (hd : List.Forall₂ (fun x l => Cells Is (flatOf x) len.val (v l)) d.val (listed H)) :
    firm.fit.through_values t (len, short) all d U a ⦃ r => Cells Is r.val len.val fun i => ∑ l ∈ members U.val, w l * v l i ⦄ := by
  unfold firm.fit.through_values firm.fit.through_values_loop
  dsimp only
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl len as ⟨s, hs⟩
  refine sum_loop (fun (x : alloc.vec.Vec U32) => Cells Is x.val len.val) w v _ ha S.panel _ (by simp) s
    (hs ▸ Cells.fill h0 _) ?_ fun it it' x e => by simp [firm.fit.through_values_loop.body, e]
  intro i it it' x u h1 h2 h3 m nx hx
  have q := along_at hd h3
  simp only [firm.fit.through_values_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at all i h1, slice_at d i (hd.length_eq ▸ h3),
    alloc.vec.Vec.deref_mut, lift.eq_1 (_ : Slice _ × _)]
  generalize all.val[i.val]! = l at h2 m ⊢
  refine part_turn U _ (mem_members.1 m).1 fun _ => ?_
  step with hw _ (members_lt S.holders m) as ⟨y, hy⟩
  step with flat_spec d.val[i.val]! (by rw [q.1]; scalar_tac) as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  step as ⟨p2, hp2⟩
  rw [← hp, ← h2, ← hp1, ← hp2, ← deref_val] at q
  have add : firm.fit.add_values x.slice p2.deref y short ⦃ r => Cells Is r.val len.val fun j => u j + w l.val * v l.val j ⦄ := by
    unfold firm.fit.add_values firm.fit.add_values_loop
    refine cells_loop _ (fun s : Slice U32 × U8 × U32 × U32 => s.1.val) (fun _ s => s.2 = y) _ _ _ _ hx.1 hx rfl ?_
      fun it it' x e h _ => by simpa [firm.fit.add_values_loop.body, e] using h
    rintro j it it' ⟨z, y⟩ hj e lz hz rfl
    dsimp only at lz hz
    simp only [firm.fit.add_values_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at z j (by omega), slice_at p2.deref j (by rw [q.1]; omega)]
    refine spec_bind (step _ _ _ _ _ _ hy hz (q.2 _ hj)) ?_
    rintro ⟨i1, i2, i3, c⟩ ⟨e1, hc⟩
    simp only [uncurry_apply_pair, slice_put z j c (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, c, rfl, Slice.set_val_eq .., hc, e1⟩
  step with add as ⟨r, hr⟩
  exact ⟨_, rfl, hr⟩

end Refine.SeedEngineFirm.Proof.Fit
