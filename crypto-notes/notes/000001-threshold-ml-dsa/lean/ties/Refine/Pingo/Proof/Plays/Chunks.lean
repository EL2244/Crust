import Refine.Pingo.Proof.Plays.Frame
/-! # Chunks, the message of Roots, and the frame of a step of a pool -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ}

theorem digest_length (l p) : (digest cshake l p).length = 64 := List.length_ofFn
theorem ofFn_digest (l p) : ofFn (fix 64 (digest cshake l p)) = digest cshake l p := ofFn_fix _ _ (digest_length l p)
theorem ofFn_read (n : ℕ) (f i) : ofFn (fix n (read f i n)) = read f i n := ofFn_fix _ _ List.length_ofFn
theorem flat_ofFn {α : Type} {n : ℕ} (a : Fin n → α) (x : α → Bytes) : (ofFn a).flatMap x = (ofFn fun i => x (a i)).flatten := by
  rw [List.flatMap_def, List.map_ofFn]; rfl
theorem range_flat {α : Type} (n : ℕ) (f : ℕ → List α) : (List.range n).flatMap f = (ofFn fun i : Fin n => f i).flatten := by
  rw [List.flatMap_def]; congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp
theorem chunk (n : ℕ) : ∀ (l : List Bytes), (∀ a ∈ l, a.length = n) → ∀ i (h : i < l.length), (l.flatten.drop (n * i)).take n = l[i]
  | [], _, _, h => by simp at h
  | a :: l, hl, 0, _ => by simpa using List.take_left' (hl a (by simp))
  | a :: l, hl, i + 1, h => by
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hl a (by simp))]
    exact chunk n l (fun b hb => hl b (by simp [hb])) i (by simpa using h)
theorem chunk_fn {n m : ℕ} (f : Fin m → Fin n → Fin 256) (i : Fin m) : ((ofFn fun p => ofFn (f p)).flatten.drop (n * i)).take n = ofFn (f i) := by
  rw [chunk n _ (fun a ha => by obtain ⟨p, rfl⟩ := (List.mem_ofFn' _ _).1 ha; simp) i (by simp), List.getElem_ofFn]
theorem chunks_length {n m : ℕ} (f : Fin m → Fin n → Fin 256) : (ofFn fun p => ofFn (f p)).flatten.length = n * m := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, Nat.mul_comm]
theorem chunks (n : ℕ) : ∀ (m : ℕ) (x : Bytes), x.length = n * m → ∃ f : Fin m → Fin n → Fin 256, x = (ofFn fun p => ofFn (f p)).flatten
  | 0, x, h => ⟨Fin.elim0, List.eq_nil_of_length_eq_zero h⟩
  | m + 1, x, h => by
    obtain ⟨f, e⟩ := chunks n m (x.drop n) (by rw [List.length_drop, h, Nat.mul_succ, Nat.add_sub_cancel])
    refine ⟨Fin.cons (fix n (x.take n)) f, ?_⟩
    rw [List.ofFn_succ, List.flatten_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [ofFn_fix _ _ (by rw [List.length_take, h, Nat.mul_succ]; omega), ← e, List.take_append_drop]
theorem flat_count (f : ℕ → Bytes) (p : ℕ → Prop) [DecidablePred p] (c : ℕ) : ∀ l : List ℕ, (∀ i ∈ l, (f i).length = if p i then c else 0) →
    (l.flatMap f).length = c * (l.filter (p ·)).length
  | [], _ => rfl
  | i :: l, h => by
    rw [List.flatMap_cons, List.length_append, flat_count f p c l fun j hj => h j (by simp [hj]), h i (by simp), List.filter_cons]
    by_cases q : p i <;> simp [q, Nat.mul_add, Nat.add_comm]
theorem range_ok {β : Type} {n : ℕ} (g : ℕ → P β) (C : ℕ → β → Prop) (x : ℕ → β → Bytes)
    (hg : ∀ i s a r, (g i s).run = some (.ok (a, r)) → C i a ∧ s = x i a ++ r) {s vs r} (h : ((List.range n).mapM g s).run = some (.ok (vs, r))) :
    ∃ a : Fin n → β, vs = ofFn a ∧ (∀ i : Fin n, C i (a i)) ∧ s = (ofFn fun i : Fin n => x i (a i)).flatten ++ r := by
  rw [← mapM_finRange (fun i : Fin n => g i) g fun _ => rfl] at h
  exact fin_ok _ (fun i => C i) (fun i => x i) (fun i => hg i) h

/-! ## The message of Roots -/
theorem serial_val {b : ℕ} (h : b < W.L.blocks) : (Fin.ofNat (2 ^ 16) b).val = b := Nat.mod_eq_of_lt (h.trans W.L.blocks.2)
theorem kappa_wide (A : W.Agree) : ∀ n ∈ kappaWidths Γ, 1 ≤ n := fun n h => by
  rw [List.eq_of_mem_replicate h]; have := facts A; omega
theorem kappa_bang (i : ℕ) (h : i < 128) : (kappaWidths Γ)[i]! = Relation.kappaSize + Γ.row.extra := by
  rw [kappaWidths, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]
theorem kappa_len : (kappaWidths Γ).length = 128 := List.length_replicate
variable (A : W.Agree) {m : MRoots Γ} {p : Place Γ}
include A
theorem shaped_kappa (h : m.Shaped W.L p) {n : ℕ} (hn : n < min W.L.blocks.val Γ.turns) :
    ((m.kappa (turnOf W.K.j (.ofNat _ n))).isSome ↔ Γ.Active n p) := by
  have e := turnOf_ofNat A n (by omega)
  rw [(h.1 _).1, Layout.Uses, e]
  exact ⟨fun c => c.2, fun c => ⟨⟨by omega, by omega⟩, c⟩⟩
omit A in
theorem shaped_root (h : m.Shaped W.L p) {b : ℕ} (hb : b < W.L.blocks) : ((m.root (.ofNat _ b)).isSome ↔ Γ.Active b p) := by
  rw [h.2, Fin.lt_def, serial_val hb]
  exact ⟨fun c => c.2, fun c => ⟨hb, c⟩⟩
theorem roots_length (h : m.Shaped W.L p) : (W.putRoots m).length = W.K.rootsLength p := by
  rw [World.putRoots, List.length_append, Signer.rootsLength, A.layout.2.1, flat_count _ (Γ.Active · p) (((kappaWidths Γ).sum + 7) / 8),
    flat_count _ (Γ.Active · p) 64]
  · intro b hb
    have := shaped_root h (List.mem_range.1 hb)
    cases e : m.root (.ofNat _ b) <;> rw [e] at this <;> simp_all
  · intro n hn
    have := shaped_kappa A h (List.mem_range.1 hn)
    cases e : m.kappa (turnOf W.K.j (.ofNat _ n)) <;> rw [e] at this
    · rw [if_neg (by simpa using this)]; rfl
    · rw [if_pos (by simpa using this)]; exact putSigned_length _ _
theorem fwd_roots (h : m.Shaped W.L p) : Fwd (W.K.readRoots p) (W.readRoots m) (W.putRoots m) := fun r => by
  rw [Signer.readRoots, A.layout.2.1, World.putRoots, List.append_assoc, (fwd_mapM _ (W.kappaAt m) _ _ fun n hn => ?_).next,
    (fwd_mapM _ (fun b => ofFn ((m.root (.ofNat _ b)).getD 0)) _ _ fun b hb => ?_).next]
  · rfl
  · have := shaped_root h (List.mem_range.1 hb)
    cases e : m.root (.ofNat _ b) <;> rw [e] at this
    · rw [if_neg (by simpa using this)]; exact Fwd.ret _
    · rw [if_pos (by simpa using this)]; exact fwd_take (by simp)
  · have := shaped_kappa A h (List.mem_range.1 hn)
    rw [World.kappaAt]
    cases e : m.kappa (turnOf W.K.j (.ofNat _ n)) <;> rw [e] at this
    · rw [if_neg (by simpa using this)]; exact Fwd.ret _
    · rw [if_pos (by simpa using this)]
      refine fwd_signed (kappa_wide A) (List.length_ofFn.trans kappa_len.symm) fun i hi => ?_
      rw [kappa_len] at hi
      rw [kappa_bang i hi]
      rename_i u
      exact (congrArg _ (ofFn_bang u ⟨i, hi⟩)).mpr ((h.1 _).2 _ e ⟨i, hi⟩)
theorem roots_ok {x y} (h : (W.K.readRoots p x).run = some (.ok (y, []))) : ∃ m : MRoots Γ, m.Shaped W.L p ∧ x = W.putRoots m := by
  rw [Signer.readRoots, A.layout.2.1] at h
  obtain ⟨κ, s1, h1, h⟩ := bind_ok h
  obtain ⟨ρ, s2, h2, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := pure_ok h
  obtain ⟨a, -, ha, rfl⟩ := range_ok _ (fun n v => Γ.Active n p → v.length = 128 ∧ ∀ i < 128, Relation.Fits (Relation.kappaSize + Γ.row.extra) v[i]!)
    (fun n v => if Γ.Active n p then putSigned (kappaWidths Γ) v else []) (fun n s v r e => by
      split at e
      · obtain ⟨⟨l, f⟩, rfl⟩ := signed_ok (kappa_wide A) e
        rw [kappa_len] at l f
        exact ⟨fun _ => ⟨l, fun i hi => kappa_bang (Γ := Γ) i hi ▸ f i hi⟩, by rw [if_pos ‹_›]⟩
      · exact ⟨fun c => absurd c ‹_›, by rw [if_neg ‹_›]; exact (pure_ok e).2⟩) h1
  obtain ⟨c, -, hc, rfl⟩ := range_ok _ (fun b v => Γ.Active b p → v.length = 64) (fun b v => if Γ.Active b p then v else []) (fun b s v r e => by
      split at e
      · exact ⟨fun _ => (take_ok e).1, by rw [if_pos ‹_›]; exact (take_ok e).2⟩
      · exact ⟨fun c => absurd c ‹_›, by rw [if_neg ‹_›]; exact (pure_ok e).2⟩) h2
  refine ⟨⟨fun n => if h : W.L.Uses n ∧ Γ.Active n p then some fun t => (a ⟨n, lt_min h.1.2 h.1.1⟩)[t.val]! else none,
    fun b => if h : b < W.L.blocks ∧ Γ.Active b p then some (fix 64 (c ⟨b, h.1⟩)) else none⟩, ⟨fun n => ⟨?_, fun v hv t => ?_⟩, fun b => ?_⟩, ?_⟩
  · dsimp only; split <;> simp [*]
  · dsimp only at hv
    split at hv <;> cases hv
    rename_i q
    exact (ha ⟨n, lt_min q.1.2 q.1.1⟩ q.2).2 t t.2
  · dsimp only; split <;> simp [*]
  · rw [World.putRoots, range_flat, range_flat, List.append_nil]
    congr 3 <;> funext i
    · have e := turnOf_ofNat A i (by have := i.2; omega)
      dsimp only
      split
      · rename_i q
        rw [dif_pos ⟨⟨by have := i.2; omega, by have := i.2; omega⟩, e.symm ▸ q⟩, Option.elim]
        have l := (ha i q).1
        congr 1
        simp only [e]
        exact List.ext_getElem (by rw [l, List.length_ofFn]) fun k h1 h2 => by rw [List.getElem_ofFn]; exact (getElem!_pos (a i) k h1).symm
      · rename_i q
        rw [dif_neg fun c => q (e ▸ c.2)]; rfl
    · have e := serial_val (W := W) i.2
      dsimp only
      split
      · rename_i q
        rw [dif_pos ⟨by rw [Fin.lt_def, e]; exact i.2, e.symm ▸ q⟩, Option.elim]
        simp only [e]
        exact (ofFn_fix _ _ (hc i q)).symm
      · rename_i q
        rw [dif_neg fun c => q (e ▸ c.2)]; rfl
omit A

/-! ## The frame -/
variable {ok : ℕ → Option (Approval Γ)} {z : MStage Γ} {v : Vault Γ} {y : In Γ} {f : Stage → P (Bytes × Stage)} {x : Bytes} {s : Stage}
theorem pool_refuses (hy : y.block = none) {e} (h : (f s x).run = some (.error e)) {res v'}
    (d : Act' W 0 res (Pingo.pooling W.L W.K.j y z) v (none, .ended) v') : ∀ r ∈ Signer.pooling f x s, W.Gives ok res r z v y := by
  intro r hr
  rw [Signer.pooling, h] at hr; cases hr
  exact ⟨none, .ended, v', by simp only [MStage.step, hy, Option.elim]; exact d, trivial, trivial⟩
theorem pool_replies (hy : y.block = none) {a s' t} (h : (f s x).run = some (.ok ((a, s'), t))) {res said z' v'}
    (d : Act' W 0 res (Pingo.pooling W.L W.K.j y z) v (some said, z') v') (hs : W.Same v' s' z') (ha : W.Says 0 z' a said) :
    ∀ r ∈ Signer.pooling f x s, W.Gives ok res r z v y := by
  intro r hr
  rw [Signer.pooling, h] at hr; cases hr
  exact ⟨some said, z', v', by simp only [MStage.step, hy, Option.elim]; exact d, hs, by simpa only [hy, Option.elim] using ha⟩
theorem pool_none {res} (h : (f s x).run = none) : ∀ r ∈ Signer.pooling f x s, W.Gives ok res r z v y := by
  intro r hr
  rw [Signer.pooling, h] at hr; cases hr
theorem pool_ok {r s'} (h : Signer.pooling f x s = some (.ok r, s')) : ∃ q, (f s x).run = some (.ok q) := by
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 h
  rcases q with _ | q <;> cases e
  exact ⟨q, hq⟩
end Pl

end Refine.Pingo
