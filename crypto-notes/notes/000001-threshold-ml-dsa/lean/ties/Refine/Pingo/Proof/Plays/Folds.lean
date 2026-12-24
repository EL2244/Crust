import Refine.Pingo.Proof.Plays.Prove
/-! # Loops that collect one value for each attempt -/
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
namespace Bk
variable {α β : Type}

theorem fold_opt (step : List β × ℕ → α → Option (List β × ℕ)) (C : α → β → Prop)
    (h : ∀ Y i z r, step (Y, i) z = some r → ∃ e, r.1 = Y ++ [e] ∧ C z e) :
    ∀ (l : List α) Y i r, l.foldlM step (Y, i) = some r → ∃ E, r.1 = Y ++ E ∧ List.Forall₂ C l E
  | [], Y, i, r, e => by cases e; exact ⟨[], by simp, .nil⟩
  | z :: l, Y, i, r, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨⟨Y1, i1⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, rfl, c⟩ := h Y i z _ e1
    obtain ⟨E, e3, c'⟩ := fold_opt step C h l _ _ r e2
    exact ⟨x :: E, by simp [e3], .cons c c'⟩
theorem fold_p (step : List β × ℕ → α → P (List β × ℕ)) (C : α → β → Prop) (s : Bytes) :
    ∀ (l : List α), (∀ z ∈ l, ∀ Y i r, (step (Y, i) z s).run = some r → ∃ e i', r = .ok ((Y ++ [e], i'), s) ∧ C z e) →
      ∀ Y i r, (l.foldlM step (Y, i) s).run = some r → ∃ E i', r = .ok ((Y ++ E, i'), s) ∧ List.Forall₂ C l E
  | [], _, Y, i, r, e => by cases e; exact ⟨[], i, by simp, .nil⟩
  | z :: l, h, Y, i, r, e => by
    rw [List.foldlM_cons, run_bind] at e
    obtain ⟨q, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, i1, rfl, c⟩ := h z (by simp) Y i _ e1
    obtain ⟨E, i2, e3, c'⟩ := fold_p step C s l (fun z hz => h z (by simp [hz])) _ _ r e2
    exact ⟨x :: E, i2, by simp [e3], .cons c c'⟩
theorem zip_at {C : α × ℕ → β → Prop} {l : List α} {E : List β} (h : List.Forall₂ C l.zipIdx E) :
    E.length = l.length ∧ ∀ k (hk : k < l.length) (hk' : k < E.length), C (l[k], k) E[k] :=
  ⟨by simpa using h.length_eq.symm, fun k hk hk' => by simpa using h.get (i := k) (by simpa using hk) hk'⟩
theorem flat_length (f : ℕ → List α) (n m : ℕ) (hf : ∀ k, (f k).length = n) : ((List.range m).flatMap f).length = m * n := by
  simp [List.length_flatMap, hf]
theorem mapIdx_flat (f : ℕ → List α) (g : ℕ → α → β) (n : ℕ) (hf : ∀ k, (f k).length = n) :
    ∀ m, ((List.range m).flatMap f).mapIdx g = (List.range m).flatMap fun k => (f k).mapIdx fun c => g (k * n + c)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.mapIdx_append, mapIdx_flat f g n hf m, flat_length f n m hf]
    simp [Nat.add_comm]
theorem flat_congr {f g : ℕ → List α} {m : ℕ} (h : ∀ k < m, f k = g k) : (List.range m).flatMap f = (List.range m).flatMap g :=
  List.flatMap_congr fun k hk => h k (List.mem_range.1 hk)
theorem flat_range (E : List β) (f : β → List α) (g : ℕ → List α) (h : ∀ k (hk : k < E.length), f E[k] = g k) :
    E.flatMap f = (List.range E.length).flatMap g := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun k h1 h2 => by simpa using h k (by simpa using h1)
theorem slice_flat (n : ℕ) : ∀ (L : List (List α)) (k : ℕ) (hk : k < L.length), (∀ x ∈ L, x.length = n) → (L.flatten.drop (n * k)).take n = L[k]
  | x :: L, 0, _, h => by simpa using List.take_left' (h x (by simp))
  | x :: L, k + 1, hk, h => by
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h x (by simp))]
    exact slice_flat n L k (by simpa using hk) fun y hy => h y (by simp [hy])
theorem range_mul (g : ℕ → α) (n : ℕ) : ∀ m, (List.range (m * n)).map g = (List.range m).flatMap fun k => ofFn fun c : Fin n => g (k * n + c)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, List.range_add, List.map_append, range_mul g n m, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_map]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem ofNat_val {k : ℕ} {n : Serial} (h : k < n.val) : (Fin.ofNat (2 ^ 16) k).val = k ∧ Fin.ofNat (2 ^ 16) k < n :=
  have e := Nat.mod_eq_of_lt (h.trans n.2); ⟨e, show k % _ < _ by rwa [e]⟩
theorem read_len (f : Flow) (i n : ℕ) : (read f i n).length = n := List.length_ofFn
variable {Γ : Family}
def padOf (pid : Dig) (b : Serial) (i : Party Γ) (sd : Sd) (k : Serial) : Common.Pad 10 :=
  fun c => (cellPad (World.named pid b i) (ofFn sd) (k * 1536 + c) : ℕ)
theorem can_pad {W : World Γ} {b₀ res} (pid b i sd k) : Can (W.table b₀ res) (ora (.pad pid b i sd k)) (padOf pid b i sd k) :=
  can_ora (.pad pid b i sd k)
theorem does_pad {W : World Γ} {b₀ res v} (pid b i sd k) : Act' W b₀ res (Pingo.hash (.pad pid b i sd k)) v (padOf pid b i sd k) v :=
  does_hash (.pad pid b i sd k)
theorem commit_fix (a b : Bytes) : ofFn (fix 64 (commitment a b)) = commitment a b := ofFn_fix _ _ (read_len ..)
theorem put_same (v : Vault Γ) (b k x) : (v.put b k x).att b k = some x := by simp [Vault.put]
theorem put_other (v : Vault Γ) (b) {k k'} (x) (h : k' ≠ k) : (v.put b k x).att b k' = v.att b k' := by simp [Vault.put, Function.update_of_ne h]
/-- The vault after the attempts below n took their new values. -/
def Moved (b size : Serial) (v₀ : Vault Γ) (sd : Sd) (old new : (k : Serial) → k < size → Secret Γ) (n : ℕ) (v : Vault Γ) : Prop :=
  Apart b v₀ v ∧ v.sd b = sd ∧ ∀ k h, v.att b k = some (if k.val < n then new k h else old k h)
theorem Moved.now {b size v₀ sd old new} {k : Serial} {v : Vault Γ} (h : Moved b size v₀ sd old new k.val v) (hk) : v.att b k = some (old k hk) := by
  rw [h.2.2 k hk, if_neg (lt_irrefl _)]
theorem Moved.put {b size v₀ sd old new} {k : Serial} {v : Vault Γ} (h : Moved b size v₀ sd old new k.val v) (hk) :
    Moved b size v₀ sd old new (k.val + 1) (v.put b k (new k hk)) := by
  refine ⟨h.1.put _ _, h.2.1, fun k' h' => ?_⟩
  by_cases e : k' = k
  · subst e; rw [put_same, if_pos (Nat.lt_succ_self _)]
  · have : k'.val ≠ k.val := fun q => e (Fin.ext q)
    rw [put_other _ _ _ e, h.2.2 k' h']
    simp only [show k'.val < k.val + 1 ↔ k'.val < k.val by omega]
theorem Moved.stay {b size v₀ sd old new} {k : Serial} {v : Vault Γ} (h : Moved b size v₀ sd old new k.val v) (hk) (e : new k hk = old k hk) :
    Moved b size v₀ sd old new (k.val + 1) v := by
  refine ⟨h.1, h.2.1, fun k' h' => ?_⟩
  rw [h.2.2 k' h']
  by_cases q : k' = k
  · subst q; simp [e]
  · have : k'.val ≠ k.val := fun c => q (Fin.ext c)
    simp only [show k'.val < k.val + 1 ↔ k'.val < k.val by omega]
end Bk
end Pl

end Refine.Pingo
