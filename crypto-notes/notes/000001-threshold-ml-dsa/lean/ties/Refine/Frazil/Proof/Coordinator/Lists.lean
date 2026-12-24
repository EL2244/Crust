import Refine.Frazil.Proof.Coordinator.Base
/-! # Facts on lists and bytes -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

/-- One step of firsts. -/
def addNew (seen : List Bytes) (x : Bytes) : List Bytes := if x ∈ seen then seen else seen ++ [x]
omit X in
theorem firsts_eq (l : List Bytes) : firsts l = l.foldl addNew [] := rfl
omit X in
theorem firsts_append (l : List Bytes) (x : Bytes) : firsts (l ++ [x]) = addNew (firsts l) x := by
  simp [firsts_eq, List.foldl_append]
omit X in
theorem mem_fold {l seen : List Bytes} {x : Bytes} : x ∈ l.foldl addNew seen ↔ x ∈ seen ∨ x ∈ l := by
  induction l generalizing seen with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih]
    unfold addNew; split_ifs with c
    · constructor
      · rintro (h | h); exacts [.inl h, .inr (List.mem_cons_of_mem _ h)]
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h; exacts [.inl c, .inr h]
    · simp only [List.mem_append, List.mem_singleton, List.mem_cons]; tauto
omit X in
theorem mem_firsts {l : List Bytes} {x : Bytes} : x ∈ firsts l ↔ x ∈ l := by simp [firsts_eq, mem_fold]
omit X in
theorem prefix_fold (l seen : List Bytes) : seen <+: l.foldl addNew seen := by
  induction l generalizing seen with
  | nil => exact List.prefix_refl _
  | cons y l ih =>
    refine List.IsPrefix.trans ?_ (ih _)
    unfold addNew; split_ifs; exacts [List.prefix_refl _, List.prefix_append _ _]
omit X in
theorem firsts_prefix (l l' : List Bytes) : firsts l <+: firsts (l ++ l') := by
  rw [firsts_eq, firsts_eq, List.foldl_append]; exact prefix_fold _ _
omit X in
theorem idxOf_of_prefix {a b : List Bytes} {x : Bytes} (h : a <+: b) (hx : x ∈ a) : b.idxOf x = a.idxOf x := by
  obtain ⟨c, rfl⟩ := h
  induction a with
  | nil => simp at hx
  | cons y a ih =>
    by_cases e : y = x
    · subst e; simp
    · have : x ∈ a := by simpa [Ne.symm e] using hx
      simp [List.idxOf_cons_ne _ e, ih this]
omit X in
theorem idxOf_addNew (seen : List Bytes) (x : Bytes) : (addNew seen x).idxOf x = seen.idxOf x := by
  unfold addNew; split_ifs with c
  · rfl
  · rw [List.idxOf_append_of_notMem c]; simp [List.idxOf_eq_length c]
omit X in
theorem mem_addNew (seen : List Bytes) (x : Bytes) : x ∈ addNew seen x := by unfold addNew; split_ifs with c <;> simp [c]
omit X in
theorem fold_length_le (l seen : List Bytes) : (l.foldl addNew seen).length ≤ seen.length + l.length := by
  induction l generalizing seen with
  | nil => simp
  | cons y l ih =>
    refine (ih _).trans ?_
    unfold addNew; split_ifs <;> simp <;> omega
omit X in
theorem firsts_length_le (l : List Bytes) : (firsts l).length ≤ l.length := by simpa [firsts_eq] using fold_length_le l []
omit X in
theorem bytes_length (a : List U8) : (bytes a).length = a.length := by simp [bytes]
omit X in
theorem bytes_app (a b : List U8) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]
omit X in
theorem flatMap_take_length (l : List Bytes) (n : ℕ) : (l.flatMap (·.take n)).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.flatMap_cons, List.length_append, List.length_take, List.length_cons]; rw [Nat.mul_succ]; omega
omit X in
theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (k : ℕ) (h : ∀ x ∈ l, (f x).length ≤ k) :
    (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have a := h y (by simp); have b := ih fun x hx => h x (by simp [hx])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; rw [Nat.mul_succ]; omega
omit X in
theorem idxOf_lt {a : List Bytes} {x : Bytes} (hx : x ∈ a) : a.idxOf x < a.length := List.idxOf_lt_length_iff.2 hx
omit X in
theorem firsts_nodup (l : List Bytes) : (firsts l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp [firsts_eq]
  | append_singleton l x ih =>
    rw [firsts_append]; unfold addNew; split_ifs with c
    · exact ih
    · exact ih.append (List.nodup_singleton _) (by simpa using c)
omit X in
theorem idxOf_eq {α : Type} [BEq α] [LawfulBEq α] [Inhabited α] {l : List α} {x : α} {k : ℕ} (hk : k ≤ l.length)
    (h1 : ∀ j < k, l[j]! ≠ x) (h2 : k = l.length ∨ l[k]! = x) : l.idxOf x = k := by
  induction l generalizing k with
  | nil => simp at hk; simp [hk]
  | cons y l ih =>
    cases k with
    | zero =>
      rcases h2 with h | h
      · simp at h
      · simp at h; simp [List.idxOf_cons, h]
    | succ k =>
      have e : y ≠ x := by simpa using h1 0 (by omega)
      rw [List.idxOf_cons_ne _ e, ih (by simpa using hk) (fun j hj => by simpa using h1 (j + 1) (by omega)) (by simpa using h2)]
omit X in
theorem digest_bytes_inj {a b : Digest} : bytes a.val = bytes b.val ↔ a = b := by
  rw [bytes_inj]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => by rw [h]⟩
omit X in
theorem idxOf_digests (l : List Digest) (γ : Digest) : (l.map (bytes ·.val)).idxOf (bytes γ.val) = l.idxOf γ := by
  induction l with
  | nil => simp
  | cons y l ih =>
    by_cases e : y = γ
    · subst e; simp
    · have : bytes y.val ≠ bytes γ.val := fun h => e (digest_bytes_inj.1 h)
      simp [List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ this, ih]
/-- A loop that writes place i of a list at turn i. -/
theorem map_loop {σ T : Type} [Inhabited T] (val : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop)
    (n : Usize) (s : σ) (hn : (val s).length = n.val)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (val x).length = n.val → (val x)[i.val]! = (val s)[i.val]! →
      body (it, x) ⦃ r => ∃ x' v, r = .cont (it', x') ∧ val x' = (val x).set i.val v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => (val r).length = n.val ∧ ∀ j < n.val, P j (val r)[j]! ⦄ := by
  refine index_loop body (fun k x => (val x).length = n.val ∧ (∀ j < k, P j (val x)[j]!) ∧ ∀ j, k ≤ j → (val x)[j]! = (val s)[j]!) _ _ _ s
    (by simp) ⟨hn, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨x', v, rfl, ex, hv⟩
    have hl : i.val < (val x).length := by omega
    refine ⟨_, rfl, by simp [ex, h0], fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j (by omega)
        simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, h1⟩
omit X in
theorem umax64 (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
omit X in
theorem le_one_cast (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := (cast8 x).symm
omit X in
theorem le_two_cast (x y : Usize) (hy : y.val = x.val / 256) : le 2 x.val = [byte (UScalar.cast .U8 x), byte (UScalar.cast .U8 y)] := by
  rw [le_succ, le_succ]; simp only [le, List.range_zero, List.map_nil, List.cons.injEq, and_true]
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp only [Fin.val_ofNat, byte_val] <;> scalar_tac

end Refine.Frazil.Desk.Proof
