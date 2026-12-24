import Sylvanite.Proof.Impl.ReduceForgerCost
import Sylvanite.Proof.Leak.Bounds.ForgerLight
import Sylvanite.Proof.Leak.Bound.Oracle
/-! Step bounds for the two calls of forger.rs that copy values of variable shape. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl.Forger
open Final Cost Leak Leak.Bound Trie Table

theorem all_vals {V} {R : V → Prop} {t : trie.Trie V} (h : Ok t) (hr : ∀ b v, lookB t b = some v → R v) :
    All R (vals t) := by
  have : ∀ (t : trie.Trie V) p S, Trie.Wf t p S → ∀ v ∈ vals t, ∃ k, S k ∧ find t k p = some v := by
    intro t
    induction t with
    | Empty => intro _ _ _ _ h; cases h
    | Leaf x w =>
      intro p S h v hv
      obtain rfl := List.mem_singleton.1 hv
      exact ⟨_, h, by rw [find_leaf, if_pos rfl]⟩
    | Branch lo hi i1 i2 =>
      rintro p S ⟨h0, h1, h2⟩ v hv
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨k, ⟨a, b⟩, c⟩ := i1 _ _ h1 v hv
        exact ⟨k, a, by rw [find_branch (h0 k a), b]; exact c⟩
      · obtain ⟨k, ⟨a, b⟩, c⟩ := i2 _ _ h2 v hv
        exact ⟨k, a, by rw [find_branch (h0 k a), if_pos b]; exact c⟩
  intro v hv
  obtain ⟨k, -, e⟩ := this t 0 _ h v hv
  exact hr (bytesV k) v (by rw [lookB, toU_bytesV]; exact e)

theorem all_size (m : RMsg) : All (fun v => v.val.length ≤ size (ofMsg m)) m.val := fun v hv => by
  have := List.single_le_sum (l := (ofMsg m).map (·.length + 1)) (fun _ _ => Nat.zero_le _) (v.val.length + 1)
    (by simp only [ofMsg, List.map_map, List.mem_map]; exact ⟨v, hv, by simp⟩)
  exact (Nat.le_succ _).trans this

variable [Wt] [H : Hasher] (d : HDict H) (hb : HB H d)

omit H in
theorem and_spec {α} {m : Result α} {t P c} {Q : α → Prop} (h : B m t P c) (s : m ⦃ a => Q a ⦄) :
    B m t (fun a => P a ∧ Q a) c := fun a e => ⟨⟨(h a e).1, of_spec s e⟩, (h a e).2⟩

omit H in
theorem clone_b (v : alloc.vec.Vec U8) {n} (h : v.val.length ≤ n) :
    B (alloc.vec.CloneVec.clone core.clone.CloneU8 v)
      (Prim.alloc.vec.CloneVec.clone 1 core.clone.CloneU8 (fun _ => [.op]) v) (· = v) ⟨n + 1, n, 0, 0⟩ :=
  ((and_spec (LB.alloc.vec.CloneVec.clone (S := fun _ => True) (k := one) (fun _ _ => B.any _ W.op) (All.top _) h
    (by omega : _ ≤ n)) (clone8_spec v)).mono fun _ h => h.2).cost
    (by simp [Cost.Le, Cost.add, Cost.smul, one, Nat.add_comm])

omit H in
theorem copy_b (m : RMsg) {n} (h : size (ofMsg m) ≤ n) :
    B (forger.copy m) (Of.sylvanite_reduce.forger.copy.tr m) (· = m) ⟨n + 1, 24 * n, 0, 0⟩ := by
  have k : ∀ l : List (alloc.vec.Vec U8), (l.map fun v => v.val.length + 1).sum ≤ n → W (l.flatMap fun a =>
      Prim.alloc.vec.CloneVec.clone 1 core.clone.CloneU8 (fun _ => [.op]) a)
      ⟨(l.map fun v => v.val.length + 1).sum, 24 * n, 0, 0⟩ ∧ l.length ≤ (l.map fun v => v.val.length + 1).sum := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨W.nil _, le_rfl⟩
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons]
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨((clone_b a le_rfl _ (clone8 a)).2.append h1).le
        ⟨le_rfl, Nat.max_le.2 ⟨by dsimp only; omega, le_rfl⟩, le_rfl, le_rfl⟩, by omega⟩
  have e : size (ofMsg m) = (m.val.map fun v => v.val.length + 1).sum := by
    simp [size, ofMsg, Function.comp_def]
  obtain ⟨h1, h2⟩ := k m.val (e ▸ h)
  refine B.ofV (fun _ x => Result.ok_injective ((copy_eq m).symm.trans x) ▸ rfl) ?_
  exact ((W.alloc (k := 24 * n) (by omega)).append h1).le
    ⟨by dsimp only [Cost.add]; omega, Nat.max_le.2 ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

include hb

theorem on_hash_b (cx) (s : forger.St) (b : Slice U8) (hn : All (fun v => v.val.length ≤ 16) (vals s.keys.names))
    (hp : books.parse cx b ⦃ o => ∀ x ∈ o, x.2.1.length + x.2.2.length ≤ b.length ⦄) :
    B (forger.on_hash cx s b) (Of.sylvanite_reduce.forger.on_hash.tr d cx s b) (fun _ => True)
      ⟨142 * b.val.length + 2 ^ 14, 8 * b.val.length + 2 ^ 10, 1, b.val.length⟩ := by
  unfold forger.on_hash Of.sylvanite_reduce.forger.on_hash.tr params.DIGEST_BYTES
  have fin := fun v => (B.bind (Bounds.Forger.one d hb v).call fun v1 _ => (Bounds.Forger.done d hb s v1).call).arm 0
  refine (B.bind (Bounds.Forger.hash d hb b).call fun v _ => B.bind (and_spec (Bounds.Forger.parse d hb cx b) hp).call
    (d := ⟨4 * b.val.length + 2 ^ 13 + 2 ^ 12, b.val.length + 2 ^ 10, 0, 0⟩) ?_).cost ?_
  · rintro (_ | ⟨r, t, x⟩) ⟨h1, h2⟩
    · exact (fin v).cost (by simp [Cost.Le, Cost.add, one] <;> omega)
    have h1 : r.val.length = num(digestBytes + 1) := h1.1
    have h2 : t.val.length + x.val.length ≤ b.val.length := h2 _ rfl
    refine (B.arm 1 (B.bind (Hint.sylvanite_reduce.trie.get _ r.deref hn).call
      (d := ⟨4 * b.val.length + 2 ^ 10, b.val.length + 2 ^ 10, 0, 0⟩) ?_)).cost
      (by simp [Cost.Le, Cost.add, one, dval, h1] <;> omega)
    rintro (_ | i) hi
    · exact (fin v).cost (by simp [Cost.Le, Cost.add, one] <;> omega)
    have hi : i.val.length ≤ 16 := hi
    refine (B.arm 1 (B.bind (clone_b i hi) fun v1 e1 => B.bind (and_spec (Bounds.Forger.two d hb v1 t) (two_spec ..)).call
      fun m e2 => B.bind (B.ofV (LV.alloc.vec.Vec.push (R := fun v => v.val.length ≤ b.val.length + num(digestBytes))
        (by rw [e2.2, e1]; exact .cons (by omega) (.cons (by omega) (.nil _))) (by omega))
        (W.alloc (k := 72) (by simp [e2.2]))) fun m1 e3 => B.bind (B.ok (P := (· = num(digestBytes)#usize)) rfl W.op) fun i1 ei =>
      B.bind (B.ofV (LV.alloc.vec.Vec.index.range _ (All.top _)) (W.see _)) fun s2 e4 =>
      B.bind (LB.alloc.slice.Slice.to_vec (S := fun _ => True) (k := one) (fun _ _ => B.any _ W.op) (All.top _)
        (m := num(digestBytes)) (z := num(digestBytes)) (ei ▸ e4.2.1).le (by rw [e4.2.1, ei]; decide)) fun v2 e5 =>
      B.bind (B.ofV (LV.alloc.vec.Vec.push e3.1 (by rw [e5.2, e4.2.1, ei]; exact Nat.le_add_left num(digestBytes) _))
        (W.alloc (k := 96) (by simp [e3.2, e2.2]))) fun m2 e6 =>
      B.bind (Bounds.Forger.down d hb _ m2 _ (by simp [e6.2, e3.2, e2.2]) e6.1).call fun a _ =>
      B.bind (B.any _ (W.alloc (k := 120) (by simp [e6.2, e3.2, e2.2]))) fun _ _ => B.any _ W.op)).cost ?_
    simp [Cost.Le, Cost.add, Cost.smul, one] <;> omega
  · simp [Cost.Le, Cost.add] <;> omega

theorem on_key_b (s : forger.St) (m : RMsg) {l} (hm : All (fun v => v.val.length ≤ l) m.val)
    (hn : All (fun v => size (ofMsg v) ≤ 2 ^ 26) (vals s.keys.made)) :
    B (forger.on_key s m) (Of.sylvanite_reduce.forger.on_key.tr s m) (fun _ => True)
      ⟨1394 * l + 2 ^ 28, 2 * l + 2 ^ 31, 0, 0⟩ := by
  have nk : ∀ (k : forger.Keys) f, k.made = s.keys.made → B (forger.next_key k f)
      (Of.sylvanite_reduce.forger.next_key.tr k f) (fun r => All (fun v => v.val.length ≤ 67108864) r.val)
      ⟨2 ^ 26 + 2 ^ 12, 2 ^ 31, 0, 0⟩ := fun k f e => by
    unfold forger.next_key Of.sylvanite_reduce.forger.next_key.tr
    have id := (Bounds.Forger.idle d hb ()).call.mono (P' := fun r => All (fun v => v.val.length ≤ 67108864) r.val)
      fun _ h => h.2.mono fun _ h => by omega
    refine (B.ite (fun _ => B.arm 0 (B.bind (Bounds.Forger.num d hb _).call
      (d := ⟨2 ^ 26 + 3500, 2 ^ 31, 0, 0⟩) fun v hv =>
      (B.bind (Hint.sylvanite_reduce.trie.get _ v.deref (e ▸ hn)).call (d := ⟨2 ^ 26 + 100, 2 ^ 31, 0, 0⟩) ?_).cost
        ?_)) fun _ => B.arm 1 id).cost (by simp only [Cost.Le, Cost.add, Cost.max, one, Nat.max]; omega)
    · rintro (_ | x) hx
      · exact (B.arm 0 id).cost (by simp only [Cost.Le, Cost.add, one, Nat.max]; omega)
      · exact (B.arm 1 ((copy_b x hx).call.mono fun _ h => h ▸ (all_size x).mono fun _ h => le_trans h (le_trans hx (by norm_num)))).cost
          (by simp only [Cost.Le, Cost.add, one, Nat.max]; omega)
    · have : v.val.length = 16 := hv
      simp only [Cost.Le, Cost.add, dval, this, Nat.max]; omega
  unfold forger.on_key Of.sylvanite_reduce.forger.on_key.tr
  refine (B.bind (Bounds.Forger.label d hb _ m l hm).call (d := ⟨2 ^ 28 - 300, 2 ^ 31, 0, 0⟩) ?_).cost
    (by simp only [Cost.Le, Cost.add, Nat.max]; omega)
  rintro ⟨labels, f⟩ -
  exact (B.bind (nk _ f rfl).call fun r hr => B.bind (Bounds.Forger.enliven d hb _ _ r hr).call fun _ _ =>
    B.bind (B.any _ W.op) fun _ _ => (Bounds.Forger.done d hb _ r).call).cost (by simp only [Cost.Le, Cost.add, one, Nat.max]; omega)

end Sylvanite.Impl.Forger
