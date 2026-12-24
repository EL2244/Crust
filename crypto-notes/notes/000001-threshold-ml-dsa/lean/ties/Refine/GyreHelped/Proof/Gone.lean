import Refine.GyreHelped.Proof.Once
/-! # Dropped state stays gone -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Aeneas.Std.WP

variable {O : Oracles} {P : Setting}

/-- Only a call for a nonce adds one. -/
theorem step_nonces (s : Signer P) (c : Call) : (s.step O c).nonces ⊆ s.nonces ∨ ∃ seed, c = .nonce seed := by
  cases c with
  | nonce seed => exact .inr ⟨_, rfl⟩
  | restart m => exact .inl (List.nil_subset _)
  | close l g t => exact .inl (List.Subset.refl _)
  | forget v => exact .inl List.erase_subset
  | take b =>
    refine .inl ?_
    have sub : (accept O s.key s.nonces (bytes b.val)).2 ⊆ s.nonces := by
      rcases accept_cases O s.key s.nonces (bytes b.val) with ⟨-, sub⟩ | ⟨x, l, -, -, e, -⟩
      · exact sub.subset
      · rw [e]; exact List.erase_subset
    simp only [Signer.step, Signer.take]
    revert sub
    rcases accept O s.key s.nonces (bytes b.val) with ⟨_ | l, live⟩ <;> exact id
  | round1 msg b =>
    refine .inl ?_
    simp only [Signer.step, Signer.round1]
    split
    · exact List.Subset.refl _
    split_ifs
    · exact List.Subset.refl _
    split <;> exact List.Subset.refl _
  | round2 b =>
    refine .inl ?_
    simp only [Signer.step, Signer.round2]
    split
    · exact List.Subset.refl _
    split <;> exact List.Subset.refl _
  | round3 b =>
    refine .inl ?_
    simp only [Signer.step, Signer.round3]
    split
    · exact List.Subset.refl _
    split <;> exact List.Subset.refl _

theorem Kept.out_step {y : HolderKey P} {s St I} (h : Kept O y s St I) (c : Call)
    (ok : ¬ Clashes O (I ++ (s.input O c).toList)) {v} (i : Issued O I v) (out : v ∉ s.nonces) : v ∉ (s.step O c).nonces := by
  rcases step_nonces (O := O) s c with sub | ⟨seed, rfl⟩
  · exact fun t => out (sub t)
  by_cases few : s.issued + 1 < 2 ^ 64
  swap
  · rwa [(nonce_last few seed).1]
  simp only [(nonce_below few seed).2, Option.toList_some, h.key] at ok
  simp only [(nonce_below few seed).1, Signer.nonce, h.key, List.mem_append, List.mem_singleton, not_or]
  refine ⟨out, ?_⟩
  obtain ⟨x, hx, e, rfl⟩ := i
  intro t
  obtain ⟨seed', n, lt, e'⟩ := h.counts x hx e
  refine ok ⟨x, List.mem_append_left _ hx, _, List.mem_append_right _ List.mem_cons_self, e, fun same => ?_,
    by rw [List.ofFn_injective t, e]⟩
  simp only [e', List.cons.injEq, and_true, true_and] at same
  exact absurd (le_inj (by omega) (by omega) same.2) lt.ne

theorem Kept.lost_step {y : HolderKey P} {s : Signer P} {St J} (c : Call) (h' : Kept O y (s.step O c) (St ++ s.added O c) J) {n : Name}
    (i : n ∈ St) (out : n ∉ s.held.map (·.1.id)) : n ∉ (s.step O c).held.map (·.1.id) := by
  rcases round_cases (O := O) s c with ⟨-, k⟩ | ⟨m, a, t, ha, -, ⟨t', -, k⟩ | k⟩
  · intro hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
    exact (k a ha).elim (fun t => out (List.mem_map_of_mem t)) fun t => (List.nodup_append.1 h'.nodup).2.2 _ i _ t rfl
  · rwa [k, ids_kept t' ha]
  · rw [k]; exact fun hn => out (((List.eraseIdx_sublist _ _).map _).subset hn)

theorem Kept.stays {y : HolderKey P} (l : List Call) : ∀ {s St I}, Kept O y s St I → s.Room O l → ¬ Clashes O (I ++ s.inputs O l) →
    (∀ v, Issued O I v → v ∉ s.nonces → v ∉ (l.foldl (Signer.step O) s).nonces) ∧
    ∀ n ∈ St, n ∉ s.held.map (·.1.id) → n ∉ (l.foldl (Signer.step O) s).held.map (·.1.id) := by
  induction l with
  | nil => intro s St I _ _ _; exact ⟨fun _ _ t => t, fun _ _ t => t⟩
  | cons c l ih =>
    intro s St I h room ok
    rw [Signer.inputs, ← List.append_assoc] at ok
    have ok' : ¬ Clashes O (I ++ (s.input O c).toList) :=
      fun ⟨x, hx, z, hz, t⟩ => ok ⟨x, List.mem_append_left _ hx, z, List.mem_append_left _ hz, t⟩
    have h' := h.step c ok'
    obtain ⟨k1, k2⟩ := ih h' room.2 ok
    exact ⟨fun v i out => k1 v i.mono (h.out_step c ok' i out),
      fun n i out => k2 n (List.mem_append_left _ i) (Kept.lost_step c h' i out)⟩

theorem Signer.Room.split : ∀ (l : List Call) {s : Signer P} {m}, s.Room O (l ++ m) → s.Room O l ∧ (l.foldl (Signer.step O) s).Room O m
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: l, _, _, h => ⟨⟨h.1, (Signer.Room.split l h.2).1⟩, (Signer.Room.split l h.2).2⟩
theorem Signer.inputs_append : ∀ (l : List Call) (s : Signer P) (m), s.inputs O (l ++ m) =
    s.inputs O l ++ (l.foldl (Signer.step O) s).inputs O m
  | [], _, _ => rfl
  | c :: l, s, m => by simp only [List.cons_append, Signer.inputs, Signer.inputs_append l, List.foldl_cons, List.append_assoc]

theorem erased {l : List (Attempt P × Stage)} (nd : (l.map (·.1.id)).Nodup) (n : Name) :
    n ∉ (l.eraseIdx (l.findIdx (·.1.id = n))).map (·.1.id) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases e : a.1.id = n
    · rw [List.findIdx_cons, decide_eq_true e, if_pos rfl, List.eraseIdx_zero, List.tail_cons]
      exact e ▸ nd.1
    · rw [List.findIdx_cons, decide_eq_false e, if_neg Bool.false_ne_true, List.eraseIdx_cons_succ, List.map_cons, List.mem_cons, not_or]
      exact ⟨fun t => e t.symm, ih nd.2⟩

theorem IsSigner.mem_names {x} {s : Signer P} (h : IsSigner O x s) {a n} (e : plainOf a = Name.plain n) :
    a ∈ x.attempts.val.map nameOf ↔ n ∈ s.held.map (·.1.id) := by
  rw [← List.mem_map_of_injective plainOf_injective, h.names, e, List.mem_map_of_injective Name.plain_injective]
theorem IsSigner.mem_nonces {x} {s : Signer P} (h : IsSigner O x s) (v) : v ∈ x.nonces.val ↔ bytes v.val ∈ s.nonces := by
  have inj : Function.Injective fun a : Array U8 64#usize => bytes a.val := fun a b e => Aeneas.Std.Array.ext _ _ (bytes_injective e)
  rw [← h.nonces, List.mem_map_of_injective inj]

theorem gone [Wide] : Gone := by
  intro X O P p k y count before after c s calls hX hp hk fit room
  obtain ⟨r1, r2⟩ := Signer.Room.split before room
  refine spec_bind (((signs O P p hX hp).1 k y hk).2 count) fun x hx => ?_
  refine spec_bind (play_spec hX hp before hx (fun d hd => fit d (List.mem_append_left _ hd)) r1) fun u hu => ?_
  refine spec_bind (play_spec hX hp (c :: after) hu.1 (fun d hd => fit d (List.mem_append_right _ hd)) r2) fun w hw => ?_
  refine (spec_ok _).2 ((Classical.em _).imp_right fun ok => ?_)
  have h1 := hu.1
  have h2 := hw.1
  rw [Signer.inputs_append, Signer.inputs, ← List.append_assoc] at ok
  have start : Kept O y s [] [] := ⟨rfl, by simp, .nil, by simp [s], by simp, .nil, .refl _⟩
  have mono {I J : List (Bytes × List Bytes)} (t : ¬ Clashes O (I ++ J)) : ¬ Clashes O I :=
    fun ⟨x, hx, z, hz, e⟩ => t ⟨x, List.mem_append_left _ hx, z, List.mem_append_left _ hz, e⟩
  obtain ⟨mid, -⟩ := start.run before (An := []) ⟨by simp, .nil⟩ r1 (mono (mono ok))
  simp only [List.nil_append] at mid
  have next := mid.step c (mono ok)
  obtain ⟨k1, k2⟩ := next.stays after r2.2 ok
  rw [List.foldl_cons] at h2
  cases c with
  | close l g t =>
    let n : Name := (fixed 64 l.val, .ofNat _ g.val, .ofNat _ t.val)
    have e : plainOf (l, g, t) = n.plain := Prod.ext (ofFn_fixed 64 _ (by simp)).symm
      (Prod.ext (Nat.mod_eq_of_lt g.hBounds).symm (Nat.mod_eq_of_lt t.hBounds).symm)
    intro held
    rw [h2.mem_names e]
    exact k2 n (List.mem_append_left _ (mid.held.subset ((h1.mem_names e).1 held))) (erased (mid.nodup.sublist mid.held) n)
  | forget v =>
    intro live
    rw [h2.mem_nonces]
    exact k1 _ (mid.live _ ((h1.mem_nonces v).1 live)).mono mid.apart.not_mem_erase
  | _ => trivial
end Refine.GyreHelped
