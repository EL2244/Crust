import Refine.FrazilRobust.Proof.Case.Wants
/-! # The sums of the rows of a dispute, term by term -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.story (Story Bunch)
open frazil_robust.case (Parts)
variable {n : ℕ}

/-- The products with their slots, the linear part under weights on slots, the products and the rest modulo P, and the places in the weights and points. -/
structure Summed where
  prods : List (ℕ × K × K)
  lin : (ℕ → K) → K
  gaps : List (Six × Six)
  rest : Six
  (w pt : ℕ × ℕ)
structure Kept (n : ℕ) (x : Parts) (S : Summed) : Prop where
  slots : nats x.slots.val = S.prods.map (·.1)
  left : elsK x.left.val = S.prods.map (·.2.1)
  right : elsK x.right.val = S.prods.map (·.2.2)
  linear : x.linear.val.length = n ∧ ∀ L, ∑ s ∈ range n, elK x.linear.val[s]! * L s = S.lin L
  blinds : elsSix x.blinds.val = S.gaps.map (·.1) ∧ RedSix x.blinds.val
  gaps : elsSix x.gaps.val = S.gaps.map (·.2) ∧ RedSix x.gaps.val
  rest : IsSix x.rest S.rest
  w : nats x.weights.val = [S.w.1, S.w.2]
  pt : nats x.points.val = [S.pt.1, S.pt.2]
theorem pair_get {a : Array Usize 2#usize} {u v : ℕ} (h : nats a.val = [u, v]) : (∃ x : Usize, Array.index_usize a 0#usize = ok x ∧ x.val = u) ∧
    (∃ x : Usize, Array.index_usize a 1#usize = ok x ∧ x.val = v) ∧ ∀ y : Usize, (∃ b, Array.update a 0#usize y = ok b ∧ nats b.val = [y.val, v]) ∧
      ∃ b, Array.update a 1#usize y = ok b ∧ nats b.val = [u, y.val] := by
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 a.property
  obtain ⟨rfl, rfl⟩ : x.val = u ∧ y.val = v := by simpa [nats, e] using h
  refine ⟨⟨_, SeedEngine.Proof.Gr.aget a _ (by simp), by simp [e]⟩, ⟨_, SeedEngine.Proof.Gr.aget a _ (by simp), by simp [e]⟩, fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨b, e1, e2⟩ := spec_imp_exists (Array.update_spec a 0#usize z (by simp)); exact ⟨b, e1, by simp [e2, e, nats]⟩
  · obtain ⟨b, e1, e2⟩ := spec_imp_exists (Array.update_spec a 1#usize z (by simp)); exact ⟨b, e1, by simp [e2, e, nats]⟩
/-- A loop that changes the e cells after a base. -/
theorem bump_loop {T R : Type} [Inhabited T] (φ : T → R) (J : T → Prop) (base : List R) (e : ℕ) (A B : ℕ → R) (a b : Usize) (hb : b.val = a.val + e) (v : alloc.vec.Vec T)
    (hv : v.val.map φ = base ++ (List.range e).map A ∧ ∀ x ∈ v.val, J x) {body}
    (hs : ∀ (i : Usize) it it' (y : alloc.vec.Vec T) c, i.val = a.val + c → c < e → nextOf it = ok (some i, it') → y.val.length = base.length + e →
      φ y.val[base.length + c]! = A c → J y.val[base.length + c]! → body (it, y) ⦃ r => ∃ y' t, r = cont (it', y') ∧ y'.val = y.val.set (base.length + c) t ∧ φ t = B c ∧ J t ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (done y)) :
    loop body (⟨a, b⟩, v) ⦃ r => r.val.map φ = base ++ (List.range e).map B ∧ ∀ x ∈ r.val, J x ⦄ := by
  refine index_loop _ (fun i (y : alloc.vec.Vec T) => a.val ≤ i ∧ y.val.map φ = base ++ (List.range e).map (fun c => if a.val + c < i then B c else A c) ∧ ∀ x ∈ y.val, J x)
    _ _ _ _ (by omega) ⟨le_rfl, by simpa using hv⟩ ?_ ?_
  · rintro i it it' y hi en ⟨h0, h1, h2⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h0
    have ly : y.val.length = base.length + e := by simpa using congrArg List.length h1
    have lt : base.length + c < y.val.length := by omega
    have at' := congrArg (·[base.length + c]?) h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
      List.getElem?_range (show c < e by omega), Option.map_some, Option.some.injEq, ← hc, lt_self_iff_false, if_false] at at'
    refine spec_mono (hs i it it' y c hc (by omega) en ly (by rwa [getElem!_pos y.val _ lt]) (by rw [getElem!_pos y.val _ lt]; exact h2 _ (List.getElem_mem lt))) ?_
    rintro _ ⟨y', t, rfl, e1, e2, e3⟩
    refine ⟨_, rfl, by omega, ?_, fun x m => (List.mem_or_eq_of_mem_set (e1 ▸ m)).elim (h2 x) fun q => q ▸ e3⟩
    rw [e1, List.map_set, h1, List.set_append_right _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, e2]
    refine congrArg _ (List.ext_getElem (by simp) fun j _ _ => ?_)
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    split_ifs <;> first | rfl | omega | (subst j; rfl)
  · rintro it it' y en ⟨-, h1, h2⟩
    rw [hd it it' y en]
    exact (spec_ok _).2 ⟨_, rfl, h1.trans (congrArg _ (List.map_congr_left fun c m => if_pos (by have := List.mem_range.1 m; omega))), h2⟩
theorem got {T R : Type} [Zero R] (φ : T → R) {l : List T} {i : ℕ} (h : i < l.length) : (l.map φ).getD i 0 = φ l[i] := by simp [h]

variable {x : Parts} {S : Summed}
theorem next_k_spec {P0 e} {A R : ℕ → K} (slot first each : Usize) (hx : Kept n x S) (eS : S.prods = P0 ++ (List.range e).map fun c => (slot.val, A c, R c))
    (hs : slot.val < n)
    (h1 : first.val = P0.length) (h2 : each.val = e + 1) (ws k : Slice seed_engine.k.K) (hw : S.w.1 < ws.val.length) (hk : S.pt.1 + (e + 1) ≤ k.val.length) :
    let W := (elsK ws.val).getD S.w.1 0; let y (i : ℕ) := (elsK k.val).getD (S.pt.1 + i) 0
    Parts.next_k x ws k (first, each, slot) ⦃ r => Kept n r { S with
      prods := P0 ++ (List.range e).map fun c => (slot.val, A c + W * y (c + 1), R c), lin := fun L => S.lin L + W * y 0 * L slot.val,
      w := (S.w.1 + 1, S.w.2), pt := (S.pt.1 + (e + 1), S.pt.2) } ⦄ := by
  intro W y
  have := ws.property
  have := k.property
  have := x.left.property
  obtain ⟨⟨i, ei, hi⟩, -, uw⟩ := pair_get hx.w
  obtain ⟨⟨a, ea, ha⟩, -, up⟩ := pair_get hx.pt
  have ls : slot.val < x.linear.val.length := hx.linear.1 ▸ hs
  have ll : x.left.val.length = P0.length + e := by simpa [elsK, eS] using congrArg List.length hx.left
  simp only [Parts.next_k, Parts.term, ei, ea, bind_tc_ok, sat ws i (by omega), vix, vat _ slot ls, vmx, vmut _ slot ls, uncurry_apply_pair, bind_assoc_eq, Parts.term_loop]
  refine spec_bind (from_spec k a (by omega)) fun s es => ?_
  have ey (c) (h : c < e + 1) : elK s.val[c]! = y c := by rw [es, List.getElem!_drop, ha, getElem!_pos k.val _ (by omega)]; exact (got elK _).symm
  have eW : elK ws.val[i.val] = W := by simp only [hi]; exact (got elK _).symm
  rw [SeedEngine.Proof.Roots.sget s _ (by simp [es]; omega), bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.timesK_spec _ _) fun t ht => spec_bind (SeedEngine.Proof.plusK_spec _ _) fun u hu => ?_
  refine spec_bind (bump_loop elK (fun _ => True) (P0.map (·.2.1)) e A (fun c => A c + W * y (c + 1)) _ each (by simp; omega) _ ⟨by simpa [elsK, eS, Function.comp_def] using hx.left, by simp⟩ ?_ ?_)
    fun v ⟨hv, _⟩ => ?_
  · intro j it it' z c hj hc en lz ez _
    simp only [List.length_map, show (1#usize : Usize).val = 1 from rfl] at lz ez hj ⊢
    simp only [Parts.term_loop.body, en, bind_tc_ok, uncurry_apply_pair, vmx]
    step as ⟨j1, e1⟩
    step as ⟨j2, e2⟩
    have e3 : j2.val = P0.length + c := by omega
    rw [SeedEngine.Proof.Roots.vget' z j2 (by omega), SeedEngine.Proof.Roots.sget s j (by simp [es]; omega), bind_tc_ok, bind_tc_ok]
    refine spec_bind (SeedEngine.Proof.timesK_spec _ _) fun t ht => spec_bind (SeedEngine.Proof.plusK_spec _ _) fun u hu => ?_
    step as ⟨j3, e4⟩
    step as ⟨j4, e5⟩
    rw [vmut z j4 (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, u, rfl, by rw [alloc.vec.Vec.set_val_eq, show j4.val = P0.length + c by omega], by rw [hu, ht, e3, ez, eW, ey _ (by omega), hj, add_comm 1]⟩
  · intro it it' z en
    simp [Parts.term_loop.body, en]
  step as ⟨b, hb⟩
  obtain ⟨p', e1, e2⟩ := (up b).1
  simp only [e1, bind_tc_ok]
  step as ⟨c, hc⟩
  obtain ⟨w', e3, e4⟩ := (uw c).1
  simp only [e3, bind_tc_ok, spec_ok]
  refine ⟨by simpa [eS, Function.comp_def] using hx.slots, by simpa [elsK, Function.comp_def] using hv, by simpa [eS, Function.comp_def] using hx.right,
    ⟨by simpa using hx.linear.1, fun L => ?_⟩, hx.blinds, hx.gaps, hx.rest,
    by rw [e4, hc, hi], by rw [e2, hb, ha, h2]⟩
  dsimp only
  rw [← hx.linear.2 L, ← add_sum_erase _ _ (mem_range.2 hs), ← add_sum_erase _ _ (mem_range.2 hs),
    alloc.vec.Vec.set_val_eq, SeedEngine.Proof.Roots.set_same ls, hu, ht, eW, ey _ (by simp), getElem!_pos x.linear.val _ ls,
    sum_congr rfl fun s m => by rw [SeedEngine.Proof.Roots.set_other _ (ne_of_mem_erase m).symm]]
  simp only [show (0#usize : Usize).val = 0 from rfl]
  ring
theorem next_p_spec (W : Words64) {G0} {A R : ℕ → Six} (b : Bunch) (hx : Kept n x S)
    (eS : S.gaps = G0 ++ (List.range (b.end.val - b.position.val)).map fun c => (A c, R c))
    (first : Usize) (h1 : first.val = G0.length) (ws p : Slice seed_engine.large.Six) (numbers : Slice U64) (rw' : RedSix ws.val) (rp : RedSix p.val)
    (hw : S.w.2 < ws.val.length) (hb : b.kind.val = 2 ∧ b.position.val < b.end.val ∧ b.end.val ≤ 16) (lp : p.val.length < 2 ^ 40)
    (hp : S.pt.2 + (b.end.val - b.position.val + 1) ≤ p.val.length) :
    let W := (elsSix ws.val).getD S.w.2 0; let y (i : ℕ) := (elsSix p.val).getD (S.pt.2 + i) 0
    Parts.next_p x b ws (p, numbers) first ⦃ r => Kept n r { S with
      gaps := G0 ++ (List.range (b.end.val - b.position.val)).map fun c => (A c + W * y (c + 1), R c), rest := S.rest + W * y 0,
      w := (S.w.1, S.w.2 + 1), pt := (S.pt.1, S.pt.2 + (b.end.val - b.position.val + 1)) } ⦄ := by
  intro V y
  have := huge W
  have := ws.property
  have := x.blinds.property
  obtain ⟨-, ⟨i, ei, hi⟩, uw⟩ := pair_get hx.w
  obtain ⟨-, ⟨a, ea, ha⟩, up⟩ := pair_get hx.pt
  have ll : x.blinds.val.length = G0.length + (b.end.val - b.position.val) := by simpa [elsSix, eS] using congrArg List.length hx.blinds.1
  simp only [Parts.next_p, Parts.keeper, ei, ea, bind_tc_ok, sat ws i (by omega), uncurry_apply_pair, bind_assoc_eq, Parts.keeper_loop, story.MASK,
    if_neg (show ¬ b.kind = 4#u8 by scalar_tac)]
  refine spec_bind (from_spec p a (by omega)) fun s es => ?_
  have ey (c) (h : c < b.end.val - b.position.val + 1) : IsSix s.val[c]! (y c) := by
    rw [es, List.getElem!_drop, ha, getElem!_pos p.val _ (by omega)]; exact ⟨rp _ (List.getElem_mem _), (got elSix _).symm⟩
  have eW : IsSix ws.val[i.val] V := ⟨rw' _ (List.getElem_mem _), by simp only [hi]; exact (got elSix _).symm⟩
  step as ⟨len, hl⟩
  rw [SeedEngine.Proof.Roots.sget s _ (by simp [es]; omega), bind_tc_ok]
  refine spec_bind (Large.timesSix_spec _ _ eW.1 (ey _ (by simp)).1) fun t ht => spec_bind (Large.plusSix_spec _ _ hx.rest.1 ht.1) fun u hu => ?_
  refine spec_bind (bump_loop elSix (RedP ·.val) (G0.map (·.1)) _ A (fun c => A c + V * y (c + 1)) _ len (by simp; omega) _ 
    ⟨by simpa [elsSix, eS, Function.comp_def] using hx.blinds.1, hx.blinds.2⟩
    ?_ ?_) fun v hv => ?_
  · intro j it it' z c hj hc en lz ez rz
    simp only [List.length_map, show (0#usize : Usize).val = 0 from rfl, zero_add] at lz ez rz hj ⊢
    simp only [Parts.keeper_loop.body, en, bind_tc_ok, uncurry_apply_pair, vmx]
    step as ⟨j1, e1⟩
    have e3 : j1.val = G0.length + c := by omega
    rw [SeedEngine.Proof.Roots.vget' z j1 (by omega), bind_tc_ok, e3]
    step as ⟨j2, e2⟩
    have e4 := ey j2.val (by omega)
    rw [SeedEngine.Proof.Roots.sget s j2 (by simp [es]; omega), bind_tc_ok]
    refine spec_bind (Large.timesSix_spec _ _ eW.1 e4.1) fun t ht => spec_bind (Large.plusSix_spec _ _ rz ht.1) fun u hu => ?_
    step as ⟨j3, e5⟩
    rw [vmut z j3 (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, u, rfl, by rw [alloc.vec.Vec.set_val_eq, show j3.val = G0.length + c by omega], by
      rw [hu.2, ht.2, ez, eW.2, e4.2, e2, hj, add_comm 1], hu.1⟩
  · intro it it' z en
    simp [Parts.keeper_loop.body, en]
  step as ⟨c1, h1⟩
  step as ⟨c2, h2⟩
  step as ⟨c3, h3⟩
  obtain ⟨p', e1, e2⟩ := (up c3).2
  simp only [e1, bind_tc_ok]
  step as ⟨c, hc⟩
  obtain ⟨w', e3, e4⟩ := (uw c).2
  simp only [e3, bind_tc_ok, spec_ok]
  exact ⟨hx.slots, hx.left, hx.right, hx.linear, ⟨by simpa [elsSix, Function.comp_def] using hv.1, hv.2⟩,
    by simpa [eS, Function.comp_def] using hx.gaps, by
    rw [ht.2, hx.rest.2, eW.2, show elSix s.val[(0#usize : Usize).val]! = y 0 from (ey 0 (by simp)).2] at hu; exact hu, by rw [e4, hc, hi], by rw [e2, show c3.val = S.pt.2 + (b.end.val - b.position.val + 1) by omega]⟩
theorem next_mask_spec (hx : Kept n x S) (b : Bunch) (hb : b.kind.val = 4) (first : Usize) (ws p : Slice seed_engine.large.Six) (numbers : Slice U64) (rw' : RedSix ws.val)
    (hw : S.w.2 < ws.val.length) {v} (hv : b.position.val < numbers.val.length ∧ IsP numbers.val[b.position.val]! v) : Parts.next_p x b ws (p, numbers) first ⦃ r =>
      Kept n r { S with rest := S.rest + (elsSix ws.val).getD S.w.2 0 * inSix v, w := (S.w.1, S.w.2 + 1) } ⦄ := by
  have := ws.property
  obtain ⟨-, ⟨i, ei, hi⟩, uw⟩ := pair_get hx.w
  obtain ⟨-, ⟨a, ea, -⟩, -⟩ := pair_get hx.pt
  simp only [Parts.next_p, ei, ea, bind_tc_ok, sat ws i (by omega), story.MASK, if_pos (show b.kind = 4#u8 by scalar_tac), uncurry_apply_pair, SeedEngine.Proof.Roots.sget numbers _ hv.1]
  refine spec_bind (Large.scaleSix_spec _ _ (rw' _ (List.getElem_mem _)) hv.2.1) fun t ht => spec_bind (Large.plusSix_spec _ _ hx.rest.1 ht.1) fun u hu => ?_
  step as ⟨c, hc⟩
  obtain ⟨w', e3, e4⟩ := (uw c).2
  simp only [e3, bind_tc_ok, spec_ok]
  exact ⟨hx.slots, hx.left, hx.right, hx.linear, hx.blinds, hx.gaps, by rw [ht.2, hx.rest.2, hv.2.2] at hu; simpa only [← hi, elsSix, got elSix (hi ▸ hw)] using hu,
    by rw [e4, hc, hi], hx.pt⟩
/-- The loop on the elements of a group. I u holds after u elements. -/
theorem add_loop_spec (b : Bunch) (ws : story.Open) (k p numbers first «from» slot each) (I : ℕ → Summed) (hx : Kept n x (I 0))
    (hs : ∀ u < b.count.val, ∀ y, Kept n y (I u) → (if OverP b.kind.val then Parts.next_p y b ws.p.deref (p, numbers) «from»
      else Parts.next_k y ws.k.deref k (first, each, slot)) ⦃ r => Kept n r (I (u + 1)) ⦄) :
    Parts.add_loop ⟨0#usize, b.count⟩ x ws b.d b.kind b.position b.end b.count k p numbers first «from» slot each ⦃ r => Kept n r (I b.count.val) ⦄ := by
  unfold Parts.add_loop
  refine index_loop _ (fun u y => Kept n y (I u)) _ _ _ _ (by simp) hx (fun u it it' y hu en h => ?_) fun it it' y en h => by simpa [Parts.add_loop.body, en] using h
  have := hs _ hu y h
  simp only [Parts.add_loop.body, en, bind_tc_ok, uncurry_apply_pair, over_eq, decide_eq_true_eq]
  split_ifs at this ⊢ <;> exact spec_bind this fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
theorem guards_spec (W : Words64) (hx : Kept n x S) (b : Bunch) (numbers : Slice U64) (v : ℕ → Fp) (lg : S.gaps.length < 2 ^ 40)
    (hv : b.kind.val = 2 → b.end.val ≤ 16 ∧ ∀ i < b.end.val, i < numbers.val.length ∧ IsP numbers.val[i]! (v i)) :
    Parts.guards x b numbers ⦃ r => Kept n r { S with gaps := S.gaps ++ (Tale.guarded (sheaf b)).map fun i => (0, inSix (v i)) } ⦄ := by
  have := huge W
  unfold Parts.guards Parts.guards_loop
  refine spec_bind (Pₘ := fun (e : Usize) => e.val = if b.kind.val = 2 then b.end.val else 0) (by simp only [story.KEEPERS, UScalar.eq_equiv]; split <;> simp_all) fun e he => ?_
  refine span_loop stepsSize _ (fun i y => Kept n y { S with gaps := S.gaps ++ (List.range' b.position.val (i - b.position.val)).map fun i => (0, inSix (v i)) }) _ _ _ _
    (by simpa using hx) ?_ ?_
  · intro i it it' y h1 h2 en h
    obtain ⟨e16, hv⟩ := hv (by by_contra c; simp [c] at he; omega)
    obtain ⟨l, q⟩ := hv i.val (by split at he <;> omega)
    have l1 := congrArg List.length h.blinds.1
    have l2 := congrArg List.length h.gaps.1
    simp only [elsSix, List.length_map, List.length_append, List.length_range'] at l1 l2
    have : e.val ≤ 16 := by split at he <;> omega
    simp only [Parts.guards_loop.body, en, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Roots.sget numbers i l]
    refine spec_bind Large.defaultSix_spec fun z hz => spec_bind (alloc.vec.Vec.push_spec _ z (by omega)) fun u hu => spec_bind (Large.embedSix_spec _ q.1) fun t ht =>
      spec_bind (alloc.vec.Vec.push_spec _ t (by omega)) fun w hw => (spec_ok _).2 (.inl ⟨_, rfl, h.slots, h.left, h.right, h.linear, ?_, ?_, h.rest, h.w, h.pt⟩) <;>
      rw [show i.val + 1 - b.position.val = i.val - b.position.val + 1 by omega, List.range'_concat, show b.position.val + 1 * (i.val - b.position.val) = i.val by omega]
    · exact ⟨by rw [hu, elsSix, List.map_append, ← elsSix, h.blinds.1]; simp [hz.2], fun a m => (List.mem_append.1 (hu ▸ m)).elim (h.blinds.2 a) fun c => List.mem_singleton.1 c ▸ hz.1⟩
    · exact ⟨by rw [hw, elsSix, List.map_append, ← elsSix, h.gaps.1, List.map_singleton, ht.2, q.2]; simp, fun a m => (List.mem_append.1 (hw ▸ m)).elim (h.gaps.2 a) fun c => List.mem_singleton.1 c ▸ ht.1⟩
  · intro it it' y en h
    simp only [Parts.guards_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    convert h using 4
    by_cases c : b.kind.val = 2 <;> simp only [Tale.guarded, sheaf, he, c, if_true, if_false]
    · congr 1; omega
    · simp

end Refine.FrazilRobust.Proof.Parts
