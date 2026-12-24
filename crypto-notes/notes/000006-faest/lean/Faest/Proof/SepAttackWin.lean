import Faest.Proof.SepAttackRun
/-! When a weak leaf is hidden and no other weak key opens a commitment, the attack finds the key. -/
namespace Faest.Sep.Att
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {a : Nat} {α β : Type}

theorem evalIn_each {m : Nat} {c : Cache m} {f : α → Prog (RO m) β} {P : α → β → Prop} {l : List α}
    (h : ∀ x ∈ l, ∃ y, evalIn c (f x) = some y ∧ P x y) :
    ∃ ys, evalIn c (mapList f l) = some ys ∧ (∀ y ∈ ys, ∃ x, P x y) ∧ ∀ x ∈ l, ∃ y ∈ ys, P x y := by
  induction l with
  | nil => exact ⟨[], rfl, nofun, nofun⟩
  | cons x l ih =>
    obtain ⟨y, e, p⟩ := h x (.head _)
    obtain ⟨ys, e', h1, h2⟩ := ih fun x hx => h x (.tail _ hx)
    refine ⟨y :: ys, evalIn_bind_eq_some.2 ⟨y, e, evalIn_bind_eq_some.2 ⟨ys, e', rfl⟩⟩,
      List.forall_mem_cons.2 ⟨⟨x, p⟩, h1⟩, List.forall_mem_cons.2 ⟨⟨y, .head _, p⟩, fun x hx => ?_⟩⟩
    obtain ⟨y', m', p'⟩ := h2 x hx
    exact ⟨y', .tail _ m', p'⟩

theorem mem_found {x s} {σ : Signature C.P} {iv uh h} : h ∈ found (a := a) x s σ iv uh ↔
    ∃ i < C.P.tau, ∃ r, x ⟨s, uh, iv, i, σ.coms.getD i 0⟩ = some (some r) ∧ h = (σ, iv, uh, i, r) := by
  simp only [found, List.mem_filterMap, Option.map_eq_some_iff, Option.join_eq_some_iff, Prod.exists,
    List.mk_mem_zipIdx_iff_getElem?, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, i, ⟨j, h1, rfl⟩, r, h2, rfl⟩
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h1
    obtain rfl : i = j := by simpa using e
    exact ⟨i, by simpa using hi, r, h2, rfl⟩
  · rintro ⟨i, hi, r, h1, rfl⟩
    exact ⟨_, i, ⟨i, by simp [hi], rfl⟩, r, h1, rfl⟩

def key (h : Found C) : C.Key := C.keyOfLeaf h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem found_spec (hR : Recovers C) {k pk σ z uh} (hk : C.validKey pk k = true) (hs : Shape C k pk σ z uh)
    (hw : ¬Wrong C a uh z) (s) :
    (∀ h ∈ found (C.brk a s fun _ => true) s σ z.iv uh, key h = k) ∧
      (Hit C a z → found (C.brk a s fun _ => true) s σ z.iv uh ≠ []) := by
  constructor
  · intro h hh
    obtain ⟨i, hi, r, e, rfl⟩ := mem_found.1 hh
    simp only [brk, ite_true, Option.some.injEq] at e
    split at e
    · have p := List.find?_some e
      simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq, hs.coms i hi] at p
      have : r = leafKey C z i := Classical.byContradiction fun ne => hw ⟨i, hi, r, p.1, ne, p.2⟩
      rw [this]; exact hR k pk σ z uh i hk hs hi
    · cases e
  · rintro ⟨h1, i, hi, h2⟩
    have : ((allBits C.P.lam).find? fun r => C.weak a r && true &&
        (C.leafCommit uh z.iv i r).2 == σ.coms.getD i 0).isSome :=
      List.find?_isSome.2 ⟨leafKey C z i, mem_allBits _, by rw [hs.coms i hi]; simp [h2]⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 this
    exact List.ne_nil_of_mem (mem_found.2 ⟨i, hi, r, by simp only [brk, ite_true, h1, hr], rfl⟩)

theorem keyOf_eq {hits : List (List (Found C))} {k} (h1 : ∀ y ∈ hits, ∀ h ∈ y, key h = k) (h2 : ∃ y ∈ hits, y ≠ []) :
    keyOf hits = k := by
  unfold keyOf
  cases e : hits.flatten.head? with
  | none =>
    obtain ⟨y, hy, ne⟩ := h2
    exact absurd (List.flatten_eq_nil_iff.1 (List.head?_eq_none_iff.1 e) y hy) ne
  | some h =>
    obtain ⟨y, hy, m⟩ := List.mem_flatten.1 (List.mem_of_head? e)
    exact h1 y hy h m

abbrev Jam (C : Ctx) := C.Jammed (10 * C.P.lam + 64)

theorem complete_of (h : C.Provable) : C.CSComplete fun pk _ w => C.consAt pk w 1 := by
  have e2 (V w : Vector C.K C.P.ell) : Vector.zipWith ([·, ·]) V w = Vector.ofFn fun i => [V[i], w[i]] := by ext1 i hi; simp
  refine ⟨fun pk V w => ?_, fun pk V w Δ => ?_, fun pk _ k hk => h.2.1 pk k hk⟩
  · have := (h.2.2 pk V w).1
    rw [e2] at this; exact this.symm
  · have := (h.2.2 pk V w).2 Δ
    have e1 : (Vector.zipWith (· + · * Δ) V w).map (·, 1) = Vector.ofFn fun i => (V[i] + w[i] * Δ, 1) := by
      ext1 i hi; simp
    rw [e2, Ctx.consAt, e1] at this
    refine this.trans ?_
    congr 1
    funext p f
    simp only [Ctx.low7, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    grind

theorem forge_wins (hP : ParamsOK C.P) (hT : C.TablesOK) (hC : C.Provable) {k pk} (hk : C.validKey pk k = true) (qs c) :
    All (fun r => r.1 = true ∨ Jam C r.2) (run (forge k pk qs) c) := by
  refine all_run_bind.2 ((((run_evalIn (noCoin_sign k pk _ _) c).mono (Q := fun r => ∀ σ, r.1 = some σ →
    evalIn r.2 (C.verify pk _ σ) = some true) fun _ hr _ e => sign_verify_of hP hT (complete_of hC) hk (e ▸ hr)).and (sign_jams k pk _ _ c)).mono fun r ⟨h1, h2⟩ => ?_)
  cases e : r.1 with
  | none => exact (run_suffix _ _).mono fun _ h => .inr ((h2 e).ext h.2)
  | some σ =>
    simp only [Option.map_some, Option.getD_some, verifyBits, Signature.parse_toBits]
    rw [run_of_evalIn (h1 σ e)]; exact .inl rfl

theorem uh_eq {c : Cache C.P.M} {H iv uh} (hH : Consistent enc0 c H) (h : evalIn c (C.uhash iv) = some uh) :
    uh = uhOf C H iv := by
  unfold uhash at h; unfold uhOf
  split at h
  · rw [ite_eq_left ‹_›]; exact (Option.some.inj h).symm
  · obtain ⟨v, h1, h2⟩ := evalIn_hash.1 h
    rw [ite_eq_right ‹_›, hH iv v h1, h2]

def Miss (C : Ctx) (a : Nat) (zs : List (Seed C.P)) (H : Block → C.Ans) : Prop :=
  (∀ z ∈ zs, ¬Hit C a z) ∨ ∃ z ∈ zs, Wrong C a (uhOf C H z.iv) z

theorem tail_wins (hR : Recovers C) {k pk} (hk : C.validKey pk k = true) {fin : C.Key → Prog C.O Bool}
    (hf : ∀ c, All (fun r => r.1 = true ∨ Jam C r.2) (run (fin k) c)) (s) {qs bs c} {zs : List (Seed C.P)}
    (h1 : bs.length = qs) (h2 : zs.length = qs)
    (hm : ∀ x ∈ (messages qs).zip (bs.zip zs), Made C k pk c x.1 x.2.1 x.2.2) {H} (hH : Consistent enc0 c H)
    (hg : ¬Miss C a zs H) : All (fun r => r.1 = true ∨ Jam C r.2) (run (tail (C.brk a s fun _ => true) s pk fin bs) c) := by
  by_cases hj : Jam C c
  · exact (run_suffix _ _).mono fun _ h => .inr (hj.ext h.2)
  have each : ∀ x ∈ bs.zipIdx, ∃ y, evalIn c (probe (C.brk a s fun _ => true) s pk x) = some y ∧
      (∀ h ∈ y, key h = k) ∧ ∀ z, zs[x.2]? = some z → Hit C a z → y ≠ [] := by
    rintro ⟨b, j⟩ hx
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hx)
    have hz : j < zs.length := by omega
    have := hm (message j, bs[j], zs[j]) (List.mem_iff_getElem.2 ⟨j, by simp [messages]; omega, by simp [messages]⟩)
    obtain ⟨-, h⟩ | ⟨σ, mu, uh, e0, e1, e2, e3, hs⟩ := this
    · exact absurd h hj
    have f := found_spec hR hk hs (fun w => hg (.inr ⟨_, List.getElem_mem hz, uh_eq hH e3 ▸ w⟩)) s
    refine ⟨_, ?_, f.1, fun z e => ?_⟩
    · simp only at e0 e1
      simp only [probe, e0, Option.getD_some, Signature.read_toBits]
      exact evalIn_bind_eq_some.2 ⟨_, e1, evalIn_bind_eq_some.2 ⟨_, e2, evalIn_bind_eq_some.2 ⟨_, e3, rfl⟩⟩⟩
    · rw [List.getElem?_eq_getElem hz] at e
      exact Option.some.inj e ▸ f.2
  obtain ⟨ys, e, p1, p2⟩ := evalIn_each each
  have : keyOf ys = k := keyOf_eq (fun y hy => (p1 y hy).elim fun _ h => h.1) <| Classical.byContradiction fun n =>
    hg (.inl fun z hz hit => by
      obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.1 hz
      obtain ⟨y, m, p⟩ := p2 (bs[j]'(by omega), j) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _))
      exact n ⟨y, m, p.2 _ (List.getElem?_eq_getElem _) hit⟩)
  refine all_run_bind.2 ?_
  rw [run_of_evalIn e]
  exact (this ▸ hf c : All _ (run (fin (keyOf ys)) c))

theorem cover (x y : Prop) : 1 ≤ ind x + ind (¬(x ∨ y)) + ind y := by
  by_cases x <;> by_cases y <;> simp [ind, *] <;> grind

theorem fail_le (hI : Independent C) (hR : Recovers C) (det) {k pk} (hk : C.validKey pk k = true)
    {fin : C.Key → Prog C.O Bool} (hf : ∀ c, All (fun r => r.1 = true ∨ Jam C r.2) (run (fin k) c)) (s) {qs}
    (hq : qs ≤ 2 ^ 64) :
    1 ≤ wp ((mapList (C.signBits det k pk) (messages qs)).bind (tail (C.brk a s fun _ => true) s pk fin)) []
        (fun r => ind (r.1 = true)) +
      ((mapList (fun _ => (pick C (2 ^ 32)).bind (seed C)) (messages qs)).expect (fun zs => avg fun H => ind (Miss C a zs H))
        + 1 / 2 ^ 100 + 2 ^ (10 * C.P.lam + 64) * (1 - C.padm) ^ 2 ^ 32) := by
  have hl : (messages qs).length = qs := by simp [messages]
  have h1 := hI det k pk _ (messages_nodup hq) (hl.symm ▸ hq)
    (fun r => wp (tail (C.brk a s fun _ => true) s pk fin r.1) r.2 fun o => ind (¬(o.1 = true ∨ Jam C o.2)))
    (fun zs H => ind (Miss C a zs H)) (fun _ => wp_le _ _ fun _ => ind_le_one _) (fun _ _ => ind_nonneg _)
    fun bs c zs e1 e2 hm => by
      by_cases h : ∃ H, Consistent enc0 c H ∧ ¬Miss C a zs H
      · obtain ⟨H, hH, hg⟩ := h
        refine Rat.le_trans (expect_le_on (tail_wins hR hk hf s (e1.trans hl) (e2.trans hl) hm hH hg) (c := 0) fun r hr => ?_)
          (le_avgFun fun _ _ => ind_nonneg _)
        rw [ind_false fun n => n hr]; exact Rat.le_refl
      · refine Rat.le_trans (wp_le _ _ fun _ => ind_le_one _) (le_avgFun fun H hH => ?_)
        rw [ind_true (Classical.byContradiction fun n => h ⟨H, hH, n⟩)]; exact Rat.le_refl
  rw [← wp_bind] at h1
  have h2 := wp_jammed ((mapList (C.signBits det k pk) (messages qs)).bind (tail (C.brk a s fun _ => true) s pk fin))
    (10 * C.P.lam + 64)
  generalize (mapList (C.signBits det k pk) (messages qs)).bind (tail (C.brk a s fun _ => true) s pk fin) = p at *
  have h3 : 1 ≤ wp p [] fun r => ind (r.1 = true) + ind (¬(r.1 = true ∨ Jam C r.2)) + ind (Jam C r.2) :=
    le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => cover _ _
  rw [wp_add, wp_add] at h3
  generalize (2 : Rat) ^ (10 * C.P.lam + 64) * (1 - C.padm) ^ 2 ^ 32 = ε at *
  grind

end Faest.Sep.Att
