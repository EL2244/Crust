import Gyre.Engine.Witness.Controls
/-! # Witness: a batch with a corrupt dealer signs -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

theorem next_test' {n x M} (A : Acts s n x M) (h0 : x.halted = false) (D h) (hv : x.view = []) (hj : x.party ∈ D) (hD : p.T ≤ #D)
    (hh : ∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, Fine ω s M h x.party i k else h i = none) :
    Next Γ H E ω s (s.next n x (.dealt D h)) := by
  refine next_of (.test n D h) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, h0, hv, Bool.false_eq_true, ne_eq, not_true, or_self, if_false]
  refine returns_seq (returns_each (v := fun i => ((h i).map (·.gamma)).getD 0) fun i => returns_ask _ (returns_pure.2 rfl))
    (returns_pure.2 ?_)
  rw [if_pos]
  · simp only [State.next, hv, h0]
  refine ⟨hj, hD, fun i => ?_⟩
  have := hh i
  split
  · rename_i hi
    rw [if_pos hi] at this
    obtain ⟨a, k, hk, b, c⟩ := this
    refine ⟨a, k, hk, ?_, c⟩
    split
    · rename_i hC; rw [if_pos hC] at b; exact ⟨b, by simp only [Option.mem_def.1 hk]; rfl⟩
    · rename_i hC; rwa [if_neg hC] at b
  · rename_i hi; rwa [if_neg hi] at this
/-- The header of a corrupt dealer that deals the points `v` with `Σ = 0` and the challenge 0. -/
def crooked (v : Party p → Rows p Fq) : Header p := ⟨some v, 0, 0, 0⟩
/-- The headers of all honest parties and of the corrupt dealer `c`. -/
def headers (ω : Coins p) (task : Task p) (M : Members p) (c : Party p) (v : Party p → Rows p Fq) (i : Party p) : Option (Header p) :=
  if i = c then some (crooked v) else (whole ω task M).h i
theorem total_zero (γ : Ext Fq) : total (p := p) γ 0 = 0 := by
  funext k; simp [total, Ext.read, nth]
/-- All honest parties start and deal, and each takes the dealings if `Nx` lets it take those of `c`. -/
theorem begin_with {Nx : State p → State p → Prop} (hN : ∀ s s', Next Γ H E ω s s' → Nx s s') (task : Task p) {c : Party p} (hc : c ∈ p.C)
    (v : Party p → Rows p Fq) (hT : p.T ≤ #(honest p)) (hl : s.procs.length + #(honest p) ≤ p.procs)
    (hs : ∀ name w B, task = .sign name w B → ∀ i ∈ honest p, (s.stored i name).isSome)
    (hX : #{i | (listing s.procs.length {c} i).isSome} ≤ p.T + p.f)
    (ht : ∀ s' n x, Acts s' n x (listing s.procs.length {c}) → x.halted = false → x.view = [] → x.party ∈ honest p →
      (∀ i ∈ honest p, ∃ k ∈ headers ω task (listing s.procs.length {c}) c v i,
        Fine ω s' (listing s.procs.length {c}) (headers ω task (listing s.procs.length {c}) c v) x.party i k) →
      Nx s' (s'.next n x (.dealt (insert c (honest p)) (headers ω task (listing s.procs.length {c}) c v)))) :
    ∃ s', Relation.ReflTransGen Nx s s' ∧ Mono Γ H E ω s s' ∧ At (listing s.procs.length {c}) s' (honest p) fun j =>
      ⟨j, task, some (listing s.procs.length {c}), [.dealt (insert c (honest p)) (headers ω task (listing s.procs.length {c}) c v)],
        false, (whole ω task (listing s.procs.length {c})).own j⟩ := by
  set M := listing s.procs.length {c}
  have hh {i} (hi : i ∈ honest p) : i ∉ p.C := mem_compl.1 hi
  have l₀ := Relation.ReflTransGen.mono hN _ _ (starts (Γ := Γ) (H := H) (E := E) (ω := ω) task (honest p).toList (fun i hi => hh (mem_toList.1 hi)) s
    (by simpa using hl) fun _ _ _ e i hi => hs _ _ _ e i (mem_toList.1 hi))
  have hM : p.T ≤ #{i | (M i).isSome} := hT.trans (card_le_card fun i hi => by simp [M, listing, hi])
  obtain ⟨s₁, l₁, m₁, f₁, t₁, -⟩ := each_member (M := M) (Nx := Nx) (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun _ _ => True)
    (b := fun j => ⟨j, task, some M, [], false, (whole ω task M).own j⟩) (fun _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun s' j hj n _ mid e hn => by
      have h5 : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s'.procs[m]?, y.party = i ∧ y.task = task := fun i hi m hm => by
        obtain ⟨m', e', y, hy, h⟩ := mid i (mem_compl.2 hi)
        obtain rfl : m' = m := Option.some.inj ((Option.mem_def.1 e').symm.trans hm)
        exact ⟨y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
      refine ⟨_, .single (hN _ _ (next_deal 0 hn rfl e hM hX h5)), mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, ?_⟩
      simp only [whole, e, fresh, Option.getD_some]) (show At M _ _ _ from at_fresh task {c} s)
  obtain ⟨s₂, l₂, m₂, f₂, t₂, -⟩ := each_member (M := M) (Nx := Nx) (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun _ _ => True)
    (b := fun j => ⟨j, task, some M, [.dealt (insert c (honest p)) (headers ω task M c v)], false, (whole ω task M).own j⟩)
    (fun _ => rfl) (fun _ _ _ _ _ => trivial) (fun s' j hj n _ mid e hn => by
      refine ⟨_, .single (ht s' n _ ⟨hn, rfl⟩ rfl rfl hj fun i hi => ?_), mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, rfl⟩
      have hic : i ≠ c := fun x => hh hi (x ▸ hc)
      obtain ⟨m, e', y, hy, h⟩ := mid i hi
      refine ⟨_, (if_neg hic).trans (if_pos hi), ?_, ?_⟩
      · rw [if_neg (hh hi)]
        exact ⟨m, e', y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
      · simp only [pointsOf, headers, if_neg hic, whole, if_pos hi, header, Option.bind_some, Option.elim_some]
        exact total_at ..) t₁
  exact ⟨s₂, l₀.trans (l₁.trans l₂), .trans (b := { s with procs := s.procs ++ (honest p).toList.map (fresh task) })
    (mono_of (fun _ h => h) rfl (fun _ h => h) rfl) (m₁.trans m₂), t₂⟩
/-- The batch in which the corrupt `c` deals zeros beside all honest parties. -/
def mixed (hp : Roomy p) (ω : Coins p) (task : Task p) (base : ℕ) (c : Party p) : Bat p where
  task := task
  M := listing base {c}
  D := insert c (honest p)
  h := headers ω task (listing base {c}) c 0
  own := (whole ω task (listing base {c})).own
  plain i hi := by
    by_cases e : i = c
    · refine ⟨_, if_pos e, .inr ⟨0, rfl, hp.ok.1, ?_, fun t => ⟨0, by simp, fun j => by simp⟩⟩⟩
      refine lt_of_lt_of_le (by have := hp.ok.2.1.trans hp.quorum; omega) (card_le_card (s := honest p) fun j hj => ?_)
      exact mem_filter.2 ⟨mem_univ _, mem_compl.1 hj, by simp [listing, hj], by simp [crooked, total_zero]⟩
    · exact ⟨_, (if_neg e).trans (if_pos ((mem_insert.1 hi).resolve_left e)), .inl rfl⟩
theorem realize_mixed (hp : Roomy p) {c : Party p} (hc : c ∈ p.C) (τ : ℕ → Fq) : ∃ d : Party p → Rows p (Poly p),
    ∀ (ω : Coins p) (task : Task p) (base : ℕ), (∀ i ∈ honest p, ω.of ((listing base {c} i).getD 0) = d i) →
      let b := mixed hp ω task base c; ∀ x < size b.sid b.D, tapeClear ω b.M b.D b.h x = τ x := by
  have hc' : c ∉ honest p := fun h => mem_compl.1 h hc
  have hf : 1 ≤ p.f := (card_pos.2 ⟨c, hc⟩).trans_le hp.ok.2.2.2
  set n := #(insert c (honest p)) - p.f
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := honest p) (n := n) (by simp only [n, card_insert_of_notMem hc']; omega)
  obtain ⟨sol, hs⟩ := exists_solve hp.ok.1 A _ hcard
  refine ⟨fun i t _ => if i ∈ A then sol (fun g => τ (g + n * t)) i else 0, fun ω task base h => ?_⟩
  intro b x hx
  replace hx : x < rowsOf (task, listing base {c}) * n := hx
  have hd : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hx
  have ht : x / n < rowsOf (task, listing base {c}) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : rowsOf (task, listing base {c}) ≤ p.rows := min_le_left _ _
  rw [← Nat.mod_add_div x n, ← hs (fun g => τ (g + _)) _ (Nat.mod_lt _ hd), Nat.mod_add_div]
  show eval 0 (∑ i ∈ insert c (honest p), C (point i ^ (x % n)) * nth (rowPoly ω b.M b.h i) (x / n)) = _
  have ne {i} (hi : i ∈ honest p) : i ≠ c := fun e => hc' (e ▸ hi)
  have zero : (rowPoly ω b.M b.h c ⟨x / n, by omega⟩).eval 0 = 0 := by
    have key := tape_row b c (mem_insert_self _ _) ω ⟨x / n, by omega⟩
    have : rowPoly ω b.M b.h c ⟨x / n, by omega⟩ = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun j : honest p => point j.1)
        ((point_injective hp.ok.1).comp Subtype.val_injective) (fun j => ?_) ?_
      · rw [(key j).2]; simp [pointsOf, b, mixed, headers, crooked]
      · have := (key c).1; have := hp.ok.2.1.trans hp.quorum; rw [Fintype.card_coe]; omega
    rw [this, eval_zero]
  simp only [eval_finsetSum, eval_mul, eval_C]
  rw [sum_insert hc', nth_lt _ (by omega), zero, mul_zero, zero_add, ← sum_subset hA fun i hi hi' => ?_]
  · refine sum_congr rfl fun i hi => ?_
    rw [nth_lt _ (by omega)]
    simp only [b, mixed, rowPoly, headers, if_neg (ne (hA hi)), whole, if_pos (hA hi), header, Poly.eval_zero_poly, h i (hA hi), trim, if_pos hi]
    rw [if_neg (by omega)]
  · rw [nth_lt _ (by omega)]
    simp only [b, mixed, rowPoly, headers, if_neg (ne hi), whole, if_pos hi, header, Poly.eval_zero_poly, h i hi, trim, if_neg hi']
    split <;> simp
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
/-- Witness. Under each key, a batch whose dealers hold the corrupt party `x₀` passes its test and its check, and signs with the
attempt that it holds. The engine's own oracles answer freely at each move. -/
theorem signs_beside (H E) (hp : Roomy p) {x₀ : Party p} (hC : x₀ ∈ p.C) (hcap : #(honest p) + 1 ≤ p.T + p.f) (k : KeyDraw)
    (m : Bytes) :
    ∃ (ω : Coins p) (s : State p) (name : Name p) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (V : View p)
      (r : Ready Fq) (o₁ o₂ : List Fq) (P : List Fq[X]) (σ : Sig), Reached gyre H E ω s ∧ x₀ ∈ D ∧
      name.rho = k.2.2 ∧ name.t = image (E k.2.2) k.key ∧
      (sharing gyre H E ω (.sign name 0 1, M) (.dealt D h :: V)).1.map (eval 0) =
        spend gyre H (.of (name.rho, E name.rho) name.t) name.t (modq k.key.1) 0 2 none [r] ∧
      (finish H (E name.rho) name.t (modq k.key.1) r (muOf H (.of (name.rho, E name.rho) name.t) m)).run =
        ([o₁, o₂, P.map (eval 0)], some σ) ∧
      Valid H (name.rho, E name.rho) name.t m σ ∧ (∀ x ∈ P, x.natDegree ≤ p.f) ∧ ∀ j ∉ p.C, (j, (Task.sign name 0 1, M),
        Statement.shares (.dealt D h :: (V ++ [.message m, .echoed, .shown o₁, .shown o₂])) (P.map (eval (point j)))) ∈ s.said := by
  have hc₀ : x₀ ∉ honest p := fun h => mem_compl.1 h hC
  have cap (n : ℕ) : #{i | (listing (p := p) n {x₀} i).isSome} ≤ p.T + p.f := by
    refine le_trans (card_le_card (t := insert x₀ (honest p)) fun i hi => ?_) (by rwa [card_insert_of_notMem hc₀])
    by_contra h
    rw [mem_insert, not_or] at h
    simp [listing, h.1, h.2] at hi
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := key_fits
  have hκ := hΨ (fun _ => low) k
  rw [hk₀] at hκ
  obtain ⟨Φ, hΦ⟩ := Main.prepares (E k.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := tape_fits (E k.2.2)
  let mu := muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m
  obtain ⟨x, σ, hx⟩ := Online.accepted H (E k.2.2) k.key r₀.d mu (size_key k).1 (size_key k).2
  rw [attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => low) δ
  rw [hr₀] at hτ
  obtain ⟨c, hc⟩ := realize hp.ok.1 fun y => nth (Ψ (fun _ => low, k)).1 (y - 2944)
  obtain ⟨c', hc'⟩ := realize_mixed hp hC fun y => nth (Φ (fun _ => low, δ)).1 (y - 2944)
  obtain ⟨ω, hω⟩ := two_batches hp c c' {x₀}
  obtain ⟨s₀, name, l₀, n₀, d₀, e₀, e₁, kd⟩ := makes_key (H := H) (E := E) (ω := ω) hp ho (k := k.material) (by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hκ
    rw [hc ω _ _ (fun i hi => (hω i hi).1) _ (lt_of_lt_of_le (by have := i.2; omega) (hp.key _)), Nat.add_sub_cancel_left, nth_val])
  rw [hF] at e₀
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₀
  obtain ⟨s₁, l₁, m₁, a₁⟩ := begin_with (Γ := gyre) (H := H) (E := E) (ω := ω) (s := s₀) (fun _ _ h => h) (.sign name 0 1) hC 0 hp.quorum
    (by have := hp.procs; omega) (fun _ _ _ e i hi => by rw [((kd 0 1) _ _ _ e).2 i hi]; rfl) (cap _)
    fun s' n y A h0 hv hj hf => next_test' A h0 _ _ hv (mem_insert_of_mem hj) (hp.quorum.trans (card_le_card (subset_insert _ _))) fun i => by
      split
      · rename_i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact ⟨by simp [listing, hc₀], _, if_pos rfl, by rw [if_pos hC]; rfl, by simp [pointsOf, headers, crooked, total_zero]⟩
        · exact ⟨by simp [listing, hi], hf i hi⟩
      · rename_i hi
        rw [mem_insert, not_or] at hi
        exact (if_neg hi.1).trans (if_neg hi.2)
  rw [n₀] at a₁
  set b := mixed hp ω (.sign name 0 1) #(honest p) x₀
  have hs : 140021 ≤ size b.sid b.D := (hp.attempt _).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_le_card (subset_insert _ _)) _))
  have hB : min 1 ((size b.sid b.D - 2944) / gyre.len) = 1 :=
    min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show 1 * 137077 ≤ _ by omega))
  have hall : (prepareAll gyre (E name.rho) 1 (tapeClear ω b.M b.D b.h)).run = (o', [.ret (some (δ.ready (E k.2.2) r₀.d))]) := by
    have : (fun i : Fin 137077 => tapeClear ω b.M b.D b.h (2944 + 137077 * 0 + i)) = (Φ (fun _ => low, δ)).1 := funext fun i => by
      rw [show tapeClear ω b.M b.D b.h _ = _ from hc' ω _ _ (fun i hi => (hω i hi).2) _ (lt_of_lt_of_le (by have := i.2; omega) hs),
        show 2944 + 137077 * 0 + i.val - 2944 = i.val by omega, nth_val]
    show (together true 10 [prepare (E name.rho) fun i : Fin 137077 => tapeClear ω b.M b.D b.h (2944 + 137077 * 0 + i)]).run = _
    rw [this, e₂, together_one _ (by rw [hτ]; exact h10.le), hτ]; rfl
  obtain ⟨U, ⟨s, l, m₂, -, a, -⟩, h1, h2⟩ := to_lock (H := H) (E := E) hp b ((kd 0 1).mono m₁) a₁
    (c := prepareAll gyre (E name.rho) 1 (tapeClear ω b.M b.D b.h)) (rest := fun left => spend gyre H
      (.of (name.rho, E name.rho) name.t) name.t k.material.s1 0 2 none (readyIn left)) (by
      refine (if_pos (show 2944 ≤ size b.sid b.D by omega)).trans ?_
      rw [hB, sign_eq, ← e₁]; rfl) (by rw [hall]; exact ho')
  rw [hall] at h1
  have hf := finish_run H (E k.2.2) k.key r₀.d mu δ
  rw [hδ] at hf
  have h3 : (openings r₀.d x).length = 3 := by
    unfold outcome at hδ
    dsimp only at hδ
    split at hδ
    · rw [← (Prod.mk.inj hδ).1]; rfl
    · cases (Prod.mk.inj hδ).2
  have valid : Valid H (name.rho, E name.rho) name.t m σ := by
    have := Main.signs H E _ (Φ (fun _ => low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
    rw [hF] at this
    rw [e₂, e₃]
    exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
  obtain ⟨o₁, o₂, o₃, e3⟩ := List.length_eq_three.1 h3
  have opens : (finish H (E name.rho) name.t k.material.s1 (δ.ready (E k.2.2) r₀.d)
      (muOf H (.of (name.rho, E name.rho) name.t) m)).run = ([o₁, o₂, o₃], some σ) := by rw [e₂, e₃, ← e3]; exact hf
  have kk := (kd 0 1).mono (m₁.trans m₂)
  have hq := hp.ok.2.1.trans hp.quorum
  obtain ⟨pth, y', f⟩ := set_path (p := p) H gyreGood rfl (.of (name.rho, E name.rho) name.t) name.t k.material.s1 m (δ.ready (E k.2.2) r₀.d) (b.task = .keygen)
    (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2 (congrArg Prod.fst opens)
  have h0 : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) =
      spend gyre H (.of (name.rho, E name.rho) name.t) name.t k.material.s1 0 2 none [δ.ready (E k.2.2) r₀.d] := h1
  have l0 : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2 = true := h2
  rw [← h0] at pth f
  obtain ⟨g1, g2⟩ := clear_append (H := H) (E := E) (ω := ω) b U [.message m, .echoed, .shown o₁, .shown o₂]
  rw [l0, Bool.true_or] at g2
  replace g1 := g1.trans f
  obtain ⟨j₀, hj₀⟩ : (honest p).Nonempty := card_pos.1 (by omega)
  have low := (node_at b gyreGood kk hj₀ (U ++ [.message m, .echoed, .shown o₁, .shown o₂])).2
  generalize hd : (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂]))).1 = d at g1 low
  obtain ⟨P, d, rfl⟩ : ∃ v d', d = .tell v d' := by cases d <;> first | exact ⟨_, _, rfl⟩ | cases g1
  obtain ⟨s', l', -, -, -, q'⟩ := (drive b gyreGood (hp.quorum.trans (side_le a)) hq _ kk a pth).then
    fun s' m' a' => all_tell b gyreGood (kk.mono m') a' (Prod.ext hd g2)
  obtain rfl := (Plan.tell.inj g1).1
  exact ⟨ω, s', name, b.M, b.D, b.h, U, _, o₁, o₂, P, σ, l₀.trans (l₁.trans (l.trans l')), mem_insert_self _ _, e₂, e₃, h0, opens, valid, low.1,
    fun j hj => (q' j (mem_compl.2 hj)).1⟩
/-- The witness applies at 3 of 4 with party 3 corrupt. -/
theorem beside_four : Roomy four ∧ (3 : Party four) ∈ four.C ∧ #(honest four) + 1 ≤ four.T + four.f := ⟨roomy_four, by decide, by decide⟩
end Gyre.Engine.Witness
