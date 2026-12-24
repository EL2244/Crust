import Aggregate.Outer.Proof.Opening.Local
import Aggregate.Outer.Proof.Opening.Stream
import Aggregate.Outer.Statement.WordReading

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.StreamProof
open scoped Classical

namespace Aggregate.Iop.WordReading

section Follows
variable {T T' : Type}

theorem follows_send_inv {M : Type} {k : M → Prot T} {ss : List Step} (h : Follows (.send M k) ss) :
    ∃ (d : Decode M) (ss' : List Step), ss = .msg d :: ss' ∧ Function.Surjective d.run ∧
      ∀ m, Follows (k m) ss' := by
  rcases ss with _ | ⟨d | d, ss⟩
  · exact h.elim
  · obtain ⟨rfl, h1, h2⟩ := h
    exact ⟨d, ss, rfl, h1, h2⟩
  · exact h.elim

theorem follows_chal_inv {C : Type} {μ : PMF C} {k : C → Prot T} {ss : List Step}
    (h : Follows (.chal C μ k) ss) : ∃ (d : Decode C) (ss' : List Step), ss = .draw d :: ss' ∧
      (PMF.uniformOfFintype (Fin d.w → Word)).map d.run = μ ∧ ∀ c, Follows (k c) ss' := by
  rcases ss with _ | ⟨d | d, ss⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨d, ss, rfl, h1, h2⟩

theorem follows_send {M : Type} {k : M → Prot T} {ss : List Step} {d : Decode M}
    (hd : Function.Surjective d.run) (h : ∀ m, Follows (k m) ss) :
    Follows (.send M k) (.msg d :: ss) := ⟨rfl, hd, h⟩

theorem follows_draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot T} {ss : List Step}
    {d : Decode C} (hd : d.Uniform) (h : ∀ c, Follows (k c) ss) :
    Follows (draw C k) (.draw d :: ss) := ⟨⟨rfl, hd⟩, h⟩

theorem follows_check {b : Prop} [Decidable b] {k : Prot T} {ss : List Step} (h : Follows k ss) :
    Follows (check b k) ss := by
  unfold check
  split
  · exact h
  · trivial

theorem follows_ground {gv : ℕ} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot T}
    {ss : List Step} {d : Decode (Word × C)} (hd : d.Uniform) (h : ∀ c, Follows (k c) ss) :
    Follows (ground gv C k) (.draw d :: ss) :=
  follows_draw hd fun c => follows_check (h c.2)

theorem follows_ret (s : T) : Follows (ret s) [] := rfl

theorem follows_bind {q : T → Prot T'} {ss' : List Step} (hq : ∀ s, Follows (q s) ss') :
    ∀ {p : Prot T} {ss : List Step}, Follows p ss → Follows (p.bind q) (ss ++ ss')
  | .done none, _, _ => trivial
  | .done (some s), _, h => by
      obtain rfl : _ = [] := h
      exact hq s
  | .send _ k, _, h => by
      obtain ⟨d, ss, rfl, h1, h2⟩ := follows_send_inv h
      exact follows_send h1 fun m => follows_bind hq (h2 m)
  | .chal _ _ k, _, h => by
      obtain ⟨d, ss, rfl, h1, h2⟩ := follows_chal_inv h
      exact ⟨⟨rfl, h1⟩, fun c => follows_bind hq (h2 c)⟩

theorem follows_bind_nil {q : T → Prot T'} {p : Prot T} {ss : List Step} (hp : Follows p ss)
    (hq : ∀ s, Follows (q s) []) : Follows (p.bind q) ss := by
  simpa only [List.append_nil] using follows_bind hq hp

theorem follows_rounds : ∀ {p : Prot T} {ss : List Step}, Follows p ss → Rounds p (rounds ss)
  | .done none, _, _ => trivial
  | .done (some s), _, h => by
      obtain rfl : _ = [] := h
      rfl
  | .send _ k, _, h => by
      obtain ⟨d, ss, rfl, -, h2⟩ := follows_send_inv h
      exact fun m => follows_rounds (ss := ss) (h2 m)
  | .chal _ _ k, _, h => by
      obtain ⟨d, ss, rfl, -, h2⟩ := follows_chal_inv h
      exact ⟨Nat.succ_pos _, fun c => follows_rounds (ss := ss) (h2 c)⟩

end Follows

theorem rounds_append : ∀ a b : List Step, rounds (a ++ b) = rounds a + rounds b
  | [], b => (Nat.zero_add _).symm
  | .msg _ :: a, b => rounds_append a b
  | .draw _ :: a, b => by
      show rounds (a ++ b) + 1 = rounds a + 1 + rounds b
      rw [rounds_append a b]
      omega

theorem rounds_flatMap {st : ℕ → List Step} {c : ℕ} (h : ∀ k, rounds (st k) = c) :
    ∀ n, rounds ((List.range n).flatMap st) = n * c
  | 0 => by simp [rounds]
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, rounds_append, rounds_flatMap h n,
        List.flatMap_singleton, h, Nat.succ_mul]

theorem flatMap_const_succ (a : List Step) (n : ℕ) :
    ((List.range (n + 1)).flatMap fun _ => a) = a ++ (List.range n).flatMap fun _ => a := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

theorem pair_onto {A B : Type} {a : Decode A} {b : Decode B} (ha : Function.Surjective a.run)
    (hb : Function.Surjective b.run) : Function.Surjective (a.pair b).run := by
  rintro ⟨x, y⟩
  obtain ⟨u, rfl⟩ := ha x
  obtain ⟨v, rfl⟩ := hb y
  exact ⟨Fin.append u v, by simp [Decode.pair]⟩

theorem quad_onto : Function.Surjective quad.run :=
  Keeps.surjective (pi_uniform 4 word_uniform)

section Reads
variable {E : Type} [Field E] [Fintype E] (e : Word × Word ≃ E)

theorem reads_uniform (n : ℕ) : (reads e n).Uniform := pi_uniform n (elem_uniform e)

theorem reads_onto (n : ℕ) : Function.Surjective (reads e n).run :=
  Keeps.surjective (reads_uniform e n)

theorem elem_onto : Function.Surjective (Decode.elem e).run := Keeps.surjective (elem_uniform e)

theorem two_onto : Function.Surjective (two e).run := pair_onto (elem_onto e) (elem_onto e)

theorem three_onto : Function.Surjective (three e).run := pair_onto (elem_onto e) (two_onto e)

theorem four_onto : Function.Surjective (four e).run := pair_onto (elem_onto e) (three_onto e)

omit [Field E] [Fintype E] in
theorem list_onto (n : ℕ) : Function.Surjective (list e n).run := fun a =>
  ⟨Fin.append (fun i => (e.symm (a i)).1) fun i => (e.symm (a i)).2, by
    funext i
    simp only [list, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]⟩

theorem points_uniform (nz : ℕ) : (Decode.points e nz).Uniform := (run_law E e nz 0 0 (by omega)).1

theorem points_onto (nz : ℕ) : Function.Surjective (Decode.points e nz).run :=
  Keeps.surjective (points_uniform e nz)

theorem one_uniform : (Decode.finalRound e).Uniform := (run_law E e 0 0 0 (by omega)).2.2.2.2.2.2

variable {nz : ℕ}

theorem follows_folds : ∀ (c : ℕ) (st : St E nz), Follows (folds c st) (foldSteps e nz c)
  | 0, st => follows_send (four_onto e) fun m =>
      follows_ground (run_law E e nz 0 0 (by omega)).2.1 fun d => follows_check (follows_ret _)
  | c + 1, st => follows_send (four_onto e) fun m =>
      follows_ground (run_law E e nz 0 0 (by omega)).2.2.1 fun d => follows_check <|
      follows_send (points_onto e nz) fun hv =>
      follows_ground (run_law E e nz 0 0 (by omega)).2.2.2.1 fun η => follows_folds c _

theorem follows_final (om0 : (ℕ → E) → E) (n : ℕ) (G : ℕ → E) : ∀ (i : ℕ) (st : St E nz),
    Follows (final om0 n G i st) ((List.range i).flatMap fun _ => round e (two e))
  | 0, st => follows_check (follows_ret _)
  | i + 1, st => by
      rw [flatMap_const_succ]
      exact follows_send (two_onto e) fun m => follows_ground (one_uniform e) fun r =>
        follows_final om0 n G i _

theorem follows_points : Follows (draw (Fin nz → E × E) fun pt => check (Distinct pt) (ret pt))
    [.draw (Decode.points e nz)] :=
  follows_draw (points_uniform e nz) fun pt => follows_check (follows_ret pt)

omit [Field E] [Fintype E] in
theorem rounds_folds : ∀ c, rounds (foldSteps e nz c) = 2 * c + 1
  | 0 => rfl
  | c + 1 => by
      show rounds (foldSteps e nz c) + 1 + 1 = _
      rw [rounds_folds c]
      omega

end Reads

section Read
variable {Row S T : Type} {L W : ℕ}

theorem readQ_send {M : Type} (k : M → Iop Row S) (d : Decode M) (ss : List Step) (h : d.w ≤ L) :
    readQ L W (.send M k) (.msg d :: ss) = .send M (d.pad L h) fun m => readQ L W (k m) ss := by
  rw [readQ, dif_pos ⟨rfl, h⟩]
  rfl

theorem readQ_commit (i : ℕ) {M : Type} (k : M → Iop Row S) (d : Decode M) (ss : List Step)
    (h : d.w ≤ L) : readQ L W (.commit i M k) (.msg d :: ss) =
      .commit i M (d.pad L h) fun m => readQ L W (k m) ss := by
  rw [readQ, dif_pos ⟨rfl, h⟩]
  rfl

theorem readQ_chal {C : Type} (μ : PMF C) (k : C → Iop Row S) (d : Decode C) (ss : List Step)
    (h : d.w ≤ W) : readQ L W (.chal C μ k) (.draw d :: ss) =
      .chal C μ (d.pad W h) fun c => readQ L W (k c) ss := by
  rw [readQ, dif_pos ⟨rfl, h⟩]
  rfl

theorem readQ_done (o : Option S) (ss : List Step) :
    readQ L W (.done o : Iop Row S) ss = .done o := by rw [readQ]

theorem readQ_read (i t : ℕ) (xs : Fin t → ℕ) (k : (Fin t → Row) → Iop Row S) (ss : List Step) :
    readQ L W (.read i t xs k) ss = .read i t xs fun rows => readQ L W (k rows) ss := by rw [readQ]

theorem pad_reaches {C : Type} (d : Decode C) (h : d.w ≤ L) (v : Fin d.w → Word) :
    ∃ u, d.pad L h u = d.run v :=
  ⟨fun i => if hi : i.val < d.w then v ⟨i, hi⟩ else 0,
    congrArg d.run (funext fun i => dif_pos i.2)⟩

theorem pad_law {C : Type} (d : Decode C) (h : d.w ≤ W) :
    (PMF.uniformOfFintype (Fin W → Word)).map (d.pad W h) =
      (PMF.uniformOfFintype (Fin d.w → Word)).map d.run := by
  have hk : PMF.map _ _ = _ := keeps_restrict (X := Word) (Fin.castLE_injective h)
  rw [← hk, PMF.map_comp]
  rfl

def Good (L W : ℕ) (p : Iop Row S) (ss : List Step) : Prop :=
  (readQ L W p ss).Fair ∧ (readQ L W p ss).Covers ∧ (readQ L W p ss).iop = p

theorem good_done (o : Option S) (ss : List Step) : Good L W (.done o : Iop Row S) ss := by
  unfold Good
  rw [readQ_done]
  exact ⟨trivial, trivial, rfl⟩

theorem good_send {M : Type} {k : M → Iop Row S} {d : Decode M} {ss : List Step} (h : d.w ≤ L)
    (hc : ∀ m, ∃ v, k (d.run v) = k m) (hk : ∀ m, Good L W (k m) ss) :
    Good L W (.send M k) (.msg d :: ss) := by
  unfold Good
  rw [readQ_send k d ss h]
  refine ⟨fun m => (hk m).1, ⟨fun m => ?_, fun m => (hk m).2.1⟩,
    congrArg (Iop.send M) (funext fun m => (hk m).2.2)⟩
  obtain ⟨v, hv⟩ := hc m
  obtain ⟨u, hu⟩ := pad_reaches d h v
  exact ⟨u, by rw [(hk _).2.2, (hk _).2.2, hu, hv]⟩

theorem good_commit {i : ℕ} {M : Type} {k : M → Iop Row S} {d : Decode M} {ss : List Step}
    (h : d.w ≤ L) (hc : ∀ m, ∃ v, k (d.run v) = k m) (hk : ∀ m, Good L W (k m) ss) :
    Good L W (.commit i M k) (.msg d :: ss) := by
  unfold Good
  rw [readQ_commit i k d ss h]
  refine ⟨fun m => (hk m).1, ⟨fun m => ?_, fun m => (hk m).2.1⟩,
    congrArg (Iop.commit i M) (funext fun m => (hk m).2.2)⟩
  obtain ⟨v, hv⟩ := hc m
  obtain ⟨u, hu⟩ := pad_reaches d h v
  exact ⟨u, by rw [(hk _).2.2, (hk _).2.2, hu, hv]⟩

theorem good_chal {C : Type} {μ : PMF C} {k : C → Iop Row S} {d : Decode C} {ss : List Step}
    (h : d.w ≤ W) (hμ : (PMF.uniformOfFintype (Fin d.w → Word)).map d.run = μ)
    (hk : ∀ c, Good L W (k c) ss) : Good L W (.chal C μ k) (.draw d :: ss) := by
  unfold Good
  rw [readQ_chal μ k d ss h]
  exact ⟨⟨(pad_law d h).trans hμ, fun c => (hk c).1⟩, fun c => (hk c).2.1,
    congrArg (Iop.chal C μ) (funext fun c => (hk c).2.2)⟩

theorem good_read {i t : ℕ} {xs : Fin t → ℕ} {k : (Fin t → Row) → Iop Row S} {ss : List Step}
    (hk : ∀ rows, Good L W (k rows) ss) : Good L W (.read i t xs k) ss := by
  unfold Good
  rw [readQ_read]
  exact ⟨fun r => (hk r).1, fun r => (hk r).2.1,
    congrArg (Iop.read i t xs) (funext fun r => (hk r).2.2)⟩

def AllFit (L W : ℕ) (ss : List Step) : Prop := ∀ s ∈ ss, s.Fits L W

theorem allFit_append {a b : List Step} : AllFit L W (a ++ b) ↔ AllFit L W a ∧ AllFit L W b :=
  List.forall_mem_append

theorem allFit_cons {s : Step} {b : List Step} :
    AllFit L W (s :: b) ↔ s.Fits L W ∧ AllFit L W b := List.forall_mem_cons

theorem allFit_nil : AllFit L W [] := fun _ h => nomatch h

theorem allFit_one {s : Step} (h : s.Fits L W) : AllFit L W [s] := allFit_cons.2 ⟨h, allFit_nil⟩

theorem good_after {g : T → Iop Row S} {rest : List Step} (hg : ∀ t, Good L W (g t) rest) :
    ∀ {p : Prot T} {ss : List Step}, Follows p ss → AllFit L W ss →
      Good L W (Iop.after p g) (ss ++ rest)
  | .done none, _, _, _ => good_done none _
  | .done (some s), _, h, _ => by
      obtain rfl : _ = [] := h
      exact hg s
  | .send _ k, _, h, hf => by
      obtain ⟨d, ss, rfl, h1, h2⟩ := follows_send_inv h
      exact good_send (allFit_cons.1 hf).1 (fun m => (h1 m).imp fun v hv => by rw [hv]) fun m =>
        good_after hg (h2 m) (allFit_cons.1 hf).2
  | .chal _ _ k, _, h, hf => by
      obtain ⟨d, ss, rfl, h1, h2⟩ := follows_chal_inv h
      exact good_chal (allFit_cons.1 hf).1 h1 fun c => good_after hg (h2 c) (allFit_cons.1 hf).2

end Read

section Open
variable {E : Type} [Field E] [Fintype E] (e : Word × Word ≃ E) {nz L W : ℕ}

omit [Fintype E] in
theorem pt0_cut {n j : ℕ} (g : ℕ → E) (h : j < n) : pt0 (fun i : Fin n => g i) j = g j := dif_pos h

theorem good_levels (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ∀ (ls : List Lv) (i before : ℕ) (st : St E nz), Shallow before ls →
      AllFit L W (levelSteps e nz before ls) →
      Good L W (levelsQ cm om0 i before ls st) (levelSteps e nz before ls)
  | [], _, _, _, _, _ => good_done none _
  | [lv], i, before, st, hs, hf => by
      rw [levelsQ]
      rw [levelSteps] at hf ⊢
      simp only [List.append_assoc, allFit_append, allFit_cons] at hf ⊢
      obtain ⟨h1, ⟨h2, h3, -⟩, h4⟩ := hf
      refine good_after (fun st => good_send h2 (fun Go => ?_) fun Go => ?_) (follows_folds e _ _) h1
      · obtain ⟨v, hv⟩ := pair_onto (list_onto e (2 ^ (before - lv.k))) (reads_onto e lv.k)
          (fun j => Go.1 j, fun j => Go.2 j)
        have hg : ∀ j < 2 ^ (before - lv.k),
            pt0 (fun j : Fin (2 ^ (before - lv.k)) => Go.1 j) j = Go.1 j := fun j hj => pt0_cut _ hj
        have ho : ∀ j < lv.k, pt0 (fun j : Fin lv.k => Go.2 j) j = Go.2 j := fun j hj => pt0_cut _ hj
        have hr : ((map (list e (2 ^ (before - lv.k))) pt0).pair (map (reads e lv.k) pt0)).run v =
            (pt0 fun j : Fin (2 ^ (before - lv.k)) => Go.1 j, pt0 fun j : Fin lv.k => Go.2 j) :=
          congrArg (Prod.map pt0 pt0) hv
        exact ⟨v, by simp only [hr, St.close, Local.enc_congr hg, Local.above_congr ho,
          Local.final_congr om0 hg]⟩
      · refine good_after (ss := [_]) (fun d => good_read fun rows => ?_)
          (follows_ground (run_law E e nz lv.t _ hs.1).2.2.2.2.1 fun d => follows_ret d)
          (allFit_one h3)
        simpa only [List.append_nil] using good_after (rest := []) (fun u => good_done (some u) _)
          (follows_check (follows_final e _ _ _ _ _)) h4
  | lv :: lv' :: rest, i, before, st, hs, hf => by
      rw [levelsQ]
      rw [levelSteps] at hf ⊢
      simp only [List.append_assoc, allFit_append, allFit_cons] at hf ⊢
      obtain ⟨h1, ⟨h2, h3, h4, h5, -⟩, h6⟩ := hf
      refine good_after (fun st => good_commit h2 (fun o => ?_) fun o => ?_) (follows_folds e _ _) h1
      · obtain ⟨v, hv⟩ := pair_onto quad_onto (reads_onto e lv.k) (0, fun j => o j)
        have ho : ∀ j < lv.k, pt0 (fun j : Fin lv.k => o j) j = o j := fun j hj => pt0_cut _ hj
        have hr : (map (quad.pair (reads e lv.k)) fun x => pt0 x.2).run v =
            pt0 fun j : Fin lv.k => o j :=
          congrArg (fun x : (Fin 4 → Word) × (Fin lv.k → E) => pt0 x.2) hv
        exact ⟨v, by simp only [hr, St.close, Local.above_congr ho]⟩
      · refine good_after (ss := [_]) (fun pt => good_send h4
          (fun hv => (points_onto e nz hv).imp fun v h => by rw [h]) fun hv => ?_)
          (follows_points e) (allFit_one h3)
        exact good_after (ss := [_])
          (fun d => good_read fun rows => good_levels cm om0 (lv' :: rest) _ _ _ hs.2 h6)
          (follows_ground (run_law E e nz lv.t _ hs.1).2.2.2.2.2.1 fun d => follows_ret d)
          (allFit_one h5)

end Open

theorem open_read : OpenReadStmt := by
  intro E _ _ e nz L W cm kd front fs hfr hs hf
  show Good L W (outerCheckQ nz cm kd front) (checkSteps e nz kd fs)
  replace hf : AllFit L W (checkSteps e nz kd fs) := hf
  rw [outerCheckQ]
  rw [checkSteps] at hf ⊢
  simp only [List.append_assoc, allFit_append, allFit_cons] at hf ⊢
  obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := hf
  exact good_after (ss := [_]) (fun pt => good_send h2
    (fun hv => (points_onto e nz hv).imp fun v h => by rw [h]) fun hv =>
      good_after (fun o => good_levels e _ _ _ _ _ _ hs h4) hfr h3) (follows_points e) (allFit_one h1)

end Aggregate.Iop.WordReading
