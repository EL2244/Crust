import MoulinMajority.Counted.Proof.Coordinator.JudgeBase
import MoulinMajority.Counted.Proof.Coordinator.JudgeScan
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Judge
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ f : ℕ} {x : Party G → Vals} {s S : List (Party G)}

theorem hear_made : Made 90000 fun g => ∀ (G : Setup) [Fair G] E ρ (z : Cost.Held (Cost.both (Cost.both (duos 64) (Cost.both (many seat 128) spots)) (maybe column) :
    Cost.Rep ((List (Finset (Party G)) × List (Party G) × List (Party G)) × _))) u, upto 63 (G.f ρ) u → z.a.1.2.2.Nodup → (∀ i ∈ z.a.1.2.2, i ∈ G.members ρ) →
    Ev E (pair u z.w) (hear ρ z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2) (Cost.both (many seat 256) (maybe (maybe column))) g (2 ^ 40 + 2 ^ 36) :=
  ⟨_, fun G _ E ρ z u h hs hon => by
    have : Has (upto 63) (G.f ρ) u := ⟨h⟩
    have g₁ (y : Cost.Held (column (G := G))) (X : Cost.Held (duos (G := G) 64)) (Y : Cost.Held (spots (G := G))) (e : Y.a.Sublist z.a.1.2.2) :=
      have h₁ := ((Ev.want : Ev E (pair (pair (pair (pair u z.w) y.w) X.w) Y.w) (G.f ρ) (upto 63) _ _).two
        (Ev.want : Ev E _ (y.a, Y.a) (Cost.both column spots) _ _)).comp (e' := decode ρ y.a Y.a) (r' := maybe (coefs (G.f ρ)))
        fun _ ⟨s, t, e', p, p'⟩ => e' ▸ decode_made.spec G E ρ ⟨_, t, p'⟩ s p (hs.sublist e) fun i q => hon i (e.subset q)
      ((Ev.want : Ev E (pair (pair (pair (pair u z.w) y.w) X.w) Y.w) (G.f ρ) (upto 63) _ _).two
        (Ev.want : Ev E _ ((z.a.1.2.1, z.a.1.2.2, Y.a), X.a.length, y.a, decode ρ y.a Y.a) _ _ _)).comp
        (e' := weigh ρ z.a.1.2.1 z.a.1.2.2 Y.a X.a.length y.a (decode ρ y.a Y.a)) (r' := Cost.both (many seat 256) (maybe (maybe column)))
        fun _ ⟨s, t, e', p, p'⟩ => e' ▸ weigh_made.spec G E ρ ⟨_, t, p'⟩ s p
    have g₂ (y : Cost.Held (column (G := G))) (X : Cost.Held (duos (G := G) 64)) :=
      (Ev.want : Ev E (pair (pair (pair u z.w) y.w) X.w) (z.a.1.2.2.filter fun i => ∀ e ∈ X.a, i ∉ e) spots _ _).keep
        (y := weigh ρ z.a.1.2.1 z.a.1.2.2 (z.a.1.2.2.filter fun i => ∀ e ∈ X.a, i ∉ e) X.a.length y.a
          (decode ρ y.a (z.a.1.2.2.filter fun i => ∀ e ∈ X.a, i ∉ e))) (r' := Cost.both (many seat 256) (maybe (maybe column)))
        fun t p => g₁ y X ⟨_, t, p⟩ List.filter_sublist
    have g := Ev.caseOption (r' := Cost.both (many seat 256) (maybe (maybe column))) (hear ρ z.a.1.1 z.a.1.2.1 z.a.1.2.2)
      (Ev.want : Ev E (pair u z.w) z.a.2 (maybe column) _ _) (Ev.into' (inferInstance : Ev E (pair u z.w) (z.a.1.2.1, some none) _ _ _)) fun y =>
        (Ev.want : Ev E (pair (pair u z.w) y.w) (z.a.1.1.filter (Disjoint · z.a.1.2.1.toFinset)) (duos 64) _ _).keep fun t p => g₂ y ⟨_, t, p⟩
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem sit_neat {M} {σ : Bench G} (hs : S.Nodup) (hon : ∀ i ∈ S, i ∈ G.members ρ) (h : σ.1.Nodup ∧ ∀ j ∈ σ.1, j ∈ G.members ρ) :
    (sit ρ M S x σ).1.Nodup ∧ ∀ j ∈ (sit ρ M S x σ).1, j ∈ G.members ρ := by
  unfold sit hear weigh
  cases σ.2 <;> dsimp only [Option.elim]; swap; · exact h
  cases misfitValue ρ x _ <;> dsimp only; · exact h
  cases decode ρ _ _ <;> dsimp only; · exact h
  split_ifs; · exact h
  refine ⟨List.nodup_append.2 ⟨h.1, (hs.filter _).filter _, fun a u b t e => ?_⟩, fun j u => (List.mem_append.1 u).elim (h.2 j) fun t => ?_⟩
  · simpa [← e, u] using List.mem_of_mem_filter t
  · exact hon j (List.mem_of_mem_filter (List.mem_of_mem_filter t))
abbrev court : Cost.Rep (List (Finset (Party G)) × List (Party G) × (Party G → Vals)) := Cost.both (duos 64) (Cost.both spots (table vals))
theorem sit_grows {M} {σ : Bench G} : σ.1 ⊆ (sit ρ M S x σ).1 := by
  unfold sit hear weigh
  cases σ.2 <;> dsimp only [Option.elim]; swap; · exact .refl _
  cases misfitValue ρ x _ <;> dsimp only; · exact .refl _
  cases decode ρ _ _ <;> dsimp only; · exact .refl _
  split_ifs; exacts [.refl _, List.subset_append_left ..]
def cursor (ρ : ℕ) (S : List (Party G)) (x : Party G → Vals) (σ : Bench G) (k : ℕ) : ℕ :=
  σ.2.elim (halt (scales (G.f ρ) x (S.filter (· ∉ σ.1)))) fun _ => k
theorem cursor_none {σ : Bench G} (o : σ.2 = none) : cursor ρ S x σ k = halt (scales (G.f ρ) x (S.filter (· ∉ σ.1))) := by
  rw [cursor, o, Option.elim_none]
theorem cursor_some {σ : Bench G} {y} (o : σ.2 = some y) : cursor ρ S x σ k = k := by rw [cursor, o, Option.elim_some]
theorem cursor_fits [Fair G] {M} {σ : Bench G} (hs : S.Nodup) (hon : ∀ i ∈ S, i ∈ G.members ρ) (l : k ≤ long) (h : Fits ρ x (S.filter (· ∉ σ.1)) k) :
    k ≤ cursor ρ S x σ k ∧ cursor ρ S x σ k ≤ long ∧ Fits ρ x (S.filter (· ∉ (sit ρ M S x σ).1)) (cursor ρ S x σ k) := by
  have sub : S.filter (· ∉ (sit ρ M S x σ).1) ⊆ S.filter (· ∉ σ.1) := fun j u => by
    simp only [List.mem_filter, decide_eq_true_eq] at u ⊢; exact ⟨u.1, fun g => u.2 (sit_grows g)⟩
  have e (i) := lies_iff (f := G.f ρ) (x := x) (k := i) (hs.filter (· ∉ σ.1)) (fun j u => hon j (List.mem_of_mem_filter u)) fun _ => rfl
  rcases o : σ.2 with _ | y
  · rw [cursor_none o]; exact ⟨le_halt (fun i u => (e i).2 (h i u)) l, halt_le, Fits.sub (fun i u => (e i).1 (halt_lies u)) sub⟩
  · rw [cursor_some o]; exact ⟨le_rfl, l, h.sub sub⟩
theorem sit_made : Made 100000 fun g => ∀ (G : Setup) [Fair G] E ρ (z : Cost.Held (court (G := G))) (σ : Cost.Held (bench (G := G) ρ))
    (k : Cost.Held (upto long)) u T, upto 63 (G.f ρ) u → z.a.2.1.Nodup → (∀ i ∈ z.a.2.1, i ∈ G.members ρ) → Fits ρ z.a.2.2 (z.a.2.1.filter (· ∉ σ.a.1)) k.a →
    T = place' * (cursor ρ z.a.2.1 z.a.2.2 σ.a k.a + 1 - k.a) → Ev E (pair (pair (pair u z.w) σ.w) k.w) (sit ρ z.a.1 z.a.2.1 z.a.2.2 σ.a, cursor ρ z.a.2.1 z.a.2.2 σ.a k.a) (Cost.both (bench ρ) (upto long)) g
      (11 * 2 ^ 37 + T) :=
  ⟨_, fun G _ E ρ z σ k u T h hs hon fits hT => by
    have : Has (upto 63) (G.f ρ) u := ⟨h⟩
    have : Has (Cost.both (many seat 128) (maybe (maybe column))) σ.a σ.w := ⟨σ.ok.1⟩
    have g₀ (s : Cost.Held (spots (G := G))) (e : s.a.Sublist z.a.2.1) (o : Cost.Held (Cost.both (maybe (column (G := G))) (upto long))) :=
      ev_pair (((Ev.want : Ev E (pair (pair (pair (pair (pair u z.w) σ.w) k.w) s.w) o.w) (G.f ρ) (upto 63) _ _).two
        (Ev.want : Ev E _ ((z.a.1, σ.a.1, s.a), o.a.1) _ _ _)).comp
        (e' := hear ρ z.a.1 σ.a.1 s.a o.a.1) (r' := Cost.both (many seat 256) (maybe (maybe column)))
        fun _ ⟨a, b, e', p, p'⟩ => e' ▸ hear_made.spec G E ρ ⟨_, b, p'⟩ a p (hs.sublist e) fun i q => hon i (e.subset q))
        (Ev.want : Ev E _ o.a.2 (upto long) _ _)
    have g₁ (s : Cost.Held (spots (G := G))) (e : s.a.Sublist z.a.2.1) (l : Fits ρ z.a.2.2 s.a k.a)
        (hT : T = place' * (halt (scales (G.f ρ) z.a.2.2 s.a) + 1 - k.a)) :=
      (((Ev.want : Ev E (pair (pair (pair (pair u z.w) σ.w) k.w) s.w) (G.f ρ, z.a.2.2, s.a) (Cost.both (upto 63) (Cost.both (table vals) spots)) _ _).two
        (Ev.want : Ev E _ k.a (upto long) _ _)).comp
        (e' := (misfitValue ρ z.a.2.2 s.a, halt (scales (G.f ρ) z.a.2.2 s.a))) (r' := Cost.both (maybe column) (upto long)) (c' := seek_made.code)
        (m' := 2 ^ 38 + 2 ^ 34 + T) fun _ ⟨y, t, e', p, p'⟩ => by
          subst e'; exact seek_made.spec G E ρ ⟨(G.f ρ, z.a.2.2, s.a), y, p⟩ ⟨k.a, t, p'⟩ T (hs.sublist e) (fun i q => hon i (e.subset q)) rfl l hT).keep
        (y := (hear ρ z.a.1 σ.a.1 s.a (misfitValue ρ z.a.2.2 s.a), halt (scales (G.f ρ) z.a.2.2 s.a)))
        (r' := Cost.both (Cost.both (many seat 256) (maybe (maybe column))) (upto long)) fun t p => g₀ s e ⟨_, t, p⟩
    have n := sit_neat (M := z.a.1) (x := z.a.2.2) hs hon σ.ok.2
    have g := ev_cases (y := (sit ρ z.a.1 z.a.2.1 z.a.2.2 σ.a, cursor ρ z.a.2.1 z.a.2.2 σ.a k.a)) (r' := Cost.both (bench ρ) (upto long))
      (m' := 2 ^ 40 + 2 ^ 38 + 2 ^ 36 + 2 ^ 35 + T) (Ev.want : Ev E (pair (pair (pair u z.w) σ.w) k.w) σ.a.2 (maybe (maybe column)) _ _)
      (fun o => (((Ev.want : Ev E _ (z.a.2.1.filter (· ∉ σ.a.1)) spots _ _).keep
        (y := (hear ρ z.a.1 σ.a.1 (z.a.2.1.filter (· ∉ σ.a.1)) (misfitValue ρ z.a.2.2 (z.a.2.1.filter (· ∉ σ.a.1))),
          halt (scales (G.f ρ) z.a.2.2 (z.a.2.1.filter (· ∉ σ.a.1))))) (r' := Cost.both (Cost.both (many seat 256) (maybe (maybe column))) (upto long))
        fun y p => g₁ ⟨_, y, p⟩ List.filter_sublist fits (by rw [hT, cursor_none o])).as
        fun _ ⟨p, p'⟩ => by
          rw [cursor_none o]; rw [sit, o, Option.elim_none] at n ⊢
          exact ⟨⟨⟨p.1.le (on_length n.2 n.1), p.2⟩, n⟩, p'⟩).le (by
            simp only [show Nat.size 128 = 8 from rfl]; omega))
      fun y o => (((ev_snd (E := E) (v := pair u z.w) σ.ok).inRound.two (ev_snd k.ok)).inRound.as fun _ ⟨a, b, e, p, p'⟩ => by
        rw [cursor_some o, sit, o, Option.elim_some]; exact e ▸ ⟨p, p'⟩).le (by omega)
    exact g.le (by omega), Sized.out.trans (by decide +kernel)⟩
def ruled (ρ : ℕ) : Cost.Rep (List (Party G) × Option (Party G → Twin)) := fun σ w =>
  Cost.both (many seat 128) (maybe column) σ w ∧ σ.1.Nodup ∧ ∀ j ∈ σ.1, j ∈ G.members ρ
theorem judge_made : Made 101000 fun g => ∀ (G : Setup) [Fair G] E ρ (p : Selector G) (z : Cost.Held (court (G := G))) named u t,
    upto 63 (G.f ρ) u → z.a.1 = p.matched → z.a.2.1.Nodup → (∀ i ∈ z.a.2.1, i ∈ G.members ρ) → ruled ρ (named, none) t →
    Ev E (pair (pair u z.w) t) (blameByDecoding ρ p z.a.2.1 z.a.2.2 (z.a.2.1.length + 1) named) (ruled ρ) g (149000000 * 2 ^ 22) :=
  ⟨_, fun G _ E ρ p z named u t h e hs hon n => by
    obtain ⟨C, hC⟩ : ∃ C, C = place' := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = 11 * 2 ^ 37 := ⟨_, rfl⟩
    have h₀ := ev_credit (e := (sit ρ z.a.1 z.a.2.1 z.a.2.2)^[z.a.2.1.length + 1] (named, none)) (r' := fun σ s => bench ρ σ s.fst)
      (φ := C * long) (t := C * long) (m := B + C + 14) (fun i φ s => let σ := (sit ρ z.a.1 z.a.2.1 z.a.2.2)^[i] (named, none)
        ∃ k, Cost.both (bench ρ) (upto long) (σ, k) s ∧ Fits ρ z.a.2.2 (z.a.2.1.filter (· ∉ σ.1)) k ∧ φ = C * (long - k))
      (Ev.want : Ev E (pair u z.w) (z.a.2.1.length + 1) (upto (128 + 1)) _ _).inRound
      ((ev_snd (w := t) (r := bench ρ) (x := (named, none)) ⟨n.1, n.2⟩).two (ev_num 0 1))
      (fun _ ⟨a, b, e, p, p'⟩ => ⟨0, e ▸ ⟨p, p'.1, Nat.zero_le _⟩, fun _ l => absurd l (Nat.not_lt_zero _), rfl⟩)
      (fun i _ φ s ⟨k, q, l, e⟩ =>
        have F := cursor_fits (M := z.a.1) hs hon q.2.2 l
        ⟨C * (long - cursor ρ z.a.2.1 z.a.2.2 ((sit ρ z.a.1 z.a.2.1 z.a.2.2)^[i] (named, none)) k), _,
          (Ev.comp (e := ()) (r := fun _ y => y = pair (pair (pair u z.w) s.fst) s.snd) (c := .pair (.pair (.comp .fst (.comp .fst .fst))
            (.comp .fst .snd)) (.comp .snd .snd)) ⟨_, 13, rfl, rfl, le_rfl⟩ fun _ y =>
              y ▸ sit_made.spec G E ρ z ⟨_, s.fst, q.1⟩ ⟨k, s.snd, q.2⟩ u (C * (cursor ρ z.a.2.1 z.a.2.2 ((sit ρ z.a.1 z.a.2.1 z.a.2.2)^[i] (named, none)) k + 1 - k))
                h hs hon l (by rw [hC])).as fun _ p => by
                dsimp only; rw [Function.iterate_succ_apply']; exact ⟨_, p, F.2.2, rfl⟩, by
          rw [e, ← hB]
          generalize cursor ρ z.a.2.1 z.a.2.2 _ k = k' at F ⊢
          have : C * (k' + 1 - k) + C * (long - k') = C * (long - k) + C := by
            rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; have := F.1; have := F.2.1; omega
          omega⟩)
      fun φ _ ⟨k, q, _⟩ => ⟨q.1, Nat.le_add_right _ φ⟩
    have h₁ := h₀.comp (r' := bench ρ) (c' := .fst) (m' := 1) fun s q => ⟨_, _, rfl, q, le_rfl⟩
    subst hC hB
    have g := h₁.comp (e' := blameByDecoding ρ p z.a.2.1 z.a.2.2 (z.a.2.1.length + 1) named) (r' := ruled ρ) (c' := .pair .fst (.comp .snd .snd)) (m' := 5) fun s q =>
      ⟨pair s.fst s.snd.snd, 5, rfl, by
        rw [judge_eq, ← e]; refine ⟨⟨q.1.1, ?_⟩, q.2⟩
        have := q.1.2
        cases o : ((sit ρ z.a.1 z.a.2.1 z.a.2.2)^[z.a.2.1.length + 1] (named, none)).2 <;> rw [o] at this
        exacts [show s.snd.snd = num 0 by rw [show s.snd = num 0 from this]; rfl, this.2], le_rfl⟩
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def closing (ρ n : ℕ) (S : List (Party G)) (q : Selector G) (o : Option (Party G → Twin)) : Selector G :=
  o.elim q fun y => if n < q.blamed.length then q else if q.wide then { q with stuck := q.queue = [], queue := q.queue.drop 1 } else
    (decode ρ y S).elim { q with wide := true, suspects := [] } fun c => { q with suspects := q.suspects ++ off ρ y c S }
def morePairs (l l' : List (Finset (Party G))) := l'.foldl (fun l e => if e ∈ l then l else l ++ [e]) l
def moreNamed (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) (P : List (Finset (Party G))) : List (Party G) :=
  p.blamed ++ ((y.blamed ++ S.filter fun i => G.f ρ < P.countP (i ∈ ·)).toFinset \ p.blamed.toFinset).sort (· ≤ ·)
def opened (p : Selector G) (y : Finding G) (P : List (Finset (Party G))) (named : List (Party G)) : Selector G :=
  { p with failed := true, disputes := P, blamed := named, queue := p.queue.filter (· ∉ y.silent) ++ y.silent }
def judged (ρ : ℕ) (p : Selector G) (S named : List (Party G)) (o : Option (Party G → Vals)) :=
  o.elim (named, none) fun x => blameByDecoding ρ p S x (S.length + 1) named
theorem note_eq (p : Selector G) (y : Finding G) : p.note ρ S y = let P := morePairs p.disputes y.disputes
    let r := judged ρ p S (moreNamed ρ p ((G.members ρ).sort (· ≤ ·)) y P) y.misfit
    closing ρ p.blamed.length S (opened p y P r.1) r.2 := by
  unfold Selector.note closing judged moreNamed morePairs opened
  dsimp only
  generalize y.misfit.elim _ _ = r
  obtain ⟨named, _ | u⟩ := r; · rfl
  dsimp only [Option.elim]
  split_ifs; exacts [rfl, by rw [List.drop_one], by cases decode ρ u S <;> rfl]
theorem closing_made : Made 90000 fun g => ∀ (G : Setup) [Fair G] E ρ (z : Cost.Held (Cost.both (Cost.both (upto 128) spots) (Cost.both (planner ρ) (maybe column)) :
    Cost.Rep ((ℕ × List (Party G)) × Selector G × _))) u, upto 63 (G.f ρ) u → z.a.1.2.Nodup → (∀ i ∈ z.a.1.2, i ∈ G.members ρ ∧ i ∉ z.a.2.1.suspects) →
    Ev E (pair u z.w) (closing ρ z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (planner ρ) g (2 ^ 41) :=
  ⟨_, fun G _ E ρ z u h hs hon => by
    have : Has (upto 63) (G.f ρ) u := ⟨h⟩
    have n := planner.neat z.ok.2.1
    have g₁ (y : Cost.Held (column (G := G))) (c : Cost.Held (coefs (G.f ρ))) :=
      have := ev_seats (ev_off (E := E) (v := pair (pair (pair u z.w) y.w) c.w) (ρ := ρ) (y := y.a) (x := c.a) (s := z.a.1.2))
      ev_plan (E := E) (v := pair (pair (pair u z.w) y.w) c.w) (p := { z.a.2.1 with suspects := z.a.2.1.suspects ++ off ρ y.a c.a z.a.1.2 })
        (n₁ := 128) (n₂ := 128) (n₃ := 128 + 128) (n₄ := 2 ^ 13) (n₅ := 64) ⟨n.named, n.queue, ⟨List.nodup_append.2 ⟨n.suspects.1, hs.filter _,
          fun a p b q e => (hon b (List.mem_of_mem_filter q)).2 (e ▸ p)⟩, fun j p => (List.mem_append.1 p).elim (n.suspects.2 j)
          fun q => (hon j (List.mem_of_mem_filter q)).1⟩, n.pairs, n.matched, n.allowed⟩ (by dsimp only; exact Ev.want)
    have g₂ (y : Cost.Held (column (G := G))) := Ev.caseOption (fun o : Option (ℕ → Twin) => o.elim ({ z.a.2.1 with wide := true, suspects := [] } : Selector G)
        fun c => { z.a.2.1 with suspects := z.a.2.1.suspects ++ off ρ y.a c z.a.1.2 })
      (((Ev.want : Ev E (pair (pair u z.w) y.w) (G.f ρ) (upto 63) _ _).two
        (Ev.want : Ev E _ (y.a, z.a.1.2) (Cost.both column spots) _ _)).comp (e' := decode ρ y.a z.a.1.2) (r' := maybe (coefs (G.f ρ)))
        fun _ ⟨s, t, e', p, p'⟩ => e' ▸ decode_made.spec G E ρ ⟨_, t, p'⟩ s p hs fun i q => (hon i q).1)
      (ev_plan (n₁ := 128) (n₂ := 128) (n₃ := 0) (n₄ := 2 ^ 13) (n₅ := 64) ⟨n.named, n.queue, by simp, n.pairs, n.matched, n.allowed⟩
        (by dsimp only [Option.elim]; exact Ev.want)) (g₁ y)
    have g₃ (y : Cost.Held (column (G := G))) := ev_plan (E := E) (v := pair (pair u z.w) y.w)
      (p := { z.a.2.1 with stuck := z.a.2.1.queue = [], queue := z.a.2.1.queue.drop 1 }) (n₁ := 128) (n₂ := 128) (n₃ := 128) (n₄ := 2 ^ 13) (n₅ := 64)
      ⟨n.named, ⟨n.queue.1.sublist (List.drop_sublist ..), fun j p => n.queue.2 j (List.mem_of_mem_drop p)⟩, n.suspects, n.pairs, n.matched, n.allowed⟩
      (by dsimp only; exact Ev.want)
    have g := Ev.caseOption (closing ρ z.a.1.1 z.a.1.2 z.a.2.1) (Ev.want : Ev E (pair u z.w) z.a.2.2 (maybe column) _ _)
      (Ev.want : Ev E (pair u z.w) z.a.2.1 (planner ρ) _ _) fun y =>
        have := g₂ y; have := g₃ y
        (by unfold closing; dsimp only [Option.elim] at *; exact Ev.want :
          Ev E (pair (pair u z.w) y.w) (closing ρ z.a.1.1 z.a.1.2 z.a.2.1 (some y.a)) (planner ρ) _ _)
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Judge
