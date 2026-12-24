import Ml87.Glaze.Centred.Game.Proof.Sessions.RevealLoop
import Ml87.Glaze.Centred.Game.Proof.Sessions.CommitEnd
-- A copy of `Glaze.Centred.Game.Proof.Sessions.RevealEnd` at the constants of ML-DSA-87.
/-! # Sessions: an opening keeps the tie -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

variable {U Z d a K K' N}
theorem tie_opened {L : Real Γ} {w : Watch Γ} {cl T s m m' c t st i id b v cm padded q last T' s' u}
    (ht : Tie U Z d a K K' (((L, w), cl), T) ((s, m), (c, t), st)) (hq : s.pools id = some q)
    (made : s.made (id, b, i) = some (cm, padded)) (view : s.view (id, b, i) = none)
    (seeds : ∀ x ∈ last, ∀ l ∈ q.set.erase i, s.table (.padCommit id l b (x.2 l)) ≠ none)
    (h : Opened N i id b q ((L.vault i).seed (id, b)) last T { s with view := update s.view (id, b, i) (some v) } c
      { t with law := update t.law (.seed (id, b, i)) none } st Set.univ T' s' u)
    (m1 : ¬ m'.clash) (m2 : ¬ m'.late) :
    Tie U Z d a K K' (((L, { w with
        view := update w.view (id, b, i) (some v)
        seen := update w.seen (.padCommit id i b ((L.vault i).seed (id, b))) (w.cm (id, b, i)) }),
        if last.isSome then insert (id, b) cl else cl), T')
      (({ s' with
        table := update s'.table (.padCommit id i b ((L.vault i).seed (id, b))) (some cm)
        closed := if last.isSome then insert (id, b) s'.closed else s'.closed }, m'), u) := by
  obtain ⟨⟨c', t'⟩, st'⟩ := u
  obtain ⟨tb, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, -⟩ := h
  obtain ⟨p1, p2, p3, q₀, hq₀, p4, p5, -⟩ := ht.pending id b i _ made view
  obtain rfl : q = q₀ := Option.some.inj (hq.symm.trans hq₀)
  dsimp only at h4 h6 h7 h8 h10 p1 p2 p3 p4 p5 ⊢
  generalize hsd : (L.vault i).seed (id, b) = sd at *
  have cm0 : w.cm (id, b, i) = some cm := by have := congrFun ht.ghosts.2.2 (id, b, i); dsimp only at this; rw [this, made]; rfl
  have vw : w.view = s.view := ht.ghosts.2.1
  have cls : cl = s.closed := ht.ghosts.1
  have vk {x} (ne : x ≠ (id, b, i)) : update s.view (id, b, i) (some v) x = s.view x := update_of_ne ne ..
  have t1 (y) (h : ∀ id' l b' sd' n, y ≠ .cellPad id' l b' sd' n) : T' y = T y ∧ tb y = s.table y :=
    have : ¬ Read i id b q last y := fun ⟨_, _, _, _, _, e⟩ => h _ _ _ _ _ e
    ⟨h2 y this, h4 y this fun _ _ => h _ _ _ _ _⟩
  have t3 (key ct n) : T' (.mask key ct n) = T (.mask key ct n) := (t1 _ fun _ _ _ _ _ e => by cases e).1
  have l1 (x) (k1 : ∀ n : Fin q.order.K, x ≠ .draw id (q.order.number b n) i) (k2 : x ≠ .seed (id, b, i)) : t'.law x = t.law x :=
    (h7 x fun n _ => k1 n).trans (update_of_ne k2 ..)
  have keep {y x} (e : T y = some x) : T' y = some x := (h3 y (by rw [e]; simp)).trans e
  refine ⟨⟨ht.stop.1, m1, m2⟩, ht.lone, ⟨by dsimp only; rw [cls], by dsimp only; rw [vw], ht.ghosts.2.2⟩, fun y => ?_,
    ⟨fun id' l b' sd' => ?_, fun id' tag b' mu cms sums => ?_, fun id' l b' sd' => ?_⟩, ht.keys, fun id' => ?_, fun id' b' l x hx hv => ?_,
    fun l l' ct n k1 k2 k3 k4 => ht.masks l l' ct n k1 k2 k3 (fun c => k4 ((t3 ..).trans c)), fun ct n l y hy id' ch o q' hq' pr => ?_⟩
  · dsimp only
    by_cases u : Under id i b sd y
    · rw [if_neg (by rcases u with rfl | ⟨n, rfl⟩ <;> exact fun h => by simpa using h.2.2.1)]
      rcases u with rfl | ⟨n, rfl⟩
      · rw [update_self, keep p1]
      rw [update_of_ne fun e => by cases e]
      by_cases hn : n < q.order.K
      · obtain ⟨r, -, e⟩ := p4 n hn
        exact (h5 ⟨n, hn⟩ trivial).trans (e.trans (keep e).symm)
      have own : ¬ Read i id b q last (.cellPad id i b sd n) := by
        rintro ⟨x, -, l, hl, n, e⟩; exact (mem_erase.1 hl).1 (Ora.cellPad.inj e).2.1.symm
      have e := p5 n (not_lt.1 hn)
      rw [h4 _ own fun m _ c => hn ((Ora.cellPad.inj c).2.2.2.2 ▸ m.2), h2 _ own, e]
      exact (ht.table _).trans (by dsimp only; rw [e]; exact ite_self _)
    have same : Secret U L w.cm (update w.view (id, b, i) (some v)) y ↔ Secret U L w.cm w.view y := by
      have pads (id' l b' sd') (ne : (id', b', l) = (id, b, i) → sd' ≠ sd) :
          (l ∉ U.1 ∧ w.cm (id', b', l) ≠ none ∧ update w.view (id, b, i) (some v) (id', b', l) = none ∧ (L.vault l).seed (id', b') = sd') ↔
          (l ∉ U.1 ∧ w.cm (id', b', l) ≠ none ∧ w.view (id', b', l) = none ∧ (L.vault l).seed (id', b') = sd') := by
        by_cases e : (id', b', l) = (id, b, i)
        · have := ne e; cases e; exact iff_of_false (fun h => this (h.2.2.2.symm.trans hsd)) fun h => this (h.2.2.2.symm.trans hsd)
        · rw [update_of_ne e]
      cases y with
      | padCommit id' l b' sd' => exact pads _ _ _ _ fun e e' => u (by cases e; cases e'; exact .inl rfl)
      | cellPad id' l b' sd' n => exact pads _ _ _ _ fun e e' => u (by cases e; cases e'; exact .inr ⟨n, rfl⟩)
      | content | mask => rfl
    rw [update_of_ne fun e => u (.inl e), if_congr same rfl rfl]
    by_cases r : Read i id b q last y
    · rw [h1 y r, if_neg]
      obtain ⟨x, hx, l, hl, n, rfl⟩ := r
      exact fun k => seeds x hx l hl ((ht.table (.padCommit id l b (x.2 l))).trans (if_pos k))
    · rw [h4 y r (fun n _ e => u (.inr ⟨n, e⟩)), h2 y r]; exact ht.table y
  · dsimp only
    by_cases e : Ora.padCommit id' l b' sd' = .padCommit id i b sd
    · cases e; rw [update_self, update_self, cm0]
    · rw [update_of_ne e, update_of_ne e, (t1 _ fun _ _ _ _ _ e => by cases e).2]; exact ht.seen.1 ..
  · dsimp only
    rw [update_of_ne (fun e => by cases e), update_of_ne (fun e => by cases e), (t1 _ fun _ _ _ _ _ e => by cases e).2]
    exact ht.seen.2.1 ..
  · dsimp only
    by_cases e : Ora.padCommit id' l b' sd' = .padCommit id i b sd
    · cases e; exact iff_of_true (.inl (by rw [update_self, cm0]; simp)) (.inl (by rw [update_self]; simp))
    have := ht.seen.2.2 id' l b' sd'
    have ne (n) : Ora.cellPad id' l b' sd' n ≠ .padCommit id i b sd := fun e => by cases e
    simp only [Touched, update_of_ne e, update_of_ne (ne _), (t1 (.padCommit id' l b' sd') fun _ _ _ _ _ e => by cases e).2] at this ⊢
    rw [this]
    by_cases r : s.table (.padCommit id' l b' sd') = none
    · refine or_congr_right (exists_congr fun n => ?_)
      rw [h4 _ ?_ fun n' _ c => e (by cases c; rfl)]
      rintro ⟨x, hx, l', hl, n', c⟩; cases c; exact seeds x hx l hl r
    · exact iff_of_true (.inl r) (.inl r)
  · refine ⟨(ht.pools id').1, fun p' hp' q' hq' => ?_⟩
    have k := (ht.pools id').2 p' hp' q' hq'
    refine ⟨k.same, k.entries, k.proved, fun n => (k.shares n).frame rfl rfl rfl rfl rfl rfl h8 rfl (l1 _ nofun nofun) (congrFun h6 _),
      fun l k1 k2 b' k3 n hn => ?_⟩
    by_cases e : (id', b', l) = (id, b, i)
    · cases e; obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
      obtain ⟨e, he, f1, f2, f3, f4⟩ := k.draws i k1 k2 b k3 n hn
      refine ⟨e, he, f1, f2, fun h => absurd (made.symm.trans h) nofun, fun x hx => ?_⟩
      obtain ⟨ω, hω, r, hr, f5, -⟩ := f4 x hx
      refine ⟨ω, hω, r, hr, fun h => by simp at h, fun _ => ?_⟩
      rw [k.same.2.1] at hω f5 hn ⊢
      exact h10 ⟨n, hn⟩ trivial ω _ hω (f5 view).1
    · refine (k.draws l k1 k2 b' k3 n hn).frame rfl rfl rfl (fun _ h => h) rfl rfl rfl (vk e) rfl h8 rfl (l1 _ (fun n' c => e ?_) nofun)
      obtain ⟨rfl, e2, e3⟩ := Name.draw.inj c
      obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
      rw [k.same.2.1] at e2 hn
      rw [(number_inj hn n'.2 e2).1, e3]
  · dsimp only at hx hv ⊢
    have e : (id', b', l) ≠ (id, b, i) := fun e => by rw [e, update_self] at hv; cases hv
    obtain ⟨k1, k2, k3, q₀, hq₀, k4, k5, k6⟩ := ht.pending id' b' l x hx (vk e ▸ hv)
    refine ⟨keep k1, k2, (l1 _ (fun _ c => by cases c) fun c => e (Name.seed.inj c)).trans k3, q₀, hq₀,
      fun n hn => let ⟨r, hr, f⟩ := k4 n hn; ⟨r, hr, keep f⟩, fun n hn => (h2 _ ?_).trans (k5 n hn), k6⟩
    have cx : w.cm (id', b', l) ≠ none := by
      have := congrFun ht.ghosts.2.2 (id', b', l); dsimp only at this; rw [this, show s.made _ = some x from hx]; nofun
    have vx : w.view (id', b', l) = none := by rw [vw, ← vk e]; exact hv
    rintro ⟨y, hy, l', hl', n', c⟩
    obtain ⟨rfl, rfl, rfl, c, -⟩ := Ora.cellPad.inj c
    exact seeds y hy _ hl' ((ht.table _).trans (if_pos ⟨k6, cx, vx, c⟩))
  · simp only [t3]; exact ht.bare ct n l y hy id' ch o q' hq' pr

end Glaze.Game.Sess
