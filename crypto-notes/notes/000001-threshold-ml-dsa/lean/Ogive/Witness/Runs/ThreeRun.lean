import Ogive.Witness.Runs.ThreeSteps
import Ogive.Witness.Helped.Statement
/-! # Two pools, one list and two stages -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function Three
open Rime.Live.Sign (ev ev_bind ev_map ev_pure)
open Finset hiding image
open Three.Adaptive (party)
attribute [local irreducible] picks pick₀ mu₀ digest commit «open» takeBlock Three.list score release reclaim signature listed tables total sent
set_option maxRecDepth 100000
variable {π : Plan} {S : Three.Seats π.Γ} {α : Type} {mk : Hash → Option (Making π.Γ)} {n : ℕ} {log : List (Entry .three π.Γ)}

theorem vector_zero : vector (Γ := π.Γ) 0 0 = 0 := by simp [vector, image_zero']
theorem round {P : Fin 3 → Lead₃ π.Γ α} {a : Fin 3 → α} (A B : Fin 3 → Three.Keeper π.Γ) (L : ℕ → List (Entry .three π.Γ))
    (h : ∀ p ks, ks p = A p → Gets (Does S) (P p) ⟨true, mk, n, ks, L p⟩ (a p) ⟨true, mk, n, update ks p (B p), L (p + 1)⟩) :
    Gets (Does S) (each 3 P) ⟨true, mk, n, A, L 0⟩ a ⟨true, mk, n, B, L 3⟩ := by
  let mix (k : ℕ) (p : Fin 3) := if p.val < k then B p else A p
  rw [show B = mix 3 from funext fun p => (if_pos p.2).symm]
  refine .each (fun k => (⟨true, mk, n, mix k, L k⟩ : View π)) fun p => ?_
  have := h p (mix p) (if_neg (lt_irrefl _))
  rwa [show update (mix p) p (B p) = mix (p + 1) from funext fun i => by fin_cases p <;> fin_cases i <;> rfl] at this
theorem at_step (m : Move π.Γ) {p ks A y k} (step : Three.Keeper π.Γ → Three.Code π.Γ (m.Reply × Three.Keeper π.Γ)) (hm : Asks m) (i : party m = S p)
    (e : ∀ x, answer 0 none m ⟨true, some 0, fun _ => none, 0, x, []⟩ = State.at ⟨true, some 0, fun _ => none, 0, x, []⟩ (party m) step) (e' : ks p = A)
    (sits : Sits S p A) (h : ev zeros (step A) = (y, k)) : Walk (Does S) (send m) ⟨true, mk, n, ks, log⟩ (y, ⟨true, mk, n, update ks p k, log⟩) :=
  .call (.ask (l := []) m p hm i (e' ▸ sits) (by rw [solo, e, State.at, ev_map, ev_map, e', h]; simp only [update_self]) nofun)
def logOf (r : Ask .three π.Γ) (old : List (Entry .three π.Γ)) (k : ℕ) : List (Entry .three π.Γ) :=
  (((List.finRange 3).take k).map fun p => ⟨r.S p, 0, r⟩).reverse ++ old
theorem list_step (r : Ask .three π.Γ) {p : Fin 3} {ks A k} (e : r.S = S) (e' : ks p = A) (sits : Sits S p A)
    (h : ev zeros (Three.list A (.of 0 0) r).run = some (0, 0, k)) :
    Walk (Does S) (send (.list (S p) r)) ⟨true, mk, n, ks, logOf r log p⟩ (some 0, ⟨true, mk, n, update ks p k, logOf r log (p + 1)⟩) := by
  rw [show logOf r log (p + 1) = [⟨S p, 0, r⟩] ++ logOf r log p from by subst e; fin_cases p <;> rfl]
  refine .call (.ask _ p trivial rfl (e' ▸ sits) ?_ (by simp))
  simp only [solo, answer, ev_map, ev_orElse, ev_oBind, ev_need, Option.bind_some, Prod.snd_zero, vector_zero, e', h, ev_oPure, Option.elim_some, party, update_self]
theorem Sits.setPool {p : Fin 3} {k : Three.Keeper π.Γ} (h : Sits S p k) (pid a c) : Sits S p (k.setPool pid (pool S p a c)) := fun x P e => by
  by_cases c : x = pid
  · subst c; simp only [Keeper.setPool, update_self, Option.some.injEq] at e; exact e ▸ ⟨rfl, rfl⟩
  · exact h x P (by simpa only [Keeper.setPool, update_of_ne c] using e)

/-! ## A pool and its block -/
section
variable (S) (pid : Hash) (p : Fin 3) (k : Three.Keeper π.Γ)
def s₀ : Three.Keeper π.Γ := { k.setPool pid (pool S p 0 0) with seen := pid :: k.seen }
def s₁ : Three.Keeper π.Γ := ((s₀ S pid p k).setPool pid (pool S p 3 0)).setBlock (pid, 0) (some (.committed 3))
def s₂ : Three.Keeper π.Γ := (s₁ S pid p k).setBlock (pid, 0) (some (.opened 3 0 (total (f := .three)) 0))
def s₃ : Three.Keeper π.Γ := ((s₂ S pid p k).setBlock (pid, 0) none).release (atts .three π pid)
end
theorem gets_stock (pid pk) (A : Fin 3 → Three.Keeper π.Γ) (h : mk pid = none) (c : n + 16 ≤ π.cap) (new : ∀ p, pid ∉ (A p).seen) (sits : ∀ p, Sits S p (A p)) :
    Gets (Does S) (stock S pk 3) ⟨true, mk, n, A, log⟩ (pid, atts .three π pid)
      ⟨true, update mk pid (some ⟨S, 16, 16, some (0, ⟨0, 0⟩)⟩), n + 16, fun p => s₃ S pid p (A p), log⟩ := by
  have t₀ (p) : Sits S p (s₀ S pid p (A p)) := (sits p).setPool _ _ _
  have t₁ (p) : Sits S p (s₁ S pid p (A p)) := (t₀ p).setPool _ _ _
  have p₁ (p) : (s₁ S pid p (A p)).pools pid = some (pool S p 3 0) := by simp [s₁, Keeper.setBlock, Keeper.setPool]
  refine .bind (.mk (.call (.pool pid h))) (.bind (.mk (.call (.toss (update_self ..) c))) ?_)
  rw [update_idem]
  refine .bind (round (a := fun _ => ()) A (fun p => s₀ S pid p (A p)) (fun _ => log) fun p ks e => .lift (.call ?_)) ?_
  · have := Does.keep (S := S) p (pid := pid) (mk := update mk pid _) (n := n + 16) (ks := ks) (log := log) (update_self ..)
    rwa [e, Keeper.keep, if_neg (new p)] at this
  refine .bind (round (a := fun p => (0, sent (f := .three) p)) _ (fun p => s₁ S pid p (A p)) (fun _ => log) fun p ks e => .mk (at_step (.commit (S p) pid 0 3)
    (fun k => commit 0 (S p) k pid 0 3) trivial rfl (fun _ => rfl) e (t₀ p) (ev_commit _ _ _ (P := pool S p 0 0) (update_self ..) ⟨rfl, by simp [pool]⟩) :)) ?_
  erw [total_eq (f := .three)]
  refine .bind (round (a := fun _ => 0) _ (fun p => s₂ S pid p (A p)) (fun _ => log) fun p ks e => .mk (at_step (.open (S p) pid 0 3 0 (total (f := .three)))
    (fun k => «open» (S p) k pid 0 3 0 (total (f := .three))) trivial rfl (fun _ => rfl) e (t₁ p) (ev_open _ _ _ (p₁ p) (update_self ..)) :)) ?_
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sum_const_zero, add_zero]
  refine .bind (round (a := fun _ => ()) _ _ (fun _ => log) fun p ks e => .mk (at_step (.take (S p) pid 0 3 0)
    (fun k => takeBlock k pid 0 3 0) trivial rfl (fun _ => rfl) e (t₁ p) (ev_take _ _ (p₁ p) rfl (update_self ..)) :)) ?_
  refine .bind (gets_hashes (fun z => .ora z _) _) (.pure' ?_)
  erw [ev_listed]
theorem gets_stage (r : Fin 3 → Request π.Γ) (A B : Fin 3 → Three.Keeper π.Γ) (kit s) (sits : ∀ p, Sits S p (A p))
    (h : ∀ p, ev zeros (score 0 0 0 (A p) 0 (r p)) = (some (o s p, 0, tab S p kit s), B p)) :
    Gets (Does S) (stage S 0 r) ⟨true, mk, n, A, log⟩ (o s, ∑ p, Front.share p (o s) (tab S p kit s)) ⟨true, mk, n, B, log⟩ := by
  refine .bind (round (a := fun p => (o s p, 0, tab S p kit s)) A B (fun _ => log) fun p ks e => .mk (at_step (.score (S p) 0 (r p))
    (fun k => score 0 (vector (Γ := π.Γ) 0 0) 0 k 0 (r p)) trivial rfl (fun _ => rfl) e (sits p) (vector_zero (π := π) ▸ h p) :)) (.pure' ?_)
  simp only [sub_zero]

/-! ## The run -/
variable (π) in
def x (m : ℕ) : Attempt := att .three π (if m % 2 = 0 then 0 else 1) (m / 2)
variable (π) in
def xs : List Attempt := (List.range 6).map (x π)
variable (π) in
def places (a k : ℕ) : Places := (List.range' a k).map fun m => (m, x π m, pick₀)
section
variable (S) (ap : Finset π.Γ.Party)
def r : Ask .three π.Γ := { request 0 S 0 0 with approvers := ap, places := (xs π).map fun y => (y.pid, y.j) }
def r' : Ask .three π.Γ := { r S ap with pid := 1, places := (r S ap).places.drop (3 + 1), msg := [0] }
def l (y : Phase π.Γ) : Listed (After π.Γ) := ⟨0, mu₀, xs π, 0, y⟩
variable (p : Fin 3)
def K₃ : Three.Keeper π.Γ := s₃ S 1 p (s₃ S 0 p .empty)
def K₄ : Three.Keeper π.Γ := { (K₃ S p).setList 0 (some (l .listed)) with free := fun y => if y ∈ (r S ap).places then none else (K₃ S p).free y }
def K₅ : Three.Keeper π.Γ := ((K₄ S ap p).setPool 0 (pool S p 3 2)).setList 0 (some (l (.scored 0 0 0 2 (st p (places π 0 2) 0))))
def K₆ : Three.Keeper π.Γ := ((K₅ S ap p).setPool 0 (pool S p 3 6)).setList 0 (some (l (.scored 0 0 0 6 (st p (places π 2 4) 2))))
def K₇ : Three.Keeper π.Γ := (K₆ S ap p).setList 0 (some (l (.released 0 3)))
def K₈ : Three.Keeper π.Γ := ((K₇ S ap p).setList 0 none).release ((xs π).drop 4)
def K₉ : Three.Keeper π.Γ := { (K₈ S ap p).setList 0 (some ⟨1, mu₀, (xs π).drop 4, 0, .listed⟩) with
  free := fun y => if y ∈ (r' S ap).places then none else (K₈ S ap p).free y }
end
/-- What the run needs of the row and of the set. -/
structure Ready (π : Plan) (S : Three.Seats π.Γ) (ap : Finset π.Γ.Party) : Prop where
  (seated : Seated .three S) (T : ap ⊆ univ.image S ∧ #ap = π.T) (cap : 32 ≤ π.cap) (key : π.ρ.Passes 0) (fine : π.Fine .three)
  (miss : π.ρ.verdict π.δ.low 0 (π.δ.cnt + π.δ.cnt + π.δ.cnt + π.ρ.lo) = 0) (pass : π.ρ.verdict π.δ.high 0 (π.δ.cnt + π.δ.cnt + π.δ.cnt + π.ρ.lo) = 1)
theorem first_one {w : Word} (h₀ : w 0 = 0) (h₁ : w 1 = 1) : ((List.finRange 64).find? (w · = 1)).map (·.val) = some 1 := by
  rw [List.finRange_succ, List.find?_cons_of_neg (by rw [h₀]; decide), List.finRange_succ, List.map_cons, List.find?_cons_of_pos (by exact decide_eq_true h₁)]; rfl
def start : View π := ⟨false, fun _ => none, 0, fun _ => .empty, []⟩
theorem run_all {ap} (ok : Ready π S ap) : ∃ mk n, Walk (Does S) (helped ap S 3 2 1 0) start (([], π.sig .three), ⟨true, mk, n, K₉ S ap, logOf (r' S ap) (logOf (r S ap) [] 3) 3⟩) := by
  have ne : (1 : Hash) ≠ 0 := one_ne_zero
  have ora (v : View π) (z) : Does S (.inl z) v (ev zeros z.answer, v) := .ora z v
  have t₀ (p) : Sits S p (s₃ S 0 p .empty) := (Sits.setPool (k := .empty) nofun _ _ _).setPool _ _ _
  have t₃ (p) : Sits S p (K₃ S p) := ((t₀ p).setPool _ _ _).setPool _ _ _
  have t₅ (p) : Sits S p (K₅ S ap p) := (t₃ p).setPool _ _ _
  have t₆ (p) : Sits S p (K₆ S ap p) := (t₅ p).setPool _ _ _
  have p₃ (p) (y : Hash) (h : y = 0 ∨ y = 1) : (K₃ S p).pools y = some (pool S p 3 0) := by
    rcases h with rfl | rfl <;> simp [K₃, s₃, s₂, s₁, s₀, Keeper.release, Keeper.setBlock, Keeper.setPool]
  have p₈ (p) : (K₈ S ap p).pools 0 = some (pool S p 3 6) ∧ (K₈ S ap p).pools 1 = some (pool S p 3 0) := by
    simp [K₈, K₇, K₆, K₅, K₄, Keeper.release, Keeper.setList, Keeper.setPool, p₃]
  have pk (κ) {Y : Type} (y : Y) (a k) (h : a + k ≤ 6) : ev (low κ) (picks (f := .three) (Γ := π.Γ) 0 0 0 ⟨0, mu₀, xs π, y⟩ 0 a k) = places π a k :=
    ev_picks ok.fine _ _ _ _ a k (x π) (fun m hm => by have := List.mem_range'_1.1 hm; simp [xs, show m < 6 by omega]) fun _ => rfl
  refine ⟨?_, ?_, ?_⟩; rotate_right
  refine Gets.done (.bind (.mk (.call .deal)) (.bind (gets_stock 0 _ _ rfl (by have := ok.cap; omega) (fun _ => nofun) fun _ => nofun)
    (.bind (gets_stock 1 _ _ (update_of_ne ne ..) ok.cap (fun _ => by simp [s₃, s₂, s₁, s₀, Keeper.release, Keeper.setBlock, Keeper.setPool, Keeper.empty]) t₀) ?_)))
  dsimp only
  rw [show ((atts .three π 0).zip (atts .three π 1)).flatMap (fun y => [y.1, y.2]) = xs π from rfl]
  refine .bind (gets_hashes (ora _) _) ?_
  erw [show ev seen (Front.naming (.of 0 0) (r S ap) (xs π)) = (mu₀, 0) from by simp only [Front.naming, ev_bind, ev_digest, ev_H, low, ev_pure]]
  dsimp only
  refine .bind (round (a := fun _ => 0) (K₃ S) (K₄ S ap) (logOf (r S ap) []) fun p ks e => .mk (list_step (r S ap) rfl e (t₃ p) (ev_list _ p ok.T 0 _ _ _
    (p₃ p 0 (.inl rfl)) ⟨rfl, rfl, rfl⟩ (by simp [r, xs, x, att, List.range_succ]) (by simp [r, xs, x, att, List.range_succ, p₃, pool])
    (by simp [r, xs, x, att, atts, List.range_succ, K₃, s₃, s₂, s₁, s₀, Keeper.release, Keeper.setBlock, Keeper.setPool])
    (by simp [K₃, s₃, s₂, s₁, s₀, Keeper.release, Keeper.setBlock, Keeper.setPool, Keeper.empty])))) ?_
  simp only [sum_const_zero]
  refine .bind (gets_stage _ (K₄ S ap) (K₅ S ap) 0 2 t₃ fun p => ev_score (K₄ S ap p) p (kit := 0) (l := l .listed) (by simp [K₄, Keeper.setList])
    (p₃ p 0 (.inl rfl)) (enter_first ..) (by simp [l, xs])
    (pk _ _ 0 2 (by decide))) (.bind (gets_hashes (ora _) _) (.bind (.test ⟨funext fun e => ?_, congrArg List.length (pk _ () 0 2 (by decide))⟩) ?_))
  · dsimp only; rw [word_eq]; split_ifs with c
    · rw [number, if_pos (by omega), ok.miss]; rfl
    · rfl
  refine .bind (gets_stage _ (K₅ S ap) (K₆ S ap) 2 4 t₅ fun p => ev_score (K₅ S ap p) p (kit := 2) (l := l (.scored 0 0 0 2 (st p (places π 0 2) 0))) (used := 2)
    (by simp [K₅, Keeper.setList]) (by simp [K₅, l, Keeper.setList, Keeper.setPool])
    (enter_later ..) (by simp [l, xs]) (pk _ _ 2 4 (by decide))) (.bind (gets_hashes (ora _) _) ?_)
  erw [pk _ () 2 4 (by decide)]
  refine .bind (.need (a := (3, x π 3, pick₀)) rfl) (.bind (.test ⟨?_, rfl, ne⟩) ?_)
  · exact first_one ((word_eq ..).trans ok.miss) ((word_eq ..).trans ok.pass)
  refine .bind (round (a := fun _ => 0) (K₆ S ap) (K₇ S ap) (fun _ => _) fun p ks e => .mk (at_step (.release (S p) 0 2 (o 4 p)) (fun k => release 0 0 (S p) k 0 2 (o 4 p))
    trivial rfl (fun _ => rfl) e (t₆ p) (ev_release (S := S) (K₆ S ap p) p (pid := 0) (ys := xs π) (n := 1)
      (xs := places π 2 4) (kit := 2) (done := 6) (used := 6) _ (by simp [K₆, l, Keeper.setList])
      (by simp [K₆, Keeper.setList, Keeper.setPool]) rfl) :)) ?_
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  refine .bind (.same (v := fun _ => 0 - 0) fun p => gets_hashes (ora _) _) ?_
  refine .bind (round (a := fun _ => ()) (K₇ S ap) (K₈ S ap) (fun _ => _) fun p ks e => .mk (at_step (.reclaim (S p) 0 0) (fun k => pure (reclaim k 0 0))
    trivial rfl (fun _ => rfl) e (t₆ p) (y := some ()) (k := K₈ S ap p) (by simp [reclaim, K₇, Keeper.setList, l, K₈]) :)) ?_
  refine .bind (round (a := fun _ => 0) (K₈ S ap) (K₉ S ap) (logOf (r' S ap) _) fun p ks e => .mk (list_step (r' S ap) rfl e (t₆ p) (ev_list (K₈ S ap p) p ok.T 0 _ _ _
    (p₈ p).2 ⟨rfl, rfl, rfl⟩ (by simp [r', r, xs, x, att, List.range_succ]) (by simp [r', r, xs, x, att, List.range_succ, p₈, pool])
    (by simp [r', r, xs, x, att, List.range_succ, K₈, Keeper.release]) (by simp [K₈, Keeper.release, Keeper.setList])))) ?_
  rw [show Form.three.add (fun _ : Fin 3 => (0 - 0 : Resp)) = 0 from by simp [Form.add], ← ev_signature ok.fine _ 0 0 3 (x π 3) rfl]
  exact gets_hashes (ora _) _
end Ogive.Witness.Runs
