import Small.LowR
/-! Calls of the calling program and of hash functions in the intermediate form. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

theorem exec_out {E : Env} {enter fp frame f k args} {s : Ir.St} (h : E.P f = some (.out k)) :
    exec E enter fp frame (.call f args none) s = out E k (args.map (·.val s)) s := by
  rw [Ir.exec]; simp only [h, if_true]
/-- The two slices of a copy. -/
theorem two_slices (hG : G.Ok) {x n d bl ρ m} {s : Ir.St} {enter c y z p a n1 f q b n2 g ra rb t1 t2} (hr : Rel G x n d bl ρ m s) (hk : Known G c)
    (he : ∀ e ∈ [y.off, y.len, z.off, z.len], e ∈ c.exprs) (h1 : lowS G.C x y n = some (p, a, n1, f)) (h2 : lowS G.C x z n1 = some (q, b, n2, g))
    (g1 : Reg (ρ.view m) y ra t1) (g2 : Reg (ρ.view m) z rb t2) :
    n ≤ n2 ∧ ra.a = y.a ∧ rb.a = z.a ∧ ∃ s2, Same n s s2 ∧ Leads a n2 d.fp s2 (spot x d ra).1 ra.len ∧ Leads b n2 d.fp s2 (spot x d rb).1 rb.len ∧
      Lies bl (ρ.ptr ra) (x.h.arr y.a).w (x.h.writable y.a) (spot x d ra).1 ∧ Lies bl (ρ.ptr rb) (x.h.arr z.a).w (x.h.writable z.a) (spot x d rb).1 ∧
      ∀ {dep k t r} {F : Nat × Nat → Nat × Nat → Nat → K Nat}, enter = run G.E dep →
        Follows G x n dep d bl ρ k (F (spot x d ra) (spot x d rb)) s2 t r →
        Follows G x n dep d bl ρ (.seq p (.seq q k)) (fun j => do let u ← f d; let v ← g d; F u v j) s (t1 ++ (t2 ++ t)) r := by
  obtain ⟨l1, c1, nl1, u1, s1, e1, k1, v1, w1⟩ := lowS_sound (enter := enter) (frame := x.frame) hr.dyn.1 h1 (Nat.le_refl _) (hr.view hG)
    (fun e p => hr.tabs hG hk (he e (List.mem_append_left [z.off, z.len] p))) g1
  have r1 := hr.same k1 (Nat.le_refl _)
  obtain ⟨l2, c2, nl2, u2, s2, e2, k2, v2, w2⟩ := lowS_sound (enter := enter) (frame := x.frame) hr.dyn.1 h2 l1 (r1.view hG)
    (fun e p => r1.tabs hG hk (he e (List.mem_append_right [y.off, y.len] p))) g2
  obtain ⟨_, _, -, -, a1, a2, -⟩ := g1
  obtain ⟨_, _, -, -, b1, b2, -⟩ := g2
  refine ⟨by omega, a1, b1, s2, k1.trans k2 l1, (v1.same k2 (Nat.le_refl _)).mono l2, v2, a1 ▸ hr.slice (a1 ▸ c1) (a1 ▸ a2),
    b1 ▸ hr.slice (b1 ▸ c2) (b1 ▸ b2), fun {dep k t r F} e h => ?_⟩
  subst e
  exact .plain e1 nl1 k1 (Nat.le_refl _) (fun κ => w1 _) (g := fun j κ => g d fun v => F (spot x d ra) v j κ) (.plain e2 nl2 k2 l1 (fun κ => w2 _) h)

section
variable {E : Env} {s : Ir.St} {p n q k : Nat} {a b : Bytes}
theorem out_reveal (hb : E.io < 2 ^ 64 ∧ p < 2 ^ 64 ∧ n < 2 ^ 64 ∧ k < 2 ^ 64) (hi : inside (s.read ++ s.write) p n = true) (hm : n % k = 0) :
    out E 2 [E.io, p, n, k] s = some ([.leak [E.io, p, n, k], .reveal ((List.range (n / k)).map fun i => load s.mem (p + k * i) k)], false, s) := by
  simp [out, guard, bytesOf, hi, hm, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
theorem out_reply (hb : E.io < 2 ^ 64 ∧ p < 2 ^ 64 ∧ n < 2 ^ 64 ∧ q < 2 ^ 64 ∧ k < 2 ^ 64) (ha : bytesOf s p n = some a)
    (hc : bytesOf s q k = some b) : out E 3 [E.io, p, n, q, k] s = some ([.leak [E.io, p, n, q, k], .reply a b], false, s) := by
  simp [out, guard, ha, hc, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
theorem out_commit (hb : E.io < 2 ^ 64 ∧ p < 2 ^ 64 ∧ n < 2 ^ 64 ∧ q < 2 ^ 64 ∧ k < 2 ^ 64) (ha : bytesOf s p n = some a)
    (hc : bytesOf s q k = some b) : out E 1 [E.io, p, n, q, k] s =
      if E.durable s.done then some ([.leak [E.io, p, n, q, k], .commit (a, b)], false, { s with done := s.done + 1 })
      else some ([.leak [E.io, p, n, q, k], .leak []], true, { s with done := s.done + 1 }) := by
  simp [out, guard, ha, hc, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
theorem Holds.reveal {w : W} {A : Array Nat} (h : Holds s p w A) :
    (List.range (A.size * nb w / nb w)).map (fun i => load s.mem (p + nb w * i) (nb w)) = A.toList := by
  rw [Nat.mul_div_cancel _ (nb_pos w), toList_eq_map rfl]
  exact List.map_congr_left fun i hi => by rw [← h.2 i (List.mem_range.1 hi), shl_sh, Nat.mul_comm]

theorem pairs_getD (tail : List Nat) : ∀ (l : List (Nat × Nat)) (j : Nat),
    (j < l.length → (l.flatMap (fun r => [r.1, r.2]) ++ tail).getD (2 * j) 0 = (l.getD j (0, 0)).1 ∧
      (l.flatMap (fun r => [r.1, r.2]) ++ tail).getD (2 * j + 1) 0 = (l.getD j (0, 0)).2) ∧
    (l.flatMap (fun r => [r.1, r.2]) ++ tail).getD (2 * l.length + j) 0 = tail.getD j 0
  | [], j => ⟨nofun, by simp⟩
  | r :: l, j => by
    refine ⟨fun h => ?_, ?_⟩
    · cases j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j => exact (pairs_getD tail l j).1 (Nat.lt_of_succ_lt_succ h)
    · rw [List.length_cons, show 2 * (l.length + 1) + j = 2 * l.length + j + 1 + 1 by omega]
      exact (pairs_getD tail l j).2
theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self, mapM_some fun y hy => h y (List.mem_cons_of_mem _ hy)]; rfl
theorem map_getD {α β : Type} (l : List α) (z : α) (f : α → β) : (List.range l.length).map (fun j => f (l.getD j z)) = l.map f :=
  List.ext_getElem (by simp) fun j h _ => by
    have : j < l.length := by simpa using h
    simp [List.getD_eq_getElem?_getD, this]
/-- A hash function on the parts l, with the contents B, and the output at (p, n). -/
theorem hook_ok {α : Type} (d : Dom) (l : List α) (z : α) (P : α → Nat × Nat) (B : α → Bytes) (hb : E.io < 2 ^ 64 ∧ p < 2 ^ 64 ∧ n < 2 ^ 64)
    (hi : inside s.write p n = true) (h : ∀ r ∈ l, (P r).1 < 2 ^ 64 ∧ (P r).2 < 2 ^ 64 ∧ bytesOf s (P r).1 (P r).2 = some (B r) ∧
      (B r).length = (P r).2 ∧ apart (P r) (p, n)) :
    hook E d l.length (E.io :: ((l.map P).flatMap (fun r => [r.1, r.2]) ++ [p, n])) s =
      some ([.leak (E.io :: ((l.map P).flatMap (fun r => [r.1, r.2]) ++ [p, n])), .hash d (l.map fun r => (P r).2) n], false,
        { s with mem := splice s.mem p (stream E.O d (l.flatMap B) n).toArray }) := by
  have k := pairs_getD [p, n] (l.map P)
  rw [List.length_map] at k
  have g : ∀ j, j < l.length → l.getD j z ∈ l ∧ (l.map P).getD j (0, 0) = P (l.getD j z) := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  have x0 : ((l.map P).flatMap (fun r => [r.1, r.2]) ++ [p, n]).getD (2 * l.length) 0 = p := (k 0).2
  have x1 : ((l.map P).flatMap (fun r => [r.1, r.2]) ++ [p, n]).getD (2 * l.length + 1) 0 = n := (k 1).2
  have len : ∀ l : List (Nat × Nat), (l.flatMap fun r => [r.1, r.2]).length = 2 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons r l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons (as := l)]; simp only [List.length_cons, List.length_nil]; omega
  have m := mapM_some (l := List.range l.length) (g := fun j => B (l.getD j z))
    (f := fun j => bytesOf s (((l.map P).flatMap (fun r => [r.1, r.2]) ++ [p, n]).getD (2 * j) 0)
      (((l.map P).flatMap (fun r => [r.1, r.2]) ++ [p, n]).getD (2 * j + 1) 0)) fun j hj => by
    have hj := List.mem_range.1 hj
    rw [((k j).1 hj).1, ((k j).1 hj).2, (g j hj).2]; exact (h _ (g j hj).1).2.2.1
  rw [map_getD] at m
  have e : (l.map B).map (·.length) = l.map fun r => (P r).2 := by
    rw [List.map_map]; exact List.map_congr_left fun r hr => (h r hr).2.2.2.1
  simp only [hook, List.getD_cons_succ, x0, x1, m, guard]
  rw [if_pos]
  · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, e, List.flatMap_def]
  · refine ⟨by rw [List.length_cons, List.length_append, len, List.length_map]; rfl, ?_, hi, fun j hj => ?_⟩
    · simp only [List.all_eq_true, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, decide_eq_true_eq, List.not_mem_nil, or_false]
      rintro v (rfl | ⟨_, ⟨r, hr, rfl⟩, rfl | rfl⟩ | rfl | rfl)
      · exact hb.1
      · exact (h r hr).1
      · exact (h r hr).2.1
      · exact hb.2.1
      · exact hb.2.2
    · rw [((k j).1 hj).1, ((k j).1 hj).2, (g j hj).2]; exact (h _ (g j hj).1).2.2.2.2
end

theorem passed_any : ∀ (l : List (Nat × Nat)) (as : List Arr), l.length = as.length → (∀ a ∈ as, a.size = none) →
    passed l as = l.flatMap fun r => [r.1, r.2]
  | [], [], _, _ => rfl
  | r :: l, a :: as, h, k => by
    rw [passed, k a List.mem_cons_self, passed_any l as (Nat.succ.inj h) fun b hb => k b (List.mem_cons_of_mem _ hb)]; rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h
theorem Passes.zip {x d n} {s : Ir.St} : ∀ {cs rs as}, Passes x d n s cs rs as → rs.length = as.length ∧
    ∀ z ∈ rs.zip as, (x.acc z.1.a).isSome ∧ (x.h.arr z.1.a).w = z.2.w ∧ (z.2.out → x.h.writable z.1.a)
  | [], [], [], _ => ⟨rfl, nofun⟩
  | _ :: _, _ :: _, _ :: _, h => ⟨congrArg (· + 1) h.2.zip.1, fun z hz => (List.mem_cons.1 hz).elim (· ▸ h.1.2) (h.2.zip.2 z)⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim
theorem Regs.arrs {v : Lang.St} : ∀ {ys rs t}, Regs v ys rs t → rs.map (·.a) = ys.map (·.a)
  | [], _, _, ⟨rfl, _⟩ => rfl
  | _ :: _, _, _, ⟨_, _, _, _, ⟨_, _, _, _, e, _⟩, k, rfl, _⟩ => by rw [List.map_cons, List.map_cons, e, k.arrs]

end Small
