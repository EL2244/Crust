import NistP.GoSmall.Check.Passes
import NistP.GoSmall.Check.Calls
import NistP.GoSmall.Asm.Offset
import NistP.Cert.Inv.NeonGroup
import NistP.Word.CoversSound
/-! # Units that repeat a pass: the proof of the checks of Check/Passes.lean -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
open NistP.Cert.Inv.Neon (nodes pad app_sat)
variable {env : Env} {p : Program} {F : Calls} {L : Passes} {σ : Nat → W}

namespace Passes
def next (L : Passes) (F : Calls) (c y : List W) : List W := pad L.w (F.fn L.pass (y ++ c))
def given (L : Passes) (x : List W) : List W := L.more.map (x.getD · 0)
/-- The state after t passes. -/
def state (L : Passes) (F : Calls) (x : List W) (t : Nat) : List W := (L.next F (L.given x))^[t] (pad L.w (F.fn L.start (pad L.nIn x)))
def result (L : Passes) (F : Calls) (x : List W) (t : Nat) : List W := pad L.nOut (F.fn L.finish (L.state F x t ++ L.given x))
def exits (L : Passes) (F : Calls) (y : List W) : Prop := if L.flip then (F.fn L.test y).getD 0 0 = 0 else (F.fn L.test y).getD 0 0 ≠ 0

def Goes (L : Passes) (F : Calls) (c : List W) : List Nat → List W → Prop
  | [], _ => True
  | k :: r, y => ((k = 0 → ¬ L.exits F (L.next F c y)) ∧ (k = 1 → L.exits F (L.next F c y))) ∧ Goes L F c r (L.next F c y)

theorem lt {s k i : Nat} (h : s + k ≤ i) : (nodes s k).all (·.lt i) = true := by simp [nodes, Atom.lt]; omega
theorem more_lt (h : L.more.all (· < L.nIn) = true) {i} (hi : L.nIn ≤ i) : (L.more.map Atom.n).all (·.lt i) = true := by
  simp only [List.all_map, List.all_eq_true, decide_eq_true_eq, Function.comp, Atom.lt] at h ⊢; exact fun a m => (h a m).trans_le hi

theorem rounds_sem (hp : ∀ f x, F.pre f x) (hm : L.more.all (· < L.nIn) = true) {c} (hc : (L.more.map Atom.n).map (·.eval σ) = c) : ∀ tests s i, L.nIn ≤ i → s + L.w ≤ i → ∀ rest,
    let r := L.rounds tests s i
    (wfBody r.2.2 rest = true → wfBody i (r.1 ++ rest) = true) ∧ (L.nIn ≤ r.2.2 ∧ r.2.1 + L.w ≤ r.2.2) ∧ (Sat F σ i (r.1 ++ rest) → Sat F σ r.2.2 rest ∧
      (nodes r.2.1 L.w).map (·.eval σ) = (L.next F c)^[tests.length] ((nodes s L.w).map (·.eval σ)) ∧ (Goes L F c tests ((nodes s L.w).map (·.eval σ)) → Ok F σ r.1))
  | [], s, i, hi, hs, rest => ⟨id, ⟨hi, hs⟩, fun S => ⟨S, rfl, fun _ => nofun⟩⟩
  | k :: r, s, i, hi, hs, rest => by
    obtain ⟨w, le, h⟩ := rounds_sem hp hm hc r i (i + L.w + 2) (by omega) (by omega) rest
    refine ⟨fun w' => ?_, le, fun S => ?_⟩
    · simp only [rounds, List.cons_append, List.nil_append, wfBody, Stmt.atoms, Stmt.width, List.all_append, Bool.and_eq_true]
      exact ⟨⟨lt hs, more_lt hm hi⟩, lt le_rfl, by simp [Atom.lt], by cases L.flip <;> split_ifs <;> simp [Atom.lt] <;> omega, w w'⟩
    · obtain ⟨a, b, z, -, S⟩ := S
      obtain ⟨k1, k2, k3⟩ := h S
      have a := app_sat a
      rw [List.map_append, hc] at a
      have b := b 0 Nat.one_pos
      simp only [Stmt.Sat, Stmt.width, Atom.eval, Op.eval] at z
      simp only [Stmt.width, Nat.add_zero] at b
      refine ⟨k1, by rw [List.length_cons, Function.iterate_succ_apply, next, ← a]; exact k2, fun g => ?_⟩
      rw [Goes, next, ← a, exits, ← b] at g
      simp only [rounds, Ok, List.cons_append, List.nil_append, List.forall_mem_cons]
      refine ⟨hp .., hp .., trivial, show _ ≠ _ from ?_, k3 g.2⟩
      split_ifs with h0 h1
      · have := g.1.1 h0; cases c : L.flip <;> simp_all [Atom.eval, W.ofBool]
      · have := g.1.2 h1; cases c : L.flip <;> simp_all [Atom.eval, W.ofBool]
      · exact (by decide : (1 : W) ≠ 0)

theorem fn_sem (hp : ∀ f x, F.pre f x) (hm : L.more.all (· < L.nIn) = true) (tests) (x : List W) :
    (L.fn tests).eval F x = L.result F x tests.length ∧ (Goes L F (L.given x) tests (L.state F x 0) → (L.fn tests).Pre F x) := by
  have i0 := (L.fn tests).nodes_in F x
  have hc : (L.more.map Atom.n).map (·.eval ((L.fn tests).nodes F.fn x)) = L.given x := by
    rw [List.map_map]; exact List.map_congr_left fun a m => i0 a (of_decide_eq_true (List.all_eq_true.1 hm a m))
  obtain ⟨w, le, k⟩ := rounds_sem hp hm hc tests L.nIn (L.nIn + L.w) (by omega) le_rfl [.app L.finish (nodes (L.rounds tests L.nIn (L.nIn + L.w)).2.1 L.w ++ L.more.map .n) L.nOut]
  have S := (L.fn tests).nodes_sat F x (by
    simp only [fn, List.cons_append, wfBody, Stmt.atoms, Stmt.width, Bool.and_eq_true]
    exact ⟨lt (by omega), w (by simp only [wfBody, Stmt.atoms, List.all_append, lt le.2, more_lt hm le.1]; rfl)⟩)
  have e : (nodes 0 L.nIn).map (·.eval ((L.fn tests).nodes F.fn x)) = pad L.nIn x := by
    simp only [nodes, pad, List.map_map]; exact List.map_congr_left fun a m => by simpa [Atom.eval] using i0 a (List.mem_range.1 m)
  have s := app_sat S.1
  obtain ⟨k1, k2, k3⟩ := k S.2
  have f := app_sat k1.1
  rw [e] at s
  erw [s] at k2 k3
  rw [List.map_append, hc, k2] at f
  refine ⟨f, fun g t m => ?_⟩
  simp only [fn, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
  rcases m with rfl | m | rfl
  exacts [hp .., k3 g t m, hp ..]

theorem goes_zeros {c} : ∀ (t : Nat) y r, (∀ j < t, ¬ L.exits F ((L.next F c)^[j + 1] y)) → Goes L F c r ((L.next F c)^[t] y) → Goes L F c (.replicate t 0 ++ r) y
  | 0, _, _, _, g => g
  | t + 1, y, r, h, g => ⟨⟨fun _ => h 0 (by omega), nofun⟩, goes_zeros t _ r (fun j hj => h (j + 1) (by omega)) g⟩
theorem goes_twos {c} : ∀ (t : Nat) y, Goes L F c (.replicate t 2) y
  | 0, _ => trivial
  | t + 1, _ => ⟨⟨nofun, nofun⟩, goes_twos t _⟩

theorem goes_some {N} (h : 0 < N) (c y) : ∃ x ∈ L.paths N, Goes L F c x y ∧ 0 < x.length ∧ x.length ≤ N ∧ (x.length = N ∨ L.exits F ((L.next F c)^[x.length] y)) := by
  classical
  by_cases e : ∃ j, j < (if L.last then N else N - 1) ∧ L.exits F ((L.next F c)^[j + 1] y)
  · obtain ⟨a, b⟩ := Nat.find_spec e
    refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 a, rfl⟩), goes_zeros _ _ _ (fun j hj c => Nat.find_min e hj ⟨by omega, c⟩) ⟨⟨nofun, fun _ => ?_⟩, trivial⟩,
      by simp, by rw [List.length_append, List.length_replicate, List.length_singleton]; generalize Nat.find e = z at a; split at a <;> omega, .inr (by simpa using b)⟩
    rwa [Function.iterate_succ_apply'] at b
  · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), goes_zeros _ _ _ (fun j hj c => e ⟨j, by split <;> omega, c⟩) ⟨⟨fun z c => e ⟨N - 1, ?_, ?_⟩, fun z => ?_⟩, trivial⟩,
      by simp, by simp; omega, .inl (by simp; omega)⟩
    · split at z <;> [rw [if_pos ‹_›]; cases z]; omega
    · rwa [Function.iterate_succ_apply']
    · split at z <;> cases z
end Passes

theorem along_sound (hl : Loaded env p) {t c us path f k} (h : along p t c us path f k = true) (ht : InlinesPre F t) (hu : ∀ u ∈ us, u.Valid env p F) :
    Valid env p c (f.eval F) (f.Pre F) := by
  obtain ⟨⟨d, g⟩, e, k⟩ := (Option.any_eq_true ..).1 h
  simp only [weaker, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Option.any_eq_true] at k
  rw [← k.1.1]
  refine ((check_sound hl e hu).mono (fun x => (covers_sound ht k.2 x).2) fun x _ => (covers_sound ht k.2 x).1).weaken ?_
  simp only [Contract.coarser, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
  exact ⟨fun e m => (k.1.2.1 e m).imp id byPlace_mem, fun e m => let ⟨a, b, c⟩ := k.1.2.2 e m; ⟨a, byPlace_mem b, c⟩⟩

variable {t : Trie Fn} {c : Contract} {us : List Use} {N : Nat}

theorem Passes.whole_sound (hl : Loaded env p) {k} (h : L.whole p t c us N k = true) (hp : ∀ f x, F.pre f x) (ht : InlinesPre F t) (hu : ∀ u ∈ us, u.Valid env p F) :
    Valid env p c (L.result F · N) fun _ => True := by
  rw [Passes.whole, Bool.and_eq_true] at h
  exact (along_sound hl h.2 ht hu).mono (fun x _ => (Passes.fn_sem hp h.1 _ x).2 (Passes.goes_twos ..)) fun x _ => by rw [(Passes.fn_sem hp h.1 _ x).1, List.length_replicate]

theorem Passes.pad_eq (hm : L.more.all (· < L.nIn) = true) (x : List W) : L.given (pad L.nIn x) = L.given x ∧ L.state F (pad L.nIn x) = L.state F x := by
  have a : L.given (pad L.nIn x) = L.given x := List.map_congr_left fun i m => Cert.Inv.Neon.pad_getD x (by simpa using List.all_eq_true.1 hm i m)
  have b : pad L.nIn (pad L.nIn x) = pad L.nIn x := List.map_congr_left fun i m => Cert.Inv.Neon.pad_getD x (List.mem_range.1 m)
  exact ⟨a, funext fun t => by rw [Passes.state, a, b]; rfl⟩

theorem Passes.result_congr {x y} (h : L.given x = L.given y) (e : L.state F x 0 = L.state F y 0) (n) : L.result F x n = L.result F y n := by
  rw [Passes.result, Passes.state, h, show pad _ _ = _ from e]; rfl

/-- With the exit: the result after all passes, or after one whose test holds. -/
theorem Passes.early_sound (hl : Loaded env p) {taken ks} (h : L.early p t c us N taken ks = true) (hp : ∀ f x, F.pre f x) (ht : InlinesPre F t) (hu : ∀ u ∈ us, u.Valid env p F) :
    ∃ n : List W → List W → Nat, Valid env p c (fun x => L.result F x (n (L.given x) (L.state F x 0))) (fun _ => True) ∧
      ∀ x, let k := n (L.given x) (L.state F x 0); 0 < k ∧ k ≤ N ∧ (k = N ∨ L.exits F (L.state F x k)) := by
  simp only [Passes.early, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm, pub⟩, h0⟩, k⟩ := h
  choose pick mem go using Passes.goes_some (L := L) (F := F) h0
  refine ⟨fun c y => (pick c y).length, Valid.cases (fun x => pick (L.given x) (L.state F x 0)) fun y => ?_, fun x => (go _ _).2⟩
  by_cases hy : y ∈ L.paths N
  · obtain ⟨_, k⟩ := allWith_spec k y hy
    have e (x : List W) (hx : True ∧ pick (L.given (c.pub.map (x.getD · 0))) (L.state F (c.pub.map (x.getD · 0)) 0) = y) : pick (L.given x) (L.state F x 0) = y := by
      rw [← hx.2, pub, ← (Passes.pad_eq (F := F) hm x).1, ← (Passes.pad_eq hm x).2]; rfl
    exact (along_sound hl k ht hu).mono (fun x hx => (Passes.fn_sem hp hm _ x).2 (e x hx ▸ (go _ _).1)) fun x hx => by rw [(Passes.fn_sem hp hm _ x).1, ← e x hx]
  · exact ⟨fun _ _ => [], fun β z s u _ _ hz => absurd (hz.2 ▸ mem _ _) hy⟩

/-- The call with the flags of MXCSR to set. -/
theorem head_sound (hl : Loaded env p) {c r nIn n ks} (h : headOk p c r nIn n ks = true) {G : List W → List W} (v : Valid env p r G fun _ => True)
    (g : ∀ x, G (x.take nIn) = G x ∧ pad n (G (pad nIn x)) = G x) : ∀ m < 64, Valid env p (c (0x1f80 + m)) G fun _ => True := fun m hm => by
  obtain ⟨_, k⟩ := allWith_spec h m (List.mem_range.2 hm)
  let F : Calls := ⟨fun _ => G, fun _ _ => True⟩
  refine (along_sound (F := F) hl k (.nil _) (List.forall_mem_singleton.2 (v.mono (fun _ _ => trivial) fun x _ => (g x).1))).mono
    (fun x _ s hs => by cases List.mem_singleton.1 hs; trivial) fun x _ => ?_
  have S := app_sat ((called nIn n).nodes_sat F x (by simp only [called, wfBody, Stmt.atoms, Passes.lt (show 0 + nIn ≤ nIn by omega)]; rfl)).1
  have e : (nodes 0 nIn).map (·.eval ((called nIn n).nodes F.fn x)) = pad nIn x := by
    simp only [nodes, pad, List.map_map]; exact List.map_congr_left fun a m => by simpa [Atom.eval] using (called nIn n).nodes_in F x a (List.mem_range.1 m)
  rw [e] at S
  exact ((g x).2.symm.trans S.symm)

end NistP.GoSmall.Asm
