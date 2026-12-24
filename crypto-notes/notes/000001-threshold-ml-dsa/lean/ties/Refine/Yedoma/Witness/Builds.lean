import Refine.Yedoma.Witness.Engine
import Refine.Yedoma.Proof.Sets
/-! # The engine of nets meets the laws on programs -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Result Rust Rust.Scalar yedoma Classical Function
open _root_.seed_engine.program (Wire View Dot)
attribute [local instance] engine

theorem late_val {n : ℕ} (h : n < late) : (word n).val = n := word_val (by have := usize_big; simp only [late] at h; omega)
theorem lanes_val {n : ℕ} (h : n < lanes) : (word n).val = n := word_val (h.le.trans lanes_le)
theorem fresh_val {n : Net} {i : ℕ} (h : n.calls < lanes) (hi : i < 64) : (fresh n i).val = 64 * n.calls + i :=
  word_val (by have := usize_big; simp only [lanes] at *; omega)
theorem signed_val {z : ℤ} (h : |z| ≤ 2 ^ 20) : (signed z).val = z := by
  have := abs_le.1 h
  have : 32 ≤ IScalarTy.Isize.numBits := by cases System.Platform.numBits_eq <;> simp [*]
  have : (2 : ℤ) ^ 32 ≤ 2 ^ IScalarTy.Isize.numBits := pow_le_pow_right₀ (by norm_num) this
  simp only [signed, IScalar.val, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> push_cast <;> omega
theorem side_view {x : Side Wire} (h : ∀ z ∈ [x.start, x.row, x.step], |z| ≤ 2 ^ 20) : sideOf (view x) = x := by
  simp only [List.forall_mem_cons] at h
  simp [sideOf, view, signed_val h.1, signed_val h.2.1, signed_val h.2.2.1]
theorem dot_of {a b : Side Wire} {z : Sizes} (h : Bounded a b z) : sideOf (view a) = a ∧ sideOf (view b) = b ∧ sizesOf (dotOf a b z) = z ∧
    (word z.rows).val = z.rows ∧ (word z.cols).val = z.cols ∧ (word z.outer).val = z.outer := by
  obtain ⟨h1, -, -, h2⟩ := h
  simp only [List.forall_mem_cons] at h1 h2
  have w {n : ℕ} (h : 0 < n ∧ n ≤ 2 ^ 20) : (word n).val = n := lanes_val (by simp only [lanes]; omega)
  refine ⟨side_view (by simp only [List.forall_mem_cons]; tauto), side_view (by simp only [List.forall_mem_cons]; tauto), ?_,
    w h1.2.1, w h1.2.2.1, w h1.1⟩
  simp [sizesOf, dotOf, w h1.1, w h1.2.1, w h1.2.2.1, w h1.2.2.2.1]
theorem sends_zero (n : Net) : n.sends 0 = n := by simp [Net.sends]

variable {n : Net} {k : ℕ}
/-- A call that takes only its own names. -/
theorem makes {α : Type} {x : Build.Makes α} {post : α → Net → Prop} (a : α) (m : Net) (more : ℕ → ℕ)
    (run : ∀ p : Prog, p.net = n → x p = some (a, ⟨m, more p.more⟩)) (terms : m.terms = n.terms) (calls : m.calls = n.calls + 1 ∨ m.calls = n.calls + 17 ∧ 1024 ≤ k)
    (names : n.calls < lanes → ∀ w : Usize, 64 * n.calls + 64 ≤ w.val →
      m.node w = n.node w ∧ m.shown w = n.shown w ∧ m.sum w = n.sum w ∧ m.early w = n.early w ∧ m.check w = n.check w)
    (h : n.calls < lanes → Unused n → post a m)
    (ties : n.calls < lanes → Unused n → ∀ w : Usize, 64 * n.calls + 64 ≤ w.val → m.tie w = n.tie w := by intros; rfl)
    (calm : m.run = false → n.run = false ∧ more 0 = 0 := by exact fun h => ⟨h, rfl⟩)
    (open' : m.refused → n.refused := by exact id)
    (kept : n.calls < lanes → Unused n → ∀ k, Met n k → Met m (more k) := by exact fun _ _ _ h => h) :
    sight.Makes n k x post := by
  rintro p s ⟨e, v, f, u, z, y⟩ c
  replace c : n.calls < lanes := by simp only [room, lanes] at *; omega
  refine ⟨a, _, m, run p e, ⟨rfl, terms ▸ v, by omega, fun w hw => ?_, fun r => by rw [z (calm r).1]; exact (calm r).2, kept c u _ y⟩, h c u⟩
  obtain ⟨a, b, c', d, e⟩ := names c w (by omega)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := u w (by omega)
  rw [a, b, c', d, e, ties c u w (by omega)]; exact ⟨u1, u2, u3, u4, u5, u6, u7 ∘ open'⟩
theorem not_fresh (c : n.calls < lanes) {w : Usize} (hw : 64 * n.calls + 64 ≤ w.val) {i : ℕ} (hi : i < 64) : w ≠ fresh n i := by
  rintro rfl; rw [fresh_val c hi] at hw; omega
theorem unused (c : n.calls < lanes) (u : Unused n) {i : ℕ} (hi : i < 64) : n.node (fresh n i) = none ∧ n.shown (fresh n i) = none ∧
    n.sum (fresh n i) = none ∧ n.early (fresh n i) = none ∧ n.check (fresh n i) = none ∧ n.tie (fresh n i) = none :=
  have ⟨a, b, d, e, f, g, _⟩ := u (fresh n i) (by rw [fresh_val c hi]; omega); ⟨a, b, d, e, f, g⟩
theorem calm (c : n.calls < lanes) (u : Unused n) : ¬ n.refused := (u (fresh n 0) (by rw [fresh_val c (by omega)]; omega)).2.2.2.2.2.2
theorem ticks {x : Build.Makes Unit} (run : ∀ p : Prog, x p = some ((), ⟨p.net.tick, p.more⟩)) : sight.Makes n k x fun _ n' => n' = n.tick :=
  makes () n.tick id (fun p e => e ▸ run p) rfl (.inl rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => rfl
theorem adds {x : Build.Makes Wire} (r : ℕ) (y : Node) (run : ∀ p : Prog, p.net = n → x p = returns (p.node r y)) :
    sight.Makes n k x fun w => (n.sends r).Adds w y :=
  makes (fresh n 0) { (n.sends r).tick with node := update n.node (fresh n 0) (some y) } id
    (fun p e => by rw [run p e]; subst e; simp [Prog.node]) rfl (.inl rfl)
    (fun c w hw => ⟨update_of_ne (not_fresh c hw (by omega)) .., rfl, rfl, rfl, rfl⟩) fun c u => ⟨(unused c u (by omega)).1, rfl⟩
theorem adds0 {x : Build.Makes Wire} (y : Node) (run : ∀ p : Prog, p.net = n → x p = returns (p.node 0 y)) :
    sight.Makes n k x fun w => n.Adds w y := by simpa only [sends_zero] using adds 0 y run
theorem shows {x : Build.Makes Wire} (r : ℕ) (y : Shown) (run : ∀ p : Prog, p.net = n → x p = some (fresh n 0, p.shown (n.sends r) y)) :
    sight.Makes n k x fun w => (n.sends r).Shows w y :=
  makes (fresh n 0) (Prog.shown ⟨n, 0⟩ (n.sends r) y).net id
    (fun p e => by rw [run p e]; subst e; rfl) rfl (.inl rfl)
    (fun c w hw => ⟨rfl, update_of_ne (not_fresh c hw (by omega)) .., rfl, rfl, rfl⟩) fun c u => ⟨(unused c u (by omega)).2.1, rfl⟩
theorem form_val {l : List (Wire × Wire)} (h : l.length < 256) (a) : (form l a).products.val = l ∧ (form l a).linear = a ∧ l.length < lanes :=
  have : l.length < lanes := by simp only [lanes]; omega
  ⟨vec_val (this.le.trans lanes_le), rfl, this⟩
theorem planned (p : Prog) (m : Net) (v : SeedEngine.Valid m.terms) (l : m.last = p.net.last) :
    ∀ P ∈ (outcome id (p.plan m)).toOption, ∃ R, sight.Plans P m R := by
  unfold Prog.plan
  by_cases h : p.rounds < if m.run then 256 else 2 ^ 32
  · rw [if_pos h]
    rintro P ⟨⟩
    refine ⟨_, rfl, v, l ▸ le_max_left .., by split at h <;> omega, fun r => by simpa [r] using h⟩
  · rw [if_neg h]; rintro P ⟨⟩

open Build in
theorem builds : Begins sight where
  new t p v _ := ⟨_, returns_ok _, rfl, v, Nat.zero_le _, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fun _ => rfl, .inl rfl⟩
  run t U _ f v := ⟨_, returns_ok _, rfl, v, Nat.zero_le _, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fun _ => rfl, .inl rfl⟩
  turnTo n s h := fun p z e c => by
    have : s < 32 := by have := e.2.1; simp only [SeedEngine.Valid] at this; omega
    exact ticks (fun p => by simp [turnTo, Engine.program_turn_to, changes, this, Prog.tick]) p z e c
  plain n b rule := ⟨ticks fun p => by simp [follow, Engine.program_follow, changes, Prog.tick], ticks fun p => by simp [pack, Engine.program_pack, changes, Prog.tick],
    ticks fun p => by simp [tag, Engine.program_tag, changes, Prog.tick]⟩
  guard n U b := makes () { n.tick with guards := some (U, b), sealing := false, forced := [] } id
    (fun p e => by subst e; simp [Build.guard, Engine.program_guard, changes]) rfl (.inl rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => rfl
  «seal» n b _ _ := makes () { n.tick with sealing := b } id (fun p e => by subst e; simp [Build.seal, Engine.program_seal, changes]) rfl (.inl rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => rfl
  named n a i ha hi := ticks fun p => by simp only [named, Engine.program_named, changes, ha, hi]; simp [Prog.tick]
  output n w x h := fun p z e c => makes (n := n)
    (post := fun _ n' => n' = { n.tick with node := update n.node w (some { x with output := true }) }) () { n.tick with node := update n.node w (some { x with output := true }) } id
    (fun p e => by subst e; simp [output, Engine.program_output, changes, h])
    rfl (.inl rfl)
    (fun _ v hv => ⟨update_of_ne (show v ≠ w by rintro rfl; have := (e.2.2.2.1 v (by omega)).1; simp [h] at this) .., rfl, rfl, rfl, rfl⟩)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun h => ⟨h, by first | rfl | exact e.2.2.2.2.1 h⟩) id (fun _ _ _ h => h) p z e c
  node p n _ w x e h := by
    obtain ⟨rfl, -⟩ := e
    exact ⟨fun c => ⟨_, by simp [count, Engine.program_count, reads, under, Net.count, h, lanes_val c, c], rfl⟩,
      fun c => ⟨_, by simp [ready, Engine.program_ready, reads, under, h, late_val c, c], rfl⟩⟩
  shown p n _ u x e h c := by
    obtain ⟨rfl, -⟩ := e
    exact ⟨_, by simp [readyPublic, Engine.program_ready_public, reads, under, Prog.readyOf, h, late_val c, c], rfl⟩
  source n f ring c hc _ := adds0 _ fun p e => by subst e; simp [source, Engine.program_source, answers, hc, lanes_val hc]
  given n ring c r hc hr _ := adds0 _ fun p e => by subst e; simp [given, Engine.program_given, answers, hc, hr, lanes_val hc, late_val hr]
  ofSet n U c r hc hr := adds0 _ fun p e => by subst e; simp [ofSet, Engine.program_of_set, answers, hc, hr, lanes_val hc, late_val hr]
  givenPublic n c r hc hr := by
    simpa only [sends_zero] using shows 0 _ fun p e => by subst e; simp [givenPublic, Engine.program_given_public, answers, hc, hr, lanes_val hc, late_val hr, sends_zero]
  xor n a b _ _ := adds0 _ fun p e => by subst e; simp [Build.xor, Engine.program_xor, answers]
  not n a _ := adds0 _ fun p e => by subst e; simp [Build.not, Engine.program_not, answers]
  and n a u x _ h := adds0 _ fun p e => by subst e; simp [Build.and, Engine.program_and, answers, Prog.countOf, Prog.readyOf, h]
  concat n l hl hs h := adds0 _ fun p e => by
    subst e
    have b : ∀ x ∈ l, x.2.1 < lanes ∧ x.2.2 < lanes := fun x m =>
      ⟨(h x m).2, lt_of_le_of_lt (List.single_le_sum (by simp) _ (List.mem_map.2 ⟨x, m, rfl⟩)) hs⟩
    have r : runs (slice (l.map fun x => (x.1, word x.2.1, word x.2.2))).val = l := by
      rw [slice_val (by simpa using hl.le.trans lanes_le), runs, List.map_map]
      exact (List.map_congr_left fun x m => by simp [lanes_val (b x m).1, lanes_val (b x m).2]).trans (List.map_id _)
    simp only [concat, Engine.program_concat, answers, if_pos (And.intro hl b), r]
  zeros n c hc := adds0 _ fun p e => by subst e; simp [zeros, Engine.program_zeros, answers, hc, lanes_val hc]
  picks n c r hc hr := by
    simpa only [sends_zero] using shows 0 _ fun p e => by subst e; simp [picks, Engine.program_picks, answers, hc, hr, lanes_val hc, late_val hr, sends_zero]
  pick n l u x hl _ h _ _ := adds0 _ fun p e => by
    subst e
    replace hl : l.length < lanes := by simp only [lanes]; omega
    simp [pick, Engine.program_pick, answers, hl, slice_val (hl.le.trans lanes_le), Prog.countOf, Prog.readyOf, h]
  input n j c r hj hc hr := adds r _ fun p e => by
    subst e; simp [input, Engine.program_input, answers, hj, hc, hr, lanes_val hc, late_val hr, lanes_val (show j < lanes by simp only [lanes]; omega)]
  keep n l a U h := adds _ _ fun p e => by
    subst e; obtain ⟨x, y, z⟩ := form_val h.2.1 a; simp only [keep, Engine.program_keep, answers, if_pos z, x, y]
  keepIn n l a U slots h := by
    obtain ⟨x, y, z⟩ := form_val h.2.1 a
    have k := card_le slots
    refine makes ((List.range (1 + card slots)).map (fresh n)) { (n.sends (n.kept l a).ready).tick with
      node := fun w => if w ∈ (List.range (1 + card slots)).map (fresh n) then some (n.kept l a) else n.node w } id (fun p e => ?_) rfl (.inl rfl) (fun c w hw => ⟨if_neg ?_, rfl, rfl, rfl, rfl⟩)
      fun c u => ⟨by simp, ?_, ?_, rfl⟩
    · subst e
      simp only [keepIn, Engine.program_keep_in, run_map, answers, if_pos z, x, y, returns_ok]
      exact ⟨_, _, rfl, by rw [vec_val (by have := usize_big; simp; omega)]; rfl⟩
    · simp only [List.mem_map, List.mem_range, not_exists, not_and]
      exact fun i hi e => not_fresh c hw (by omega) e.symm
    · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
      have := congrArg (·.val) e
      simp only [List.mem_range] at hi hj
      simp only [fresh_val c (show i < 64 by omega), fresh_val c (show j < 64 by omega)] at this; omega
    · simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩; exact (unused c u (by omega)).1
  «open» n l a U r h hr := shows _ _ fun p e => by
    subst e; obtain ⟨x, y, z⟩ := form_val h.2.1 a; simp only [Build.open, Engine.program_open, answers, if_pos (And.intro z hr), x, y, late_val hr, returns_ok]
  openParts n l U r _ hl _ hr := shows _ _ fun p e => by
    subst e; simp only [openParts, Engine.program_open_parts, answers, if_pos (And.intro hl hr), slice_val (hl.le.trans lanes_le), late_val hr, returns_ok]
  keepDot n a b z U r h hr := adds _ _ fun p e => by
    subst e; obtain ⟨x, y, s, -⟩ := dot_of h.2.2.1
    simp only [keepDot, Engine.program_keep_dot, answers, if_pos (And.intro h.2.2.1 hr), s, late_val hr]; simp only [dotOf, x, y]; rfl
  openDot n a b z c U r h _ hr := shows _ _ fun p e => by
    subst e; obtain ⟨x, y, s, s1, s2, s3⟩ := dot_of h.2.2.1
    simp only [openDot, Engine.program_open_dot, answers, if_pos (And.intro h.2.2.1 hr), s, late_val hr, returns_ok]; simp only [dotOf, x, y, s1, s2, s3]; rfl
  sum n U c r hc hr := makes (fresh n 0, fresh n 0)
    (Prog.shown ⟨n, 0⟩ { n.sends r with sum := update n.sum (fresh n 0) (some (c, r)) } ⟨.Residue, c, r, true, .free⟩).net id
    (fun p e => by subst e; simp only [sum, Engine.program_sum, answers, if_pos (And.intro hc hr), lanes_val hc, late_val hr, returns_ok]; rfl) rfl (.inl rfl)
    (fun k w hw => ⟨rfl, update_of_ne (not_fresh k hw (by omega)) .., update_of_ne (not_fresh k hw (by omega)) .., rfl, rfl⟩)
    fun k u => ⟨(unused k u (by omega)).2.2.1, (unused k u (by omega)).2.1, rfl⟩
  ties n l hl _ x hx := makes (fresh n 0) (n.links (fresh n 0) (l, [])) id
    (fun p e => by
      subst e
      obtain rfl | ⟨w, rfl, rfl⟩ := hx <;>
        simp [tieParts, tie, Engine.program_tie, Engine.program_tie_parts, answers, hl, Prog.tie, slice_val (hl.le.trans lanes_le)] <;> rfl) rfl (.inl rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun c u => ⟨(unused c u (by omega)).2.2.2.2.2, rfl⟩)
    fun c _ w hw => update_of_ne (not_fresh c hw (by omega)) ..
  numbers n j l t x hj _ hl _ ht := makes () (n.links t (x.1, x.2 ++ [(j, l)])) id
    (fun p e => by
      subst e
      have h1 : (word j).val = j := lanes_val (by simp only [lanes]; omega)
      have h2 : (l.zipIdx.map fun x => (x.1, word32 (2 ^ x.2))).length ≤ Usize.max := by
        have := lanes_le; simp only [lanes] at this; simp; omega
      simp only [numbers, Engine.program_numbers, changes, hj, hl, h1, slice_val h2, ht]
      simp [Function.comp_def]) rfl (.inl rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl)
    fun _ u w hw => update_of_ne (by rintro rfl; rw [(u w (by omega)).2.2.2.2.2.1] at ht; cases ht) ..
  finish p n _ e := by
    obtain ⟨rfl, v, -⟩ := e
    exact ⟨_, by simp [finish, Engine.program_finish], planned p _ v rfl⟩
  early n left a b z c r h hl _ _ _ hr := by
    obtain ⟨x, y, s, -, s2, -⟩ := dot_of h.2.2.1
    exact makes (fresh n 0, fresh n 0) (Prog.shown ⟨n, 0⟩ { n.sends r with early := update n.early (fresh n 0) (some (a, b, z, r)) }
      ⟨.Short, z.cols, r, true, .early left a b z c⟩).net id (fun p e => by
        subst e
        simp only [early, Engine.program_early, answers, if_pos (And.intro h.2.2.1 (And.intro hl hr)), s, (dot_of hl).1, late_val hr, returns_ok]
        simp only [dotOf, x, y, s2]; rfl) rfl (.inl rfl)
      (fun k w hw => ⟨rfl, update_of_ne (not_fresh k hw (by omega)) .., rfl, update_of_ne (not_fresh k hw (by omega)) .., rfl⟩)
      fun k u => ⟨(unused k u (by omega)).2.2.2.1, (unused k u (by omega)).2.1, rfl⟩
  lateKeep n e a b z r' r h hr := adds _ _ fun p e => by
    subst e; simp only [lateKeep, Engine.program_late, answers, if_pos hr, h, late_val hr, Option.elim]; rfl
  check n r hn hr := makes (fresh n 0) { n with calls := n.calls + 17, check := update n.check (fresh n 0) (some (max n.last r + 1)), refused := n.refused ∨ max n.last r + 1 ≤ r }
    (max · (max n.last r + 1))
    (fun p e => by subst e; simp only [check, Engine.program_check, answers, if_pos hr, late_val hr, returns_ok]) rfl (.inr ⟨rfl, by omega⟩)
    (fun k w hw => ⟨rfl, rfl, rfl, rfl, update_of_ne (not_fresh k hw (by omega)) ..⟩)
    (fun k u => ⟨_, (unused k u (by omega)).2.2.2.2.1, by omega, rfl⟩) (fun _ _ _ _ => rfl) (fun h => absurd (hn.symm.trans h) nofun)
    (fun h => h.resolve_right (by omega)) fun c u k y => by
      rcases le_total k (max n.last r + 1) with l | l
      · exact .inr ⟨fresh n 0, by simp [max_eq_right l]⟩
      · obtain rfl | ⟨w, e⟩ := y
        · omega
        · refine .inr ⟨w, ?_⟩
          have : w ≠ fresh n 0 := by rintro rfl; rw [(unused c u (by omega)).2.2.2.2.1] at e; cases e
          simp only [max_eq_left l]; exact (update_of_ne this ..).trans e
  verdict p n _ c v e h hv := by
    obtain ⟨rfl, -⟩ := e
    exact ⟨_, by simp [verdict, Engine.program_verdict, reads, under, h, late_val hv, hv], rfl⟩
  grow n := fun p z e c => makes (n := n) (post := fun o n' => n' = n.tick ∧ ∀ P ∈ o.toOption, ¬ n.refused ∧ ∃ R, sight.Plans P n' R) (outcome id (p.plan n.tick)) n.tick (fun _ => p.more) (x := fun _ => grow p)
    (fun _ _ => by obtain ⟨rfl, -⟩ := e; simp [grow, Engine.program_grow, answers]) rfl (.inl rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun k u => ⟨rfl, fun P h => ⟨calm k u, planned p n.tick e.2.1 (by rw [e.1]; rfl) P h⟩⟩) (fun _ _ _ _ => rfl)
    (fun h => ⟨h, by first | rfl | exact e.2.2.2.2.1 h⟩) id (fun _ _ _ _ => e.2.2.2.2.2) p z e c

end Refine.Yedoma.Witness
