import Refine.MoulinMajority.Proof.Packed.CoordinatorBase
import Refine.MoulinMajority.Proof.Packed.Math.Give
import Refine.MoulinMajority.Proof.Packed.Math.Got
import Refine.MoulinMajority.Proof.Packed.Math.Split
import Refine.MoulinMajority.Proof.Packed.Weights
open Common Moulin MoulinMajority MoulinMajority.Packed
/-! # The coordinator shares opened values again -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
open MoulinMajority.Check (le_per_mul)
open Refine.Moulin.Audit (Tab Is IsP IsQ IsZ tab_slice tab_vec tab_iff tab_p tab_q)
open Refine.Moulin.Pk (zeros slotWeight give_sum weightG mem_rotate_drop)
variable {G : Setup} {t : MoulinMajority.Task G} {l : packed.layout.Layout} {g : group.Group}

theorem side_facts (F : Facts t) (b : Bool) : t.f < (holders t b).length ∧ (holders t b).length ≤ 128 := by
  have := card_le_card F.keepOld; have := F.old; have := F.keep; have := F.old128; have := F.k2
  unfold holders deg at *; rw [length_sort]; split <;> omega
theorem zeros_eq (F : Facts t) (b : Bool) (c : ℕ) : (zeros t b c).map (fun j => (G.point j : Fp)) = (List.range t.f).map fun z =>
    ((holders t b).map fun j => (G.point j : Fp)).getD ((c % (holders t b).length + z) % (holders t b).length) 0 := by
  have := (side_facts F b).1
  refine List.ext_getElem (by simp [zeros]; omega) fun z h1 h2 => ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simpa using Nat.mod_lt _ (by omega)), List.getElem_map]
  simp only [zeros, List.getElem_take, List.getElem_rotate, Nat.mod_add_mod, Nat.add_comm z c]
/-- The weights of the code on the slots and the zero parties give the model's point. -/
theorem give_eq (F : Facts t) (b : Bool) (n : ℕ) (y : ℕ → Fp) (c : ℕ) (j : Party G) : givenPoint t b n y c j =
    ∑ s ∈ range n, weightG (((List.range n).map fun s => (slotAt s : Fp)) ++ (List.range t.f).map fun z =>
      ((holders t b).map fun j => (G.point j : Fp)).getD ((c % (holders t b).length + z) % (holders t b).length) 0) s (G.point j) * y s := by
  rw [give_sum, ← zeros_eq F]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  rw [mul_comm, Pk.weightG_split _ _ (by simpa using hs), slotWeight, List.map_map]
  simp only [List.length_map, List.length_range, List.getD_eq_getElem _ _ (show s < ((List.range n).map fun s => (slotAt s : Fp)).length by simpa using hs),
    List.getElem_map, List.getElem_range]
  congr 2
  exact prod_congr rfl fun r hr => by rw [List.getD_eq_getElem _ _ (by simpa using mem_range.1 (mem_of_mem_erase hr))]; simp
theorem filter_tab {α β : Type} {R : α → β → Prop} (q : ℕ → Bool) (f : ℕ → β) (n : ℕ) {v : List α} {x : α}
    (h : List.Forall₂ (fun x g => R x (f g)) v ((List.range n).filter q)) (hq : q n) (hx : R x (f n)) :
    List.Forall₂ (fun x g => R x (f g)) (v ++ [x]) ((List.range (n + 1)).filter q) := by
  rw [List.range_succ, List.filter_append, List.filter_cons_of_pos hq]; exact List.rel_append h (.cons hx .nil)
theorem tab_of_forall₂ {α β : Type} {R : α → β → Prop} {f : ℕ → β} {v : List α} {s : List ℕ} (h : List.Forall₂ (fun x g => R x (f g)) v s) :
    Audit.Tab R v s.length fun y => f (s.getD y 0) :=
  ⟨h.length_eq, fun i hi => by
    dsimp only; rw [List.getD_eq_getElem _ _ (h.length_eq ▸ hi)]; exact (List.forall₂_iff_get.1 h).2 i hi _⟩
/-- Each party of the side takes its points of the polynomials with the values Y. -/
theorem share_spec (h : LayoutIs l t) (hg : GroupIs g t) (v count : Usize) {b : Bool} (hb : b = decide (v.val ≠ 0)) (hc : 0 < count.val ∧ count.val ≤ 128)
    {y : Slice field.Fp} {N : ℕ} {Y : ℕ → ℕ → Fp} (hN : N ≤ 2 ^ 24) (hy : Audit.Tab IsP y.val (count.val * N) fun x => Y (x / count.val) (x % count.val))
    {given : Slice (alloc.vec.Vec U8)} {A : Party G → Bytes} (hA : Pieces t given.val A) (hs : ∀ j, (A j).length ≤ 2 ^ 40) {n : ℕ} (hn : n ≠ 2) :
    packed.desk.share g l v count y given ⦃ r => Pieces t r.val fun j => A j ++
      MoulinMajority.pack [(false, (gotAt t j n (b, false, N)).length)] fun e => ofP (fun c => givenPoint t b count.val (Y c) c j) ((gotAt t j n (b, false, N)).getD e 0) ⦄ := by
  unfold packed.desk.share
  have F := h.facts; have mx := h.max; obtain ⟨f1, f2⟩ := side_facts F b
  refine spec_bind (h.side_spec hg v) ?_
  rintro ⟨side, _⟩ ⟨es, -⟩
  dsimp only at es
  rw [← hb] at es
  set S := holders t b
  have ls : side.val.length = S.length := by simpa [placesOf] using congrArg List.length es
  have lm : side.len.val = S.length := by simpa using ls
  refine spec_bind (hg.points_spec (side_sub b) (by rw [deref_val]; exact es)) fun ps eps => spec_bind (points_numbers_spec fpLaws _) fun all ⟨ga, ea⟩ => ?_
  replace ea : all.val.map fpLaws.val = S.map fun j => (G.point j : Fp) := by
    rw [ea, deref_val, show ps.val.map (·.val) = nats ps.val from rfl, eps, numL, List.map_map]; rfl
  have la : all.val.length = S.length := by simpa using congrArg List.length ea
  set nodes : ℕ → List Fp := fun c => ((List.range count.val).map fun s => (slotAt s : Fp)) ++ (List.range t.f).map fun z =>
    (S.map fun j => (G.point j : Fp)).getD ((c + z) % S.length) 0
  set R : alloc.vec.Vec (alloc.vec.Vec field.Fp) → ℕ → Prop := fun x c => (∀ row ∈ x.val, Goods fpLaws row.val) ∧ x.val.map (·.val.map fpLaws.val) =
    S.map fun j => (List.range count.val).map fun a => weightG (nodes c) a (G.point j)
  refine spec_bind (?_ : _ ⦃ (z : group.Group × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp))) => z.1 = g ∧ Audit.Tab R z.2.val S.length id ⦄) ?_
  · unfold packed.desk.share_loop0
    refine index_loop _ (fun p (tb : alloc.vec.Vec _) => Audit.Tab R tb.val p id) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
    · intro c it it' tb hp k J
      simp only [packed.desk.share_loop0.body, k, bind_tc_ok]
      refine spec_bind (slots_spec fpLaws 0#usize count (by simp) hc.2) fun ns ⟨gn, en⟩ => ?_
      refine spec_bind (?_ : _ ⦃ (w : alloc.vec.Vec field.Fp) => Goods fpLaws w.val ∧ w.val.map fpLaws.val = nodes c.val ⦄) fun w ⟨gw, ew⟩ => ?_
      · unfold packed.desk.share_loop0_loop0
        refine index_loop _ (fun p (w : alloc.vec.Vec field.Fp) => Goods fpLaws w.val ∧ w.val.map fpLaws.val =
          ((List.range count.val).map fun s => (slotAt s : Fp)) ++ (List.range p).map fun z => (S.map fun j => (G.point j : Fp)).getD ((c.val + z) % S.length) 0)
          _ _ _ _ (by simp) ⟨gn, by simpa [List.range_eq_range'] using en⟩ ?_ ?_
        · rintro z it it' w hz k ⟨g1, e1⟩
          have := hg.f
          have lw : w.val.length = count.val + z.val := by simpa using congrArg List.length e1
          simp only [packed.desk.share_loop0_loop0.body, k, bind_tc_ok]
          step as ⟨i, ei⟩
          step as ⟨i1, ei1⟩
          have lt : i1.val < S.length := by rw [ei1, lm]; exact Nat.mod_lt _ (by omega)
          step as ⟨x, ex⟩
          step as ⟨w', ew⟩
          refine ⟨_, rfl, fun a ha => ?_, ?_⟩
          · rw [ew] at ha; exact (List.mem_append.1 ha).elim (g1 a) fun q => by rw [List.mem_singleton.1 q, ex]; exact ga _ (List.getElem_mem _)
          · rw [ew, List.map_append, e1, List.range_succ, List.map_append, List.append_assoc, ← ea, List.map_singleton, List.map_singleton,
              ← ei, ← lm, ← ei1, getD_val _ (by omega), ex]
        · rintro it it' w k ⟨g1, e1⟩
          simp only [packed.desk.share_loop0_loop0.body, k, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, g1, by rw [e1, hg.f]⟩
      have lw : w.val.length = count.val + t.f := by simpa [nodes] using congrArg List.length ew
      refine spec_bind (weights_spec fpLaws w.deref count all.deref (by rwa [deref_val]) (by rwa [deref_val]) (by rw [deref_val]; omega)) fun x hx => ?_
      rw [deref_val, deref_val, ew, ea, List.map_map] at hx
      refine spec_bind (alloc.vec.Vec.push_spec tb x (by rw [J.1]; omega)) fun tb' e => (spec_ok _).2 ⟨_, rfl, e ▸ J.push hx⟩
    · intro it it' tb k J
      simp only [packed.desk.share_loop0.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, lm ▸ J⟩
  rintro ⟨g', tb⟩ ⟨eg', T⟩
  obtain rfl : g = g' := eg'.symm
  show packed.desk.share_loop1 _ _ _ _ _ _ _ _ ⦃ _ ⦄
  unfold packed.desk.share_loop1
  set P : Party G → Bytes := fun j => MoulinMajority.pack [(false, (gotAt t j n (b, false, N)).length)] fun e =>
    ofP (fun c => givenPoint t b count.val (Y c) c j) ((gotAt t j n (b, false, N)).getD e 0)
  have ly : y.len.val / count.val = N := by simp [hy.1, Nat.mul_div_cancel_left _ hc.1]
  refine index_loop _ (fun p (z : group.Group × Slice (alloc.vec.Vec U8)) => z.1 = g ∧ Pieces t z.2.val fun j => A j ++ if j ∈ S.take p then P j else [])
    _ _ _ _ (by simp) ⟨rfl, by simpa using hA⟩ ?_ ?_
  · rintro p it it' ⟨g', testVal⟩ hp k ⟨eg', J⟩
    obtain rfl : g = g' := eg'.symm
    rw [lm] at hp
    simp only [packed.desk.share_loop1.body, k, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i3, e3⟩
    rw [ly] at e3
    refine spec_bind (?_ : _ ⦃ (z : group.Group × alloc.vec.Vec field.Fp) => z.1 = g ∧ List.Forall₂ (fun x c => IsP x (givenPoint t b count.val (Y c) c S[p.val]))
      z.2.val ((List.range N).filter fun c => t.f ≤ rank p.val c S.length) ⦄) ?_
    · unfold packed.desk.share_loop1_loop0
      refine index_loop _ (fun q (w : alloc.vec.Vec field.Fp) => List.Forall₂ (fun x c => IsP x (givenPoint t b count.val (Y c) c S[p.val]))
        w.val ((List.range q).filter fun c => t.f ≤ rank p.val c S.length)) _ _ _ _ (by simp) .nil ?_ ?_
      · intro c it it' w hc' k J
        have lw : w.val.length ≤ c.val := J.length_eq ▸ (List.length_filter_le ..).trans (by simp)
        simp only [packed.desk.share_loop1_loop0.body, k, bind_tc_ok]
        step as ⟨r, er⟩
        rw [lm] at er
        have := hg.f
        split
        · step as ⟨m, em⟩
          rw [lm] at em
          refine spec_bind (tab_vec tb m T (em ▸ Nat.mod_lt _ (by omega))) fun x ⟨gx, ex⟩ => ?_
          have lx : x.val.length = S.length := by simpa using congrArg List.length ex
          step as ⟨row, erow⟩
          have hr : row.val.map fpLaws.val = (List.range count.val).map fun a => weightG (nodes m.val) a (G.point S[p.val]) := by
            have := congrArg (·[p.val]?) ex
            simpa [erow, List.getElem?_eq_getElem (show p.val < x.val.length by omega), List.getElem?_eq_getElem hp] using this
          have b1 : count.val * c.val + count.val ≤ count.val * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          have b2 : count.val * N ≤ 128 * 2 ^ 24 := Nat.mul_le_mul hc.2 hN
          step as ⟨a2, e2⟩
          step as ⟨a3, e3'⟩
          step as ⟨a4, e4⟩
          rw [e3', Nat.mul_succ] at e4
          refine spec_bind (Audit.slice_range hy a2 a4 count.val (by omega) (by omega)) fun s hs' => ?_
          have lr : row.val.length = count.val := by simpa using congrArg List.length hr
          refine spec_bind (fp_dot_spec row.deref s (by rw [deref_val]; exact gx _ (erow ▸ List.getElem_mem _)) (tab_goods hs')
            (by rw [deref_val, lr]; omega)) fun z ⟨gz, ez⟩ => spec_bind (alloc.vec.Vec.push_spec w z (by omega)) fun w' ew =>
            (spec_ok _).2 ⟨_, rfl, ew ▸ filter_tab _ _ _ J (by simp; scalar_tac) ⟨gz, ez.trans ?_⟩⟩
          rw [give_eq F, dotOf, deref_val, lr, hs'.1, min_self, show row.val.map fpOf = _ from hr, show s.val.map fpOf = _ from tab_map hs', ← em]
          refine sum_congr rfl fun a ha => ?_
          have ha := mem_range.1 ha
          rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ (by simpa using ha)]
          simp only [List.getElem_map, List.getElem_range, e2, Nat.mul_add_div hc.1, Nat.div_eq_of_lt ha, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.add_zero]
          rfl
        · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
          rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (by simp; scalar_tac)]; simpa using J
      · intro it it' w k J
        simp only [packed.desk.share_loop1_loop0.body, k, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, e3 ▸ J⟩
    rintro ⟨g', w⟩ ⟨eg', hw⟩
    obtain rfl : g = g' := eg'.symm
    have eg : gotAt t S[p.val] n (b, false, N) = (List.range N).filter fun c => t.f ≤ rank p.val c S.length := by
      simp only [gotAt, if_neg hn]
      exact List.filter_congr fun c _ => by rw [decide_eq_decide, mem_rotate_drop (Packed.seats_nodup b) hp c t.f, not_lt]
    rw [← eg] at hw
    have tw := tab_of_forall₂ hw
    have lg : (gotAt t S[p.val] n (b, false, N)).length ≤ N := (List.length_filter_le ..).trans (by simp)
    refine spec_bind (Pₘ := fun i => i.val = placeOf t S[p.val]) ?_ fun i ei => ?_
    · step as ⟨i, ei⟩
      have := congrArg (·[p.val]?) es
      simpa [nats, placesOf, ei, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem (ls ▸ hp)] using this
    refine spec_bind (piece_put hg.sound (Packed.seats_nodup b) (side_sub b) hp J i ei) ?_
    rintro ⟨u, back⟩ ⟨eu, hb'⟩
    refine spec_bind (side_p.write_spec (s := w.deref) (z := fun e => ofP (fun c => givenPoint t b count.val (Y c) c S[p.val])
      ((gotAt t S[p.val] n (b, false, N)).getD e 0)) (by rw [deref_val]; exact (tab_iff (h := false)).1 tw) (by omega)) fun o eo => ?_
    have lo := congrArg List.length eo; have lu := congrArg List.length eu
    rw [bytes_length] at lo lu; rw [Byte.pack_length] at lo
    have := size_le_six [(false, (gotAt t S[p.val] n (b, false, N)).length)]; have := hs (holders t b)[p.val]
    refine spec_bind (extend_vec _ (fun _ => rfl) u o.deref (by rw [deref_val]; simp at *; omega)) fun u' eu' =>
      (spec_ok _).2 ⟨_, rfl, rfl, hb' u' (by rw [eu', bytes_append, deref_val, eu, eo])⟩
  · rintro it it' ⟨g', testVal⟩ k ⟨-, J⟩
    simp only [packed.desk.share_loop1.body, k, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, J.congr fun j _ => ?_⟩
    rw [lm, List.take_length]
    split
    · rfl
    · simp [Pk.gotAt_off t hn (b, false, N) ‹_›, MoulinMajority.pack, Form.size, le]
end Refine.Moulin.Packed
