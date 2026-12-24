import Refine.LargeEngine.Proof.Program
import Refine.LargeEngine.Proof.Copies
import Refine.LargeEngine.Statement.Supply
/-! # A finished plan on bits

One given and one chosen vector, and their product, for 25 holders with 5 slots. -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open Build

/-- All vectors and pools are on bits, and no key of three is read. -/
def OnBits (P : Plan) : Prop := (∀ n ∈ P.nodes.val, n.ring = .Bit) ∧ (∀ x ∈ P.pools.val, ringOf x.1 = .Bit) ∧ P.groups = false
theorem mem_vec {α : Type} {l : List α} {x : α} (h : x ∈ (vec l).val) : x ∈ l := by
  unfold vec at h; split at h <;> simp_all
/-- The part x of a call keeps a plan on bits. -/
def Stays {α : Type} (x : Makes α) : Prop := ∀ c, OnBits c.plan → OnBits (x c).2.plan
theorem Stays.bind {α β : Type} {x : Makes α} {f : α → Makes β} (h : Stays x) (k : ∀ a, Stays (f a)) : Stays (x >>= f) :=
  fun c e => k _ _ (h c e)
theorem Stays.node (k s op r) : Stays (addNode .Bit k s op r) := fun _ h =>
  ⟨fun n hn => (List.mem_append.1 (mem_vec hn)).elim (h.1 n) fun e => by rw [List.mem_singleton.1 e], h.2⟩
theorem Stays.words {code : Code} (e : ringOf code = .Bit) (k) : Stays (takeWords code k) := fun _ h => by
  refine ⟨h.1, fun x hx => ?_, h.2.2⟩
  have := mem_vec hx
  split at this
  · exact (List.mem_or_eq_of_mem_set this).elim (h.2.1 x) fun a => a ▸ e
  · exact (List.mem_append.1 this).elim (h.2.1 x) fun a => List.mem_singleton.1 a ▸ e
theorem Stays.source (s k) : Stays (source .Bit s k) :=
  .bind (fun _ h => h) fun _ => .bind (fun _ h => h) fun _ => .bind (.words rfl _) fun _ => .node _ _ _ _
theorem Stays.masks (f : ℕ → ℕ) : ∀ l : List ℕ, Stays (l.mapM fun b => Build.source .Bit .Whole (f b))
  | [] => fun _ h => h
  | b :: l => by rw [List.mapM_cons]; exact .bind (.source _ _) fun _ => .bind (masks f l) fun _ _ h => h
theorem Stays.tested (ρ : Ring) : Stays (tested ρ) := fun c h => by
  rw [Build.tested, bind_run, plan_run]
  dsimp only
  by_cases e : ∃ x ∈ c.plan.nodes.val, x.ring = ρ
  swap
  · rw [if_pos e]; exact h
  rw [if_neg (not_not.2 e)]
  obtain ⟨x, hx, rfl⟩ := e
  rw [h.1 x hx, if_neg (by simp)]
  refine (?_ : Stays _) c h
  exact .bind (.source _ _) fun _ => .bind (.source _ _) fun _ => .bind (.masks _ _) fun _ => .bind (.source _ _) fun _ =>
    .bind (.source _ _) fun _ => .bind (.words rfl _) fun _ => .bind (.source _ _) fun _ _ h => h
theorem Stays.all : ∀ l : List Ring, Stays (l.forM Build.tested)
  | [] => fun _ h => h
  | ρ :: l => .bind (.tested ρ) fun _ => all l

/-- The program. -/
def product : Form := ⟨vec [(0#usize, 1#usize)], none, none⟩
def first (t : points.Terms) : Program := (Call.given .Bit .Lanes 1).next (new t)
def second (t : points.Terms) : Program := (Call.chosen .Bit .Lanes 1 1#usize).next (first t)
def third (t : points.Terms) : Program := (Call.keep product).next (second t)

variable [W : Fact Words64] {t : points.Terms}
theorem second_eq (v : Valid t) (h : t.slots.val = 5) : second t = ⟨⟨t, vec [⟨.Bit, 1#usize, .Lanes, .Given, 0#usize⟩,
    ⟨.Bit, 1#usize, .Lanes, .Chosen 1#usize, 1#usize⟩], .new _, .new _, 2#usize, .new _, false, false⟩, false⟩ := by
  simp [second, first, Call.next, given, Build.chosen, new, bind_run, plan_run, rule, addNode, snoc, vec_val, v, h, Admits, Laned']
theorem reads (v : Valid t) (h : t.slots.val = 5) : formCount (second t).plan product = 1 ∧ Build.formRing (second t).plan product = .Bit ∧
    Build.Reads (second t).plan product False := by
  have a : formCount (second t).plan product = 1 := by
    simp [second_eq v h, formCount, product, Build.firstOf, formWires, vec_val, nodeAt]
  have b : Build.formRing (second t).plan product = .Bit := by
    simp [second_eq v h, Build.formRing, product, Build.firstOf, formWires, vec_val, nodeAt]
  refine ⟨a, b, ?_⟩
  rw [Build.Reads, a, b]
  refine ⟨by simp [second_eq v h, product, formWires, vec_val, Open, supplyOf, IsRoot, nodeAt], ?_⟩
  constructor <;> simp [second_eq v h, product, formWires, vec_val, formRound, readyOf, most, nodeAt, Has, countAt]

/-- **A finished plan** on valid terms, with a given and a chosen vector. -/
theorem planned : ∃ P, Formed P ∧ OnBits P ∧ mass P < 2 ^ 18 ∧ (P.terms.n.val = 25 ∧ Whole P.terms ∧ ∃ w, Open P w) ∧
    (∃ i < P.nodes.val.length, (nodeAt P i).op = .Given) ∧ ∃ i < P.nodes.val.length, ∃ r, (nodeAt P i).op = .Chosen r := by
  obtain ⟨t, -, ht⟩ := spec_imp_exists (Calls.Terms.new_spec 25#usize 8#usize 5#usize)
  have v := Proof.termsMet_holds t (.inl ht)
  have h : t.slots.val = 5 := ht.2.2.1
  obtain ⟨a, b, r⟩ := reads v h
  have built : Built (third t) 100 := .call _ (.call _ (.call _ (.new t 2 v le_rfl (by norm_num)) (m := 4) (by simp [Call.cost]) (by norm_num))
    (m := 6) (by simp [Call.cost]) (by norm_num)) (by simp only [Call.cost, a]; simp [product, vec_val, starSize]) (by norm_num)
  have good : (third t).refused = false ∧ (third t).plan.steps.val ≠ [] := by
    have p : product.star = none := rfl
    simp only [third, Call.next, keep, bind_run, plan_run, pure_run, a, rule, takeWords, addNode, addStep, r, p]
    simp [second_eq v h, snoc, vec_val]
  have bits : OnBits (third t).plan := by
    have : OnBits (second t).plan := by simp [second_eq v h, OnBits, vec_val]
    rw [third, Call.next, keep, bind_run, plan_run]
    dsimp only
    rw [b]
    refine (?_ : Stays _) _ this
    exact .bind (fun _ h => h) fun _ => .bind (.words (by split <;> rfl) _) fun _ => .bind (.node _ _ _ _) fun _ =>
      .bind (fun _ h => h) fun _ _ h => h
  obtain ⟨P, hP, bits, small⟩ : ∃ P ∈ finish (third t), OnBits P ∧ mass P < 2 ^ 18 := by
    refine ⟨_, by rw [finish, if_pos good, Option.mem_def], Stays.all _ _ bits, ?_⟩
    obtain ⟨m1, -, hs, sh⟩ := built_facts built
    obtain ⟨d, -, hd, k⟩ := spec_imp_exists (finish_loop_eq (c := third t) (.start (sh good.1) hs.tests) (by omega))
    have := k.mass
    have b : OnBits d.plan := hd ▸ Stays.all _ _ bits
    rw [show [Ring.Bit, .Small, .Wide, .Q, .Huge] = [Ring.Bit, .Small, .Wide, .Q] ++ [.Huge] from rfl, forM_snoc, ← hd,
      tested_skip fun ⟨x, hx, e⟩ => by simp [b.1 x hx] at e]
    simp only [List.length_cons, List.length_nil] at this ⊢
    omega
  obtain ⟨f, ⟨e, ⟨l, el⟩, -, op⟩, -⟩ := ((closes_holds W.out).2 _ _ built).2 P hP
  have nodes : (third t).plan.terms = t ∧ ∃ x, (third t).plan.nodes.val =
      [⟨.Bit, 1#usize, .Lanes, .Given, 0#usize⟩, ⟨.Bit, 1#usize, .Lanes, .Chosen 1#usize, 1#usize⟩, x] := by
    simp only [third, Call.next, keep, bind_run, plan_run, pure_run, rule, takeWords, addNode, addStep]
    simp [second_eq v h, snoc, vec_val]
  obtain ⟨e', x, ex⟩ := nodes
  have zero : Open (third t).plan 0#usize := by simp [Open, supplyOf, IsRoot, nodeAt, ex, (built_facts built).2.2.1.tests]
  rw [ex] at el
  refine ⟨_, f, bits, small, by rw [e, e']; exact ⟨ht.1, ht.2.2.2, _, op _ zero⟩, ⟨0, ?_⟩, 1, ?_⟩ <;>
    simp [nodeAt, ← el]

end Refine.LargeEngine.Reached
