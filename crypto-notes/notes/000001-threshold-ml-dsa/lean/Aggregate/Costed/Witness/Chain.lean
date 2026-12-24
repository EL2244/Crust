import Aggregate.Costed.Proof.Descent
import Aggregate.Witness.Games
/-! Controls for the descent on programs. In a chain of two nodes a short program wins at depth 1. If the lower node
exists, the premises hold with no error. If it does not, they fail there for each growth of cost. If the lower node is long, the
growth must pay for it. -/
noncomputable section
namespace Aggregate.Witness
open Classical Common Descent Cost Costed
open Cost.Data (code)

local instance : Data Empty := ⟨Empty.elim⟩
/-- Node `n` has one child, of level `n`. Node 1 passes, and node 0 passes if `c` holds. -/
abbrev chain (c : Prop) : Descent.Shape := ⟨Unit, ℕ, ℕ, id, fun n => [n], fun n => n = 1 ∨ c ∧ n = 0, ⊤, ⊤, ⊤, fun _ _ => true, ⊤⟩
@[inherit_doc chain] abbrev plainForm := form True (unif Bool) ⊤ ⊤
@[inherit_doc chain] abbrev numbers (c : Prop) : Format plainForm (chain c) Unit :=
  { Said := ℕ, Words := Unit, move n := ((), n, n), lose := ((), 2, 2), serves _ _ := c, reads _ := []
    next j _ _ _ y := if y.1 = j + 1 then j else y.1, fee := 0, room := 2, long := 2 }
/-- The format is lawful, and a program of cost 8 wins at depth 1. The premises hold with no error exactly if `c` does. -/
def CostedControls (c : Prop) : Prop := ∀ run,
  (numbers c).Lawful run ∧ (numbers c).value run 1 8 = 1 ∧ ((∃ grow, (numbers c).Premises run grow 0 0 0 1) ↔ c)

theorem constant {c : Prop} {α : Type} [Data α] [Nonempty α] (hi : Function.Injective (code : α → Val)) (a : α) (k : Code)
    (m n : ℕ) (hk : ∀ v, run (numbers c).library k v = .ret (code a, m)) (hn : 1 + m + (code a).size ≤ n)
    (E : plainForm.Held × Option α → Prop) (hE : ∀ h, E (h, some a)) :
    wp (challenge ((numbers c).player α ⟨.num 0, k, n⟩)) (fun r => ind (E r)) = 1 := by
  simp only [challenge, Format.player, Format.exec, aside, link, hk, run, bind_eq, pure_eq, map_eq, wp_ret, sample_bind,
    wp_draw, serve_ret, Lazy.Proof.via_ret, ret_bind]
  rw [show Nat.size 0 + 1 = 1 from rfl]
  have yes : Codes α (code a) := ⟨a, rfl⟩
  simp only [hn, yes, and_self, if_true, Costed.Proof.decode_code hi, ind_true (hE _), mul_one, PMF.tsum_coe]

theorem costedControls (c : Prop) : CostedControls c := by
  intro run
  have nat : Function.Injective (code : ℕ → Val) := fun _ _ h => Val.num.inj h
  have both : Function.Injective (code : ℕ × Unit → Val) := fun _ _ h => Prod.ext (nat (Val.pair.inj h).1) rfl
  have law : (numbers c).Lawful run := by
    refine ⟨⟨?_, ?_, fun _ _ _ => rfl, both⟩, fun _ _ _ => le_rfl, fun _ => le_rfl, by simp,
      fun j h ((n, _) : ℕ × Unit) T _ ⟨⟨⟨rel, _, _, _, lv, _⟩, _⟩, sv⟩ => ?_⟩
    · rintro (⟨⟨⟩⟩ | _) (⟨⟨⟩⟩ | _) -; rfl
    · rintro (_ | _) (_ | _) h <;> first | rfl | cases h
    · have rel : n = 1 ∨ c ∧ n = 0 := rel
      have lv : n ≤ j + 1 := lv
      have sv : n = j + 1 → c := sv
      refine ⟨⟨show (if n = j + 1 then j else n) = 1 ∨ c ∧ (if n = j + 1 then j else n) = 0 from ?_, trivial, trivial,
        List.mem_singleton.2 rfl, show (if n = j + 1 then j else n) ≤ j by split_ifs <;> omega, rfl⟩,
        Nat.succ_le_succ (Nat.size_le_size (show (if n = j + 1 then j else n) ≤ 1 by split_ifs <;> omega))⟩
      split_ifs with e
      exacts [.inr ⟨sv e, by omega⟩, rel]
  have wins : (numbers c).value run 1 8 = 1 := by
    refine le_antisymm (Real.iSup_le (fun _ => Costed.Proof.pr_le_one _ _) zero_le_one) (le_trans (le_of_eq ?_)
      (Costed.Proof.le_value _ run (P := ⟨.num 0, .num 1, 5⟩) (by decide)))
    rw [Costed.Proof.law_eq (numbers c) run]
    exact (congrArg ENNReal.toReal (constant (c := c) nat 1 (.num 1) 2 5 (fun _ => rfl) (by decide)
      (fun r => Win _ 1 (out run r.1 (r.2.elim (numbers c).lose (numbers c).move))) fun _ =>
      ⟨.inl rfl, trivial, trivial, List.mem_singleton.2 rfl, le_rfl, rfl⟩)).symm
  refine ⟨law, wins, fun ⟨grow, hp⟩ => by_contra fun hc => ?_, fun hc => ⟨fun _ => 20, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩,
    fun j hj => ⟨fun g P _ => ?_, fun g P _ => ⟨⟨.num 0, .pair (.num 1) (.num 0), 10⟩, show _ ≤ 20 by decide, ?_⟩⟩⟩⟩
  · have bd := Costed.Proof.descends _ run law grow 0 0 0 1 8 hp
    have none (g) : (numbers c).value run 0 g = 0 := le_antisymm (Real.iSup_le (fun P => (Descent.Proof.pr_mono _
      (F := fun _ => False) fun o ⟨rel, _, _, mem, lv, _⟩ => by
        rcases rel with e | ⟨h, -⟩
        exacts [by rw [List.mem_singleton.1 mem, e] at lv; exact Nat.not_succ_le_zero 0 lv, hc h]).trans (by simp [pr])) le_rfl) (Costed.Proof.value_nonneg _ _ _ _)
    simp [Format.bound, none, wins] at bd
    linarith
  · exact (Descent.Proof.pr_mono _ (F := fun _ => False) fun o h => h.2.2 trivial).trans (by simp [pr])
  · obtain rfl : j = 0 := by omega
    rw [Descent.Proof.pr_law, constant both (1, ()) _ 4 10 (fun _ => rfl) (by decide) _ fun _ => ⟨_, rfl,
      ⟨⟨.inl rfl, trivial, trivial, List.mem_singleton.2 rfl, le_rfl, rfl⟩, fun _ => trivial⟩, fun _ => hc⟩]
    simpa using Costed.Proof.pr_le_one _ _
/-- Node 0 has a child of level 1, and node `2^N` opens it. -/
abbrev far (N : ℕ) : Descent.Shape :=
  ⟨Unit, ℕ, ℕ, fun n => if n = 0 then 1 else 0, fun n => [n], fun n => n = 0 ∨ n = 2 ^ N, ⊤, ⊤, ⊤, fun _ _ => true, ⊤⟩
@[inherit_doc far] abbrev longer (N : ℕ) : Format plainForm (far N) Unit :=
  { Said := ℕ, Words := ℕ, move n := ((), n, n), lose := ((), 2 ^ N + 1, 2 ^ N + 1), serves _ w := w = 2 ^ N, reads _ := []
    next _ _ _ _ _ := 2 ^ N, fee := 0, room := 2, long := N + 2 }
/-- Cost binds: no growth below `N` meets the premise with no error. -/
theorem costBinds (N : ℕ) (run) (grow : ℕ → ℕ) (hk : (longer N).Knows run grow 0 0 0) : N < grow 8 := by
  have nat : Function.Injective (code : ℕ → Val) := fun _ _ h => Val.num.inj h
  have both : Function.Injective (code : ℕ × ℕ → Val) := fun _ _ h => Prod.ext (nat (Val.pair.inj h).1) (nat (Val.pair.inj h).2)
  obtain ⟨E, hE, le⟩ := hk 8 ⟨.num 0, .num 0, 5⟩ (by decide)
  by_contra small
  have zero : pr (Env.closed.law (challenge ((longer N).player ((longer N).Said × (longer N).Words) E))) (fun r => ∃ y ∈ r.2, (longer N).Served run 0 r.1 y) = 0 := by
    rw [Descent.Proof.pr_law]
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_antisymm ?_ bot_le))
    simp only [challenge, Format.player, bind_eq, pure_eq, map_eq, wp_bind, wp_ret, sample_bind, wp_draw, serve_bind, serve_ret]
    refine (wp_mono _ fun n => mean_le _ fun z _ => mean_le _ fun s _ => ((wp_mono _ fun r => le_of_eq (ind_false ?_)).trans (wp_const _ 0).le)).trans (wp_const _ 0).le
    rintro ⟨⟨a, w⟩, hy, ⟨⟨rel, -⟩, -⟩, sv⟩
    split_ifs at hy with ok
    · obtain ⟨⟨a', w'⟩, e⟩ := ok.2
      have sz := ok.1
      rw [← e] at hy sz
      rw [Costed.Proof.decode_code both] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hy)
      have sz : _ + (a'.size + 1 + (w'.size + 1) + 1) ≤ E.steps := sz
      have rel : a' = 0 ∨ a' = 2 ^ N := rel
      have sv : (if a' = 0 then 1 else 0) = 0 + 1 → w' = 2 ^ N := sv
      have p := Nat.size_pow (n := N)
      unfold Program.cost at hE
      rcases rel with e | e
      · have := sv (by simp [e]); subst this; omega
      · subst e; omega
    · cases hy
  have one : pr (((longer N).programs run).law ⟨.num 0, .num 0, 5⟩) (Accepted _ 0) = 1 := by
    rw [Costed.Proof.law_eq (longer N) run]
    have yes : Codes ℕ (.num 0) := ⟨0, rfl⟩
    have d : (decode (.num 0) : ℕ) = 0 := Costed.Proof.decode_code nat 0
    have acc (h) : Accepted (far N) 0 (out run h ((), 0, 0)) := ⟨⟨.inl rfl, trivial, trivial, List.mem_singleton.2 rfl, le_rfl, rfl⟩, fun _ => trivial⟩
    simp only [challenge, Format.player, Format.exec, aside, link, Cost.run, bind_eq, pure_eq, map_eq, wp_ret, sample_bind,
      wp_draw, serve_ret, Lazy.Proof.via_ret, ret_bind, Nat.size_zero, Val.size]
    simp only [show 0 + 1 + (0 + 1) + (0 + 1) ≤ 5 from by decide, yes, d, and_self, if_true, Option.elim_some, ind_true (acc _), mul_one, PMF.tsum_coe, ENNReal.toReal_one]
  rw [zero, one] at le
  norm_num at le
end Aggregate.Witness
