import OracleKit.SlipDefs
import OracleKit.Examples
/-! The halting rule on a small run. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] (a : X)

theorem views_zero {M C : Type} {n T : ℕ} [Fintype M] (H' : X → Y) (P : Prog X Y M C n T) (V c) :
    P.views H' (fun _ _ _ => 0) V c = 0 := by simpa using P.views_sum (H' := H') (∅ : Finset Unit) 0 0 V c
theorem slip_halts : Halts (· = none) (slip a False : One X Y) (slip a True) :=
  .step _ fun _ => .step _ fun _ => .step _ fun _ => .step _ fun x => by
    show Halts _ (@ite _ _ (_) _ _) (@ite _ _ (_) _ _)
    rw [if_neg And.left]
    split_ifs
    exacts [.halt _ rfl, .step _ fun _ => .stop]
theorem slip_all {q : Cfg X Y Unit (Option Y) 1 1 → Op X Y Unit (Option Y) 1 1 → Prop} (h1 : q .start (.close {a}))
    (h2 : ∀ c, c.cl = {a} → c.coined = 0 → q c (.call a)) (h3 : ∀ c l, c.coined = 0 → q c (.note l))
    (h4 : ∀ c, c.coined = 0 → q c (.draw (@unif X _ ⟨a⟩))) (h5 : ∀ c x, c.cl = {a} → c.coined = 0 → x ≠ a → q c (askAt x)) :
    (slip a True : One X Y).All q .start :=
  ⟨h1, fun _ => ⟨h2 _ (empty_union _) rfl, fun _ => ⟨h3 _ _ rfl, fun _ => ⟨h4 _ rfl, fun x : X => by
    show Prog.All q (@ite _ _ (_) _ _) _
    split_ifs with k
    · exact ⟨h3 _ _ (add_zero _), fun _ => trivial⟩
    · exact ⟨h5 _ _ (by simp [Cfg.next, Op.draw, Cfg.start]) (add_zero _) fun e => k ⟨trivial, e⟩, fun _ => trivial⟩⟩⟩⟩⟩
theorem slip_misses : (slip a True : One X Y).Misses fun _ => False :=
  slip_all a (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id)
    fun c x k _ ne _ _ _ _ _ ⟨_, _, y, m, e⟩ => ne (by
      rw [k] at m; exact (Option.some.inj e).trans (mem_singleton.1 (mem_sdiff.1 m).1))
theorem slip_eval : (slip a False : One X Y).alpha = 1 / Fintype.card X ∧
    (slip a True : One X Y).prR (fun l _ _ => l = none) = 1 / Fintype.card X := by
  have s : ∀ (f : Cfg X Y Unit (Option Y) 1 1 → Op X Y Unit (Option Y) 1 1 → ℝ) g (p : Prop) [Decidable p] (P Q : One X Y) c,
      (if p then P else Q).sum f g c = if p then P.sum f g c else Q.sum f g c := fun _ _ _ _ _ _ _ => by split_ifs <;> rfl
  constructor <;>
    simp only [slip, Prog.prR, Prog.alpha, Prog.leaves, Prog.nodes, Prog.sum, Op.seq, callAt, Op.draw, true_and, false_and, if_false,
      s, askAt, Fintype.sum_bool, Cfg.next, Op.kraus, smul_ite, smul_zero,
      apply_ite (wt _), wt_smul] <;> run_it
  simp [wt]
theorem slip_bound (E : Option Y → St Y Unit 1 1 → (X → Y) → Prop) :
    |(slip a False : One X Y).prL E - (slip a False : One X Y).prR E| ≤ 1 / Fintype.card X := by
  have near := k3_party (slip a True : One X Y) (who := fun _ => False) (r := fun _ => 0) (D := 0) (N := 1) (p := 0)
    (slip_all a ⟨nofun, nofun⟩ (fun c k _ => ⟨fun _ e => by cases e; simp [k], nofun⟩) (fun _ _ _ => ⟨nofun, nofun⟩)
      (fun _ _ => ⟨nofun, nofun⟩) fun _ _ _ _ _ => ⟨nofun, nofun⟩)
    (Prog.All.mono (fun _ _ _ => ⟨fun _ => le_rfl, fun _ => False.elim⟩) (Prog.all_true _ _)) (slip_misses a)
    (slip_all a (fun _ _ => zero_lt_one) (fun _ _ _ => nofun) (fun _ _ _ => nofun) (fun _ _ => nofun) fun _ _ _ _ _ => nofun)
    (paid_of_coined _ le_rfl (slip_all a (fun _ => le_rfl) (fun _ _ k _ => k.le) (fun _ _ k _ => k.le)
      (fun _ k _ => ((add_zero _).trans k).le) fun _ _ _ k _ _ => k.le)) le_rfl
  have b : (slip a True : One X Y).beta 0 = 0 := beta_zero _
    (slip_all a (fun _ _ _ => rfl) (fun _ _ _ => nofun) (fun _ _ _ => nofun) (fun _ _ => nofun) fun _ _ _ _ _ => nofun)
  have := (halting (slip_halts a) (slip_halts a) near E).1
  simpa [b, (slip_eval a).2] using this

end OracleKit
