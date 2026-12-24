import MoulinMajority.Witness.Bytes.OddWhole
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
open Common.Hop (fixed_bind fixed_pure fixed_map)
variable {G : Setup} (k : Kit G) (level : ℕ)

abbrev reΓ := (approvalLayer k fun o : End G => tested o.1).comp (game k level)

def reGt (g : (z : (whole k level).Z) → (whole k level).V z) : (y : Empty ⊕ (reΓ k level).Z) → Two Nothing (reΓ k level).V y :=
  fun | .inl e => e.elim | .inr z => g z

theorem re_raise (g : (z : (whole k level).Z) → (whole k level).V z) {β : Type}
    (p : Prog (Empty ⊕ (reΓ k level).Z) (Two Nothing (reΓ k level).V) β) : fixed g (raise p) = fixed (reGt k level g) p :=
  Linking.Mch.fixed_via _ _ _ (fun y => by rcases y with e | z; exact e.elim; rfl) p

def reOra (g : (z : (whole k level).Z) → (whole k level).V z) (z : Ora) : z.Ans := g (.inr (.inl (.inr (.inr z))))

theorem re_gamma (g : (z : (whole k level).Z) → (whole k level).V z) (w : Win) (acc : Option (Account G)) (flag : Bool)
    (d : Hosts G) (s : (game k level).σ) :
    fixed (reGt k level g) ((reΓ k level).last (.inl w, acc, flag) (d, s)) =
      (fixed (reOra k level g) (lost level ((.inl w, acc, flag), (true, w), d) s.1.2.2.2)).map
        fun b => b || decide (ByteMove.Unequal s.1.1 s.2.1 ∨ ¬ ByteMove.Matches s.1.1 (s.1.2.2.2.stored.map fun y => (y.1, y.2.1))) := by
  show fixed _ (right ((game k level).last ((.inl w, acc, flag), (true, w), d) s)) = _
  refine (od_fixed_right _ _).trans ?_
  exact Split.game_fixed k _ (lost level) _ _

def ReTame (g : (z : (whole k level).Z) → (whole k level).V z) : Prop := ∀ z, ¬ Odd k level z (g (.inr z))

theorem re_last (g : (z : (whole k level).Z) → (whole k level).V z) (hg : ReTame k level g) (w : Win)
    (acc : Option (Account G)) (flag : Bool) (σ : (whole k level).σ)
    (hl : ∀ a ∈ σ.2, ∀ z y, a = ⟨.inr z, y⟩ → ¬ Odd k level z y) :
    fixed g (raise ((whole k level).last (.inl w, acc, flag) σ)) =
      (fixed (reOra k level g) (lost level ((.inl w, acc, flag), (true, w), σ.1.1) σ.1.2.1.2.2.2)).map fun b =>
        flag || (b || decide (ByteMove.Unequal σ.1.2.1.1 σ.1.2.2.1 ∨
          ¬ ByteMove.Matches σ.1.2.1.1 (σ.1.2.1.2.2.2.stored.map fun y => (y.1, y.2.1)))) := by
  refine (congrArg (fixed g) ((Hop.tools.plays.1 _ _ _).1 _)).trans ?_
  refine (od_logged g _ _ ?_ _ _).trans ?_
  · intro c l z
    rcases z with e | z
    · exact e.elim
    · have := hg z
      refine decide_eq_decide.2 ⟨fun h => h.imp_right fun ⟨a, ha, hm⟩ => ?_,
        fun h => h.imp_right fun ⟨a, ha, hm⟩ => ⟨a, List.mem_cons_of_mem _ ha, hm⟩⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact (this hm).elim
      · exact ⟨a, ha, hm⟩
  refine (congrArg (PMF.map _) ((re_raise k level g _).trans ((fixed_map ..).trans
    (congrArg (PMF.map _) (re_gamma k level g w acc flag σ.1.1 σ.1.2))))).trans ?_
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp]
  have hn : ¬ ∃ a ∈ σ.2, match a with | ⟨.inr z, y⟩ => Odd k level z y | _ => False := by
    rintro ⟨⟨z', y⟩, ha, hm⟩
    rcases z' with e | z
    · exact hm
    · exact hl _ ha z y rfl hm
  simp
  intro x y hm hodd
  exact absurd ⟨⟨x, y⟩, hm, hodd⟩ hn

theorem re_says (g : (z : (whole k level).Z) → (whole k level).V z) (hg : ReTame k level g) (w : Win)
    (acc : Option (Account G)) (flag : Bool) (σ : (whole k level).σ)
    (hl : ∀ a ∈ σ.2, ∀ z y, a = ⟨.inr z, y⟩ → ¬ Odd k level z y) (b : Bool) :
    Says (whole k level) g (.inl w, acc, flag) σ b ↔
      (fixed (reOra k level g) (lost level ((.inl w, acc, flag), (true, w), σ.1.1) σ.1.2.1.2.2.2)).map (fun c =>
        flag || (c || decide (ByteMove.Unequal σ.1.2.1.1 σ.1.2.2.1 ∨
          ¬ ByteMove.Matches σ.1.2.1.1 (σ.1.2.1.2.2.2.stored.map fun y => (y.1, y.2.1))))) = PMF.pure b := by
  unfold Says
  rw [re_last k level g hg w acc flag σ hl]
end MoulinMajority.OnBytes.Witness
