import Rime.Estimates.Repair.Proof.MoveSeedCount
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} [M : Caps]
abbrev may (G : Setting) : Hand G → Use G → Prop := fun _ _ => True
abbrev KCall (G : Setting) := Keyed.Call Key (may G)
abbrev KReply (G : Setting) : KCall G → Type := Keyed.Call.Reply (Use.Ans G) (may G)
omit M in
abbrev Rest.Ans (z : Rest T) : Type := z.1.Ans
abbrev Mixed (T : Signer G) := Prog (KCall G ⊕ Rest T) (Two (KReply G) Rest.Ans)
def att : (z : Ora T) → Mixed T z.Ans := parted (fun k u => call (Sum.inl (Keyed.Call.ask k u))) fun z => call (Sum.inr z)
def hon (h : Home G) : (z : Ora T) → Mixed T z.Ans :=
  match hand h with
  | some a => parted (fun _ u => call (Sum.inl (Keyed.Call.eval a u trivial))) fun z => call (Sum.inr z)
  | none => parted (fun _ u => call (Sum.inl (Keyed.Call.ask 0 u))) fun z => call (Sum.inr z)
def toKeyed (T : Signer G) (c : Win) :
    Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Unit (KReply G) Bool where
  σ := State T
  Z := Rest T
  V := Rest.Ans
  ν z := z.1.law
  first _ := do
    let xi ← each G.n fun i => if Honest i then some <$> hon (T := T) (.inl i) (.h (.identity 0)) else pure none
    let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
    pure (vk, start₀ vk)
  host x s := (answer x (prep x s)).via (if x.isOra then att else hon (homeOf s x))
  last f s := (ending T c f s).via att
theorem cost_att (z : Ora T) : Still.Keygen.Cost (att z) 1 := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> exact Still.Keygen.cost_call _
theorem cost_hon (h : Home G) (z : Ora T) : Still.Keygen.Cost (hon h z) 1 := by
  unfold hon
  cases hand h <;> rcases z with x | _ | _ | _ <;> (try cases x) <;> exact Still.Keygen.cost_call _
theorem keyed_profile (c : Win) : (toKeyed T c).Profile Call.isOra (· matches .ask ..) fun k => max k 1 := by
  intro x s o
  cases x
  case ora z =>
    refine ⟨att z, (Hop.via_map ..).trans (congrArg _ (Keygen.via_call ..)), fun k => ?_⟩
    rcases z with x | _ | _ | _ <;> (try cases x) <;>
      first | exact weigh_side _ (le_max_right _ _) | exact weigh_below rfl (le_max_left _ _)
  all_goals cases o
theorem keyed_steps {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Still.Keygen.Fit T C' ld w) (c : Win) (m) :
    (toKeyed T c).Steps Call.isOra m (fun _ => True) (Keygen.work G w) := by
  have nw := Still.Keygen.n_le (G := G)
  have big : 100 * (G.width + 1) ^ 2 + w + 1 ≤ Keygen.work G w := by
    have hA : 1 ≤ (G.width + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hB : w ≤ (2 * (G.n * (G.n + 1)) + 8) * (G.n * (G.n + 1) + w) := by nlinarith [Nat.zero_le (G.n * (G.n + 1))]
    simp only [Keygen.work, Still.Keygen.work]; nlinarith [hA, hB]
  refine ⟨fun _ => spends_of (Still.Keygen.Cost.any ?_ m) (leaves_true _),
    fun x s _ _ => spends_of (Still.Keygen.Cost.any ?_ m) (leaves_true _), fun a s _ => Still.Keygen.Cost.any ?_ m⟩
  · refine (Still.Keygen.cost_bind (Still.Keygen.cost_each fun _ => Still.Keygen.cost_ite
      (Still.Keygen.cost_map _ (cost_hon ..)) (Still.Keygen.cost_pure _)) fun _ => Still.Keygen.cost_pure _).le ?_
    simp only [Nat.max_zero, Nat.mul_one, Nat.add_zero]; nlinarith
  · refine (Still.Keygen.cost_via (k := 1) (cost_answer fit x _) fun z => ?_).le (by nlinarith)
    split_ifs
    exact cost_hon _ z
  · exact (Still.Keygen.cost_via (cost_ending ..) cost_att).le (by nlinarith)
end Rime.Estimates.Repair.Moves.Seed
