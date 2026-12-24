import Common.KeyOnly.Proof.Bare
/-! # The game at a bare `μ` can be won -/
noncomputable section
namespace Common.KeyOnly.Witness
open Classical Function
theorem assoc {Q α β γ : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- A forger on messages names the digest of its message. -/
def fromMessage (B : Public → P (Bytes × Sig)) (k : Public) : P (Dig × Sig) := do
  let a ← B k; let t ← call k.pk.encode; let o ← call (take 64 t ++ a.1)
  pure (fun i => o (Fin.castLE (by norm_num) i), a.2)
theorem take_eq (o : Out) : List.ofFn (fun i : Fin 64 => o (Fin.castLE (by norm_num) i)) = take 64 o := by
  apply List.ext_getElem
  · rw [take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl
  · intro i h1 h2; simp only [take, List.getElem_take, List.getElem_ofFn]; rfl
/-- It wins at that digest exactly as often as in the stock key-only game. -/
theorem digest_wins (χ : PMF Pair) (B : Public → P (Bytes × Sig)) :
    Pr (atMu χ (fromMessage B)) = World.rom.nma true χ 55 B := by
  rw [← forged_eq]
  refine congrArg Pr (congrArg (Prog.bind _) (funext fun k => ?_))
  refine (assoc (B k.pub) _ _).trans (congrArg (Prog.bind _) (funext fun a => ?_))
  refine congrArg (Prog.ask _) (funext fun t => congrArg (Prog.ask _) (funext fun o => ?_))
  exact congrArg (fun mu => acceptsAt call k.pub.pk mu a.2) (take_eq o)
end Common.KeyOnly.Witness
