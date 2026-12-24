import LedgerRules.DeviceSigner
import LedgerRules.LiveBorn
/-! signD refines sign, and agrees with it on built plans. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {E : Env W}
theorem signD_sub {sd q r} (h : signD o P sd q = some r) : sign o P box (fun _ => SReq.plain) sd q = some r := (Option.filter_eq_some_iff.1 h).1
theorem signD_one {sd} {q : SReq W} (h : q.one o P = true) : signD o P sd q = sign o P box (fun _ => SReq.plain) sd q := by
  unfold signD; rw [h]; cases sign o P box (fun _ => SReq.plain) sd q <;> rfl
theorem Built.one {Au ks nk x q c p all f rg} (hP : P.Ok) (b : Built o P Au ks nk x q c p all f rg) : p.q.one o P = true := by
  have d := b.disp hP
  simp only [SReq.one, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨b.ok.lo, by simp [SReq.hi, b.ok.lo, b.ok.lenAs]⟩, d.2.2.2.2.1.trans b.hd.1.symm⟩, d.2.1⟩
theorem part_one (hP : P.Ok) {p dk ch q co pl y} (h : (core o P Hs low).part (ksOf o E p) dk ch q co = some (pl, y))
    (pk : ∀ y ∈ q.ins, y.2.pk = (ksOf o E p y.1).pk o P) {pl' l ord} (j : (core o P Hs low).join pl l ord = some pl') : pl'.q.one o P = true :=
  let ⟨_, _, b⟩ := part_built hP h pk (.inr ⟨_, _, j⟩); b.one hP
end LedgerRules.ChainCircuits
