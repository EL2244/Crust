import MoulinUnaided.Proof.Whole.Flat.PathOverStart
open Common MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Even
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Nothing)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

variable {B : Stack G It Pad Share Long σ₀ R} {π : Site B α n}
theorem Site.rows_at (π : Site B α n) (born z) : (π.rows born z).2.lines π.l = z := Function.update_self ..
theorem new_asks {x o} {f : π.Λ.V o → R x} {t : π.new.σ} (h : B.free x = true)
    (e : π.Λ.host 0 x (t.2.2.2.1.2.lines 0).2 = .ask (.inr o) fun v => .ret (f v, (t.2.2.2.1.2.lines 0).2)) :
    π.new.host (.ora (.free x)) t = .ask (.inr (.inl o)) fun v => .ret (some (some (f v)), t) := by
  obtain ⟨d, u, m, ⟨p, a⟩, v⟩ := t
  have low : π.Δ.host (.free x) (p, a) = .ask (.inr o) fun v => .ret (some (f v), p, a) := by
    show _ <$> _ <$> (ofCoins (layer (π.A p) B π.nb (.free x) (a.lines 0).1)).serve (π.Λ.host 0) (a.lines 0).2 = _
    rw [layer, if_pos h]
    show _ <$> _ <$> (π.Λ.host 0 x (a.lines 0).2).bind _ = _
    rw [e]
    exact congrArg (Prog.ask _) (funext fun v => congrArg (fun l => Prog.ret (some (f v), p, ({ a with lines := l } :
      Stay.All G It π.Λ))) (Function.update_eq_self _ _))
  show _ <$> (ofCoins (OnHosts.layer π.K _ true _ _ (.ora (Lines.Call.free x)) u)).serve _ _ = _
  rw [OnHosts.layer, if_pos (by exact h)]
  show _ <$> Prog.bind (_ <$> OnHosts.inside π.Δ (π.Δ.host (.free x) (p, a))) _ = _
  rw [low]
  rfl
end MoulinUnaided.Whole.DigestLayer.Lines.Even
