import MoulinCores.Witness.Engine.Honest.Plan

/-! # Rules for results that all meet a condition, or of which one does -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Function Classical
variable {all : Bool} {α β σ ι Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}

namespace Meet
theorem mono {l : PMF α} {Φ Ψ : α → Prop} (m : Meet all l Φ) (i : ∀ a ∈ l.support, Φ a → Ψ a) : Meet all l Ψ := by
  cases all
  · obtain ⟨a, ha, e⟩ := m; exact ⟨a, ha, i a ha e⟩
  · exact fun a ha => i a ha (m a ha)
theorem of_all {l : PMF α} {Φ : α → Prop} (m : ∀ a ∈ l.support, Φ a) : Meet all l Φ := by
  cases all
  · obtain ⟨a, ha⟩ := l.support_nonempty; exact ⟨a, ha, m a ha⟩
  · exact m
theorem pure {a : α} {Φ : α → Prop} (e : Φ a) : Meet all (.pure a) Φ := of_all fun _ ha => (PMF.mem_support_pure_iff ..).1 ha ▸ e
theorem bind {l : PMF α} {f : α → PMF β} {Ψ : β → Prop} (m : Meet all l fun a => Meet all (f a) Ψ) : Meet all (l.bind f) Ψ := by
  cases all
  · obtain ⟨a, ha, b, hb, e⟩ := m; exact ⟨b, (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hb⟩, e⟩
  · intro b hb; obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact m a ha b hb
theorem map {l : PMF α} {f : α → β} {Ψ : β → Prop} (m : Meet all l fun a => Ψ (f a)) : Meet all (l.map f) Ψ :=
  bind (m.mono fun _ _ => pure)
/-- All results meet `Φ`, and one of them also meets `Ψ`. -/
theorem pick {l : PMF α} {Φ : α → Prop} {Ψ : α → Prop} (m : ∀ a ∈ l.support, Φ a) (e : all = false → ∃ a ∈ l.support, Ψ a) :
    Meet all l fun a => Φ a ∧ (all = false → Ψ a) := by
  cases all
  · obtain ⟨a, ha, x⟩ := e rfl; exact ⟨a, ha, m a ha, fun _ => x⟩
  · exact fun a ha => ⟨m a ha, nofun⟩
theorem seq {m : Prog Q R α} {f : α → Prog Q R β} {s : σ} {Φ : α × σ → Prop} {Ψ : β × σ → Prop} (a : Meet all (lawWith h m s) Φ)
    (b : ∀ r, Φ r → Meet all (lawWith h (f r.1) r.2) Ψ) : Meet all (lawWith h (m >>= f) s) Ψ := by
  rw [lawWith_seq]; exact bind (a.mono fun r _ => b r)
theorem ret {a : α} {s : σ} {Φ : α × σ → Prop} (e : Φ (a, s)) : Meet all (lawWith h (Pure.pure a) s) Φ := pure e
theorem call {x : Q} {s : σ} {Φ : R x × σ → Prop} (e : Meet all (h x s) Φ) : Meet all (lawWith h (Common.call x) s) Φ := by rwa [lawWith_call]
theorem fmap {m : Prog Q R α} {f : α → β} {s : σ} {Ψ : β × σ → Prop} (a : Meet all (lawWith h m s) fun r => Ψ (f r.1, r.2)) :
    Meet all (lawWith h (f <$> m) s) Ψ := a.seq fun _ => ret
theorem foldlM {f : β → ι → Prog Q R β} {Inv : List ι → β → σ → Prop} (l done : List ι)
    (step : ∀ d j rest b s, done ++ l = d ++ j :: rest → Inv d b s → Meet all (lawWith h (f b j) s) fun r => Inv (d ++ [j]) r.1 r.2)
    {b : β} {s : σ} (i : Inv done b s) : Meet all (lawWith h (l.foldlM f b) s) fun r => Inv (done ++ l) r.1 r.2 := by
  induction l generalizing done b s with
  | nil => exact ret (by simpa using i)
  | cons j l ih =>
    rw [List.foldlM_cons]
    exact (step done j l b s rfl i).seq fun r hr => by
      simpa using ih (done ++ [j]) (fun d j' rest b s e => step d j' rest b s (by simpa using e)) hr
theorem forM {f : ι → Prog Q R Unit} {Inv : List ι → σ → Prop} (l done : List ι)
    (step : ∀ d j rest s, done ++ l = d ++ j :: rest → Inv d s → Meet all (lawWith h (f j) s) fun r => Inv (d ++ [j]) r.2)
    {s : σ} (i : Inv done s) : Meet all (lawWith h (l.forM f) s) fun r => Inv (done ++ l) r.2 := by
  induction l generalizing done s with
  | nil => exact ret (by simpa using i)
  | cons j l ih =>
    exact (step done j l s rfl i).seq fun r hr => by
      simpa using ih (done ++ [j]) (fun d j' rest s e => step d j' rest s (by simpa using e)) hr
end Meet

end MoulinCores.Run.Honest
