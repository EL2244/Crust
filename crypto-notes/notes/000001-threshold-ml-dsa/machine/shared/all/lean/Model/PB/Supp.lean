import Model.PB.Gen
namespace E2E.PB
open Skel Skel.Dist Skel.Prog Classical MM

theorem supp_bind_of {γ δ : Type} {d : Dist γ} {k : γ → Dist δ} {x : γ} {y : δ} (hx : d.Supp x) (hy : (k x).Supp y) :
    (d.bind k).Supp y := by
  obtain ⟨w, h1, h2⟩ := hx
  obtain ⟨v, h3, h4⟩ := hy
  exact ⟨w * v, List.mem_flatMap.mpr ⟨(x, w), h1, List.mem_map.mpr ⟨(y, v), h3, rfl⟩⟩, Rat.mul_pos h2 h4⟩
theorem supp_zero {γ : Type} {x : γ} (h : (Dist.zero : Dist γ).Supp x) : False := by
  obtain ⟨w, hw, _⟩ := h; cases hw
theorem supp_fail {β : Type} {τ : Tb} {r : β × Tb} (h : ((Prog.fail : PH β).run lz τ).Supp r) : False := by
  obtain ⟨y, hy, _⟩ := supp_bind h; exact supp_zero hy
theorem supp_ret {β : Type} {x : β} {τ : Tb} {r : β × Tb} (h : ((Prog.ret x : PH β).run lz τ).Supp r) : r = (x, τ) := supp_pure h
theorem supp_ofD {β : Type} {d : Dist β} {τ : Tb} {r} (h : ((ofD d).run lz τ).Supp r) : d.Supp r.1 ∧ r.2 = τ := by
  obtain ⟨y, hy, e⟩ := supp_bind h
  rw [supp_pure e]; exact ⟨hy, rfl⟩
theorem supp_pmap {β γ : Type} {P : PH β} {f : β → γ} {τ : Tb} {r} (h : ((P.map f).run lz τ).Supp r) :
    ∃ y, (P.run lz τ).Supp y ∧ r = (f y.1, y.2) := by
  induction P generalizing τ with
  | ret x => exact ⟨(x, τ), ⟨1, by simp [run, Dist.pure], by decide⟩, supp_pure h⟩
  | ask q c ih =>
    obtain ⟨a, ha, h⟩ := supp_bind h
    obtain ⟨y, hy, e⟩ := ih a.1 h
    exact ⟨y, supp_bind_of ha hy, e⟩
  | coin d c ih =>
    obtain ⟨a, ha, h⟩ := supp_bind h
    obtain ⟨y, hy, e⟩ := ih a h
    exact ⟨y, supp_bind_of ha hy, e⟩
theorem supp_guarded {σ : Type} {E : Env} {cap : Caps} {c : σ → VQ → PH (VA × σ)} {s : VH × σ} {q : VQ} {τ : Tb} {r}
    (h : ((guarded E cap c s q).run lz τ).Supp r) : Legal E s.1 cap q ∧
      ∃ y, ((c s.2 q).run lz τ).Supp y ∧ r = ((y.1.1, ((q, y.1.1) :: s.1, y.1.2)), y.2) := by
  unfold guarded at h
  split at h
  · exact ⟨‹_›, supp_pmap h⟩
  · exact (supp_fail h).elim
theorem ex_guarded {σ : Type} (E : Env) (cap : Caps) (c : σ → VQ → PH (VA × σ)) (s : VH × σ) (q : VQ) (τ : Tb) (f) :
    ex (guarded E cap c s q) τ f =
      if Legal E s.1 cap q then ex (c s.2 q) τ fun r τ' => f (r.1, ((q, r.1) :: s.1, r.2)) τ' else 0 := by
  unfold guarded
  split
  · exact ex_map _ _ _ _
  · exact ex_fail _ _

end E2E.PB
