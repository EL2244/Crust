import Sylvanite.Proof.Math.Passwords.YardOff.Lin
import Sylvanite.Proof.Math.Passwords.YardOff.Defs
import Sylvanite.Proof.Math.Passwords.Yard.Plays
/-! The layer over the hall plays the whole web server when hash queries count. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
variable [Raid.Channel] {K St SK ι : Type} {shape : Bytes → Option Shape} {rates : Rate × Rate} {tenant : Bytes}

omit [Raid.Channel] in
theorem Agree.fairOff {b u : Raid.Site K St SK} (h : Agree b u) {off g g' p} (f : b.Fair off g g' p) : u.Fair off g g' p := by
  have e := h.share
  have e₁ : b.secrets = u.secrets := by rw [← e]; rfl
  have e₂ : b.asked = u.asked := by rw [← e]; rfl
  have e₃ : b.corrupt = u.corrupt := by rw [← e]; rfl
  refine ⟨le_trans ?_ f.1, h.pw ▸ f.2⟩
  simp only [Raid.Site.guesses, Raid.Site.online, e₁, e₂, e₃, h.mine, h.exposed, h.lost, h.tried, le_refl]

omit [Raid.Channel] in
theorem Rel.ticked {s : State K St SK} {w t} (h : Rel tenant s w t) (n) :
    Rel tenant (s.ticked n) w { t with site := t.site.ticked n } :=
  { h with
    core := { h.core with bad := by rw [h.core.bad]; simp [Raid.Site.ticked, Function.comp_def] }
    agree := { h.agree with share := by have := h.agree.share; dsimp only [State.ticked]; rw [← this]; rfl }
    jobs := ⟨h.jobs.len, fun j => (h.jobs.each j).imp_right fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e,
      f.later (j := none) ⟨List.prefix_rfl, fun _ _ _ x => x, fun _ => rfl, List.prefix_rfl⟩ fun _ _ => Option.some_ne_none _⟩, h.jobs.apart⟩ }

/-- `echoes` for the hall that counts. -/
def echoesOff (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) {win : ∀ {K St SK}, ι → Hall K St SK → Prop}
    {win' : ∀ {K St SK}, ι → State K St SK → Prop}
    (hw : ∀ a s w t, Rel tenant s w t → win' (K := K) (St := St) (SK := SK) a s → win a t) :
    (cast shape tenant).Echoes (yard shape rates tenant @win') (hallOff shape rates @win) K St SK :=
  let P := echoes (rates := rates) hs hw
  have e : Act.over (K := K) (St := St) (SK := SK) (hallOff shape rates @win) = Act.over (hall shape rates true @win) := by
    funext a s; cases a <;> rfl
  ⟨Rel tenant, P.init, fun q s w t h => e ▸ P.step q s w t h, P.tick, P.judge⟩

end Sylvanite.Pw.Yard
