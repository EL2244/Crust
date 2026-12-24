import Graupel.Proof.NoiseHeadEnds
import Graupel.Proof.NoiseHeadTry
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Graupel.Proof.Noise.Slots.Outs

theorem headed [hF : Fact First] : Headed := fun r x sign u σ hσ hx hs => by
  refine (gives_doubled hx).bind fun c hc => ?_
  have all : Gives r (firsts c [8, 6, 4, 3, 1]) (Has r · 9 1 4 (whole fun s => doubled u 8 s + stretch u 90 (s.1, partner 8 s.2))) :=
    (gives_firsts hc 6 [4, 3, 1] (by decide)).bind fun _ y => (gives_rs y le_rfl (by omega : 8 < 9)).bind fun _ z =>
      (gives_add (hc 8 le_rfl) z).mono fun _ h => h.cast rfl rfl (funext fun s => by simp [whole])
  refine all.bind fun _ ha => (gives_firsts hc 6 [5, 4, 3, 1, 0] (by decide)).bind fun _ hb => (gives_sub ha hb).bind fun _ hd =>
    (gives_rs hs le_rfl (by omega : 0 < 9)).bind fun _ t => (gives_mul hs t le_rfl 2 _).bind fun _ t =>
    (gives_rescale t le_rfl 1).bind fun x0 h0 => (gives_rescale hx le_rfl 2).bind fun x1 h1 =>
    (gives_mul hd hd le_rfl 2 _).bind fun x2 h2 => (gives_mul hb hb le_rfl 2 _).bind fun x3 h3 => ?_
  refine (Gives.each (gives_head ![x0, x1, x2, x3] _ fun n => ?_)).mono fun d hd k => hd k _ (head_sum hσ u
    (fun s => doubled u 8 s + stretch u 90 (s.1, partner 8 s.2)) (stretch u 123) k (coin_all u k) (coin_second u k))
  fin_cases n
  · exact h0.val.trans (funext fun s => by simp [whole, alike])
  · exact h1.val
  · exact h2.val.trans (funext fun s => by simp [whole])
  · exact h3.val.trans (funext fun s => by simp [whole])

theorem finished [hF : Fact First] (hS : Spelt) : Finished := fun r x hot n o f hf hx hh ho =>
  (gives_ends hS hx (gives_raised hh hf (hx 3).factor)).mono fun e ⟨hy, hk, hu⟩ k =>
    ⟨fun j => shows_x (hy _) k j _ (wire ho k j),
      by simpa only [paired_eq fun j a => n (noncePlace k j).1 (0, (noncePlace k j).2, a), wire ho] using hk k, shows_hot hu ho k⟩
end Graupel.Proof.Noise.Slots
