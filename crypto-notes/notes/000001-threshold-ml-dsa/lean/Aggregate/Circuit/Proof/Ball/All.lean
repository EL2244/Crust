import Aggregate.Circuit.Proof.Ball.Alg
import Aggregate.Circuit.Proof.Ball.Count
import Aggregate.Circuit.Proof.Ball.Route
import Aggregate.Circuit.Proof.BallBase.Floyd5
import Aggregate.Circuit.Proof.BallBase.Top

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ

theorem sib_sound8 : SibSound8 := by
  intro L _ z h h1 h2 h3
  have hs1 : ∀ x ∈ step1 L, x.Ok z := fun x hx => h x (by simp [sibAnds8, hx])
  have hs2 : ∀ x ∈ step2 L, x.Ok z := fun x hx => h x (by simp [sibAnds8, hx])
  have hs3 : ∀ x ∈ step3 L, x.Ok z := fun x hx => h x (by simp [sibAnds8, hx])
  have hs4 : ∀ x ∈ Circ.step4 L.proj, x.Ok z := fun x hx => h x (by simp [sibAnds8, hx])
  obtain ⟨hC, hn⟩ := counter_sound8 L z hs1
  have hRt := routeSound8 L z hs2 hs3 hC hn
  have hacc : accList8 (sbyte8 L z) = accK (sbyte8 L z) 256 := rfl
  have hlen : (accList8 (sbyte8 L z)).length = 49 := by rw [hacc, accK_length, hn]
  have hj : ∀ t < 49, jbyte L.proj z t ≤ 207 + t := by
    intro t ht
    rw [hRt t ht, hacc]
    exact accK_le _ 256 t (by rw [accK_length, hn]; exact ht)
  have hmap : (List.range 49).map (jbyte L.proj z) = accList8 (sbyte8 L z) := by
    apply List.ext_getElem (by simp [hlen])
    intro t h1' _
    simp only [List.getElem_map, List.getElem_range]
    rw [hRt t (by simpa using h1'), List.getD_eq_getElem]
  refine ⟨_, sampleInBall_acc8 L z hn, ?_⟩
  rw [floydSound L.proj z hs4 h1 h2 h3 hj, hmap]

end Aggregate.Circuit.Rounds.Circ.Ball8
