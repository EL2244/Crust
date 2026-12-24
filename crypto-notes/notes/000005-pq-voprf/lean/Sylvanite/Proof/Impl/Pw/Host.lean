import Sylvanite.Spec.Code.Pw.Host
import Sylvanite.Proof.Impl.Pw.Exec
import Sylvanite.Proof.Impl.Final.Meets
import Sylvanite.Proof.Math.Passwords.Tape
/-!
A host made of a scheme and a tape of random bytes meets `HostSpec` (`Coins.spec`). Each call of the world has the law
of `call` on a uniform tape (`call_law`), with lemmas on `exec` and on buffers.
-/
open Aeneas Aeneas.Std sylvanite_pw PMF

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {Leak : Type} {S : Scheme Bytes H Leak}

namespace Coins
variable (c : Coins S 𝒪) (hard : Stretch → Bytes → Bytes → Bytes)

omit [Hashing 𝒪] in
theorem call_law (q l) : (world S hard q l).eval 𝒪 = (bytes (c.need q)).map (c.call hard q · l) := by
  rcases q with s | n | ⟨k, s, y⟩ | (_ | k | ⟨k, t, b⟩ | ⟨pk, b⟩ | ⟨k, t, x⟩ | ⟨st, b⟩) <;>
    simp only [world, scheme, need, call, Comp.eval_map, Comp.eval_bind, Comp.eval_coin, Comp.eval_ask,
      const_map, pure_map, c.eval_law, c.validate_law, c.blind_law, map_comp, Function.comp_def]
  · rfl
  · rw [← PMF.bind_bind, c.gen_law, PMF.bind_map]; rfl
  · rfl
  · have := congrArg (PMF.map fun o : Leak × Option (List Bytes) => (o.2.bind List.head?, o.1 :: l))
      (c.finalize_law st b)
    simpa only [map_comp, pure_map, Function.comp_def] using this

theorem exec_eq {η K St SK α} (a : ∀ q : Call K St SK, η → q.Ans × η) (p : Hon K St SK α) (h) :
    exec a p h = runPure a p h := by
  induction p generalizing h with
  | query q k ih => exact ih _ _
  | _ => rfl

theorem bV_buf {b : Bytes} (h : b.length < 2 ^ 32) : bV (buf b) = b := by
  obtain ⟨s, e, hs⟩ := Code.slice_of_fits (Code.fits_of_le h)
  rw [buf, Code.vec, e]; exact hs

theorem length_buf {b : Bytes} (h : b.length < 2 ^ 32) : (buf b).val.length = b.length := by
  simpa [bV, bytesV] using congrArg List.length (bV_buf h)

theorem map_buf {o : Option Bytes} (h : ∀ y ∈ o, y.length < 2 ^ 20) :
    (o.map buf).map bV = o ∧ ∀ v ∈ o.map buf, Small v.val := by
  rcases o with _ | y
  · simp
  · have := h y rfl
    exact ⟨congrArg some (bV_buf (by omega)), by simp [Small, length_buf (show y.length < 2 ^ 32 by omega)]; simpa using this⟩

def spec {shape : Bytes → Option host.Shape} (hs : ∀ k, ∀ x ∈ shape k, x.response.val < 2 ^ 20)
    (hh : ∀ k s y, (hard k s y).length < 2 ^ 20) : HostSpec (c.host hard shape) where
  ans := c.ans hard
  shape k := (shape k).map shapeV
  block _ _ := rfl
  rand h n hn := by
    have : (next n.val h.1).length < 2 ^ 32 := by rw [length_next]; omega
    exact (WP.spec_ok _).2 ⟨_, rfl, (length_buf this).trans (length_next ..), Prod.ext (bV_buf this) rfl⟩
  hard h k s y := by
    have := hh (stretchV k) (sV s) (sV y)
    have h' := this.trans (show _ < 2 ^ 32 by norm_num)
    exact (WP.spec_ok _).2 ⟨_, rfl, (length_buf h').trans_lt this, Prod.ext (bV_buf h') rfl⟩
  shapes _ k := (WP.spec_ok _).2 ⟨rfl, hs _⟩
  blind h k t x := by
    have := c.blind_short k (sV t) (sV x) (next c.nBlind h.1)
    refine (WP.spec_ok _).2 ?_
    simp only [WP.uncurry', onTape, call, need, Prod.map]
    generalize c.blind _ _ _ _ = r at this
    rcases r with ⟨l, _ | ⟨y, st⟩⟩
    · simp
    · have : y.length < 2 ^ 20 := this _ rfl
      simp [bV_buf (show y.length < 2 ^ 32 by omega), length_buf (show y.length < 2 ^ 32 by omega)]
      simpa using this
  finalize h st b := by
    have := map_buf (o := (c.finalize st (sV b)).2.bind List.head?) fun y hy => by
      obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 hy
      exact c.finalize_short _ _ o ho y (List.mem_of_mem_head? e)
    exact (WP.spec_ok _).2 ⟨Prod.ext this.1 rfl, this.2⟩
  evaluate h k t b := (WP.spec_ok _).2 (Prod.ext (map_buf (c.eval_short _ _ _ _)).1 rfl)

end Coins
end Sylvanite.Impl.Pw
