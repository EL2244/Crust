import Sponge.Hash
import Sponge.Run
import Small.Top
/-! An image that passes the checks runs over any permutation. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir
open Sponge (sponge)
attribute [local irreducible] fuel
variable {D : Data} {vec : Proc → Option (Fn × (Dyn → K Unit))} {S : Source} {ε : Type} {code : ε → Proc} {k : Nat}

/-- An entire call on a machine that carries out π at k. -/
theorem Built.driven (B : Built D vec S code) (hK : D.PermOk S k) {π : Sponge.St → Sponge.St} (e P ins junk s)
    (hR : ((D.binary code).call code e P ins junk true).Ready s ins) (hn : Ev.fault ∉ trace (sponge π) (code e) ins)
    {N R φ} (d : Drives π ((D.binary code).call code e P ins junk true) k D.tbl s.mem N R φ) :
    R fuel s = φ (replace (D.spongeOn S k) (((D.binary code).call code e P ins junk true).events (sponge π) s)) := by
  generalize hc0 : (D.binary code).call code e P ins junk true = c0 at hR d
  let c := c0.hooked (D.image.hooks ++ [(k, .shake256, 0)]) true
  have hc : OfOn D k (code e) c := by subst hc0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hR' : c.Ready s ins := hR.hooked _ _
  obtain ⟨n, u, m, x, h0, h1, h2, h3, h4⟩ :=
    entireOn (N := lump N (D.spongeOn S k)) B.lowers B.source B.data hK
      (B.entry e) hc hR' (sponge π) hn
      (fun s pc l s' a b h z => .inl (d.covers s pc l s' a b (fun _ => by
        have := h rfl
        simp only [c, Call.hooked, List.lookup_append, Option.or_eq_none_iff] at this
        exact this.2) z))
      (fun s j l s' a b z => .inl (d.out s j l s' a b z))
      fun f a y n i hk hi vs fp s r hr => sponge_runs_on B.source B.data hK hR' hc.T hc.I (by subst hc0; exact d.covers)
        (fun i hi E dep io a fp s t b s' u v => (d.perm i hi E dep io a fp s t b s' u v).hooked _ _)
        (fun n s u s' z w => (z.noHash d.plain).words w) hk hi _ vs fp s r hr
  obtain ⟨j, hj⟩ : ∃ k, fuel = n + (k + 1) := ⟨fuel - n - 1, by omega⟩
  have id := (B.ideal e P ins junk s (sponge π) (hc0 ▸ hR) hn).1
  have h4' : ((D.tr vec S (code e) P).feed (trace (sponge π) (code e) ins)).1 = u ++ [.leak x] := by subst hc0; exact h4
  rw [hc0] at id
  rw [id, h4', hj]
  exact (d.lumped h1 (t := [.leak x]) nofun (d.last m x j h2 h3)).2

theorem Built.sponged (B : Built D vec S code) (hK : D.PermOk S k) : Sponged k (D.binary code) code (D.spongeOn S k) :=
  fun _ e P ins junk s hR hn => B.driven hK e P ins junk s hR hn (drives_on hR B.data.two fun i hi => by
    obtain ⟨i', a, b⟩ := hK.place
    rw [hi] at a; cases a; exact b)
end Small
