import Sylvanite.Proof.Leak.Bound.Oracle
import Meta.BoundWalk
import Sylvanite.TCB.Traces.Core
import Meta.Instrument
/-! SHAKE256 as the code computes it: its steps, and that it allocates nothing. -/
open sylvanite_core Aeneas Aeneas.Std Result
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sylvanite.Leak.Bound
namespace Shake
bound_theorem new : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) ,
  B (sponge.Shake256.new) (Of.sylvanite_core.sponge.Shake256.new.tr) (fun _ => True) _
bound_theorem absorb : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) s x,
  B (@sponge.Shake256.absorb Perm.keccak_rs s x) (@Of.sylvanite_core.sponge.Shake256.absorb.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr s x) (fun _ => True) _
bound_theorem absorb_word : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) s x,
  B (@sponge.Shake256.absorb_word Perm.keccak_rs s x) (@Of.sylvanite_core.sponge.Shake256.absorb_word.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr s x) (fun _ => True) _
bound_theorem block : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) s,
  B (@sponge.Shake256.block Perm.keccak_rs s) (@Of.sylvanite_core.sponge.Shake256.block.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr s) (fun _ => True) _
bound_theorem finish : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) s,
  B (@sponge.Shake256.finish Perm.keccak_rs s) (@Of.sylvanite_core.sponge.Shake256.finish.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr s) (fun _ => True) _
bound_theorem squeeze : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) s (o : Slice U8),
  B (@sponge.Shake256Reader.squeeze Perm.keccak_rs s o) (@Of.sylvanite_core.sponge.Shake256Reader.squeeze.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr s o)
    (fun x => x.2.val.length = o.val.length) _
bound_theorem hash_block : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) t a b,
  B (@sponge.hash_block Perm.keccak_rs t a b) (@Of.sylvanite_core.sponge.hash_block.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr t a b) (fun _ => True) _
bound_theorem hash4 : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) t m,
  B (@sponge.hash4 Perm.keccak_rs t m) (@Of.sylvanite_core.sponge.hash4.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr t m) (fun _ => True) _
bound_theorem block4 : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) t s i c,
  B (@sponge.block4 Perm.keccak_rs t s i c) (@Of.sylvanite_core.sponge.block4.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr t s i c) (fun _ => True) _
end Shake

theorem B.zero {α : Type} {m : Result α} {t s} {P Q : α → Prop} {c : Cost} (h : @B Wt.zero α m t Q ⟨s, 0, 0, 0⟩)
    (p : ∀ a, Q a → P a) : @B Wt.zero α m (Tr.call t) P c := fun a e =>
  ⟨p a (h a e).1, by simp [Wt.w], fun x hx => let k := (@B.call Wt.zero _ _ _ _ _ h a e).2.2.1 x hx
    ⟨fun n hn => (k.1 n hn).trans (Nat.zero_le _), Nat.zero_le _⟩, by simp [Wt.hc], by simp [Wt.hb]⟩

/-- Some hasher for the binders of the theorems above. -/
def HB.any : @HB Wt.zero (Hasher.oracle fun _ _ => 0) Sylvanite.Cost.oracleTr :=
  @HB.ofOracle Wt.zero (fun _ => And.intro (Nat.zero_le _) (Nat.zero_le _)) _

noncomputable def HB.shake : @HB Wt.zero (@Hasher.sponge_rs Perm.keccak_rs) Of.shake.tr :=
  @HB.mk Wt.zero _ _ (fun _ => 0)
    (B.zero (@Shake.new Wt.zero (_) _ HB.any ) fun _ _ => Nat.zero_le _)
    (fun s x => B.zero (@Shake.absorb Wt.zero (_) _ HB.any s x) fun _ _ => Nat.zero_le _)
    (fun s x => B.zero (@Shake.absorb_word Wt.zero (_) _ HB.any s x) fun _ _ => Nat.zero_le _)
    (fun s => B.zero (@Shake.block Wt.zero (_) _ HB.any s) fun _ _ => trivial)
    (fun s => B.zero (@Shake.finish Wt.zero (_) _ HB.any s) fun _ _ => trivial)
    (fun s o => B.zero (@Shake.squeeze Wt.zero (_) _ HB.any s o) fun _ h => h)
    (fun t a b => B.zero (@Shake.hash_block Wt.zero (_) _ HB.any t a b) fun _ _ => trivial)
    (fun t m => B.zero (@Shake.hash4 Wt.zero (_) _ HB.any t m) fun _ _ => trivial)
    (fun t s i c => B.zero (@Shake.block4 Wt.zero (_) _ HB.any t s i c) fun _ _ => trivial)

/-- With `HB.shake`, a bound limits every allocation in a run that returns. -/
theorem B.allocs {α : Type} {m : Result α} {t P c a} (h : @B Wt.zero α m t P c) (e : m = .ok a) :
    ∀ n, .alloc n ∈ t → n ≤ c.a := @W.alloc_le Wt.zero _ _ (h a e).2

end Sylvanite.Leak.Bound
