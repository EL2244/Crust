import Common.Hops.Proof.LawComp
import Rime.Mldsa87.Masked.Proof.Bound.SmallIdleBase
import Rime.Mldsa87.Masked.Statement.Number
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound.Idle
open Classical Function Shared.Games Common Rime.Mldsa87.Keygen
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ) (f : Forgery G)
abbrev None {Q : Type} : Q → Prop := fun _ => False
def Hosts (x : Keygen.Op T) : Prop := ∃ i, x = .own i .host
theorem only_ret {I Q α : Type} {R : Q → Type} (a : α) (_ : I) : Only (R := R) None (· = a) (.ret a) := rfl
theorem upper_only (i) : Only Hosts (· = none) ((upper C' ld T r).run (fun _ => .ret f) i) := by
  refine run_quiet (upper C' ld T r) (fun s : Up T => s.params = none) i ?_ (only_ret f) fun a s _ k => ?_
  · refine Only.via (S := Hosts) ((only_each fun j => ?_).bind fun _ _ => rfl) fun _ h => only_call h
    split_ifs
    · exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
    · trivial
  · show Only _ _ (alone (OptionT.run (OptionT.mk (pure s.params) >>= _)))
    rw [k]; exact rfl
theorem dealt_only (i) : Only None (· = ([], [], [], [])) ((toDealt T C' ld r).run (fun _ => .ret f) i) := by
  rw [toDealt, composes]
  refine run_only _ Any i ((only_sample _).map fun _ _ => trivial) (upper_only C' ld r f) ?_ fun a s e _ => by subst e; exact rfl
  rintro _ s ⟨j, rfl⟩ -
  exact (only_side _).map fun _ _ => trivial
theorem host_zero (i) : euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run fun _ => .ret f)) = 0 := by
  refine euf_zero fun vk => run_quiet (P := (· = none)) _ Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_quiet (Shell.toEuf T) (fun s : Shell.Now T => s.1.description = none ∧ s.2.forged = none) j ⟨rfl, rfl⟩ (only_ret f) fun a s _ k => ?_
  show Only _ _ (Shell.low (Shell.found a s))
  unfold Shell.found; rw [k.1, k.2]; exact rfl
theorem kem_zero (c j i) : cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run fun _ => .ret f))) = 0 := by
  refine cca_zero fun y => run_quiet (P := Any) (toPair G.W.kem (G.n ^ 2) j i) (·.2.2.2.2 = false) y ((only_sample _).map fun _ _ => rfl) (fun u => ?_)
    fun a s _ k => by show (a && s.2.2.2.2) = false; rw [k, Bool.and_false]
  refine run_only _ Any u (only_side _) (upper_only C' ld r f) ?_ fun _ _ _ _ => only_side _
  rintro _ s ⟨j, rfl⟩ -
  exact Only.via (S := Below None) (only_side _) fun
    | .inl _, h => h.elim
    | .inr _, _ => only_call trivial
theorem prf_zero' (c i) : prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run fun _ => .ret f)) ()) = 0 := by
  refine prf_zero (run_quiet (P := (· = false)) _ Any () ((only_sample _).map fun _ _ => trivial) (fun u => ?_) fun a s e _ => e)
  refine run_only (toPrf T c C' ld) (fun s : Box' T => s.won = false) u (Only.side (S₀ := Any) ((only_sample _).bind fun _ _ => rfl)) (upper_only C' ld r f) ?_
    fun a s e k => ?_
  · rintro _ s ⟨j, rfl⟩ k
    show Only _ _ ((refuse C' ld 10 s (.own j .host)).via toRandom)
    unfold refuse
    split_ifs
    · exact k
    · exact ⟨trivial, fun _ => k⟩
  · subst e
    refine Only.side (S₀ := Any) ?_
    unfold boxLast
    rw [if_neg (by simp [k])]
    split_ifs <;> exact rfl
theorem msis_zero' : Strong.msis ((Sess.toMsis T C').run ((toDealt T C' ld r).run fun _ => .ret f)) = 0 := by
  refine msis_zero fun A => run_quiet _ Any A ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => trivial)
    (dealt_only C' ld r f) fun a s e _ => ?_
  subst e
  show (_ - _, -s.A.app (_ - _)) = 0
  have z : s.A.app 0 = 0 := by
    funext p; simp [Mat.app, ringMul]
  rw [sub_self, z, neg_zero]; rfl
theorem hardKey (c) : HardKey T c C' ld (fun _ => .ret f) 0 0 :=
  ⟨fun i => (host_zero f i).le, fun r _ => ⟨fun j i => (kem_zero C' ld r f c j i).le, fun i => (prf_zero' C' ld r f c i).le,
    fun _ => (msis_zero' C' ld r f).le⟩⟩
theorem hardBox (F : Core.Frame) (weak : Bool) {E : Core.Caller F.t} (h : ∀ i, Only None Any (E i)) : HardBox F weak E 0 := by
  refine ⟨(mlwe_zero fun x => run_quiet (Core.toKey F _) (fun s : Core.State => s.dealt = none) x ((only_sample _).bind fun _ _ => rfl) h fun a s _ k => ?_).le,
    (selfTarget_zero fun x => run_quiet (Core.toSis F) (fun s : Core.State => s.dealt = none) x ((only_sample _).bind fun _ _ => rfl) h fun a s _ k => ?_).le⟩
  · show Only _ _ (lower (Core.ending _ a s))
    unfold Core.ending; rw [k]; exact rfl
  · simp only [Core.toSis, k]; exact rfl
end Rime.Mldsa87.MaskedForm.Bound.Idle
