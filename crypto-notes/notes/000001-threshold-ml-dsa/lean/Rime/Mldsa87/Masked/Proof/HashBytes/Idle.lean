import Rime.Mldsa87.Masked.Proof.Bound.SmallIdle
import Rime.Mldsa87.Masked.Statement.BytesNumber
import Rime.Mldsa87.Proof.HashBytes.OneBase
import Rime.Mldsa87.Witness.Live.KeyEval
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Mldsa87.MaskedForm.Bound.Idle
section
variable {Q Z Z₀ β : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {S : Q → Prop} {P : β → Prop}
theorem only_right {p : Prog (Q ⊕ Z) (Two R V) β} (h : Only (Bound.Idle.Below S) P p) : Only (Bound.Idle.Below S) P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
end
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ) (f : Forgery G)
theorem streamed_only (rho : Key) (z) (h : Bound.Idle.Below None z) : Only (Bound.Idle.Below None) Any (streamed (T := T) rho z) := by
  rcases z with y | e | (x | rho' | x | y) | c
  · exact h.elim
  · exact e.elim
  · exact ⟨trivial, fun _ => trivial⟩
  · show Only _ _ (if rho' = rho then _ else _); split_ifs
    · exact ⟨trivial, fun _ => trivial⟩
    · exact only_each fun _ => only_each fun _ => Only.map (P := Any) ⟨trivial, fun _ => trivial⟩ fun _ _ => trivial
  all_goals exact ⟨trivial, fun _ => trivial⟩
theorem dealt_first (i) : Only (Bound.Idle.Below None) (fun y => y.2.1.params = none) ((toDealt T C' ld r).first i) := by
  refine (only_right (P := Any) ((only_sample _).map fun _ _ => trivial)).bind fun y _ => Only.map
    (Only.serve (S := Bound.Idle.Below Hosts) (P := fun y : _ × Up T => y.2.params = none) (K := Any) (p := (upper C' ld T r).first y.1)
      (g := (bottom T C' ld).inner (upper C' ld T r).V) ?_ ?_ trivial) fun _ e => e.1
  · refine Only.via (S := Hosts) ((only_each fun j => ?_).bind fun _ _ => rfl) fun _ h => only_call h
    split_ifs
    · exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
    · trivial
  · rintro (_ | e) s h -
    · obtain ⟨j, rfl⟩ := h
      exact only_right ((only_side _).map fun _ _ => trivial)
    · exact e.elim
theorem dealt_last (a) (s : (toDealt T C' ld r).σ) (k : s.1.params = none) :
    Only (Bound.Idle.Below None) (· = ([], [], [], [])) ((toDealt T C' ld r).last a s) := by
  show Only _ _ ((alone (OptionT.run (OptionT.mk (pure s.1.params) >>= _))).serve _ _ >>= _)
  rw [k]; exact rfl
theorem planted_only (i) : Only None (· = ([], [], [], [])) ((planted T C' ld r).run (fun _ => .ret f) i) :=
  run_quiet (planted T C' ld r) (fun s => s.1.1.params = none) i
    (((only_all _).via (S' := Bound.Idle.Below None) (r := fun z => .ask (.inr z) .ret) fun _ _ => ⟨trivial, fun _ => trivial⟩).bind fun _ _ =>
      ((dealt_first C' ld r i).via (streamed_only _)).map fun _ e => e)
    (only_ret f) fun a s _ k => (dealt_last C' ld r a s.1 k).via (streamed_only _)
theorem msis_quiet {B : Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output}
    (b : ∀ i, Only None (· = ([], [], [], [])) (B i)) : Strong.msis ((Sess.toMsis T C').run B) = 0 := by
  refine msis_zero fun A => run_quiet _ Any A ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => trivial) b
    fun a s e _ => ?_
  subst e
  show (_ - _, -s.A.app (_ - _)) = 0
  have z : s.A.app 0 = 0 := by
    funext p; simp [Mat.app, ringMul]
  rw [sub_self, z, neg_zero]; rfl
theorem wide_ret (C : Coding T) (whole) : (toWide C whole).run (fun _ => .ret f) = fun _ => .ret f := rfl
theorem mat_ret : (toMat T).run (fun _ => .ret f) = fun _ => .ret f := rfl
theorem rec_ret : (toRec T).run (fun _ => .ret f) = fun _ => .ret f := rfl
theorem box_quiet {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (weak : Bool) {B : Share.Player ρ W} {P}
    (b : ∀ i, Only None P (B i)) :
    Bound.HardBox (Core.Many.frame ρ W 480) weak ((Core.Many.toIdeal C').run ((Share.toSums C').run B)) 0 :=
  hardBox _ _ fun i => run_quiet (P := Any) (Core.Many.toIdeal C') Any i ((only_sample _).bind fun _ _ => trivial)
    (fun j => run_quiet (Share.toSums C') Any j ((only_sample _).map fun _ _ => trivial) b fun _ _ _ _ => trivial) fun _ _ _ _ => trivial
theorem hard {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (whole) (C' : PieceSet (Masked.setting ρ W)) (ld f c) :
    Hard w whole C' ld c (fun _ => .ret f) 0 0 := by
  have b r := planted_only (T := Masked.signer ρ W) C' ld r f
  unfold Hard
  intro T A₁ A₂
  have e₁ : A₁ = fun _ => .ret f := wide_ret f (code w) whole
  have e₂ : A₂ = fun _ => .ret f := (congrArg (toMat T).run e₁).trans (mat_ret f)
  clear_value A₂ A₁
  subst e₁ e₂
  refine ⟨fun i => ⟨(host_zero f i).le, ?_⟩, fun r _ => ⟨fun j i => (kem_zero C' ld r f c j i).le,
    fun i => (prf_zero' C' ld r f c i).le, fun _ => (msis_quiet C' (b r)).le, box_quiet C' _ (b r)⟩⟩
  rw [rec_ret]; exact (host_zero f i).le
def idleWire : Wire (Masked.setting rows[1] world) := ⟨3, "rime/masked-87/", fun x : Key => x.bytes ++ .replicate 2560 0,
  fun _ => .replicate 1568 0, fun x : Key => x.bytes ++ .replicate 1536 0, none⟩
theorem idle_wired : Wired idleWire 3 "rime/masked-87/" :=
  have i (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) := fun _ _ e => bytes_inj.1 (List.append_cancel_right e)
  have l (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by simp
  ⟨⟨i _, fun _ _ _ => rfl, i _, l 2560, fun _ => List.length_replicate⟩, l 1536, rfl, rfl⟩
theorem idle : Idle := fun whole => by
  have h : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by simp
  exact ⟨rows[1], List.getElem_mem _, rfl, rfl, world, idleWire, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3),
    ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .ret (junk _ (0, [], []))⟩, rfl,
    idle_wired,
    ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨by norm_num [Bound.Within], ⟨unit_mass, fun _ => trivial⟩, fun _ => trivial⟩, if_pos (.inl (by decide)), hard _ whole _ _ _⟩
end Rime.Mldsa87.MaskedForm.Joined
