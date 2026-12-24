import NilasRoot.Proof.Rime
import NilasRoot.Proof.Works
/-! # How often a step of Rime's game calls `H` -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace NilasRoot
open Classical Function Common Rime Rime.Model
namespace RimeCalls
variable {G : Setting} {T : Signer G} {α β ι : Type}
abbrev mk : Ora T → Bool | .f _ => true | _ => false
def Z0 (p : Y T α) : Prop := Prog.Calls mk p.run 0
theorem zp (a : α) : Z0 (pure a : Y T α) := trivial
theorem zf : Z0 (failure : Y T α) := trivial
theorem zb {p : Y T α} {f : α → Y T β} (h : Z0 p) (g : ∀ a, Z0 (f a)) : Z0 (p >>= f) :=
  Prog.Calls.bind (a := 0) (b := 0) h fun o => by cases o; exacts [trivial, g _]
theorem zm {p : Y T α} {f : α → β} (h : Z0 p) : Z0 (f <$> p) := zb h fun _ => trivial
theorem zH (x) : Z0 (H (T := T) x) := ⟨le_rfl, fun _ => trivial⟩
theorem zA (x) : Z0 (expandA (T := T) x) := ⟨le_rfl, fun _ => trivial⟩
theorem zt (p) : Z0 (test (T := T) p) := by unfold test; split_ifs <;> trivial
theorem zn (o : Option α) : Z0 (need (T := T) o) := trivial
theorem zs (p : PMF α) : Z0 (OptionT.lift (sample p) : Y T α) := fun _ => trivial
theorem zM {f : ι → Y T β} (l : List ι) (h : ∀ a, Z0 (f a)) : Z0 (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact zb (h x) fun _ => zb ih fun _ => trivial
theorem zall {f : ι → Y T Unit} (l : List ι) (h : ∀ a, Z0 (f a)) : Z0 (all l f) := by
  unfold all
  induction l with
  | nil => trivial
  | cons x l ih => exact zb (h x) fun _ => ih
theorem zd {p : Y T α} (h : Z0 p) : Z0 (discard p) := zm h
theorem ztries (k s C) (l) : Z0 (pieceTries (T := T) k s C l) := by
  induction l with
  | nil => exact zf
  | cons r l ih =>
    unfold pieceTries
    repeat' first
    | assumption | exact zH _ | exact zA _ | exact zt _ | exact zn _ | exact zp _ | exact zf | exact zs _
    | (with_reducible refine zb ?_ fun _ => ?_) | (with_reducible refine zall _ fun _ => ?_) | (with_reducible refine zM _ fun _ => ?_)
    | (with_reducible refine zd ?_) | (with_reducible refine zm ?_) | split | dsimp only
theorem zpiece (k s C) : Z0 (piece (T := T) k s C) := zb (zH _) fun _ => ztries ..
theorem zkey (K s i j) : Z0 (keyId (T := T) K s i j) := zb (zH _) fun _ => zp _
theorem zdeal (r i j) : Z0 (dealSeeds (T := T) r i j) := zM _ fun _ => zH _
theorem zview (V k e) : Z0 (Rime.view (T := T) V k e) := zb (zM _ fun _ => zH _) fun _ => zH _
theorem zunbox (s g i b) : Z0 (unbox (T := T) s g i b) := by
  unfold unbox
  repeat' first
  | assumption | exact zH _ | exact zA _ | exact zt _ | exact zn _ | exact zp _ | exact zf | exact zs _
  | (with_reducible refine zb ?_ fun _ => ?_) | (with_reducible refine zall _ fun _ => ?_) | (with_reducible refine zM _ fun _ => ?_)
  | (with_reducible refine zd ?_) | (with_reducible refine zm ?_) | split | dsimp only
theorem zload (P i s) : Z0 (load (T := T) P i s) := by
  unfold load
  repeat' first
  | exact zH _ | exact zA _ | exact zt _ | exact zn _ | exact zp _ | exact zf | exact zs _
  | exact zpiece .. | exact zkey .. | exact zdeal .. | exact zview .. | exact zunbox ..
  | (with_reducible refine zb ?_ fun _ => ?_) | (with_reducible refine zall _ fun _ => ?_) | (with_reducible refine zM _ fun _ => ?_)
  | (with_reducible refine zd ?_) | (with_reducible refine zm ?_) | split | dsimp only
theorem zcheck (p r) : Z0 (check (T := T) p r) := by
  unfold check
  repeat' first
  | exact zH _ | exact zA _ | exact zt _ | exact zn _ | exact zp _ | exact zf | exact zs _
  | exact zpiece .. | exact zkey .. | exact zdeal .. | exact zview .. | exact zunbox ..
  | (with_reducible refine zb ?_ fun _ => ?_) | (with_reducible refine zall _ fun _ => ?_) | (with_reducible refine zM _ fun _ => ?_)
  | (with_reducible refine zd ?_) | (with_reducible refine zm ?_) | split | dsimp only
theorem zrecover (p s i r) : Z0 (recover (T := T) p s i r) := zb (zcheck ..) fun _ => zb (zunbox ..) fun _ => zb (zload ..) fun _ => zp _
variable {ρ : Row} {W : Rime.World ρ.n}
theorem zsign (s c m r) : Z0 (Model.identitySign (W := W) s c m r) := zb (zH _) fun _ => zn _
theorem zround1 (p s i) : Z0 (round1 (W := W) p s i) := by
  unfold round1
  repeat' first
  | exact zH _ | exact zA _ | exact zt _ | exact zn _ | exact zp _ | exact zf | exact zs _
  | exact zpiece .. | exact zkey .. | exact zdeal .. | exact zview .. | exact zunbox ..
  | (with_reducible refine zb ?_ fun _ => ?_) | (with_reducible refine zall _ fun _ => ?_) | (with_reducible refine zM _ fun _ => ?_)
  | (with_reducible refine zd ?_) | (with_reducible refine zm ?_) | split | dsimp only
theorem zel {o : Option ι} {p : Y T α} {f : ι → Y T α} (h : Z0 p) (g : ∀ a, Z0 (f a)) : Z0 (o.elim p f) := by cases o; exacts [h, g _]
set_option maxHeartbeats 2000000 in
theorem zround (x p s i a r) : Z0 (Model.round (W := W) x p s i a r) := by
  unfold Model.round
  repeat' first
  | with_reducible exact zH _ | with_reducible exact zA _ | with_reducible exact zt _ | with_reducible exact zn _ | with_reducible exact zp _ | with_reducible exact zf | with_reducible exact zs _
  | with_reducible exact zpiece .. | with_reducible exact zkey .. | with_reducible exact zdeal .. | with_reducible exact zview .. | with_reducible exact zunbox .. | with_reducible exact zsign .. | with_reducible exact zload ..
  | (with_reducible refine zb ?_ fun _ => ?_) | (with_reducible refine zall _ fun _ => ?_) | (with_reducible refine zM _ fun _ => ?_)
  | (with_reducible refine zd ?_) | (with_reducible refine zm ?_) | (with_reducible refine zel ?_ fun _ => ?_) | split | dsimp only
open Masked in
abbrev ak : Ask (Model.setting ρ W) (Masked.Point ρ W) → Bool | .f _ => true | _ => false
theorem b0 {Q} {R : Q → Type} {o} {p : Prog Q R α} {f : α → Prog Q R β} {a} (h : p.Calls o 0) (g : ∀ x, (f x).Calls o a) : (p >>= f).Calls o a :=
  Prog.Calls.bind_le h g (by omega)
theorem ea0 {Q} {R : Q → Type} {o n} {f : Fin n → Prog Q R β} (h : ∀ k, (f k).Calls o 0) : (each n f).Calls o 0 := by simpa using Prog.Calls.each h
theorem h0 (x) : (Masked.H (ρ := ρ) (W := W) x).Calls ak 0 := ⟨le_rfl, fun _ => trivial⟩
theorem o0 (x) : (Masked.own (ρ := ρ) (W := W) x).Calls ak 0 := ⟨le_rfl, fun _ => trivial⟩
theorem offer0 : (Masked.offer (ρ := ρ) (W := W)).Calls ak 0 := fun _ => h0 _
theorem steer16 (A t h mu w) : (steer (Masked.fips (ρ := ρ) (W := W)) A t h mu w).Calls ak 16 :=
  Prog.Calls.bind_le (Prog.Calls.each (a := 1) fun _ => (Prog.Calls.call_one _).map)
    (fun _ => Prog.Calls.bind (Prog.Calls.each (a := 1) fun _ => (Prog.Calls.call_one _).map) fun _ => .pure _ 0) (by omega)
set_option maxRecDepth 20000 in
theorem share0 (a S v X k c) : (Masked.share (ρ := ρ) (W := W) a S v X k c).Calls ak 0 := by
  unfold Masked.share; dsimp only
  refine b0 (h0 _) fun _ => ?_
  refine b0 (o0 _) fun _ => ?_
  refine Prog.Calls.ite ?_ (.pure _ _)
  refine b0 (h0 _) fun _ => b0 ?_ fun _ => .pure _ _
  unfold Masked.masks
  refine b0 (ea0 fun _ => ?_) fun _ => .pure _ _
  split_ifs
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem sess (g a y s) : (session (W := W) g a y s).Calls ak (ρ.K * 16 + 2) := by
  cases y with
  | offer => exact b0 offer0 fun _ => trivial
  | commit hd salt =>
    refine Prog.Calls.ite (b0 (b0 (h0 _) fun _ => b0 (ea0 fun _ => b0 (h0 _) fun _ => (o0 _).map) fun _ => b0 (o0 _) fun _ => b0 (h0 _) fun _ => trivial)
      fun _ => Prog.Calls.ite (b0 offer0 fun _ => trivial) trivial) trivial
  | reveal hd S cms sum ctx M =>
    unfold session; dsimp only; split
    · exact Prog.Calls.ite (Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.digest (k := 1) (fun _ => .call_one _) _ _) (b := 0)
        (fun _ => b0 (h0 _) fun _ => trivial) (by omega)) trivial) trivial
    · trivial
  | sign hd sd =>
    unfold session; dsimp only; split
    · refine b0 (ea0 fun _ => by split_ifs; exacts [h0 _, trivial]) fun _ => Prog.Calls.ite
        (Prog.Calls.bind_le (Prog.Calls.each fun _ => steer16 ..) (b := 0) (fun pk => Prog.Calls.ite
          (b0 (h0 _) fun _ => b0 (ea0 fun k => ?_) fun _ => trivial) trivial) (by omega)) trivial
      cases pk k
      exacts [trivial, share0 ..]
    · trivial
end RimeCalls
theorem rimeWorks : RimeWorks := by
  intro ρ W x k least
  refine works_over rimeHash _ RimeCalls.mk (fun _ => rfl) (Prog.Calls.sample_bind fun _ => ?_) fun y s => ?_
  · exact RimeCalls.b0 (RimeCalls.ea0 fun _ => by split_ifs; exacts [trivial, RimeCalls.zH _]) fun _ => trivial
  show (Model.answer x y s).Calls _ _
  cases y with
  | name p => trivial
  | start j =>
    cases h : s.description <;> simp only [Model.answer, h]
    exacts [trivial, Prog.Calls.ite (RimeCalls.b0 (RimeCalls.zround1 ..) fun _ => trivial) trivial]
  | deliver m r =>
    cases h : s.description <;> rcases h' : s.runs[m]? with _ | ⟨j, _ | a⟩ <;> simp only [Model.answer, h, h']
    iterate 5 trivial
    exact RimeCalls.b0 (RimeCalls.zround ..) fun _ => trivial
  | recover j r =>
    cases h : s.description <;> simp only [Model.answer, h]
    exacts [trivial, Prog.Calls.ite (RimeCalls.b0 (RimeCalls.zrecover ..) fun _ => trivial) trivial]
  | ack j gid => exact Prog.Calls.ite (fun _ => (Prog.Calls.mono (RimeCalls.zsign ..) (Nat.zero_le _)).map) trivial
  | request m y =>
    rcases e : s.processes[m]? with _ | ⟨g, a⟩ <;> simp only [Model.answer, e]
    · trivial
    refine ((Prog.Calls.via (k := 1) (fun z => ?_) (RimeCalls.sess g a.toShare y _)).mono (by omega)).map
    cases z
    all_goals first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
end NilasRoot
