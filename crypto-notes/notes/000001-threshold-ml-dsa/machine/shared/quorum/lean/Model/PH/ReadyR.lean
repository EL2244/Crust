import Model.PH.ReadyI
import Model.PH.ShutR
set_option exponentiation.threshold 400
/-! From the shares of ready processes to those in the vault. -/
namespace E2E.SR.Ft
open MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

theorem up_partySlot (H : RInv c s x σ z) {hd rid} {P : RProc K} (m : P ∈ s.procs) (u : RO.Up c.U hd rid P) :
    ∃ P', UpI c.W z.w.1 (σ.num rid) (c.U.par hd) P' ∧ P'.i = P.i ∧ P'.cs = P.cs ∧ P'.st = P.st ∧ z.w.2.1.out (σ.num rid) P.i = P.out ∧
      z.w.2.1.key (σ.num rid) P.i = P.share ∧ P'.wh = P.wh ∧ P'.key = hd.kh ∧ hd.kh.isSome := by
  obtain ⟨d, rfl, kb, r, cs, n, ln⟩ := u
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((H.procs P m).static.kh (by rw [kb]; nofun)).1
  obtain ⟨h, hP⟩ := List.getElem?_of_mem m
  obtain ⟨Q, _, ρ, P', cm, He⟩ := here_of H hP d r n hk (.inl ⟨kb, ln⟩)
  have o := He.partySlot.out
  have p := He.partySlot.up
  have a := He.partySlot.par
  rw [He.hrid, He.eqs.1, He.eqs.2.2.2.2.1, He.eqs.2.2.2.2.2] at o
  rw [He.hrid, ← He.hcs] at p
  rw [He.eqs.2.1] at a
  exact ⟨P', ⟨⟨_, p.here⟩, p.run, a, He.partySlot.kind, cs, p.cs, ln⟩, He.partySlot.pi.trans He.eqs.1, p.cs.trans n.symm, He.st, o.1, o.2, He.wh.1,
    p.key.trans hk.symm, by rw [hk]; rfl⟩
theorem ready_fit (H : RInv c s x σ z) {C} (f : FitReady c.W C z.w.1 z.w.2.1) {hd rid} (u : ∃ P ∈ s.procs, RO.Up c.U hd rid P) :
    ∃ y d live a ka fam, Truth (c.U.par hd) y d live a ka fam (fun i => (z.w.2.1.key (σ.num rid) i).sec) ∧ ∀ P ∈ s.procs, RO.Up c.U hd rid P →
      Sits c.U s hd rid y d live fam (fun i => (z.w.2.1.key (σ.num rid) i).sec) P ∧ C (rhoAt hd.kh) a P.wh := by
  obtain ⟨P₀, m₀, u₀⟩ := u
  obtain ⟨y, d, live, a, ka, fam, t, al⟩ := f _ _ ⟨_, (up_partySlot H m₀ u₀).choose_spec.1⟩
  refine ⟨y, d, live, a, ka, fam, t, fun P m u => ?_⟩
  obtain ⟨P', v, e1, e2, e3, e4, e5, e6, e7, -⟩ := up_partySlot H m u
  have b := al P' v
  rw [e1, e2, e3, e4, e6, e7] at b
  obtain ⟨b0, b1, b2, b3, b5, b6, b7⟩ := b
  refine ⟨⟨b1, b2, b3, congrArg Vec.sec e5.symm, b5, b6, fun Q mQ uQ ne => ?_⟩, b0⟩
  obtain ⟨Q', w, g1, -, -, g4, -⟩ := up_partySlot H mQ uQ
  have := b7 Q' w (g1 ▸ ne)
  rwa [g1, g4] at this
end E2E.SR.Ft

namespace E2E.RO
open MM Fields Classical Skel E2E E2E.SR E2E.SR.Ft
variable {K : Kem1}

attribute [local irreducible] playV rplay sstep in
theorem ready_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) {α : Type} (A : RAdv K α) :
    rplay U cap np false (Borne U) A (runready U) (boxESys K cd nk cm) ≤ cap.run * (1 / 2 ^ 384) :=
  Rat.le_trans (rplay_v cd U cap np nk cm sm A (fun _ _ => True) _ (fun s v => ¬ FitReady (wide U cap) (fun _ _ _ => True) s v)
    (fun _ => SK.All.triv _) fun _ _ _ _ _ _ H _ y => decide_eq_false fun n => y fun g => n fun _ _ u =>
      let ⟨x, d, l, a, ka, fam, t, al⟩ := ready_fit H g u; ⟨x, d, l, a, ka, fam, _, t, fun P m v => (al P m v).1⟩)
    (playV_off (wide U cap) cap _ _ PB.OffR (fun _ => PB.offR_never) fun _ _ _ _ I y => PB.offR_of I fun f => y fun n R u =>
      let ⟨x, d, l, a, ka, fam, t, al⟩ := f n R u; ⟨x, d, l, a, ka, fam, t, fun P v => ⟨trivial, (al P v).2⟩⟩)
end E2E.RO
