import Model.TR.PhP
import Model.TR.PhQ
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {m : Inner}
  {ρ : Rec K} {P' : Proc} {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {κ : Kap} {φ : RPhase} {γ δ : Type}
  {S : γ → SB K → δ → RW K → Prop}

theorem pl_len {R : Par} (ok : R.Ok) : R.S.length ≤ 128 := by
  have n : (R.S.map Fin.val).Nodup := List.Pairwise.map _ (fun _ _ k => Nat.ne_of_lt k) ok.S_sorted
  have := n.length_le_of_subset (l₂ := List.range 128) fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; exact List.mem_range.2 (ok.S_old i hi)
  simpa using this
theorem pl_shuts {G : PartySlot} {J ts : List Nat} {L st o u v} {i : Id} {f : Id → What → Vec → Prop} (hG : G.W.length ≤ 128)
    (h1 : f i (.v st J (withKits J ts o)) u) (h2 : f i (.row G J L) v) : ∀ a ∈ shuts G J L o, ShutOk f i J a := fun a ha => by
  rcases List.mem_append.1 ha with q | q
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 q
    have := List.mem_range.1 hj
    exact ⟨hG, Nat.succ_pos j, by omega, v, h2⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 q
    refine ⟨st, _, u, (nonces J).getD (b.2 / 2) 0, 2 * ts.getD (b.2 / 2) 0 + b.2 % 2, h1, ?_⟩
    unfold withKits
    rw [List.getElem?_map, List.getElem?_zipIdx, List.mem_zipIdx_iff_getElem?.1 hb, Nat.zero_add]; rfl
theorem two_tri (H : RInv c s x σ z) (A : InPh s h t P rid cs k φ) (r : φ.r = 2) (a : RReply) (sum : Bytes) (lk : Nat) :
    Tri c (Lost c.U) (ronline c.U c.E s h P cs k t φ a sum lk) (sTwo c.cd c.U c.nk c.cm σ h (eraseP P) rid cs t φ a lk) x z (Rel c) := by
  have r1 : φ.r ≠ 1 := by omega
  unfold ronline sTwo
  dsimp only
  rw [if_neg r1, if_pos r]
  refine checks_tri A H (.inr ⟨_, rfl⟩) fun tg y z₁ H₁ _ ni ev => tri_ite (fun _ => Tri.ret ⟨rfl, H₁⟩) fun ct => ?_
  obtain ⟨Q, m, ρ, P', cm, He, ph⟩ := A.here H₁
  obtain ⟨⟨b, ch⟩, -, own⟩ := ph.two r1
  obtain ⟨u1, u2, u3, u4, u5, -, ok, -⟩ := He.up H₁.inv
  have sn := He.seen H₁.inv (ok := What.isV φ.I) (Classical.not_not.1 ct) ni ⟨_, ⟨_, _, rfl⟩, own⟩ fun j hj q => by
    obtain ⟨_, κ, d, w, ⟨_, _, _, _, p, -⟩, ch', iv, sd⟩ := ev j hj q
    obtain ⟨_, _, _, _, p₀, -⟩ := ph.beg
    obtain ⟨e1, e2, -⟩ := ch'.inj H₁.inv.sound ch
    have e3 : κ.1 = rid := (p₀.task H₁.inv p).2 e1
    exact ⟨w, e2 ▸ iv, e3 ▸ sd⟩
  have sp := speaks_row (u := z₁.w.2) u1 u2 u3 u4 sn
  rw [u5] at sp
  refine He.speak H₁ sp nofun fun σ₂ W e H₂ M => ?_
  refine Tri.bind ((shuts_tri A (sent lk) _ y _ H₂ (pl_shuts (pl_len ok) (M.said _ own) (by rw [e]; exact List.mem_cons_self))).mono
    (fun _ _ _ _ q => q) nofun) fun l y₃ l' z₃ ⟨q, H₃, _⟩ => Tri.ret ⟨by rw [q]; rfl, ?_⟩
  obtain ⟨_, _, _, _, _, He₃, p⟩ := A.here H₃
  refine H₃.setPh A.hP A.hc He₃.len A.hφ { φ with r := 3 } ⟨rfl, rfl⟩ P.unused (fun _ q => .inl q) fun _ _ q1 q2 => ?_
  cases A.hr.symm.trans q1; cases A.hk.symm.trans q2
  exact ⟨p.beg, p.len, p.sign, p.mu, nofun, fun _ => p.two r1⟩

end E2E.TR
