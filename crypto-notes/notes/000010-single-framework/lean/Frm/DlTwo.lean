import Frm.DlMany
import Frm.DlGate
import Frm.DlStd
import Frm.KeyEager
import Frm.KeyWide
namespace Frm.Dl
open Skel Skel.Dist Comp Lean.Grind Frm.Lss Frm.Key Frm.Std
variable {Pt K Pb L X O A C : Type}

/-- A source beside a mask that is drawn at the start is Born if the source is. The mask is shared when its first holder is named. -/
noncomputable def eagerBorn (M : Dist X) (p : Pb) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) :
    Born (eager M p Y).init (eager M p Y).hon (eager M p Y).adv where
  entry (s : X × List Pt × Y.σ) g := match g with | 0 => some (p, s.1) | g + 1 => Z.entry s.2.2 g
  val (s : X × List Pt × Y.σ) g := match g with | 0 => some s.1 | g + 1 => Z.val s.2.2 g
  Live (s : X × List Pt × Y.σ) g := match g with | 0 => s.2.1 ≠ [] | g + 1 => Z.Live s.2.2 g
  born a c := match a, c with | .inl _, _ => some 0 | .inr a, .inr c => (Z.born a c).map (· + 1) | _, _ => none
  Ok (s : X × List Pt × Y.σ) := Z.Ok s.2.2
  ok0 s h := by obtain ⟨t, ht, h⟩ := supp_bind h; obtain ⟨_, _, rfl⟩ := supp_map h; exact Z.ok0 t ht
  okS s a r h o := by
    cases a with
    | inl i => rw [supp_pure h]; exact o
    | inr a => obtain ⟨t, ht, rfl⟩ := supp_map h; exact Z.okS _ a t ht o
  start s g h := by
    obtain ⟨t, ht, h⟩ := supp_bind h; obtain ⟨_, _, rfl⟩ := supp_map h
    cases g with
    | zero => exact fun x => x rfl
    | succ g => exact Z.start t g ht
  read s i g o := by
    cases g with
    | zero => exact ⟨_, rfl, fun z e => by dsimp only at e; split at e; exact ⟨e, List.ne_nil_of_mem ‹_›⟩; cases e⟩
    | succ g =>
      obtain ⟨x, e, hx⟩ := Z.read s.2.2 i g o
      refine ⟨x, ?_, hx⟩
      show (Y.hon s.2.2 (i, g)).map (fun r => (r.1, (s.1, s.2.1, r.2))) = _
      rw [e]; exact map_pure' _ _
  keep s a r g z h e := by
    cases a with
    | inl i => rw [supp_pure h]; cases g <;> exact e
    | inr a => obtain ⟨t, ht, rfl⟩ := supp_map h; cases g; exact e; exact Z.keep _ a t _ z ht e
  live s a r g h e := by
    cases a with
    | inl i => rw [supp_pure h] at e; cases g; exact .inr rfl; exact .inl e
    | inr a =>
      obtain ⟨t, ht, rfl⟩ := supp_map h
      cases g; exact .inl e
      exact (Z.live _ a t _ ht e).imp id fun x => by simp only [x, Option.map_some]
  link s g z e := by cases g; cases e; rfl; exact Z.link _ _ z e
  stay s a r g x h e := by
    cases a with
    | inl i => rw [supp_pure h]; cases g <;> exact e
    | inr a => obtain ⟨t, ht, rfl⟩ := supp_map h; cases g; exact e; exact Z.stay _ a t _ x ht e
  fixed s a r g h e := by
    cases a with
    | inl i => cases e; rfl
    | inr a =>
      obtain ⟨t, ht, rfl⟩ := supp_map h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e
      exact Z.fixed _ a t k ht hk

variable [CommRing K] [Mod K X] [Mod K O]
variable {M : Dist X} (p : Pb) (cor nw : Pt → Bool) (deg : Nat → Nat) (pt inv : Pt → K)
  (bad : Nat → List Pt) (hu : ∀ i, inv i * pt i = 1) (few : ∀ c, (bad c).length ≤ deg c)
  (hc : ∀ j, cor j = true → j ∈ bad (nw j).toNat) (ap : ∀ i j, i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (pt i - pt j) = 1)
  (Q : List Pt → Prop)
  (hQ : ∀ W, Q W → W.Nodup ∧ ∃ c, (∀ j ∈ W, (nw j).toNat = c) ∧ deg c + 1 ≤ (W.filter fun j => !cor j).length)
  {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n : Nat}
omit [CommRing K] [Mod K X] [Mod K O] in
include hQ in
theorem two_honest (W) (h : Q W) : ∃ j ∈ W, cor j = false := by
  obtain ⟨-, c, -, k⟩ := hQ W h
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := W.filter fun j => !cor j) (by omega)
  exact ⟨j, (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2⟩
include hu few hc ap hQ hn hm
/-- **Shamir openings for two committees on the ordinary dealer** realize F_open on the standard source beside a mask. -/
theorem two_layer :
    let S := fun bad => shamir (fun i => (nw i).toNat) deg pt inv bad
    let Z := eagerBorn M p (stdBorn gen pub D mk n)
    Realizes 0 (engine (L := L) (O := O) (S fun _ => []) (linBox K cor Q) (dealerN (S fun _ => []) cor (coinsN (S fun _ => []) u 2) Z))
      ((((simN Pt cor 2 (coinsN (S fun _ => []) u 2) Z.born).left _ _).right _ _).comp (sim (S bad) cor _ _))
      ((box (linBox K cor Q)).on ((masked M p).on (stdSrc gen pub D mk n))) := by
  intro S Z
  refine Le.trans0 (lss_of (S bad) (linBox K cor Q) (shamir_hides hu few hc)
    (shamir_quorum ap hQ) (fun _ _ h => h) (dealerN_realizes (S := S bad) _ Z (fun i => ?_) (shamir_hides hu few hc) hn hm))
    (Le.simu _ (Le.proto _ (eager_le M p _)))
  show (nw i).toNat < 2
  cases nw i <;> decide
/-- **Resharing between two committees on the ordinary dealer, for any target of openings**: each committee has its own degree
and its own bound, and the dealer's polynomials do not depend on the corrupt set. -/
theorem two_committees (hM : Flip K M) :
    let S := fun bad => shamir (fun i => (nw i).toNat) deg pt inv bad
    let Z := eagerBorn M p (stdBorn gen pub D mk n)
    Realizes 0 (reshWide (L := L) (O := O) K id cor nw Q
        (engine (S fun _ => []) (linBox K cor Q) (dealerN (S fun _ => []) cor (coinsN (S fun _ => []) u 2) Z)))
      (((((((((simN Pt cor 2 (coinsN (S fun _ => []) u 2) Z.born).left _ _).right _ _).comp (sim (S bad) cor _ _)).left _ _).right _ _).comp
        (simResh (Code.inl (K := K)) M cor nw Q _ _)).right _ _).comp (Pub.simNarrow (wide K Pb O id) _ _)
        |>.comp ((simStdMoved Pb nw).right _ _))
      ((box (linBox K cor Q)).on (stdSrc gen pub D mk n)) :=
  ((reshare_any p cor nw Q (two_honest cor nw deg Q hQ) hM (two_layer p cor nw deg pt inv bad hu few hc ap Q hQ hn hm)).trans
    ((moved_std gen pub D mk n nw).under _)).mono (by grind)

end Frm.Dl
