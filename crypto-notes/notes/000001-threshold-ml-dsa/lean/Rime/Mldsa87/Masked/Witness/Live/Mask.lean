import Rime.Mldsa87.Masked.Witness.Controls.Spec
import Rime.Mldsa87.Masked.Witness.Live.Hash
import Rime.Mldsa87.Witness.Live.SignToy
import Rime.Witness.Live.KeyZero
open Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live.Sign.M
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds sizes)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each goes_lower free take_const msgOf byte)
open Rime.Mldsa87.Live (Width fine zeroStr toyF use_id use_piece use_nonce use_coins use_abort toyWorld toyTable)
open Rime.Mldsa87.Live.Sign (Move Handler Runs logOf ballOf chal w1_length key_length world take_zero Single shareOf_zero image_zero Zero group zero_mem_pieceLaw plays_dealt tableOf)
open Rime.Mldsa87.MaskedForm.Masked Rime.Mldsa87.MaskedForm.Ctl
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
variable {ρ : Row} {W : World ρ.n} (v : Handler (signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (w : Switch)
def val (u : Dig) (salt : Key) : Values ρ := ev v (values g a u salt)
theorem offer_mem (f : Seed) : v (.h (.handle f)) ∈ (fixed v (Masked.offer (ρ := ρ) (W := W))).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif f) (mem_ev rfl)
theorem offers (r : Room) (hr : r.offer) (o o' f) : (some (v (.h (.handle f))), ⟨some (v (.h (.handle f))), o⟩, [.offer]) ∈
    (fixed v (Ctl.M.stepWith g a w r .offer ⟨o', o⟩)).support := by
  simp only [Ctl.M.stepWith, hr, if_true]; exact mem_bind (offer_mem v f) (mem_ev rfl)
theorem commits (r : Room) (hr : r.offer ∧ r.commit) (u salt o f) (hn : ∀ j, ((val v g a u salt).nonce j).isSome) :
    let x := val v g a u salt
    (some (x.commit, fun k => (cellOf (image g.A ((x.nonce k).getD 0))).wrap + x.pad k, v (.h (.handle f))),
      ⟨if w.offer then some (v (.h (.handle f))) else some u, some ((u, salt), none)⟩, [.offer, .commit]) ∈
    (fixed v (Ctl.M.stepWith g a w r (.commit u salt) ⟨some u, o⟩)).support := by
  simp only [Ctl.M.stepWith, hr.1, hr.2, and_self, if_true]
  refine mem_bind (mem_ev (x := val v g a u salt) rfl) ?_
  rw [if_pos hn]; exact mem_bind (offer_mem v f) (mem_ev rfl)
def content (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sealed : Wraps ρ) (M : Bytes) : Session ρ W :=
  let mu := ev v (digest Masked.fips g.pk (format [] M)); ⟨S, mu, v (.h (.session g.gid mu S (cms ·) sealed)), cms, sealed⟩
theorem reveals (r : Room) (u salt o b S cms sealed M) (hb : w.once → b = none) (hi : a.i ∈ S.1)
    (hm : w.listed → cms a.i = (val v g a u salt).commit) (hr : w.cap → ∀ ct, r.bind ct) : let c := content v g S cms sealed M
    (some (val v g a u salt).sd, ⟨o, some ((u, salt), some c)⟩, [.bind S c.ssid (format [] M)]) ∈
      (fixed v (Ctl.M.stepWith g a w r (.reveal u S cms sealed [] M) ⟨o, some ((u, salt), b)⟩)).support := by
  refine mem_ev ?_
  simp only [Ctl.M.stepWith]
  unfold val at hm
  rw [if_pos ⟨hb, trivial, hi, by decide⟩, ev_bind, if_pos hm, ev_bind, ev_bind, ev_pure, if_pos fun h => hr h _]; rfl
def pads (c : Session ρ W) (sd : Fin ρ.n → Seed) (j : Fin ρ.n) : Dig × Wraps ρ :=
  if j ∈ c.S.1 then v (.h (.commit g.gid j (sd j))) else (c.commits j, 0)
theorem ev_pads (c : Session ρ W) (sd : Fin ρ.n → Seed) : ev v (each ρ.n fun j =>
    if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)) = pads v g c sd := by
  rw [ev_each]; funext j; simp only [pads]; split <;> rfl
def picked (c : Session ρ W) (sd : Fin ρ.n → Seed) : Fin ρ.K → Option Pick := ev v (picks g Masked.fips c (∑ j, (pads v g c sd j).2))
theorem signs (u salt) (c : Session ρ W) (sd) (m : Fin ρ.K) (x : Pick) (h₂ : picked v g c sd m = some x)
    (h₃ : ∀ X, (ev v (Masked.share a c.S (val v g a u salt) X m x.c)).isSome) :
    ∃ z pts, (∀ (w : Switch) r o, (w.seeds → ∀ j, (pads v g c sd j).1 = c.commits j) →
      (some z, ⟨o, if w.spent then none else some ((u, salt), none)⟩, [.answer c.ssid pts]) ∈
      (fixed v (Ctl.M.stepWith g a w r (.sign u sd) ⟨o, some ((u, salt), some c)⟩)).support) ∧ (z m).isSome ∧
      (m.val, x.point) ∈ pts ∧ Single pts := by
  let X : Dig := ev v (Masked.H (.challenges c.ssid fun m => (picked v g c sd m).elim (List.replicate 64 0) (·.ctilde)))
  let z := ev v (each ρ.K fun m => (picked v g c sd m).elim (pure none) fun x => Masked.share a c.S (val v g a u salt) X m x.c)
  have hz : (z m).isSome := by simp only [z, ev_each, h₂]; exact h₃ X
  refine ⟨z, (List.finRange ρ.K).filterMap fun m => (z m).bind fun _ => (picked v g c sd m).map (m, ·.point),
    fun w r o h₁ => ?_, hz, ?_, ?_⟩
  · simp only [Ctl.M.stepWith, if_true]
    refine mem_bind (mem_ev (ev_pads ..)) ?_
    rw [if_pos h₁]
    refine mem_bind (mem_ev (x := picked v g c sd) rfl) ?_
    rw [if_pos ⟨m, by rw [h₂]; rfl⟩]
    exact mem_bind (mem_ev (x := X) rfl) (mem_bind (mem_ev (x := val v g a u salt) rfl) (mem_bind (mem_ev (x := z) rfl) (mem_ev rfl)))
  · refine List.mem_filterMap.2 ⟨m, List.mem_finRange _, ?_⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hz
    rw [hy, h₂]; rfl
  · intro k x x' h h'
    obtain ⟨m, -, e⟩ := List.mem_filterMap.1 h; obtain ⟨m', -, e'⟩ := List.mem_filterMap.1 h'
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, -, e'⟩ := Option.bind_eq_some_iff.1 e'
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y', hy', e'⟩ := Option.map_eq_some_iff.1 e'
    simp only [Prod.mk.injEq] at e e'
    obtain rfl := Fin.ext (e.1.trans e'.1.symm)
    rw [← e.2, ← e'.2, Option.some.inj (hy.symm.trans hy')]

theorem nd_values (u salt) : NoDraw (values g a u salt) :=
  nd_bind (nd_call _) fun _ => nd_bind (nd_each _ _ fun _ => nd_bind (nd_call _) fun _ => nd_map _ (nd_call _)) fun _ =>
  nd_bind (nd_call _) fun _ => nd_bind (nd_call _) fun _ => trivial
abbrev Refuses (r : Room) (x : Req ρ W) (s s' : Link ρ W) : Prop :=
  ∀ o ∈ (fixed v (Masked.step g a r x s)).support, o = (none, s', [])
theorem no_commit (r u u' salt o) (h : u' ≠ u) : Refuses v g a r (.commit u salt) ⟨some u', o⟩ ⟨some u', o⟩ := by
  simp only [Refuses, Masked.step, Option.some.injEq, h, false_and, if_false]; exact all_pure v rfl
theorem no_reveal (r u S cms sealed ctx M o s) (h : ∀ k, s ≠ some (k, none)) :
    Refuses v g a r (.reveal u S cms sealed ctx M) ⟨o, s⟩ ⟨o, s⟩ := by
  rcases s with _ | ⟨k, _ | c⟩
  · exact all_pure v rfl
  · exact (h k rfl).elim
  · exact all_pure v rfl
theorem no_state (r u sd o) : Refuses v g a r (.sign u sd) ⟨o, none⟩ ⟨o, none⟩ := all_pure v rfl
theorem no_listed (r : Room) (u salt S cms sealed M o) (hi : a.i ∈ S.1) (h : cms a.i ≠ (val v g a u salt).commit ∨ ∀ ct, r.bind ct = false) :
    Refuses v g a r (.reveal u S cms sealed [] M) ⟨o, some ((u, salt), none)⟩ ⟨o, none⟩ := by
  simp only [Refuses, Masked.step]
  rw [if_pos ⟨trivial, hi, by decide⟩]
  refine all_bind v (nd_values g a u salt) ?_
  split
  · rename_i e
    refine all_bind v (nd_digest _ (fun _ => nd_call _) _ _) (all_bind v (nd_call _) (all_pure v ?_))
    rw [if_neg (by simp [h.resolve_left (not_not.2 e)])]
  · exact all_pure v rfl
theorem no_sign (r : Room) (k) (c : Session ρ W) (o sd) (h : ¬ ∀ j, (pads v g c sd j).1 = c.commits j) :
    Refuses v g a r (.sign k.1 sd) ⟨o, some (k, some c)⟩ ⟨o, none⟩ := by
  simp only [Refuses, Masked.step, if_true]
  refine all_bind v (nd_each _ _ fun _ => nd_ite _ (nd_call _) trivial) ?_
  erw [ev_pads v g c sd]; rw [if_neg h]; exact all_pure v rfl

abbrev F (ρ : Row) : Prf := toyF ((ρ.vp1, 256), ρ.vp2, 256) (fun _ => ((32 * ρ.V, 1), ρ.V, 1)) fun _ _ => 0
theorem use_sd (K lab) : (F ρ).use K (.abort lab) = (0 : Seed) := by rw [use_abort]; funext i; simp [Block.cut]
abbrev Wd (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (Qs : ℕ) : World ρ.n := world ρ.n C h (F ρ) Qs
def sess : (x : Masked.Point ρ W) → x.Ans
  | .handle r => B.take 64 r | .commit _ _ sd => (B.take 64 sd, 0) | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. => 0
theorem sess_support (x : Masked.Point ρ W) : sess x ∈ x.law.support := by cases x <;> exact mem_unif _
def hand : Handler (signer ρ W) | .h x => sess x | .f y => hash y | .own u => W.prf.use 0 u | .pair _ u => W.prf.use 0 u
section
variable {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {Qs : ℕ} (g : Group (setting ρ (Wd C h Qs))) (a : Share (setting ρ (Wd C h Qs)))
  (u : Dig) (salt : Key)
theorem val_cm : (val hand g a u salt).commit = 0 := by simp [val, values, Masked.H, own, hand, sess, use_sd]
theorem val_sd : (val hand g a u salt).sd = 0 := by simp [val, values, Masked.H, own, hand, sess, use_sd]
theorem val_nonce (hw : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (j) : (val hand g a u salt).nonce j = some 0 := by
  simp only [val, values, ev_bind, ev_pure, ev_each, ev_map, own, ev_call, hand, use_nonce]; exact samp_zeroStr _ hw
theorem sign_fun (hρ : ρ ∈ rows.take 2) (hw : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (hE : a.E = fun _ => 0) (x : Session ρ (Wd C h Qs))
    (b : Bool) (hmu : x.mu = List.replicate 64 (byte b)) (sd m) :
    ∃ z pts, (∀ (w : Switch) r o, (w.seeds → ∀ j, (pads hand g x sd j).1 = x.commits j) →
      (some z, ⟨o, if w.spent then none else some ((u, salt), none)⟩, [.answer x.ssid pts]) ∈
      (fixed hand (Ctl.M.stepWith g a w r (.sign u sd) ⟨o, some ((u, salt), some x)⟩)).support) ∧ (z m).isSome ∧
      (∃ y, (m.val, List.replicate 64 (byte b) ++ w1Encode y) ∈ pts) ∧ Single pts := by
  obtain ⟨y, hy⟩ : ∃ y, picked hand g x sd m =
      some ⟨List.replicate 64 (byte b) ++ w1Encode y, List.replicate 64 (byte b), chal fine (byte b)⟩ := by
    simp only [picked, picks, ev_each, hmu]; exact ev_pick _ _ (fun _ => rfl) ..
  obtain ⟨z, pts, h₂, h₃, h₄, h₅⟩ := signs hand g a u salt x sd m _ hy fun X => by
    have e (lab) : (fun j : Fin 64 => hand (W := Wd C h Qs) (.own (.coins lab)) (.ofNat _ j)) = 0 := by
      funext j; simp only [hand, use_coins]; rfl
    simp only [Masked.share, ev_bind, own, ev_call, e, hE, shareOf_zero, val_nonce g a u salt hw, Option.getD_some,
      accept_zero ρ hρ, if_true, ev_pure, Option.isSome_some]
  exact ⟨z, pts, h₂, h₃, ⟨y, h₄⟩, h₅⟩
theorem sign_ok (hρ : ρ ∈ rows.take 2) (hw : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (hE : a.E = fun _ => 0) (x : Session ρ (Wd C h Qs))
    (b : Bool) (hmu : x.mu = List.replicate 64 (byte b)) (r o sd) (h₁ : w.seeds → ∀ j, (pads hand g x sd j).1 = x.commits j) (m) :
    ∃ z pts, (some z, ⟨o, if w.spent then none else some ((u, salt), none)⟩, [.answer x.ssid pts]) ∈
      (fixed hand (Ctl.M.stepWith g a w r (.sign u sd) ⟨o, some ((u, salt), some x)⟩)).support ∧ (z m).isSome ∧
      ∃ y, (m.val, List.replicate 64 (byte b) ++ w1Encode y) ∈ pts :=
  let ⟨z, pts, q, a', y, _⟩ := sign_fun g a u salt hρ hw hE x b hmu sd m; ⟨z, pts, q w r o h₁, a', y⟩
end
end Rime.Mldsa87.MaskedForm.Live.Sign.M
