import Rime.Estimates.Proof.ShownKeep
import Rime.Estimates.Proof.Via
import Rime.Estimates.Repair.Proof.ShownPlan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
export Rime.Estimates.Shown (Rel rel_same sign_end)
attribute [local irreducible] accept steer
variable {ρ : Row} {W : World ρ.n}
section
variable (τ : Asks ρ W) (g : Group (Gs ρ W)) (a : Share (Gs ρ W))
def Held (k : Dig × Key) (f : Masked.Flagged ρ W) (z : Fin ρ.K → Option (Vec 5 Fq × Bytes)) : Prop := ∀ m,
  (z m).map (fun x => x.1 + scale (Hop.eval (fun y => τ (.f y)) (challenge x.2)) ((ρ.L : Fq)⁻¹ • modq (centre τ g a f.S).1)) =
    (f.c m).map fun c => Hop.eval τ (Masked.share a f.S (Hop.eval τ (Masked.values g a k.1 k.2)) f.X m c)
inductive Tie : Masked.Link ρ W → Keep ρ W → Rest.Masked.Link ρ W → Prop
  | idle (o S) : Tie ⟨o, none⟩ ⟨S, none⟩ ⟨o, none⟩
  | committed (o k S) : Tie ⟨o, some (k, .committed)⟩ ⟨S, none⟩ ⟨o, some (k, none)⟩
  | revealed (o k c) : Tie ⟨o, some (k, .revealed c)⟩ ⟨some c.S, none⟩ ⟨o, some (k, some (toContent c))⟩
  | flagged (o k f z) : Held τ g a k f z → Tie ⟨o, some (k, .flagged f)⟩ ⟨some f.S, some (k.1, z)⟩ ⟨o, none⟩
def Both (x : Rest.Masked.Req ρ W) (e : Keep ρ W) (r : Option (up x).Rep × Masked.Link ρ W × List (Note (Gs ρ W)))
    (r' : Option x.Rep × Rest.Masked.Link ρ W × List (Note (Gs ρ W))) : Prop :=
  r.1 = r'.1.map (back x) ∧ r.2.2 = r'.2.2 ∧ Tie τ g a r.2.1 (after x r'.1 r'.2.2 e) r'.2.1
abbrev low : Rest.Share (Gs ρ W) := ⟨a.i, a.ks, slots a.E (centre τ g a)⟩
end
variable {τ : Asks ρ W} {τ' : Asks' ρ W} {g : Group (Gs ρ W)} {a : Share (Gs ρ W)} {l e l'} {room : Room}
theorem Tie.offer (t : Tie τ g a l e l') : l.offer = l'.offer ∧ ∀ o, Tie τ g a { l with offer := o } e { l' with offer := o } := by
  cases t <;> exact ⟨rfl, fun _ => by constructor <;> assumption⟩
variable (h : Agree τ τ') (t : Tie τ g a l e l')
include h t
theorem rel_offer : Rel τ τ' (Both τ g a .offer e) (Masked.step g a room .offer l) (Rest.Masked.step g.toGroup (low τ g a) room .offer l') := by
  rw [Masked.step, Rest.Masked.step]
  refine rel_ite Iff.rfl (fun _ => rel_bind h.offer fun u u' e => rel_pure ?_) fun _ => rel_pure ⟨rfl, rfl, t⟩
  subst e; exact ⟨rfl, rfl, t.offer.2 _⟩
theorem rel_commit (u salt) : Rel τ τ' (Both τ g a (.commit u salt) e) (Masked.step g a room (.commit u salt) l)
    (Rest.Masked.step g.toGroup (low τ g a) room (.commit u salt) l') := by
  rw [Masked.step, Rest.Masked.step]
  refine rel_ite (by rw [t.offer.1]) (fun _ => rel_both (nd_values _ _ _ _) (nd_values' _ _ _ _) ?_) fun _ => rel_pure ⟨rfl, rfl, t⟩
  rw [h.values]
  generalize Hop.eval τ (Masked.values g a u salt) = v
  refine rel_ite Iff.rfl (fun _ => rel_bind h.offer fun u u' e => rel_pure ?_) fun _ => rel_pure ⟨rfl, rfl, t.offer.2 _⟩
  subst e; exact ⟨rfl, rfl, .committed ..⟩
set_option maxRecDepth 2048 in
theorem rel_reveal (u S cms sealed ctx M) : Rel τ τ' (Both τ g a (.reveal u S cms sealed ctx M) e)
    (Masked.step g a room (.reveal u S cms sealed ctx M) l) (Rest.Masked.step g.toGroup (low τ g a) room (.reveal u S cms sealed ctx M) l') := by
  cases t with
  | idle o S => exact rel_pure ⟨rfl, rfl, .idle ..⟩
  | revealed o k c => exact rel_pure ⟨rfl, rfl, .revealed ..⟩
  | flagged o k f z d => exact rel_pure ⟨rfl, rfl, .flagged _ _ _ _ d⟩
  | committed o k S' =>
    simp only [Masked.step, Rest.Masked.step]
    refine rel_ite Iff.rfl (fun _ => rel_both (nd_values _ _ _ _) (nd_values' _ _ _ _) ?_) fun _ => rel_pure ⟨rfl, rfl, .committed ..⟩
    rw [h.values]
    generalize Hop.eval τ (Masked.values g a u k.2) = v
    refine rel_ite Iff.rfl (fun _ => rel_both (noDraw_digest nd_fips _ _) (noDraw_digest nd_fips' _ _) ?_) fun _ => rel_pure ⟨rfl, rfl, .idle ..⟩
    rw [h.digest]
    refine rel_both (nd_H _) (nd_H' _) (rel_pure ?_)
    rw [h.ct]
    generalize Hop.eval τ (Masked.H _) = ct
    cases room.bind ct
    · exact ⟨rfl, rfl, .idle ..⟩
    · exact ⟨rfl, rfl, .revealed _ _ ⟨S, _, ct, cms, sealed⟩⟩
omit h t in
theorem rest_eq (S) : Rest.shareOf (slots a.E (centre τ g a)) a.i S = Masked.rest a.i a.E (Hop.eval τ (noise (.estimate g.sid) id a.i)) S := by
  unfold Rest.shareOf Masked.rest centre; simp only [slots]
omit t in
theorem share_eq (S v X m c) : Hop.eval τ' (Rest.Masked.share (low τ g a) S (toValues v) X m c) =
    if Hop.eval τ (Masked.flag (Masked.rest a.i a.E (Hop.eval τ (noise (.estimate g.sid) id a.i)) S) v X m c) then
      some (Hop.eval τ (Masked.share a S v X m c) - scale c ((ρ.L : Fq)⁻¹ • modq (centre τ g a S).1)) else none := by
  simp only [Rest.Masked.share, Masked.flag, Masked.share, eval_bind, eval_pure]
  rw [h.coin, h.coins]
  rw [← rest_eq]
  generalize accept ρ.Z ρ.L ρ.lnMZ c _ _ _ = o
  cases o
  · rfl
  · simp only [if_true, eval_bind, eval_pure]
    rw [h.mask, h.masks, eq_comm, Option.some.injEq, sub_eq_iff_eq_add, ← rest_add _ _ _ _ _ (centre τ g a S)]
    rfl
theorem rel_sign (u sd) : Rel τ τ' (Both τ g a (.sign u sd) e) (Masked.step g a room (.sign u sd) l)
    (Rest.Masked.step g.toGroup (low τ g a) room (.sign u sd) l') := by
  cases t with
  | idle o S => exact rel_pure ⟨rfl, rfl, .idle ..⟩
  | committed o k S => exact rel_pure ⟨rfl, rfl, .committed ..⟩
  | flagged o k f z d => exact rel_pure ⟨rfl, rfl, .flagged _ _ _ _ d⟩
  | revealed o k c =>
    simp only [Masked.step, Rest.Masked.step]
    refine rel_ite Iff.rfl (fun hu => rel_same (noDraw_each fun _ => noDraw_if (nd_H _) (noDraw_pure _))
      (noDraw_each fun _ => noDraw_if (nd_H' _) (noDraw_pure _)) ?_ fun pads _ => rel_ite Iff.rfl (fun _ => rel_same
        (noDraw_each fun _ => noDraw_steer nd_fips _ _ _ _ _) (noDraw_each fun _ => noDraw_steer nd_fips' _ _ _ _ _) (h.picks g.toGroup c _)
        fun p hp => rel_ite Iff.rfl (fun _ => rel_same (nd_H _) (nd_H' _) (h.x _ _) fun X _ =>
          rel_both (nd_values _ _ _ _) (nd_values' _ _ _ _) ?_) fun _ => rel_pure ⟨rfl, rfl, .idle ..⟩)
        fun _ => rel_pure ⟨rfl, rfl, .idle ..⟩) fun _ => rel_pure ⟨rfl, rfl, .revealed ..⟩
    · simp only [eval_each]
      funext j
      by_cases k : j ∈ c.S.1
      · rw [if_pos k, if_pos k, h.cm]
      · rw [if_neg k, if_neg k]; rfl
    subst hu
    rw [h.values]
    refine rel_left (noise_noDraw _ _ _) (rel_both (nd_flags _ _ _ p) (nd_shares' _ _ _ _ p) (rel_pure ?_))
    generalize hf : Hop.eval τ (each _ _) = f
    generalize hz : Hop.eval τ' (each _ _) = z
    rw [eval_each] at hf hz
    have key (m) : z m = ((p m).filter fun _ => f m).map fun x =>
        Hop.eval τ (Masked.share a c.S (Hop.eval τ (Masked.values g a k.1 k.2)) X m x.c) -
          scale x.c ((ρ.L : Fq)⁻¹ • modq (centre τ g a c.S).1) := by
      rw [← hf, ← hz]; beta_reduce
      rcases p m with _ | x
      · rfl
      · simp only [Option.elim_some]
        rw [share_eq h]
        generalize Hop.eval τ (Masked.flag _ _ _ _ _) = b
        cases b <;> rfl
    obtain ⟨e₁, e₂⟩ := sign_end (p := p) (f := f) (fun m e => by rw [← hf]; beta_reduce; rw [e]; rfl) key
    refine ⟨congrArg some e₁, congrArg (fun o => [Note.answer c.ssid ((List.finRange ρ.K).filterMap o)]) e₂,
      .flagged o k ⟨c.S, X, _⟩ _ fun m => ?_⟩
    show ((z m).map fun y => (y, noted [.answer c.ssid ((List.finRange ρ.K).filterMap fun m => (z m).bind fun _ =>
      (p m).map fun x => (m.val, x.point))] m)).map _ = (((p m).filter fun _ => f m).map (·.c)).map _
    rw [← e₂, key]
    rcases e : (p m).filter fun _ => f m with _ | x
    · rfl
    have n := lookup_given (o := fun m : Fin ρ.K => ((p m).filter fun _ => f m).map fun x => (m.val, x.point))
      (fun _ _ hy => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy; rfl) (m := m) (x := x.point) (by rw [e]; rfl) (List.mem_finRange m)
    have q := (Option.filter_eq_some_iff.1 e).1
    rw [hp, Masked.picks, eval_each] at q
    have s := pick_spec τ q
    rw [show (fun y => Hop.eval τ (Masked.fips y)) = fun y => τ (.f y) from rfl] at s
    simp only [Option.map_some, noted, List.flatMap_cons, List.flatMap_nil, List.append_nil, n, Option.getD_some, ← s, sub_add_cancel]
omit h in
theorem answer_eq (u want) : let r := Hop.eval (fun y => τ (.f y)) (reply (centre τ g a) u want e)
    ∃ m, fixed τ (Masked.step g a room (.answer u want) l) = .pure (r.1, m, []) ∧ Tie τ g a m r.2 l' := by
  cases t with
  | idle o S => cases S <;> exact ⟨_, rfl, .idle ..⟩
  | committed o k S => cases S <;> exact ⟨_, rfl, .committed ..⟩
  | revealed o k c => exact ⟨_, rfl, .revealed ..⟩
  | flagged o k f z d =>
    simp only [Masked.step, reply]
    by_cases c : k.1 = u ∧ #{m | want m} ≤ 4
    · rw [if_pos c, if_pos c]
      refine ⟨⟨o, none⟩, ?_, by simp only [eval_map]; exact .idle ..⟩
      obtain ⟨rfl, -⟩ := c
      rw [fixed_eval τ (noDraw_bind (nd_values _ _ _ _) fun _ => noDraw_bind
        (noDraw_each fun _ => noDraw_elim _ (noDraw_pure _) fun _ => noDraw_map _ (nd_share _ _ _ _ _ _)) fun _ => noDraw_pure _)]
      simp only [eval_bind, eval_map, eval_each, eval_pure]
      refine congrArg (fun z => PMF.pure (some z, _, _)) (funext fun m => ?_)
      have := d m
      rcases e : z m with _ | x <;> rcases e' : f.c m with _ | c <;> rw [e, e'] at this
      · rfl
      · cases this
      · cases this
      · cases want m
        · rfl
        · exact (eval_map τ _ _).trans (this.symm.trans (by symm; exact eval_map _ _ _))
    · rw [if_neg c, if_neg c]; exact ⟨_, rfl, .flagged _ _ _ _ d⟩
omit h t
theorem keeps : Keeps := fun ρ W => ⟨Tie, fun _ _ _ => .idle .., fun τ τ' g a room x l e l' F F' h t le => by
  have k : Rel τ τ' (Both τ g a x e) (Masked.step g a room (up x) l) (Rest.Masked.step g.toGroup (low τ g a) room x l') := by
    cases x
    exacts [rel_offer h t, rel_commit h t _ _, rel_reveal h t _ _ _ _ _ _, rel_sign h t _ _]
  refine k F F' fun ⟨r, m, n⟩ ⟨r', m', n'⟩ ⟨e₁, e₂, e₃⟩ => ?_
  obtain rfl : r = r'.map (back x) := e₁
  obtain rfl : n = n' := e₂
  exact le _ _ _ _ e₃, fun _ _ _ _ u want _ _ _ t => answer_eq t u want⟩
end Rime.Estimates.Repair.Shown
