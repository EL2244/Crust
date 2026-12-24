import Coordinator.GView
import Coordinator.GRun
import Coordinator.GRead
import Coordinator.LRerun
/-! A message and the text of its replay. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}
variable {Y : Place → Rerun} {r : Nat}
attribute [local irreducible] Par.send Spec.fetch Par.test Par.Form Mixed.text E2E.Hon.com E2E.Hon.prv

noncomputable def bareT (o : Ops) (x : Mixed) (r : Nat) (i : Place) : Bytes := plain ((x.text o (r + 2) i).m, []) (x.text o (r + 2) i).keys
theorem rp_fit (g : Ctx o x) (a : i ∈ x.c.R.places) (hr : r < 17) (rd : Read o x (r + 2)) :
    Speaks x.c.R (r + 2) i ∧ (runForm x.c.R r i).Fits (x.text o (r + 2) i) ∧ x.c.form (r + 2) i = runForm x.c.R r i := by
  have s : Speaks x.c.R (r + 2) i := (g.speaks _ i).2 (by rw [if_neg (by omega)]; exact a)
  have e : x.c.form (r + 2) i = runForm x.c.R r i := if_pos (by omega)
  exact ⟨s, by have := rd.fit i s; rwa [g.form (by omega), e] at this, e⟩
theorem core_eq (g : Ctx o x) (a : i ∈ x.c.R.places) (hr : r < 16) (rd : Read o x (r + 2)) : coreOf x.c i (r + 2) (x.msg o (r + 2) i) =
    if r = 0 then (bareT o x r i).drop 64 else L.strip o (sums o x (r + 2) i) (x.rs o (r + 2)).th i false (bareT o x r i) := by
  obtain ⟨s, f, -⟩ := rp_fit g a (by omega) rd
  have tl := fc_tags f.2.2.2.2.2.2.2.2.2.2
  rw [f.2.2.2.2.2.2.2.2.2.1, fc_to g.par.2.2.1 a] at tl
  have pt := JPf.plain_tags (x.text o (r + 2) i).m (x.text o (r + 2) i).tags (x.text o (r + 2) i).keys
  have l48 : 64 ≤ (bareT o x r i).length := by rw [bareT, plain, List.length_append, List.length_append, List.length_replicate]; omega
  generalize List.flatMap _ (x.text o (r + 2) i).tags = tb at tl pt
  have en : zeros 64 ++ (x.text o (r + 2) i).enc = bareT o x r i ++ tb := (List.append_assoc ..).symm.trans pt
  unfold coreOf
  by_cases z : r = 0
  · subst z
    obtain ⟨e, l⟩ := rd.two rfl i a
    rw [if_neg (by decide)] at tl
    rw [List.eq_nil_of_length_eq_zero tl, List.append_nil] at en
    rw [if_pos rfl, if_pos rfl, ← en, List.drop_left' (show (zeros 64).length = 64 from List.length_replicate), Nat.zero_add, e, List.length_append, l,
      Nat.add_sub_cancel, List.take_left]
  · obtain ⟨-, l, e⟩ := rd.shut (by omega) i s
    have sk : skip x (r + 2) i = 64 * (x.c.R.places.length - 1) := by rw [(rr_skip g).1, if_neg (by omega), (g.len s).1, if_neg (by omega)]
    have le := congrArg List.length en
    rw [List.length_append, List.length_append, show (zeros 64).length = 64 from List.length_replicate] at le
    have tb' : (if r + 2 ∈ [3, 11, 17] then 32 * (x.c.R.S.filter (· ≠ i)).length else 0) = tb.length := by
      rw [tl]; simp only [List.mem_cons, List.not_mem_nil, or_false, show ¬ r + 2 = 18 by omega]; split <;> rfl
    rw [if_neg (by omega), if_neg z, tb', List.drop_take, ← sk, ← strip_strip (o := o) (sums o x (r + 2) i) (x.rs o (r + 2)).th i false (List.drop _ _), e, en,
      strip_take _ _ _ _ (by rw [List.length_append]; omega), List.take_left' (by omega)]
/-- A replay meets the message exactly if it has its text. -/
theorem sealed_iff (g : Ctx o x) (a : i ∈ x.c.R.places) (hr : r < 16) (rd : Read o x (r + 2)) {Z : Rerun} (e : Z.i = i ∧ Z.tr.length = r)
    (l : (Z.text o x.c (x.ledger o n)).length = (bareT o x r i).length) (d : Z.text o x.c (x.ledger o n) ≠ bareT o x r i) :
    let z := coreOf x.c i (r + 2) (x.msg o (r + 2) i); ∃ t, Z.sealedBy o x.c (x.ledger o n) (x.got o (r + 2) i).2.1 (z.take 64) = some t ∧ t ≠ z := by
  intro z
  have h1 : (Z.text o x.c (x.ledger o n)).take 64 = zeros 64 := (plain_head ..).1
  have h2 : (bareT o x r i).take 64 = zeros 64 := (plain_head ..).1
  have ez : z = _ := core_eq g a hr rd
  unfold Rerun.sealedBy
  dsimp only
  rw [e.1, e.2]
  generalize Z.text o x.c (x.ledger o n) = u at *
  by_cases q : r = 0
  · rw [if_pos q] at ez
    have ne : u.drop 64 ≠ z := fun w => d (by rw [← List.take_append_drop 64 u, h1, w, ez, ← h2, List.take_append_drop])
    refine ⟨_, (if_neg fun w => ne ?_).trans (if_pos (List.eq_nil_of_length_eq_zero (e.2.trans q))), ne⟩
    have w := (List.take_eq_nil_iff.1 w).resolve_left (by decide)
    have := congrArg List.length (ez.symm.trans w)
    rw [w]; exact List.eq_nil_of_length_eq_zero (by rw [List.length_drop] at this ⊢; rw [l]; exact this)
  · rw [if_neg q] at ez
    have so := rd.sum i
    rw [if_neg (by omega)] at so
    have hz : z.take 64 = _ := ez ▸ strip_head _ _ _ _ h2
    have nz : z.take 64 ≠ [] := fun w => by have := congrArg List.length (hz.symm.trans w); rw [fa_len] at this; cases this
    refine ⟨_, (if_neg nz).trans ((if_neg fun w => q (e.2.symm.trans (congrArg List.length w))).trans
      (if_pos ⟨so.1, (strip_head _ _ _ _ h1).trans hz.symm⟩)), fun w => d ?_⟩
    have := congrArg (L.strip o (sums o x (r + 2) i) (x.rs o (r + 2)).th i false) (w.trans ez)
    rw [strip_strip] at this
    exact (strip_strip ..).symm.trans this
theorem twin_text (g : Ctx o x) (h : Told x Y) (a : i ∈ x.c.R.places) (hr : r < 17) (rd : Read o x (r + 2)) : let u := (twin o x i Y r).text o x.c (x.ledger o n)
    u.length = (bareT o x r i).length ∧ (u = bareT o x r i → (x.text o (r + 2) i).m = Hon.strip ((play o x Y (r + 1)).h.getD r .nil i)) := by
  obtain ⟨-, f, ef⟩ := rp_fit g a hr rd
  have sn := twin_send (n := n) g h a hr
  obtain ⟨k, h⟩ := h
  have me : (Y i).i = i := congrArg Rerun.i (h i a).2.1
  have tl : ((play o x Y r).tr i).length = r := E2E.Hon.tr_len ..
  have f' := send_text g a ((twin o x i Y r).view o x.c (x.ledger o n)) .nil (tr := (play o x Y r).tr i) (by omega) (fun z => by
    rw [show ((play o x Y r).tr i).map E2E.Reply.com = _ from E2E.Hon.tr_com .., E2E.Hon.cs_get _ _ _ _ _ (show 1 < r by omega)]
    simp only [E2E.Hon.comAt, E2E.Hon.com, E2E.Hon.h_len, Nat.add_sub_cancel, g.par.2.2.1, Nat.le_refl, not_true_eq_false, if_false, if_true])
    (h i a).2.2 (tg := (x.text o (r + 2) i).tags) (by rw [tl]; exact f.2.2.2.2.2.2.2.2.2)
  intro u
  dsimp only at f'
  rw [tl] at f'
  generalize hk : (if Msg.seeds _ = [] then [] else _ : List Bytes) = keys at f'
  have eu : u = plain (Hon.strip ((play o x Y (r + 1)).h.getD r .nil i), []) keys := by
    rw [← hk, ← sn]; unfold u Rerun.text; dsimp only; rw [show (twin o x i Y r).i = i from me]; rfl
  rw [sn] at f'
  have e1 : zeros 64 ++ Text.enc ⟨keys, Hon.strip ((play o x Y (r + 1)).h.getD r .nil i), _⟩ = _ :=
    (List.append_assoc ..).symm.trans (JPf.plain_tags _ (x.text o (r + 2) i).tags keys)
  rw [← eu] at e1
  have e2 : zeros 64 ++ (x.text o (r + 2) i).enc = bareT o x r i ++ _ := (List.append_assoc ..).symm.trans (JPf.plain_tags ..)
  have l1 := congrArg List.length e1
  have l2 := congrArg List.length e2
  rw [List.length_append, List.length_append (as := u), show (Text.enc _).length = _ from (text_size g.par.2.2.1 (ef ▸ f')).2.1] at l1
  rw [List.length_append, List.length_append (as := bareT o x r i), (text_size g.par.2.2.1 (ef ▸ f)).2.1] at l2
  refine ⟨Nat.add_right_cancel (l1.symm.trans l2), fun w => ?_⟩
  rw [w, ← e2] at e1
  exact congrArg Text.m (text_pre (r := []) (r' := []) f f' (congrArg (· ++ []) (List.append_cancel_left e1).symm))
theorem sealed_same (g : Ctx o x) (a : i ∈ x.c.R.places) (hr : r < 16) (rd : Read o x (r + 2)) {Z : Rerun} (e : Z.i = i ∧ Z.tr.length = r)
    (d : Z.text o x.c (x.ledger o n) = bareT o x r i) {hd u : Bytes} (h : Z.sealedBy o x.c (x.ledger o n) (x.got o (r + 2) i).2.1 hd = some u) :
    u = coreOf x.c i (r + 2) (x.msg o (r + 2) i) := by
  unfold Rerun.sealedBy at h
  dsimp only at h
  rw [e.1, e.2, d] at h
  rw [core_eq g a hr rd]
  split at h; · cases h
  split at h
  · next z => rw [if_pos (show r = 0 from e.2.symm.trans (congrArg List.length z))]; exact (Option.some.inj h).symm
  next z =>
  split at h
  · rw [if_neg fun q => z (List.eq_nil_of_length_eq_zero (e.2.trans q))]; exact (Option.some.inj h).symm
  · cases h
end Threshold.Moulin.Out.G
