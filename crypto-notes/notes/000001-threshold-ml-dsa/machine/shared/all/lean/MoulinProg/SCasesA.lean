import Model.SR.LocalB
import Model.PE.OnW
import Model.PA.Open2
/-! A place alone: the functions of a run read no corrupt set, and one step on a reply. -/
namespace Threshold.JPf.Al
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO E2E.SR
attribute [local irreducible] keygen keygenShape
variable {R : Par} {i : Id}

/-- The places whose tag the inner step takes as false. -/
noncomputable def falseOf (R : Par) (i : Id) (r : Nat) (x : Reply) : List Id := match R.lst r with
  | some ⟨some _, snd, rcv, _⟩ => if i ∈ rcv then snd.filter fun j => j ≠ i ∧ ¬ x.prv.ok j = true else []
  | _ => []
theorem false_eq (tags : List Tag) (J : Join) (tr : List Reply) (x : Reply) :
    (alone R i).falseTags tags J i tr x = falseOf R i tr.length x := by
  unfold Par.falseTags falseOf
  rw [alone_lst]
  split
  · next e =>
    simp only [e]
    split
    · refine List.filter_congr fun j _ => ?_
      by_cases ne : j = i
      · simp [ne]
      · simp only [alone_valid _ _ _ _ _ ne]
    · rfl
  · next h =>
    split
    · next e => exact absurd e (h _ _ _ _)
    · rfl
/-- The entry of a message reads no block for Gauss. -/
theorem ent_blk (s : Strm) (b b' : Nat → Nat → Nat → Nat) (key : Vec) (tr : List Reply) :
    (R.send ⟨s, b⟩ key i tr).ent = (R.send ⟨s, b'⟩ key i tr).ent := by
  have e1 : R.shP ⟨s, b⟩ = R.shP ⟨s, b'⟩ := by funext j t n; cases n <;> rfl
  have e2 : R.shQ ⟨s, b⟩ = R.shQ ⟨s, b'⟩ := by funext j t n; cases n <;> rfl
  have e3 : R.onS ⟨s, b⟩ = R.onS ⟨s, b'⟩ := rfl
  have e4 : R.onW ⟨s, b⟩ = R.onW ⟨s, b'⟩ := by funext j t; exact PE.onW_same rfl rfl rfl
  have e5 : R.onQ ⟨s, b⟩ = R.onQ ⟨s, b'⟩ := rfl
  unfold Par.send
  split
  · unfold Par.sendR
    simp only [apply_ite Msg.ent, e1, e2, Par.dealMsg]
  · split
    · unfold Par.sendP
      simp only [apply_ite Msg.ent, e3, e4, e5]
    · unfold Par.sendKB
      simp only [apply_ite Msg.ent, e1, e2, Par.dealMsg]
theorem ent_view {v v' : View} (h : v.s = v'.s) (key : Vec) (tr : List Reply) : (R.send v key i tr).ent = (R.send v' key i tr).ent := by
  obtain ⟨s, b⟩ := v
  obtain ⟨s', b'⟩ := v'
  cases h
  exact ent_blk ..
/-- Only a rounder of a batch opens seeds. -/
theorem seeds_ne {v : View} {key : Vec} {tr : List Reply} (h : (R.send v key i tr).seeds ≠ []) : R.kind = .batch ∧ i ∈ R.D := by
  refine Classical.byContradiction fun c => h ?_
  unfold Par.send
  split
  · unfold Par.sendR
    simp only [apply_ite Msg.seeds, Par.dealMsg, ite_self]
  · split
    · next p =>
      have d : i ∉ R.D := fun d => c ⟨p.1, d⟩
      unfold Par.sendP
      simp only [apply_ite Msg.seeds, d, and_false, if_false, ite_self]
    · have d : ∀ r, ¬ (R.kind = .batch ∧ r = 2 ∧ i ∈ R.D) := fun _ d => c ⟨d.1, d.2.2⟩
      unfold Par.sendKB
      simp only [apply_ite Msg.seeds, Par.dealMsg, d, if_false, ite_self]
theorem aud_lt (cs : List Common) : ∀ c ∈ audOf R cs, c < nPairs R := by
  unfold audOf nPairs
  split
  · unfold Par.pDraw
    split
    · split
      · next h => exact h.2.2.1
      · exact nofun
    · exact nofun
  · unfold Par.draw
    split
    · split
      · next h => exact h.2.2.1
      · exact nofun
    · exact nofun
theorem nPairs_le (ok : R.Ok) (hk : R.kind = .batch) : nPairs R ≤ 64 := by
  have k := ok.K_ok hk
  unfold nPairs
  split
  · next p =>
    obtain ⟨p1, p2, _⟩ := ok.P_ok p
    have e : R.task.k = R.K / 4 := by
      unfold Par.task; rw [dif_pos ⟨ok.f_pos, p1, p2, ok.S_len, by omega⟩]
    unfold Index.Task.Kc Index.Task.Ka Index.Task.K
    omega
  · omega
/-- One step on a reply. -/
theorem step_reply (ω : Om) (t : RunSt) (J : Join) (x : Reply) (hJ : t.join i = some J) (hd : t.dead i = false)
    (hr : (t.tr i).length < R.stop i) :
    (alone R i).step ω t (.reply i x) =
      if ¬ (R.Form i (t.tr i).length x ∧ ∀ L, R.lst (t.tr i).length = some L → i ∈ L.snd →
          x.com.ents i = (R.send (view (alone R i).C ω i J) J.key i (t.tr i)).ent) then (.quiet, { t with dead := E2E.upd t.dead i true })
      else match falseOf R i (t.tr i).length x with
        | j :: _ => (if R.kind = .batch then .complaint j else .quiet, { t with dead := E2E.upd t.dead i true })
        | [] => if R.test ((t.tr i).map (·.com)) x.com then (alone R i).emit ω t J i (t.tr i ++ [x])
          else (.quiet, { t with dead := E2E.upd t.dead i true }) := by
  unfold Par.step
  simp only [hJ]
  rw [if_neg (by rw [hd, alone_stop]; intro c; rcases c with c | c; exact nomatch c; omega), false_eq]
  unfold Par.Own
  rw [alone_send, alone_Form, alone_lst, alone_test, alone_kind]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  cases falseOf R i (t.tr i).length x <;> rfl
theorem emit_eq (ω : Om) (t : RunSt) (J : Join) (tr : List Reply) :
    (alone R i).emit ω t J i tr = let v := view (alone R i).C ω i J
      if tr.length = R.stop i ∧ R.keeps i then
        (.pass (R.out v i tr) (tr.map (·.com)) (R.conv v i (R.out v i tr)), { t with tr := E2E.upd t.tr i tr })
      else (.msg (R.send v J.key i tr), { t with tr := E2E.upd t.tr i tr, tags := R.newTags J i tr (R.send v J.key i tr) ++ t.tags }) := by
  unfold Par.emit
  rw [alone_send, alone_out, alone_conv, alone_stop, alone_keeps, alone_newTags]
  all_goals rfl
end Threshold.JPf.Al
