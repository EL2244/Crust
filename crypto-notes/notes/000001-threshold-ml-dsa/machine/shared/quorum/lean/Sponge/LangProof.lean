import Sponge.LangTable
import Sponge.LangCall
import Lang.Link
/-! The procedures of the sponge over the table. -/
namespace Threshold.Lang
open Kp Threshold.Keccak
open Sponge (sponge firstBlock keccakF lanesOf feedF outF feedF_append feedF_pos)
variable {π : Sponge.St → Sponge.St} {O : Oracle} {tr : Events} {β : Stmt} {F : Vec → Vec}

theorem on_call (p : Proc) (x args arrs) : withBody β (p.call x args arrs) = (p.with β).call x args arrs := rfl
theorem on_other {p : Proc} (h : p.head.name ≠ "keccak_f") : p.with β = { p with body := withBody β p.body } := by
  unfold Proc.with; rw [if_neg h]
theorem absorb_on : sponge_absorb.with β = absorbB β := by
  rw [on_other (by decide)]
  have a : sponge_xor.head.name ≠ "keccak_f" := by decide
  have b : keccak_f.head.name = "keccak_f" := rfl
  simp only [sponge_absorb, withBody, if_neg a, if_pos b]; rfl
theorem squeeze_on : sponge_squeeze.with β = squeezeB β := by
  rw [on_other (by decide)]
  have a : sponge_xor.head.name ≠ "keccak_f" := by decide
  have b : keccak_f.head.name = "keccak_f" := rfl
  have c : sponge_read.head.name ≠ "keccak_f" := by decide
  have d : store_lane.head.name ≠ "keccak_f" := by decide
  have e : withBody β sponge_read.body = sponge_read.body := by
    simp only [sponge_read, withBody, if_neg d]; rfl
  simp only [sponge_squeeze, withBody, if_neg a, if_pos b, if_neg c, e]; rfl
theorem start_on : sponge_start.with β = sponge_start := by rw [on_other (by decide)]; rfl
theorem table_computes : Computes O (table π) (onLanes π) := fun _ ha => on_keccak (π := π) ▸ table_does ha
theorem flat_computes : Computes O flat fun _ => zeros 25 := fun _ ha => flat_does ha

theorem absorbsOn_wp (hb : Computes O β F) (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) (n j p : Nat) (A : Vec) (hj : j + n = bs.length)
    (hA : A.size = 25) (hp : p < rate d) :
    wp O (withBody β (absorbs d bs.length n j)) [p] (bs ++ [y, A]) tr (fun _ as tr' => tr' = tr ∧ as.getD bs.length #[] =
      ((List.range y.size).map (outF F (rate d)
        (close (rate d) (suffix d) (feedF F (rate d) (A, p) ((bs.drop j).flatMap (·.toList)))))).toArray) fun _ => False := by
  induction n generalizing j p A with
  | zero =>
    have e : bs.drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [e, absorbs, on_call, squeeze_on]
    refine wp_call (p := squeezeB β) (rs := [⟨bs.length + 1, 0, 25⟩, ⟨bs.length, 0, y.size⟩]) rfl rfl
      (.cons (Val.var rfl) (.cons Val.lit (.cons Val.lit .nil)))
      (.cons (Reg.all (getD_last ..) hA Val.lit (Val.len (getD_last ..) hA))
        (.cons (Reg.all (getD_out ..) rfl Val.lit (Val.len (getD_out ..) rfl)) .nil))
      (.fix rfl rfl (.any rfl .nil))
      (squeezeB_does hb hA (domRate_eq d ▸ hp) (domRate_eq d ▸ (rate_le d).2) hy) ?_
    intro B hB z hz r h
    refine ⟨rfl, ?_⟩
    show (((bs ++ [y, A]).set (bs.length + 1) _).set bs.length (splice (List.getD _ bs.length #[]) 0 z)).getD bs.length #[] = _
    rw [set_last, getD_out, set_out, getD_out, splice_all rfl hz, ← domRate_eq, ← domSuffix_eq]
    exact h
  | succ n ih =>
    have hlt : j < bs.length := by omega
    have hm : (bs ++ [y, A]).getD j #[] = bs[j] := by simp [List.getElem?_append_left hlt, hlt]
    rw [absorbs, withBody, on_call, absorb_on]
    refine wp_seq (wp_call (p := absorbB β) (rs := [⟨bs.length + 1, 0, 25⟩, ⟨j, 0, bs[j].size⟩]) rfl rfl
      (.cons (Val.var rfl) (.cons Val.lit .nil))
      (.cons (Reg.all (getD_last ..) hA Val.lit (Val.len (getD_last ..) hA))
        (.cons (Reg.all hm rfl Val.lit (Val.len hm rfl)) .nil))
      (.fix rfl rfl (.any rfl .nil))
      (absorbB_does hb hA (domRate_eq d ▸ hp) (domRate_eq d ▸ (rate_le d).2)) ?_)
    intro B hB r h
    show wp O _ [r] ((bs ++ [y, A]).set (bs.length + 1) (splice (List.getD _ (bs.length + 1) #[]) 0 B)) tr _ _
    rw [set_last, getD_last, splice_all hA hB, List.drop_eq_getElem_cons hlt, List.flatMap_cons, feedF_append]
    have h' : (B, r) = feedF F (rate d) (A, p) bs[j].toList := domRate_eq d ▸ h
    rw [← h']
    refine ih (j + 1) r B (by omega) hB ?_
    have := feedF_pos (F := F) (r := rate d) (A, p) bs[j].toList hp
    rw [← h'] at this
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq this) (Nat.mod_lt _ (rate_le d).1)

theorem hasher_name (d : Dom) (k : Nat) : (hasher d k).head.name ≠ "keccak_f" := fun h => by
  have e : ((hasher d k).head.name).toList.head? = "keccak_f".toList.head? := by rw [h]
  cases d <;> simp [hasher, domName, String.toList_append] at e
theorem hasherOn_wp (hb : Computes O β F) (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    wp O ((hasher d bs.length).with β).body [0] (bs ++ [y, zeros 25]) tr (fun _ as tr' => tr' = tr ∧ as.getD bs.length #[] =
      ((List.range y.size).map (outF F (rate d)
        (close (rate d) (suffix d) (feedF F (rate d) (start d, 0) (bs.flatMap (·.toList)))))).toArray) fun _ => False := by
  rw [on_other (hasher_name d bs.length)]
  refine wp_seq (wp_set Val.lit ?_)
  show wp O (withBody β (if d = .cshake then _ else _)) [0] _ _ _ _
  split
  · rename_i e
    subst e
    rw [withBody, on_call, start_on]
    refine wp_seq (wp_call (p := sponge_start) (rs := [⟨bs.length + 1, 0, 25⟩]) rfl rfl .nil
      (.cons (Reg.all (getD_last ..) size_zeros Val.lit (Val.len (getD_last ..) size_zeros)) .nil) (.fix rfl rfl .nil)
      (sponge_start_does size_zeros) ?_)
    intro B hB r h
    show wp O _ [0] ((bs ++ [y, zeros 25]).set (bs.length + 1) (splice (List.getD _ (bs.length + 1) #[]) 0 B)) tr _ _
    rw [set_last, getD_last, splice_all size_zeros hB]
    have h' : B = start .cshake := h
    rw [← h']
    exact absorbsOn_wp hb .cshake bs y hy _ 0 0 B (by omega) hB (by decide)
  · rename_i e
    have : start d = zeros 25 := by
      cases d
      · rfl
      · rfl
      · exact absurd rfl e
    rw [this]
    exact absorbsOn_wp hb d bs y hy _ 0 0 _ (by omega) size_zeros (rate_le d).1

theorem hasherOn_any (hb : Computes O β F) (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    ∃ t, (full O ((hasher d bs.length).with β).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).1 = some t ∧
      t.arr bs.length = ((List.range y.size).map (outF F (rate d)
        (close (rate d) (suffix d) (feedF F (rate d) (start d, 0) (bs.flatMap (·.toList)))))).toArray ∧
      noLeak (full O ((hasher d bs.length).with β).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).2 = [] := by
  have h := hasherOn_wp (tr := []) hb d bs y hy
  have e : St.of [0] (bs ++ [y, zeros 25]) = (hasher d bs.length).head.frame [] (bs ++ [y]) := by
    simp [St.of, Head.frame, hasher]
  unfold wp at h
  rw [e, show ([] : Events) = noLeak [] from rfl, den_eq_full] at h
  rcases hx : full O ((hasher d bs.length).with β).body ((hasher d bs.length).head.frame [] (bs ++ [y])) [] with ⟨_ | t, u⟩ <;> rw [hx] at h
  · exact h.elim
  · exact ⟨t, rfl, by rw [← h.2]; simp [St.arr], h.1⟩
/-- The run of the sponge over the table: its result, and no event but leakage. -/
theorem hasherOn_full {d : Dom} (hπ : d = .cshake → π firstBlock = keccakF firstBlock) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    ∃ t, (full O ((hasher d bs.length).on π).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).1 = some t ∧
      t.arr bs.length = (stream (sponge π) d (bs.flatMap (·.toList)) y.size).toArray ∧
      noLeak (full O ((hasher d bs.length).on π).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).2 = [] := by
  rw [Sponge.sponge_stream onLanes_lanes hπ]
  exact hasherOn_any table_computes d bs y hy
/-- Without the premise on the first block: no fault, and no event but leakage. -/
theorem hasherOn_quiet (hb : Computes O β F) (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    ∃ t, (full O ((hasher d bs.length).with β).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).1 = some t ∧
      noLeak (full O ((hasher d bs.length).with β).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).2 = [] :=
  have ⟨t, a, _, b⟩ := hasherOn_any hb d bs y hy
  ⟨t, a, b⟩
end Threshold.Lang
