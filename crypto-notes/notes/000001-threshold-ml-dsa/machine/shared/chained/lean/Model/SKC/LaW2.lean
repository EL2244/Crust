import Model.SKC.LaW1
import Model.PC.W2
namespace E2E.SKC.W
open Lean.Grind MM Fields Classical Skel E2E.PC
variable {α β : Type}

variable {U : Setup} {cap : Caps} {E : Env} {s : World} {h : VH} {tab : TieTab} {fr : FR} {t n : Nat} {P : Proc} {ns : Id → Nat}
  {cs : List Common}
abbrev KW (U : Setup) (tab : TieTab) (fr : FR) : Ans × World → VH → Prop := fun r h' => WI U r.2 h' tab fr
theorem along_liftV (W : WI U s h tab fr) (T : Prog Bytes Y α) : Along (liftV T) h fun _ h' => WI U s h' tab fr := by
  induction T generalizing h with
  | ret x => exact W
  | ask x k ih => simp only [liftV]; exact fun a _ => by cases a <;> first | exact ih _ (W.call nostoreL) | exact along_fail
  | coin d k ih => exact fun b _ => ih b W
theorem along_encResps (W : WI U s h tab fr) {i I} (l : List (Sig.NP Int × Nat)) :
    Along (askEncResps n i I l) h fun _ h' => WI U s h' tab fr := by
  induction l generalizing h with
  | nil => exact W
  | cons x l ih =>
    simp only [askEncResps]
    exact fun a _ => by cases a <;> first | exact (ih (W.call nostoreL)).bind fun _ _ w => w | exact along_fail
theorem along_askVec {i w} {k : Vec → CP} {Q} (hk : ∀ v, Along (k v) ((.form n i w, .vec v) :: h) Q) :
    Along (askVec (.form n i w) k) h Q := fun a _ => by cases a <;> first | exact hk _ | exact along_fail

variable (W : WI U s h tab fr) (hP : s.procs[t]? = some P)
include W hP
theorem wi_dead : WI U (s.put t { P with dead := true }) h tab fr :=
  W.light hP rfl ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨c, x, List.prefix_refl _⟩⟩ (.inl rfl) rfl rfl
    (fun _ x => .inl x) (.inl ⟨rfl, rfl⟩)
theorem along_refuse {j} : Along (refuse s t P j) h (KW U tab fr) := wi_dead W hP
theorem along_onOk {v k} (hk : ∀ e, v = .ok e → Along (k e) h (KW U tab fr)) : Along (onOk s t P v k) h (KW U tab fr) := by
  unfold onOk; split
  · exact along_refuse W hP
  · exact along_refuse W hP
  · exact hk _ rfl
theorem wi_phase {s' : World} {a b c} (procs : s'.procs = s.procs.set t { P with unused := a, phases := b, sent := c })
    (runs : s'.runs = s.runs) (disk : s'.disk = s.disk) (mark : s'.mark = s.mark) (tags : ∀ x ∈ s'.tags, x ∈ s.tags ∨ TagW s' x) :
    WI U s' h tab fr :=
  W.light hP procs
    ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨c, x, List.prefix_refl _⟩⟩ (.inl runs) disk mark
    tags (.inl ⟨rfl, rfl⟩)
theorem along_batchPost (hk : P.hd.kind = .batch) (hc : P.cs = some cs) {x} : Along (batchPost U s t P n cs x) h (KW U tab fr) := by
  have le : ∀ c, P.cs = some c → ∃ c', some (cs ++ [x.com]) = some c' ∧ c <+: c' := fun c y => by
    rw [hc] at y; cases y; exact ⟨_, rfl, List.prefix_append _ _⟩
  unfold batchPost; dsimp only; split
  · exact along_onOk W hP fun _ _ => W.light hP rfl ⟨rfl, rfl, rfl, rfl, fun _ x => x, le⟩ (.inl rfl) rfl rfl
      (tags_other nofun nofun) (.inr (.inr (.inl hk)))
  split
  · exact along_onOk W hP fun _ _ => W.light hP rfl ⟨rfl, rfl, rfl, rfl, fun _ x => x, le⟩ (.inl rfl) rfl rfl
      (fun _ x => .inl x) (.inr (.inr (.inl hk)))
  · exact W
theorem along_begin {k I M} : Along (begin U s t P n cs k I M) h (KW U tab fr) := by
  unfold begin; split
  · exact W
  · exact (along_liftV W _).bind fun _ _ W' => wi_phase W' hP rfl rfl rfl rfl (tags_other nofun nofun)
theorem along_online {k u φ x} : Along (online U E s t P n cs k u φ x) h (KW U tab fr) := by
  have c : ∀ {i w v}, WI U s ((.form n i w, .vec v) :: h) tab fr := W.call nostoreL
  unfold online; dsimp only; split
  · exact W
  split
  · exact wi_phase W hP rfl rfl rfl rfl fun _ x => .inl x
  split
  · exact along_onOk W hP fun _ _ => along_askVec fun _ => wi_phase c hP rfl rfl rfl rfl (tags_other nofun nofun)
  split
  · refine along_onOk W hP fun _ _ => (along_liftV W _).bind fun o _ W' => ?_
    cases o with
    | none => exact wi_phase W' hP rfl rfl rfl rfl fun _ x => .inl x
    | some L => exact along_askVec fun _ => wi_phase (W'.call nostoreL) hP rfl rfl rfl rfl (tags_other nofun nofun)
  · exact along_onOk W hP fun _ _ => along_askVec fun _ => (along_encResps c _).bind fun _ _ W' =>
      wi_phase W' hP rfl rfl rfl rfl fun _ x => .inl x
omit hP in
theorem along_keyed {u j x} : Along (keyed s t u j x) h (KW U tab fr) := by
  unfold keyed; split
  · rename_i P hP
    split
    · split
      · exact W
      · refine along_askVec fun _ => ?_
        split
        · exact W.call nostoreL
        · exact wi_phase (W.call nostoreL) hP rfl rfl rfl rfl fun _ x => .inl x
    · exact W
  · exact W
theorem along_first (hr : P.run = none) (hc : P.cs = none) {a b} : Along (firstReply U cap s t P ns a b) h (KW U tab fr) := by
  have le : ∀ {m l}, Le P { P with run := some (m, ns), link := l } :=
    ⟨rfl, rfl, rfl, rfl, fun _ x => (by rw [hr] at x; cases x), fun c x => ⟨c, x, List.prefix_refl _⟩⟩
  unfold firstReply; dsimp only; split
  · exact along_refuse W hP
  split
  · intro y _
    cases y with
    | out o => exact (W.call nostoreL).light hP rfl le (.inl rfl) rfl rfl (fun _ x => .inl x) (.inr (.inl hc))
    | _ => exact along_fail
  split
  · exact along_fail
  · intro y0 _ y _
    cases y with
    | out o =>
      exact ((W.call nostoreL).call nostoreL).light hP rfl le (.inr ⟨_, _, rfl, rfl⟩) rfl rfl (fun _ x => .inl x) (.inr (.inl hc))
    | _ => exact along_fail

end E2E.SKC.W
