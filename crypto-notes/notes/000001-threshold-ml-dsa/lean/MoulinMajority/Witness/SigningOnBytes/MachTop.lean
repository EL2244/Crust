import MoulinMajority.Witness.OnBytes.MachSFirst
import MoulinMajority.Witness.OnBytes.MachSStep1
import MoulinMajority.Witness.OnBytes.MachSStepAll
import MoulinMajority.Witness.OnBytes.MachSWide
import MoulinMajority.Witness.SigningOnBytes.MachArc
import MoulinMajority.Witness.SigningOnBytes.MachInst
import MoulinMajority.Witness.SigningOnBytes.MachStep
import MoulinMajority.Witness.SigningOnBytes.Plan
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Run (Tri Sit kit Plain namedOf Streams machTab machv_oraTab mach_fair machs_first machs_step_one machs_step_inl machs_step_wide machs_next machs_stop kit_ok')

theorem all_partners {l : Link Tri} (k : Script.Kind l.task) (o : Sit) (ho : o ≠ l.party) : o ∈ l.task.partners l.party := by
  rw [Task.partners, if_pos (.inl (k.dealers _))]; exact (arc_others k).2 ho
theorem getD_head (l : List (Fin 256)) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

section
variable {g : Oracles} {T₁ T₂ : Table Tri} {rid₁ rid₂ : Dig} {wd : Sit → Vals} {v : Sit → Fin 4 → Stream} {h : Bytes → Dig}
  (hrun : ∀ ys, ((streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v).prf (label "run") (encode ys)).read 0 64 = mark ys)

theorem step_make (hP₁ : Plain T₁) (hne : (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0)
    (hw : ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes, wideOf (fun x => gs2 T₁ T₂ ((List.ofFn rid₂).headD 0) v (label "draw")
      (encode [(gs2 T₁ T₂ ((List.ofFn rid₂).headD 0) v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide",
        le 2 x])) = wd j)
    (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : Run.Below) (e : ℕ) (y : Response Tri) (z : GameState Tri)
    (he : l.runBelow = .inl e) (ht : l.task = .keygen 0) (h2 : l.n = 2 → l.seeds = []) (hrid : l.sid = List.ofFn rid₁)
    (hmk : l.n = 1 → Marked (machLow2 _ g h hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₁ l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer ((machLow2 _ g h hrun).core m))).support) :
    ∃ m', (machLow2 _ g h hrun).act (.step l r p) m y m' ∧ (machLow2 _ g h hrun).core m' = z ∧
      (machLow2 _ g h hrun).Keeps 0 m m' := by
  have hT : tl T₁ T₂ ((List.ofFn rid₂).headD 0) l = T₁ := by
    unfold tl pickT; rw [if_neg]; rw [hrid, getD_head]; exact hne
  by_cases h1 : l.n = 1
  · rw [if_pos h1, if_neg (by omega)] at hd
    obtain ⟨nl, w, hn⟩ := arc_all2 (T₁ := T₁) (T₂ := T₂) (b₂ := (List.ofFn rid₂).headD 0) (v := v) (g := g) (h := h)
      m.1.2 m.2 (by rw [hT]; exact hP₁) (by rw [ht]; rfl) (by rw [ht]; exact trio_on_zero) (by rw [hrid]; simp) h1
      (fun o ho => (hmk h1 o ho).2)
      (fun o ho hp _ _ => absurd (all_partners (.inl ht) o ho) hp)
    rw [hT] at hn
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) T₁ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · rw [if_neg h1] at hd
    by_cases h23 : l.n = 23
    · rw [if_pos h23] at hd
      obtain ⟨lo, e1, e2, w⟩ := arc_wide2 T₁ T₂ ((List.ofFn rid₂).headD 0) v g h hw m.1.2 m.2 l.party
      refine ⟨(((), z), lo), ⟨machs_step_wide _ g (machv_oraTab _ g _) l e he r p h23 0 ht m.1.2 m.2 lo _ w y z hd, ?_⟩, rfl,
        ?_, fun n hn => ?_⟩
      · show m.2.1.names <+: lo.1.names
        rw [e2]
      · show kit.m - m.2.2.2.length ≤ kit.m - lo.2.2.length + 0
        rw [e1]
        exact le_rfl
      · show (lo.1.names.getD n []).length = 64
        rw [e2]
        exact hn
    · rw [if_neg h23] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_inl _ g (machv_oraTab _ g _) l e he r p h1 h2 (fun c => h23 c.1) m.1.2 m.2 y z hd,
        List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩

theorem step_packed (hP₂ : Plain T₂) (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : Run.Below) (e : ℕ) (y : Response Tri)
    (z : GameState Tri) (he : l.runBelow = .inl e) (hpk : Batch l.task) (hrid : l.sid = List.ofFn rid₂)
    (hmk : l.n = 1 → Marked (machLow2 _ g h hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₂ l.party else fun _ => none }
      0 0).answer ((machLow2 _ g h hrun).core m))).support) :
    ∃ m', (machLow2 _ g h hrun).act (.step l r p) m y m' ∧ (machLow2 _ g h hrun).core m' = z ∧
      (machLow2 _ g h hrun).Keeps 0 m m' := by
  obtain ⟨key, hk, htk⟩ := hpk
  have hT : tl T₁ T₂ ((List.ofFn rid₂).headD 0) l = T₂ := by
    unfold tl pickT; rw [if_pos]; rw [hrid, getD_head]
  have hn0 : l.task.receivers = ∅ := by rw [htk]; rfl
  have ho0 : l.task.parties = univ := by rw [htk]; rfl
  have hall := all_partners (l := l) (.inr ⟨key, hk, htk⟩)
  by_cases h1 : l.n = 1
  · rw [if_pos h1] at hd
    obtain ⟨nl, w, hn⟩ := arc_all2 (T₁ := T₁) (T₂ := T₂) (b₂ := (List.ofFn rid₂).headD 0) (v := v) (g := g) (h := h)
      m.1.2 m.2 (by rw [hT]; exact hP₂) hn0 ho0 (by rw [hrid]; simp) h1 (fun o ho => (hmk h1 o ho).2)
      (fun o ho hp _ _ => absurd (hall o ho) hp)
    rw [hT] at hn
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) T₂ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · by_cases h2 : l.n = 2
    · rw [if_neg h1] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_two T₁ T₂ _ v g h l e he r p h2
        (by rw [htk]; exact congrArg Tri.roundingRow hk) m.1.2 m.2 y z hd, List.prefix_refl _⟩,
        rfl, le_refl _, le_rfl⟩
    · rw [if_neg h1] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_inl _ g (machv_oraTab _ g _) l e he r p h1 (fun c => absurd c h2)
        (by rw [htk]; simp) m.1.2 m.2 y z hd, List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
end

theorem machine2 : Machine2 := fun g T₁ T₂ rid₁ rid₂ wd h hP₁ hP₂ hw hne => by
  obtain ⟨v, hv⟩ := serve_wide g T₁ T₂ ((List.ofFn rid₂).headD 0) wd hw
  have hrun : ∀ ys, ((streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v).prf (label "run") (encode ys)).read 0 64 = mark ys :=
    prf2_run T₁ T₂ ((List.ofFn rid₂).headD 0)
  refine ⟨machTab (streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v) g h, machLow2 _ g _ hrun,
    mach_fair _ g _, rfl, fun _ => rfl, fun q m r m' a => a.1, fun m => rfl, ?_,
    fun l r p m e y z he ht h2 hrid hmk hd => step_make hrun hP₁ hne hv l r p m e y z he ht h2 hrid hmk hd,
    fun l r p m e y z he hpk hrid hmk hd => step_packed hrun hP₂ l r p m e y z he hpk hrid hmk hd,
    fun l r p m e y z he hd => ⟨(((), z), m.2), ⟨machs_next _ g (machv_oraTab _ g _) l e he r p m.1.2 m.2 y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩⟩
  obtain ⟨pk, m, hmem, hk, hcore, -, hring⟩ := machs_first (machTab (streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v) g h)
  refine ⟨pk, m, hmem, hk, hcore, ?_⟩
  show 6 ≤ kit.m - m.2.2.2.length
  rw [hring]
  simp [Run.kit]
end MoulinMajority.ByteMove.Run.Sign.Mach
