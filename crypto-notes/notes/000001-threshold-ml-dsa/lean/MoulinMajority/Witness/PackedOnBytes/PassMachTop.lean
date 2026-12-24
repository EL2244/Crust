import MoulinMajority.Witness.PackedOnBytes.PassMachArc
import MoulinMajority.Witness.PackedOnBytes.PassMachInst
import MoulinMajority.Witness.PackedOnBytes.PassMachStep
import MoulinMajority.Witness.PackedOnBytes.ReachWMachSFirst
import MoulinMajority.Witness.PackedOnBytes.ReachWMachSLen
import MoulinMajority.Witness.PackedOnBytes.ReachWMachSStep1
import MoulinMajority.Witness.PackedOnBytes.ReachWMachSStepAll
import MoulinMajority.Witness.PackedOnBytes.ReachWMachSWide
open MoulinMajority.ByteMove.PkWit.R5
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit Plain Mute namedOf Streams machTab machv_oraTab mach_fair machs_first machs_step_one machs_step_inl machs_step_wide machs_next machs_stop machs_stop_len partners_quiet kit_ok')

theorem getD_head (l : List (Fin 256)) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

section
variable {g : Oracles} {T₁ T₂ : Table Tri} {rid₁ rid₂ : Dig} {wd : Sit → Vals} {v : Sit → Fin 4 → Stream}
  (hrun : ∀ ys, ((streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v).prf (label "run") (encode ys)).read 0 64 = mark ys)

theorem step_make (hP₁ : R5.Plain T₁) (hM : Mute T₁) (hne : (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0)
    (hw : ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes, wideOf (fun x => gs2 T₁ T₂ ((List.ofFn rid₂).headD 0) v (label "draw")
      (encode [(gs2 T₁ T₂ ((List.ofFn rid₂).headD 0) v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide",
        le 2 x])) = wd j)
    (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : R5.Below) (e : ℕ) (y : Response Tri) (z : GameState Tri)
    (he : l.runBelow = .inl e) (ht : l.task = .keygen 0) (h2 : l.n = 2 → l.seeds = []) (hrid : l.sid = List.ofFn rid₁)
    (hmk : l.n = 1 → Marked (machLow2 _ g (hash2 rid₁ rid₂) hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₁ l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer ((machLow2 _ g (hash2 rid₁ rid₂) hrun).core m))).support) :
    ∃ m', (machLow2 _ g (hash2 rid₁ rid₂) hrun).act (.step l r p) m y m' ∧ (machLow2 _ g (hash2 rid₁ rid₂) hrun).core m' = z ∧
      (machLow2 _ g (hash2 rid₁ rid₂) hrun).Keeps 0 m m' := by
  have hT : tl T₁ T₂ ((List.ofFn rid₂).headD 0) l = T₁ := by
    unfold tl pickT; rw [if_neg]; rw [hrid, getD_head]; exact hne
  by_cases h1 : l.n = 1
  · rw [if_pos h1, if_neg (by omega)] at hd
    obtain ⟨nl, w, hn⟩ := arc_all2 (T₁ := T₁) (T₂ := T₂) (b₂ := (List.ofFn rid₂).headD 0) (v := v) (g := g) (h := hash2 rid₁ rid₂)
      m.1.2 m.2 (by rw [hT]; exact hP₁) (by rw [ht]; rfl) (by rw [ht]; exact R5.tri_on_zero) (by rw [hrid]; simp) h1
      (fun o ho => (hmk h1 o ho).2)
      (fun o ho hp u hu => by
        rw [hT]
        have k := partners_quiet (l := l) (.inl ht) ho hp
        exact ⟨hM _ _ u hu k.1 k.2, hM _ _ u hu k.2 k.1⟩)
    rw [hT] at hn
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) T₁ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · rw [if_neg h1] at hd
    by_cases h23 : l.n = 23
    · rw [if_pos h23] at hd
      obtain ⟨lo, e1, e2, w⟩ := arc_wide2 T₁ T₂ ((List.ofFn rid₂).headD 0) v g (hash2 rid₁ rid₂) hw m.1.2 m.2 l.party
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

theorem step_packed (hP₂ : R5.Plain T₂) (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : R5.Below) (e : ℕ) (y : Response Tri)
    (z : GameState Tri) (he : l.runBelow = .inl e) (hpk : Packed l.task) (hrid : l.sid = List.ofFn rid₂)
    (hmk : l.n = 1 → Marked (machLow2 _ g (hash2 rid₁ rid₂) hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₂ l.party else fun _ => none }
      (if l.n = 2 then dithAt l else 0) 0).answer ((machLow2 _ g (hash2 rid₁ rid₂) hrun).core m))).support) :
    ∃ m', (machLow2 _ g (hash2 rid₁ rid₂) hrun).act (.step l r p) m y m' ∧ (machLow2 _ g (hash2 rid₁ rid₂) hrun).core m' = z ∧
      (machLow2 _ g (hash2 rid₁ rid₂) hrun).Keeps 0 m m' := by
  obtain ⟨key, K, htk, hk⟩ := hpk
  have hT : tl T₁ T₂ ((List.ofFn rid₂).headD 0) l = T₂ := by
    unfold tl pickT; rw [if_pos]; rw [hrid, getD_head]
  have hn0 : l.task.receivers = ∅ := by rw [htk]; rfl
  have ho0 : l.task.parties = univ := by rw [htk]; rfl
  have hall (o : Sit) (ho : o ≠ l.party) : o ∈ l.task.partners l.party := by
    unfold Task.partners
    rw [if_pos (.inr (by rw [htk]; exact hk))]
    exact (others_of hn0 ho0).2 ho
  by_cases h1 : l.n = 1
  · rw [if_pos h1, if_neg (by omega)] at hd
    obtain ⟨nl, w, hn⟩ := arc_all2 (T₁ := T₁) (T₂ := T₂) (b₂ := (List.ofFn rid₂).headD 0) (v := v) (g := g) (h := hash2 rid₁ rid₂)
      m.1.2 m.2 (by rw [hT]; exact hP₂) hn0 ho0 (by rw [hrid]; simp) h1 (fun o ho => (hmk h1 o ho).2)
      (fun o ho hp _ _ => absurd (hall o ho) hp)
    rw [hT] at hn
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) T₂ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · by_cases h2 : l.n = 2
    · rw [if_neg h1, if_pos h2] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_two T₁ T₂ _ v g (hash2 rid₁ rid₂) l e he r p h2 m.1.2 m.2 y z hd, List.prefix_refl _⟩,
        rfl, le_refl _, le_rfl⟩
    · rw [if_neg h1, if_neg h2] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_inl _ g (machv_oraTab _ g _) l e he r p h1 (fun c => absurd c h2)
        (by rw [htk]; simp) m.1.2 m.2 y z hd, List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
end

theorem machine2 : Machine2 := by
  refine ⟨kit_ok', fun g T₁ T₂ rid₁ rid₂ wd hP₁ hM hP₂ hw hne => ?_⟩
  obtain ⟨v, hv⟩ := serve_wide g T₁ T₂ ((List.ofFn rid₂).headD 0) wd hw
  have hrun : ∀ ys, ((streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v).prf (label "run") (encode ys)).read 0 64 = mark ys :=
    prf2_run T₁ T₂ ((List.ofFn rid₂).headD 0)
  refine ⟨machTab (streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v) g (hash2 rid₁ rid₂), hash2 rid₁ rid₂, machLow2 _ g _ hrun,
    mach_fair _ g _, fun parts hs => hash2_rid rid₁ rid₂ parts hs, fun q m r m' a => a.1, fun m => rfl, ?_,
    fun l r p m e y z he ht h2 hrid hmk hd => step_make hrun hP₁ hM hne hv l r p m e y z he ht h2 hrid hmk hd,
    fun l r p m e y z he hpk hrid hmk hd => step_packed hrun hP₂ l r p m e y z he hpk hrid hmk hd,
    fun l r p m e y z he hd => ⟨(((), z), m.2), ⟨machs_next _ g (machv_oraTab _ g _) l e he r p m.1.2 m.2 y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩,
    fun l m e keys d z he hd hs hr => ⟨_, _, ⟨machs_stop _ g (machv_oraTab _ g _) l e he m.1.2 m.2 keys d z hd, List.prefix_refl _⟩,
      machs_stop_len m.2 l hs hr⟩⟩
  obtain ⟨pk, m, hmem, hk, hcore, -, hring⟩ := machs_first (machTab (streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v) g (hash2 rid₁ rid₂))
  refine ⟨pk, m, hmem, hk, hcore, ?_⟩
  show 20 ≤ kit.m - m.2.2.2.length
  rw [hring]
  simp [R5.kit]
end MoulinMajority.ByteMove.PkWit.Pass.Mach
