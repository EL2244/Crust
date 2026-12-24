import MoulinHelped.Witness.OnBytes.MachSFirst
import MoulinHelped.Witness.OnBytes.MachSStep1
import MoulinHelped.Witness.OnBytes.MachSStepAll
import MoulinHelped.Witness.OnBytes.MachSWide
import MoulinHelped.Witness.SigningOnBytes.MachArc
import MoulinHelped.Witness.SigningOnBytes.MachInst
import MoulinHelped.Witness.SigningOnBytes.MachStep
import MoulinHelped.Witness.SigningOnBytes.Plan
open Common.Hop Moulin Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness MoulinHelped.ByteMove.Wit
open MoulinHelped.ByteMove.Run (Tri Sit kit Plain namedOf Streams machTab machv_oraTab mach_fair machs_first machs_step_one machs_step_inl machs_step_wide machs_next machs_stop kit_ok')

theorem all_partners {l : Link Tri} (k : Script.Kind l.task) (o : Sit) (ho : o ≠ l.party) : o ∈ l.task.partners l.party := by
  rw [Task.partners, if_pos (.inl (k.dealers _))]; exact (arc_others k).2 ho
theorem getD_head (l : List (Fin 256)) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

section
variable {g : Oracles} {T₁ T₂ Ta Tb : Table Tri} {b₀ : Fin 256} {rid₁ rid₂ : Dig} {wd : Sit → Vals} {v : Sit → Fin 4 → Stream} {h : Bytes → Dig}
  (hrun : ∀ ys, ((streams2 Ta Tb b₀ v).prf (label "run") (encode ys)).read 0 64 = mark ys)

theorem step_make (hP₁ : Plain T₁) (hne : pickT Ta Tb b₀ ((List.ofFn rid₁).headD 0) = T₁)
    (hw : ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes, wideOf (fun x => gs2 Ta Tb b₀ v (label "draw")
      (encode [(gs2 Ta Tb b₀ v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide",
        le 2 x])) = wd j)
    (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : Run.Below) (e : ℕ) (y : Response Tri) (z : GameState Tri)
    (he : l.runBelow = .inl e) (ht : l.task = .keygen 0) (h2 : l.n = 2 → l.seeds = []) (hrid : l.sid = List.ofFn rid₁)
    (hmk : l.n = 1 → Marked (machLow2 _ g h hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₁ l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer ((machLow2 _ g h hrun).core m))).support) :
    ∃ m', (machLow2 _ g h hrun).act (.step l r p) m y m' ∧ (machLow2 _ g h hrun).core m' = z ∧
      (machLow2 _ g h hrun).Keeps 0 m m' := by
  have hT : tl Ta Tb b₀ l = T₁ := by
    unfold tl; rw [hrid, getD_head]; exact hne
  by_cases h1 : l.n = 1
  · rw [if_pos h1, if_neg (by omega)] at hd
    obtain ⟨nl, w, hn⟩ := arc_all2 (T₁ := Ta) (T₂ := Tb) (b₂ := b₀) (v := v) (g := g) (h := h)
      m.1.2 m.2 (by rw [hT]; exact hP₁) (by rw [ht]; rfl) (by rw [ht]; exact trio_on_zero) (by rw [hrid]; simp) h1
      (fun o ho => (hmk h1 o ho).2)
      (fun o ho hp _ _ => absurd (all_partners (.inl ht) o ho) hp)
    rw [hT] at hn
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) T₁ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · rw [if_neg h1] at hd
    by_cases h23 : l.n = 23
    · rw [if_pos h23] at hd
      obtain ⟨lo, e1, e2, w⟩ := arc_wide2 Ta Tb b₀ v g h hw m.1.2 m.2 l.party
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

theorem step_packed (hP₂ : Plain T₂) (hne : pickT Ta Tb b₀ ((List.ofFn rid₂).headD 0) = T₂) (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : Run.Below) (e : ℕ) (y : Response Tri)
    (z : GameState Tri) (he : l.runBelow = .inl e) (hpk : Batch l.task) (hrid : l.sid = List.ofFn rid₂)
    (hmk : l.n = 1 → Marked (machLow2 _ g h hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₂ l.party else fun _ => none }
      0 0).answer ((machLow2 _ g h hrun).core m))).support) :
    ∃ m', (machLow2 _ g h hrun).act (.step l r p) m y m' ∧ (machLow2 _ g h hrun).core m' = z ∧
      (machLow2 _ g h hrun).Keeps 0 m m' := by
  obtain ⟨key, hk, htk⟩ := hpk
  have hT : tl Ta Tb b₀ l = T₂ := by
    unfold tl; rw [hrid, getD_head]; exact hne
  have hn0 : l.task.receivers = ∅ := by rw [htk]; rfl
  have ho0 : l.task.parties = univ := by rw [htk]; rfl
  have hall := all_partners (l := l) (.inr ⟨key, hk, htk⟩)
  by_cases h1 : l.n = 1
  · rw [if_pos h1] at hd
    obtain ⟨nl, w, hn⟩ := arc_all2 (T₁ := Ta) (T₂ := Tb) (b₂ := b₀) (v := v) (g := g) (h := h)
      m.1.2 m.2 (by rw [hT]; exact hP₂) hn0 ho0 (by rw [hrid]; simp) h1 (fun o ho => (hmk h1 o ho).2)
      (fun o ho hp _ _ => absurd (hall o ho) hp)
    rw [hT] at hn
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) T₂ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · by_cases h2 : l.n = 2
    · rw [if_neg h1] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_two Ta Tb _ v g h l e he r p h2
        (by rw [htk]; exact congrArg Tri.roundingRow hk) m.1.2 m.2 y z hd, List.prefix_refl _⟩,
        rfl, le_refl _, le_rfl⟩
    · rw [if_neg h1] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_inl _ g (machv_oraTab _ g _) l e he r p h1 (fun c => absurd c h2)
        (by rw [htk]; simp) m.1.2 m.2 y z hd, List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
theorem pads_two (tab : Wit.Tab kit) (z : GameState Tri) (lo : (Lows kit).σ) (c : Twin) {P Q : MoulinHelped.Low Tri Drawn} {d : Drawn} (e : ∀ n, nth d n = 0)
    (hP : VWalk kit tab (z, lo) P d (z, lo)) (hQ : VWalk kit tab (z, lo) Q d (z, lo)) :
    VWalk kit tab (z, lo) ((fun (x y : Drawn) n => c * (((nth x n : ℕ) : Fp), ((nth y n : ℕ) : Fq))) <$> P <*> Q) (0 : Vals) (z, lo) := by
  have w := Run.arc_seq z lo tab (fun (x y : Drawn) n => c * (((nth x n : ℕ) : Fp), ((nth y n : ℕ) : Fq))) hP hQ
  have e : (fun n => c * (((nth d n : ℕ) : Fp), ((nth d n : ℕ) : Fq))) = (0 : Vals) := by
    funext n; simp [e, Prod.mk_zero_zero]
  rw [← e]; exact w
theorem pads_all (tab : Wit.Tab kit) (z : GameState Tri) (lo : (Lows kit).σ) (L : List Sit) (f : Sit → MoulinHelped.Low Tri Vals)
    (hf : ∀ j ∈ L, VWalk kit tab (z, lo) (f j) 0 (z, lo)) : VWalk kit tab (z, lo) (List.sum <$> L.mapM f) 0 (z, lo) := by
  have w := Run.machs_vwalk_map tab List.sum (Run.arc_mapM z lo tab f (fun _ => (0 : Vals)) L hf)
  rwa [List.map_const', List.sum_replicate, smul_zero] at w
theorem pads_of (tab : Wit.Tab kit) {l : Link Tri} (z : GameState Tri) (lo : (Lows kit).σ) {d : Drawn} (e : ∀ n, nth d n = 0)
    (one : ∀ (k : ℕ) (i j : Sit) (b : Bool), VWalk kit tab (z, lo) (safely (.onlinePad k (l.digest :: [i, j].map l.task.part) b)) d (z, lo)) :
    VWalk kit tab (z, lo) (l.pads false) 0 (z, lo) := by
  unfold Link.pads
  refine pads_all tab z lo _ _ fun j _ => ?_
  have this (b : Bool) : VWalk kit tab (z, lo) (safely (.onlinePad (l.keys j) (l.digest :: (if l.party < j then [l.party, j] else [j, l.party]).map l.task.part) b)) d (z, lo) := by
    by_cases c : l.party < j
    · rw [if_pos c]; exact one _ _ _ b
    · rw [if_neg c]; exact one _ _ _ b
  exact pads_two tab z lo _ e (this false) (this true)
theorem pads_zero (z0 : ∀ i j, Ta i j .online = 0) {l : Link Tri} (hn : l.task.receivers = ∅) (hd : l.digest.length = 64) (hb : l.digest.getD 0 0 ≠ b₀)
    (z : GameState Tri) (lo : (Lows kit).σ) : VWalk kit (machTab (streams2 Ta Tb b₀ v) g h) (z, lo) (l.pads false) 0 (z, lo) :=
  pads_of _ z lo (d := 0) (fun n => by simp [nth]) fun k i j b => by
    have e : (0 : Drawn) = fun n => Run.side b (pickT Ta Tb b₀ (l.digest.getD 0 0) i j .online n) := by
      funext n; rw [pickT, if_neg hb, z0]; simp [Run.side]
    rw [List.map_cons, List.map_singleton, part_of hn, part_of hn, e, ← funext fun n => serve_pad Ta Tb b₀ i j l.digest b n hd]
    exact Run.arc_late z lo _ _ _ b
theorem machs_brief (tab : Wit.Tab kit) (hT : oraTab kit tab = g) {l : Link Tri} {e ts msg z lo y z'} (w : VWalk kit tab (z, lo) (l.pads false) 0 (z, lo))
    (hd : (y, z') ∈ (fixed g ((StepCall.fastSign e ts msg 0).answer z)).support) :
    (y, (((), z'), lo)) ∈ (fixed tab (raise (Wit.handler kit (.fastSign l e ts msg) (((), z), lo)))).support := by
  apply handler_of_vwalk
  refine Run.machs_vwalk_bind tab w (vwalk_ask kit tab (r := y) (st' := (z', lo)) ?_ (vwalk_ret kit tab _ _))
  apply lowH_bare_point
  rw [hT]
  exact hd
theorem machs_onward (tab : Wit.Tab kit) (hT : oraTab kit tab = g) {l : Link Tri} {e r p z lo y z'} (he : l.runBelow = .inr e) (hs : l.fast = true) (hx : l.extra = 0)
    (w : VWalk kit tab (z, lo) (l.pads false) 0 (z, lo)) (hd : (y, z') ∈ (fixed g ((StepCall.fastNext e r 0).answer z)).support) :
    (y, (((), z'), lo)) ∈ (fixed tab (raise (Wit.handler kit (.step l r p) (((), z), lo)))).support := by
  apply handler_of_vwalk
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open', picks, short, masked, ctx, owed, extra⟩ := l
  dsimp only at he hs hx
  subst he hs hx
  refine Run.machs_vwalk_bind tab w (vwalk_ask kit tab (r := y) (st' := (z', lo)) ?_ (vwalk_ret kit tab _ _))
  apply lowH_bare_point
  rw [hT, add_zero]
  exact hd
theorem machs_peek (tab : Wit.Tab kit) (hT : oraTab kit tab = g) {e r z lo y}
    (hd : (y, z) ∈ (fixed g ((StepCall.move (.online (.peek e r))).answer z)).support) :
    (y, (((), z), lo)) ∈ (fixed tab (raise (Wit.handler kit (.peek e r) (((), z), lo)))).support := by
  apply handler_of_vwalk
  refine vwalk_ask kit tab (r := y) (st' := (z, lo)) ?_ (vwalk_ret kit tab _ _)
  apply lowH_bare_point
  rw [hT]
  exact hd
theorem repad_zero (z0 : ∀ i j, Ta i j .online = 0) {l : Link Tri} (hn : l.task.receivers = ∅) (hc : l.ctx.length = 64) (hb : l.ctx.getD 0 0 ≠ b₀)
    (hr : l.sid.length = 64) (hb' : l.sid.getD 0 0 ≠ b₀) (z : GameState Tri) (lo : (Lows kit).σ) :
    VWalk kit (machTab (streams2 Ta Tb b₀ v) g h) (z, lo) (l.repad false) 0 (z, lo) := by
  have one (y : Bytes) (hy : y.length = 64) (hb : y.getD 0 0 ≠ b₀) (j : Sit) :
      VWalk kit (machTab (streams2 Ta Tb b₀ v) g h) (z, lo) (l.signed y j) 0 (z, lo) := by
    have late (i j : Sit) (k : ℕ) (b : Bool) : VWalk kit (machTab (streams2 Ta Tb b₀ v) g h) (z, lo)
        (safely (.onlinePad k [y, l.task.part i, l.task.part j] b)) (0 : Drawn) (z, lo) := by
      have e : (0 : Drawn) = fun n => Run.side b (pickT Ta Tb b₀ (y.getD 0 0) i j .online n) := by
        funext n; rw [pickT, if_neg hb, z0]; simp [Run.side]
      rw [part_of hn, part_of hn, e, ← funext fun n => serve_pad Ta Tb b₀ i j y b n hy]
      exact Run.arc_late z lo _ _ _ b
    unfold Link.signed
    dsimp only
    exact pads_two _ z lo _ (d := 0) (fun n => by simp [nth]) (late _ _ _ false) (late _ _ _ true)
  unfold Link.repad
  refine pads_all _ z lo _ _ fun j _ => ?_
  rw [if_pos (.inl Bool.false_ne_true)]
  have e : (0 : Vals) = (fun y : Vals => 0 - y) 0 := (sub_zero _).symm
  refine Run.machs_vwalk_bind _ (one _ hc hb j) ?_
  rw [e]
  exact Run.machs_vwalk_map _ _ (one _ hr hb' j)
end

theorem machine2 : Machine2 := fun g T₁ T₂ rid₁ rid₂ wd h hP₁ hP₂ hw hne => by
  obtain ⟨v, hv⟩ := serve_wide g T₂ T₁ ((List.ofFn rid₁).headD 0) wd hw
  have hrun : ∀ ys, ((streams2 T₂ T₁ ((List.ofFn rid₁).headD 0) v).prf (label "run") (encode ys)).read 0 64 = mark ys :=
    prf2_run T₂ T₁ ((List.ofFn rid₁).headD 0)
  refine ⟨machTab (streams2 T₂ T₁ ((List.ofFn rid₁).headD 0) v) g h, machLow2 _ g _ hrun,
    mach_fair _ g _, rfl, fun _ => rfl, fun q m r m' a => a.1, fun m => rfl, ?_,
    fun l r p m e y z he ht h2 hrid hmk hd => step_make hrun hP₁ (if_pos rfl) hv l r p m e y z he ht h2 hrid hmk hd,
    fun l r p m e y z he hpk hrid hmk hd => step_packed hrun hP₂ (if_neg hne.symm) l r p m e y z he hpk hrid hmk hd,
    fun l r p m e y z he hs hd => ⟨(((), z), m.2), ⟨machs_next _ g (machv_oraTab _ g _) l e he hs r p m.1.2 m.2 y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩,
    fun z0 l e ts msg m y z hn hd hb u => ⟨(((), z), m.2), ⟨machs_brief _ (machv_oraTab _ g _) (pads_zero z0 hn hd hb m.1.2 m.2) u, List.prefix_refl _⟩, rfl⟩,
    fun z0 l r p m e y z he hs hx hn hd hb u => ⟨(((), z), m.2), ⟨machs_onward _ (machv_oraTab _ g _) he hs hx (pads_zero z0 hn hd hb m.1.2 m.2) u,
      List.prefix_refl _⟩, rfl⟩,
    fun z0 l m hn a b c d => ⟨handler_of_vwalk kit _ (.owed l) m.1.2 m.2 _ _ _ (repad_zero z0 hn a b c d m.1.2 m.2), List.prefix_refl _⟩,
    fun e r m y u => ⟨machs_peek _ (machv_oraTab _ g _) u, List.prefix_refl _⟩⟩
  obtain ⟨pk, m, hmem, hk, hcore, -, hring⟩ := machs_first (machTab (streams2 T₂ T₁ ((List.ofFn rid₁).headD 0) v) g h)
  refine ⟨pk, m, hmem, hk, hcore, ?_⟩
  show 6 ≤ kit.m - m.2.2.2.length
  rw [hring]
  simp [Run.kit]
end MoulinHelped.ByteMove.Run.Sign.Mach
