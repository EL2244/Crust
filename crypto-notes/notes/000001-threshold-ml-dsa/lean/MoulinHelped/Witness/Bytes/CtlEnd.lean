import MoulinHelped.Witness.Bytes.CtlCopy
import MoulinHelped.Witness.Bytes.RunCeFin
import MoulinHelped.Witness.Bytes.RunEnd2
import MoulinHelped.Witness.Bytes.RunKeyLateAll
import MoulinHelped.Witness.Bytes.RunOpen
import MoulinHelped.Witness.Bytes.RunRoundsE
import MoulinHelped.Witness.Bytes.RunTableKey
import MoulinHelped.Witness.Bytes.RunTableMach
import MoulinHelped.Witness.Bytes.RunThHub
import MoulinHelped.Witness.Bytes.RunThTame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf lvl Walks)
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK gbName gbCommon gbPrivate)

theorem ce_drawless_bind {Q γ δ : Type} {R : Q → Type} {p : Prog Q R γ} {f : γ → Prog Q R δ} (hp : Drawless p)
    (hf : ∀ x, Drawless (f x)) : Drawless (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact fun y => ih y (hp y)
theorem ce_drawless_block {α : Type} (ms : List (ByteMove T3)) {K : Prog (Play T3) Play.Reply α} (hK : Drawless K) :
    Drawless (klBlock ms K) := by
  induction ms with
  | nil => exact hK
  | cons x ms ih => exact fun _ => ih
theorem ce_drawless_pre (y : Bytes) (pk : Sit → Bytes) : Drawless (wkPre y pk) := by
  unfold wkPre call
  repeat' intro _
  trivial
theorem ce_drawless_cwK (key : KeyInfo) (r n : Bytes) : Drawless (cwK key r n) := by
  simp [cwK, Drawless]

theorem control_rule : Control false true := by
  obtain ⟨g₀, T, B, rid, key, v, kr, -, qz, hsH, -⟩ := ByteMove.Run.tk_tame_script
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, home, -⟩ := id kr
  obtain ⟨St, gs, prf, pz0, fair, hr, sd, core, -, s1, s2, en⟩ :=
    ByteMove.Run.machine_tame.2 g₀ T rid (fun _ => 0) pl wide qz (fun _ => rfl)
  obtain ⟨pk, m, hf, ky, c0, hsafe, hring⟩ := ByteMove.Run.machs_first (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid))
  have c : (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)).core m = GameState.init := (core m).trans c0
  have rm : 6 ≤ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)).room m := by
    show 6 ≤ kit.m - m.2.2.2.length
    rw [hring]
    simp [kit]
  have pz : PrZero kit (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid)) := fun _ y => pz0 y
  have k₀ : KInv ({ pk := pk } : Wires KG) m := ⟨by rw [hsafe]; simp, by simp, by simp⟩
  let g : (z : (whole kit 1).Z) → (whole kit 1).V z := fun z => match z with
    | .inl e => e.elim
    | .inr w => ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid) w
  obtain ⟨κ', A', q', p', ν', ct, l₀, l₇, w₃, m₃, h0, t0, t7, st, zinit, wrec, kv, run⟩ :=
    wk_open ByteMove.Run.walks kr hr sd s1 s2 hf ky c rm pz k₀ g (fun _ => rfl)
  have iv₀ : KlInv ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)) 0 ∅ w₃ m₃
      (wkHeld pk (wbHash kit g (ByteMove.Run.rosterOf pk)) (yOf (ByteMove.Run.machH rid) pk)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, kv, fun i τ _ le => absurd le (by simp [lvl]), ?_, by rw [st.traces]; simp; rfl,
      fun i τ _ le => absurd le (by simp [lvl])⟩ <;>
      simp [zinit, wrec, GameState.init, wkHeld, wbMade, wbGranted, wbRostered]
  obtain ⟨w, m', d, l, r27, lay, same, t27, iv, kg⟩ := kl_keygenE st ByteMove.Run.walks (kl_long_of_sound st.sound) pz iv₀ l₇
  have at' : CwAt 1 g (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid)) (ByteMove.Run.machH rid) pk
      ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)) ct d w m' :=
    ⟨sd, ky, home, fun _ => rfl, r27, lay, iv.2.2.2.2.2.2.2.2.1, klinv_traces iv⟩
  have hro : d.committees = [(0, yOf (ByteMove.Run.machH rid) pk)] := by rw [same.2.1]; rfl
  have hsp : ∀ j : Sit, ∃ γ ∈ d.spent, γ.1 = j ∧ γ.2.r.name = [] ∧ (0, γ.2.new) ∈ d.committees := by
    intro j
    have : ∃ i : Fin 3, wkS i = j := ⟨⟨j.val, j.2⟩, Fin.ext rfl⟩
    obtain ⟨i, rfl⟩ := this
    refine ⟨(wkS i, wkGrant (wkS i) (wbHash kit g (ByteMove.Run.rosterOf pk))), ?_, rfl, rfl, ?_⟩
    · rw [same.2.2.2.2.1]; fin_cases i <;> simp [wkHeld, wbMade]
    · rw [same.2.1]; exact List.mem_singleton_self _
  have nl : ∀ c < 3, c ∉ links (coordinator (G := T3) 1) := fun c _ hc => by rw [ca_hub] at hc; simp [links, asked] at hc
  have tame := th_tame St g₀ (ByteMove.Run.machH rid) hsH gs prf g (fun _ => rfl)
  have tame0 : ReTame kit 0 g := th_tame (L := 0) St g₀ (ByteMove.Run.machH rid) hsH gs prf g (fun _ => rfl)
  have tl := tabled_trans t0 (tabled_trans t7 t27)
  obtain ⟨d', w', m'', l', y, y', tf, kt, hm, hm', hy2, G0, G1⟩ := ce_walk_rule at' pz core tl
  have F0 := run false true _ (coordinator 1) _ _ (kg false true _ (coordinator 1) { parties := [caS0, caS1, caS2] } _ _ nl G0)
  have F1 := run true true _ (coordinator 1) _ _ (kg true true _ (coordinator 1) { parties := [caS0, caS1, caS2] } _ _ nl G1)
  have fin := ce_fin_of_after (kl_after_tail core iv r27 lay hro hsp kt) l'
  have hl := wn_log kit g tame l' tf
  have hl0 := wn_log (L := 0) kit g tame0 l' tf
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := fin
  refine ⟨T3, kit, 1, fun pk => wkPre (yOf (ByteMove.Run.machH rid) pk) pk >>= fun _ =>
      klBlock (klMoves (lap ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ ct (yOf (ByteMove.Run.machH rid) pk)) 31)
        (cwK key (yOf (ByteMove.Run.machH rid) pk) (gbName ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ (ByteMove.Run.machH rid) pk)),
    g, (far, some y, false), ((d', ((w', m''.1), m''.2)), l'), ByteMove.Run.kit_ok', ?_, ⟨pk, _, h0, F0⟩, by simp, ?_, ?_,
    (far, some y', false), ((d', ((w', m''.1), m''.2)), l'), rfl, rfl, by simp, fun _ => rfl, ?_, ?_⟩
  · intro pk'
    exact ce_drawless_bind (ce_drawless_pre _ _) fun _ => ce_drawless_block _ (ce_drawless_cwK _ _ _)
  · exact (re_says1 kit g tame y ((d', ((w', m''.1), m''.2)), l') hl i1 i2 i3 i4 i5 i6 true).2
      (decide_eq_true ⟨hm, fun a _ hr' => by rw [hy2] at hr'; exact absurd hr' List.not_mem_nil⟩)
  · exact re_says0 kit g tame0 (some y) ((d', ((w', m''.1), m''.2)), l') hl0 i1 i2 i3 i4 i5 i6
  · refine ⟨pk, _, h0, ?_⟩
    dsimp only [met]
    rw [← copies T3 kit]
    exact F1
  · exact (re_says1 kit g tame y' ((d', ((w', m''.1), m''.2)), l') hl i1 i2 i3 i4 i5 i6 false).2 (decide_eq_false fun h' => hm' h'.1)

theorem ce_drawless_sw (key : KeyInfo) (r n : Bytes) (S : Script) :
    Drawless (swTail (cwAct key r n) (gbCommon S) (gbPrivate S)) := sw_drawless _ _ _

theorem control_stop : Control true false := by
  obtain ⟨g₀, T, B, rid, key, v, kr, -, qz, hsH, -⟩ := ByteMove.Run.tk_tame_script
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, home, -⟩ := id kr
  obtain ⟨St, gs, prf, pz0, fair, hr, sd, core, -, s1, s2, en⟩ :=
    ByteMove.Run.machine_tame.2 g₀ T rid (fun _ => 0) pl wide qz (fun _ => rfl)
  obtain ⟨pk, m, hf, ky, c0, hsafe, hring⟩ := ByteMove.Run.machs_first (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid))
  have c : (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)).core m = GameState.init := (core m).trans c0
  have rm : 6 ≤ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)).room m := by
    show 6 ≤ kit.m - m.2.2.2.length
    rw [hring]
    simp [kit]
  have pz : PrZero kit (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid)) := fun _ y => pz0 y
  have k₀ : KInv ({ pk := pk } : Wires KG) m := ⟨by rw [hsafe]; simp, by simp, by simp⟩
  let g : (z : (whole kit 1).Z) → (whole kit 1).V z := fun z => match z with
    | .inl e => e.elim
    | .inr w => ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid) w
  obtain ⟨κ', A', q', p', ν', ct, l₀, l₇, w₃, m₃, h0, t0, t7, st, zinit, wrec, kv, run⟩ :=
    wk_open ByteMove.Run.walks kr hr sd s1 s2 hf ky c rm pz k₀ g (fun _ => rfl)
  have iv₀ : KlInv ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)) 0 ∅ w₃ m₃
      (wkHeld pk (wbHash kit g (ByteMove.Run.rosterOf pk)) (yOf (ByteMove.Run.machH rid) pk)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, kv, fun i τ _ le => absurd le (by simp [lvl]), ?_, by rw [st.traces]; simp; rfl,
      fun i τ _ le => absurd le (by simp [lvl])⟩ <;>
      simp [zinit, wrec, GameState.init, wkHeld, wbMade, wbGranted, wbRostered]
  obtain ⟨w, m', d, l, r27, lay, same, t27, iv, kg⟩ := kl_keygenE st ByteMove.Run.walks (kl_long_of_sound st.sound) pz iv₀ l₇
  have at' : CwAt 1 g (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid)) (ByteMove.Run.machH rid) pk
      ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)) ct d w m' :=
    ⟨sd, ky, home, fun _ => rfl, r27, lay, iv.2.2.2.2.2.2.2.2.1, klinv_traces iv⟩
  have hro : d.committees = [(0, yOf (ByteMove.Run.machH rid) pk)] := by rw [same.2.1]; rfl
  have hsp : ∀ j : Sit, ∃ γ ∈ d.spent, γ.1 = j ∧ γ.2.r.name = [] ∧ (0, γ.2.new) ∈ d.committees := by
    intro j
    have : ∃ i : Fin 3, wkS i = j := ⟨⟨j.val, j.2⟩, Fin.ext rfl⟩
    obtain ⟨i, rfl⟩ := this
    refine ⟨(wkS i, wkGrant (wkS i) (wbHash kit g (ByteMove.Run.rosterOf pk))), ?_, rfl, rfl, ?_⟩
    · rw [same.2.2.2.2.1]; fin_cases i <;> simp [wkHeld, wbMade]
    · rw [same.2.1]; exact List.mem_singleton_self _
  have nl : ∀ c < 3, c ∉ links (coordinator (G := T3) 1) := fun c _ hc => by rw [ca_hub] at hc; simp [links, asked] at hc
  have tame := th_tame St g₀ (ByteMove.Run.machH rid) hsH gs prf g (fun _ => rfl)
  have tame0 : ReTame kit 0 g := th_tame (L := 0) St g₀ (ByteMove.Run.machH rid) hsH gs prf g (fun _ => rfl)
  have tl := tabled_trans t0 (tabled_trans t7 t27)
  obtain ⟨d₁, d₂, w₁, w₂, m₁, m₂, l₁, l₂, y, y', tf1, tf2, kt1, kt2, hm, hm', hy2, G0, G1⟩ :=
    ce_walk_stop at' pz ByteMove.Run.walks st.steps hr (ByteMove.Run.OnBytes.ends_e_mach St g₀ rid) core tl
  have F0 := run true false _ (coordinator 1) _ _ (kg true false _ (coordinator 1) { parties := [caS0, caS1, caS2] } _ _ nl G0)
  have F1 := run true true _ (coordinator 1) _ _ (kg true true _ (coordinator 1) { parties := [caS0, caS1, caS2] } _ _ nl G1)
  have fin1 := ce_fin_of_after (kl_after_tail core iv r27 lay hro hsp kt1) l₁
  have fin2 := ce_fin_of_after (kl_after_tail core iv r27 lay hro hsp kt2) l₂
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := fin1
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := fin2
  refine ⟨T3, kit, 1, fun pk => wkPre (yOf (ByteMove.Run.machH rid) pk) pk >>= fun _ =>
      klBlock (klMoves (lap ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ ct (yOf (ByteMove.Run.machH rid) pk)) 31)
        (swTail (cwAct key (yOf (ByteMove.Run.machH rid) pk) (gbName ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ (ByteMove.Run.machH rid) pk)) (gbCommon ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩) (gbPrivate ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩)),
    g, (far, some y, false), ((d₁, ((w₁, m₁.1), m₁.2)), l₁), ByteMove.Run.kit_ok', ?_, ⟨pk, _, h0, F0⟩, by simp, ?_, ?_,
    (far, some y', false), ((d₂, ((w₂, m₂.1), m₂.2)), l₂), rfl, rfl, by simp, fun h' => absurd h' (by decide), ?_, ?_⟩
  · intro pk'
    exact ce_drawless_bind (ce_drawless_pre _ _) fun _ => ce_drawless_block _ (ce_drawless_sw _ _ _ _)
  · exact (re_says1 kit g tame y ((d₁, ((w₁, m₁.1), m₁.2)), l₁) (wn_log kit g tame l₁ tf1) i1 i2 i3 i4 i5 i6 true).2
      (decide_eq_true ⟨hm, fun a _ hr' => by rw [hy2] at hr'; exact absurd hr' List.not_mem_nil⟩)
  · exact re_says0 kit g tame0 (some y) ((d₁, ((w₁, m₁.1), m₁.2)), l₁) (wn_log (L := 0) kit g tame0 l₁ tf1) i1 i2 i3 i4 i5 i6
  · refine ⟨pk, _, h0, ?_⟩
    dsimp only [met]
    rw [← copies T3 kit]
    exact F1
  · exact (re_says1 kit g tame y' ((d₂, ((w₂, m₂.1), m₂.2)), l₂) (wn_log kit g tame l₂ tf2) j1 j2 j3 j4 j5 j6 false).2 (decide_eq_false fun h' => hm' h'.1)

theorem controls : Controls := ⟨copies, control_rule, control_stop⟩
end MoulinHelped.OnBytes.Witness
