import MoulinHelped.Witness.Bytes.CtlCopy
import MoulinHelped.Witness.Bytes.RunEnd2
import MoulinHelped.Witness.Bytes.RunKeyLateAll
import MoulinHelped.Witness.Bytes.RunOpen
import MoulinHelped.Witness.Bytes.RunRoundsE
import MoulinHelped.Witness.Bytes.RunTableKey
import MoulinHelped.Witness.Bytes.RunTableMach
import MoulinHelped.Witness.Bytes.RunThTale
import MoulinHelped.Witness.Bytes.RunThTame
import MoulinHelped.Witness.OnBytes.RunWalkAll
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf lvl Walks)
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)

def ThMore (S : Script) (d : Hosts KG) : Prop := ∀ e ∈ d.disk, e.2.rho = S.key.rho ∧ e.2.t = S.key.t

theorem through : Through := by
  obtain ⟨g₀, T, B, rid, key, v, kr, -, qz, hsH, -⟩ := ByteMove.Run.tk_tame_script
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, home, -⟩ := id kr
  obtain ⟨St, gs, prf, pz0, fair, hr, sd, core, -, s1, s2, -⟩ :=
    ByteMove.Run.machine_tame.2 g₀ T rid (fun _ => 0) pl wide qz (fun _ => rfl)
  obtain ⟨pk, m, hf, ky, c0, hsafe, hring⟩ := ByteMove.Run.machs_first (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid))
  have c : (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)).core m = GameState.init := (core m).trans c0
  have rm : 6 ≤ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)).room m := by
    show 6 ≤ kit.m - m.2.2.2.length
    rw [hring]
    simp [kit]
  have pz : PrZero kit (ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid)) := fun _ y => pz0 y
  have k₀ : KInv ({ pk := pk } : Wires KG) m := ⟨by rw [hsafe]; simp, by simp, by simp⟩
  let g : (z : (whole kit 2).Z) → (whole kit 2).V z := fun z => match z with
    | .inl e => e.elim
    | .inr w => ByteMove.Run.machTab St g₀ (ByteMove.Run.machH rid) w
  obtain ⟨κ', A', q', p', ν', ct, l₀, l₇, w₃, m₃, h0, t0, t7, st, zinit, wrec, kv, run⟩ :=
    wk_open ByteMove.Run.walks kr hr sd s1 s2 hf ky c rm pz k₀ g (fun _ => rfl)
  have iv₀ : KlInv ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ (ByteMove.Run.machLow St g₀ (ByteMove.Run.machH rid)) 0 ∅ w₃ m₃
      (wkHeld pk (wbHash kit g (ByteMove.Run.rosterOf pk)) (yOf (ByteMove.Run.machH rid) pk)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, kv, fun i τ _ le => absurd le (by simp [lvl]), ?_, by rw [st.traces]; simp; rfl,
      fun i τ _ le => absurd le (by simp [lvl])⟩ <;>
      simp [zinit, wrec, GameState.init, wkHeld, wbMade, wbGranted, wbRostered]
  obtain ⟨w, m', d, l, r31, lay, same, t31, iv, kg⟩ := kl_keygenE st ByteMove.Run.walks (kl_long_of_sound st.sound) pz iv₀ l₇
  have hd : ∀ e ∈ d.disk, e.2.committee ≠ [] := fun e me he => by
    have h1 := (lay.disk e me).2.1
    rw [he] at h1
    have h2 : (yOf (ByteMove.Run.machH rid) pk).length = 64 := by simp [yOf, hashOf]
    rw [← h1] at h2; exact absurd h2 (by decide)
  obtain ⟨M, l'', t'', gh⟩ := th_hub 2 g true true key home d ((w, m'.1), m'.2) l { parties := [wkS 0, wkS 1, wkS 2] } hd
  have nl : ∀ c < 3, c ∉ links (coordinator (G := T3) 1) := fun c _ hc => by rw [ca_hub] at hc; simp [links, asked] at hc
  have G1 := kg true true (thTail key) (coordinator 1) { parties := [wkS 0, wkS 1, wkS 2] } _ _ nl gh
  have G2 := run true true _ (coordinator 1) _ _ G1
  refine ⟨T3, kit, 1, fun _ => wkPre (yOf (ByteMove.Run.machH rid) pk) pk >>= fun _ =>
      klBlock (klMoves (lap ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ ct (yOf (ByteMove.Run.machH rid) pk)) 31) (thTail key),
    g, (far, some (thAcc key M), false), ((d, ((w, m'.1), m'.2)), l''), thAcc key M, ByteMove.Run.kit_ok', ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨pk, _, h0, ?_⟩
    dsimp only [met]
    rw [← copies T3 kit]
    exact G2
  · obtain ⟨-, -, -, ⟨⟨A₀, ⟨-, -, p⟩, -⟩, -⟩, -, -⟩ := r31
    have h31 := (p ⟨0, by decide⟩).2 (by simp [lvl])
    rw [core m'] at h31
    exact ⟨_, h31, rfl⟩
  · exact th_acc_found key M
  · have more : ThMore ⟨g₀, T, B, rid, fun _ => 0, key, v, κ', A', q', p', ν'⟩ d := iv.2.2.2.2.2.2.2.2.1
    have tame := th_tame St g₀ (ByteMove.Run.machH rid) hsH gs prf g (fun _ => rfl)
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, -, -, -, -⟩ := iv
    rw [core m'] at i1 i2 i3 i4 i5 i6
    refine (wn_says2 kit g tame (thAcc key M) ((d, ((w, m'.1), m'.2)), l'') (wn_log kit g tame l'' (tabled_trans t0 (tabled_trans t7 (tabled_trans t31 t''))))
      i1 ?_ ?_ ?_ (not_unequal_of_kinv i7) ?_ false).2 (decide_eq_false fun h => th_acc_not_misled key home M 2 h.1)
    · show m'.1.2.2.stored.length ≤ 5
      have hl := List.Nodup.length_le_card i5
      rw [List.length_map] at hl
      have hc : Fintype.card (Party ByteMove.Run.Tri) = 3 := Fintype.card_fin _
      omega
    · obtain ⟨-, -, -, ⟨⟨A₀, ⟨bs, -, -⟩, -⟩, -⟩, -, -⟩ := r31
      rw [core m'] at bs
      intro hU
      refine hU ⟨i5, i4, fun e me => ⟨key.keyNo, me, ?_, ?_⟩⟩
      · rw [(lay.disk e me).2.1, same.2.1, ByteMove.Run.Ideal.home_zero]
        exact List.mem_singleton_self _
      · have hmem : e.1 ∈ d.disk.map (fun x : Party KG × Report => x.1) := List.mem_map_of_mem me
        rw [i4] at hmem
        obtain ⟨y₀, my, ey⟩ := List.mem_map.1 hmem
        have k₀ := bs.2.2.2.2 y₀ my
        exact ⟨y₀, my, ey, by rw [k₀], by rw [k₀, (more e me).1], by rw [k₀, (more e me).2]⟩
    · rintro ⟨a, ha, hm⟩
      rw [i2 a ha] at hm
      obtain ⟨j, -, hj⟩ := hm
      have hsp : d.spent = (wkHeld pk (wbHash kit g (ByteMove.Run.rosterOf pk)) (yOf (ByteMove.Run.machH rid) pk)).spent :=
        same.2.2.2.2.1
      have hro : d.committees = (wkHeld pk (wbHash kit g (ByteMove.Run.rosterOf pk)) (yOf (ByteMove.Run.machH rid) pk)).committees :=
        same.2.1
      have : ∃ i : Fin 3, wkS i = j := ⟨⟨j.val, j.2⟩, Fin.ext rfl⟩
      obtain ⟨i, rfl⟩ := this
      refine hj ((wkS i), wkGrant (wkS i) (wbHash kit g (ByteMove.Run.rosterOf pk))) ?_ ⟨rfl, rfl, ?_⟩
      · rw [hsp]; fin_cases i <;> simp [wkHeld, wbMade]
      · rw [hro]; exact List.mem_singleton_self _
    · obtain ⟨-, -, -, -, e, -⟩ := r31
      exact pr_matches w _ i3 fun x hx y hy => ⟨(e x hx).1.trans (e y hy).1.symm, (e x hx).2.trans (e y hy).2.symm⟩
end MoulinHelped.OnBytes.Witness
