import MoulinMajority.Sealed.Adaptive.Witness.Setting
/-! # The network signs across falls and beside copies -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval_bind eval_pure eval_call fixed_bind)
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sealed.Seen (whole none')
open MoulinMajority.Sealed.Seen.Any (request g₁)
open MoulinMajority.Witness.Keyed (s₁ A₁ ρ₁ msg₁)
open Shared.Games Moulin.Proof
open Shared.Gauss.Live (fineOut fineBall fine_ball)
variable {G : Setup} {D : Form G Unit} {F : MoulinMajority.Sealed.Form (Old G) Unit} {o : Tables G} {K : Party G × Party G → Dig}
  {st : Party G → MoulinMajority.Sealed.Store (Old G)} {dec : Bytes → MoulinMajority.Sealed.Inner (Old G)} {key : MoulinMajority.KeyInfo} {v : ℕ → Vals} {T : MoulinMajority.Table (Old G)}
  {r : ℕ → MoulinMajority.Broadcast (Old G)} {N n : ℕ} {κ : MoulinMajority.PrepResult (Old G)} {p : Party G → MoulinMajority.ReadyBatch} {cw cz : ℕ → Vals} {P : Moulin.Proof.Pick}
  {l : List MoulinMajority.KeyInfo} {c : Config (MoulinMajority.Sealed.layered F)} {x : Held G} {j₀ : Party G}

theorem ran_host {α : Type} {q : Net D α} {w a z} (h : runs o q ⟨fun _ => none, w⟩ = (a, z)) : ran o (Prod.fst <$> q.serve (acting D) fun _ => none) w = (a, z.w) := by
  rw [ran_map]; exact Prod.ext (congrArg (fun y : α × Both D => y.1) h) (congrArg (fun y : α × Both D => y.2.w) h)
theorem matrix_eq (rho) : Hop.eval g₁ (call (Box.Ora.a rho) : Box.X _) = A₁ := rfl
theorem image_same (A y) : imageOf A y = MoulinMajority.imageOf A y := rfl
theorem mu_eq (g : (z : Box.Ora) → z.Ans) (pk m) : Hop.eval g (digest hash pk m) = Up.Table.mu g pk m := rfl
attribute [local irreducible] pickOffset least Up.Table.pick Up.Table.mu g₁ in
theorem finish_eq (S : MoulinMajority.Sealed.Seen.Any.Scene F (down o) K st dec key v T r N κ p cw cz P l) (f : Facts (F := F) o K st dec key v T r N κ p l (N + 10) c x) :
    Hop.eval g₁ (finish (course F dec key N l j₀) x) = some (Correct.assemble (key.pk A₁) (enc' 14 (Common.image A₁ ρ₁)) P
      (modq ρ₁.1 + Correct.offset P.k + scale P.c (modq s₁.1))) := by
  obtain ⟨w, -, hw, -, a, th, -, s⟩ := f.wave 5 rfl
  have y₂ : (fit G.point (course F dec key N l j₀).t.parties (course F dec key N l j₀).t.f fun i => (body (x.w₂ i)).toCoordinator) = some cw := by
    simp only [f.second (show N + 6 ≤ N + 10 by omega)]; exact S.plays.fitW
  have y₆ : (fit G.point (course F dec key N l j₀).t.parties (course F dec key N l j₀).t.f fun i => (body (x.w i)).toCoordinator) = some cz := by
    simp only [hw, ups, body_up, (s _).1, S.table]; exact S.plays.fitZ
  have sh (k) : summed (course F dec key N l j₀) x 0 k + (flat (rounded (course F dec key N l j₀).t
      (((ended (course F dec key N l j₀) x).bind (·.revealed 0)).getD 0) 0) k : ℤ) = MoulinMajority.Sealed.Seen.Any.shown key T r κ k := by
    rw [f.ended S.plays (show N < N + 10 by omega), f.summed (show 3 < N + 10 by omega)]; rfl
  unfold finish; dsimp only
  rw [if_pos ⟨fun i => by rw [hw]; dsimp only [ups]; rw [(s i).1]; rfl, by rw [y₂]; rfl, by rw [y₆]; rfl⟩, y₂, y₆]
  simp only [eval_bind, eval_pure, Option.getD_some, sh, image_same, mu_eq]
  have dg := S.plays.digits
  rw [matrix_eq]
  rw [show (enc' 14 fun k : Fin (6 * 256) => (cw 0 k).2 + MoulinMajority.imageOf A₁ (fun k => MoulinMajority.Sealed.Seen.Any.shown key T r κ k) k : Pad 14) = _ from dg]
  rw [show Hop.eval g₁ (pickOffset (course F dec key N l j₀).t.row hash A₁ (Up.Table.mu g₁ ((course F dec key N l j₀).key.pk A₁) (course F dec key N l j₀).r.msg) _) = some P from
    (MoulinMajority.Witness.Keyed.eval_steer ..).trans S.plays.pick]
  exact congrArg (fun v => some (Correct.assemble _ _ _ v)) S.plays.response
theorem signsAcrossFalls : SignsAcrossFalls := fun G hG => by
  obtain ⟨D, F, dec, key, l, v, T, T', r, N, κ, p, cw, cz, P, hm, hW, v0, -, h⟩ := setting' hG
  let j₀ : Party G := ⟨0, hG.2.2.1⟩
  have long := ((h 0 _ (alike_table ..)).2 0).plays.long
  refine ⟨D, course F dec key N (l.map (·.2.1.down)) j₀, table T T', l, s₁, hW, fun e => by simpa [s₁] using congrFun e ⟨768, by norm_num⟩, moves_le _ long.2,
    fun K => ⟨alike_table .., fun o al => ⟨(h K o al).1, fun hh s g few nf nc => ?_⟩⟩⟩
  obtain ⟨made, S⟩ := h K o al
  replace S := S hh
  obtain ⟨x, z, e, st⟩ := turns_run (j₀ := j₀) (s := s) (w₀ := opening D l K hh) hm S rfl (fun i => by rw [upStore, kept_stores]; rfl) (N + 10) le_rfl
  obtain ⟨c, f, -⟩ := st.facts
  have k := st.kept
  have tb : (fun z => o (.inl z)) = g₁ := funext al.1
  have fell (i) : z.w.log.Corrupt i ↔ ∃ n ∈ s.fall i, n < N + 10 := (k.fell i).trans (st.taken i)
  have sub : fallen z.w.log ⊆ ({i | (s.fall i).isSome} : Finset (Party G)) := fun i m => by
    obtain ⟨n, u, -⟩ := (fell i).1 (mem_fallen.1 m); simp [Option.mem_def.1 u]
  have ng : ¬ z.w.log.Corrupt g := fun u => by obtain ⟨n, u, -⟩ := (fell g).1 u; rw [nf] at u; cases u
  obtain ⟨img, v', -, sh⟩ := made.shared
  obtain ⟨no, place⟩ := place_of (sh g)
  have pub : z.w.log.pub = (l.map (·.2.1), ()) := k.pub
  have mk : key.up ∈ z.w.log.pub.1 := by rw [pub]; exact List.mem_map.2 ⟨_, List.mem_of_getElem? place, rfl⟩
  have one (y) (m : y ∈ z.w.log.pub.1) : y = key.up := by
    rw [pub] at m; obtain ⟨u, mu, rfl⟩ := List.mem_map.1 m; exact made.one.2.1 u mu
  have hold : (upRequest (request F key (l.map (·.2.1.down)))).share = holding G Unit D.level z.w.log.pub.1 key.up := by
    rw [pub]; refine ((up_holding hm.level _ key).symm.trans ?_); simp [comp_def]
  have hT : key.t = Common.image A₁ s₁ := by rw [show o (.inl (.a key.up.rho)) = A₁ from al.1 _] at img; exact img.2.symm
  obtain ⟨acc, others, less⟩ := MoulinMajority.Sealed.Seen.Any.verified key.rho
  have pk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [← hT]; rfl
  rw [← pk, ← S.plays.picked] at acc others less
  have run : ran o (network D (course F dec key N (l.map (·.2.1.down)) j₀) s) (opening D l K hh) = (some (Correct.assemble (key.pk A₁)
      (enc' 14 (Common.image A₁ ρ₁)) P (modq ρ₁.1 + Correct.offset P.k + scale P.c (modq s₁.1))), z.w) :=
    ran_host ((runs_then o e).trans ((runs_hashing o _ z).trans (congrArg (·, z) (tb ▸ finish_eq (j₀ := j₀) S f))))
  refine ⟨_, z.w, run ▸ ran_mem o _ _, ⟨k.budget (Adaptive.Witness.bears_mono few sub) (mem_univ g) nc ng, g, ng, (g, key.up, curve (G.f 0) v' (G.point g)), ?_, rfl, rfl⟩,
    ⟨hold, hold ▸ given mk one made.one.1 made.one.2.2, ?_, fun m => ⟨?_, ?_⟩⟩, ?_, fun i => ⟨fell i, st.shown i⟩, fun i m nf n mn two lt => ?_⟩
  · rw [(k.store g).2]
    exact List.mem_map.2 ⟨_, List.mem_of_getElem? place, if_pos rfl⟩
  · refine (fixed_left ..).trans ?_
    rw [tb]; exact acc
  · rintro ⟨y, my, -, S', ts, -, many, ap⟩
    rw [one y my, made.one.1] at many
    obtain ⟨j, mj, nj⟩ : ∃ j ∈ S', j ∉ fallen z.w.log := by
      by_contra! u
      have := (card_le_card (inter_subset_inter_left (show S' ⊆ _ from u))).trans (Adaptive.Witness.bears_mono few sub 0)
      rw [hG.2.1, univ_inter, Setup.f] at this
      have := hG.sizes.1; omega
    obtain ⟨i, -, run, m'⟩ := ap j mj (mem_fallen.not.1 nj)
    exact congrArg (·.msg) (Command.sign.inj (k.asked i run _ m').1)
  · rintro rfl
    exact ⟨_, mk, rfl, univ, [0], by rw [made.one.1, hG.2.1], by
      rw [made.one.1, card_univ, Fintype.card_fin]; exact hG.sizes.2.1, fun j _ u => ⟨j, rfl, 1, st.approved (by omega) j fun v => u ((k.fell j).2 v)⟩⟩
  · have ct : P.ct = take 48 fineOut := by rw [S.plays.picked]
    have pc : P.c = fineBall := by rw [S.plays.picked]
    have ch : sampleInBall (g₁ (.h P.ct)) = P.c := by rw [ct, pc]; exact (congrArg sampleInBall (MoulinMajority.Witness.Keyed.hash_ct (enc' 14 (Common.image A₁ ρ₁)))).trans fine_ball
    rw [tb]
    refine ⟨?_, ?_, ?_, others, ?_⟩
    · show ∃! y : Bytes, y.length = 832 ∧ take 48 (g₁ (.h y)) = P.ct
      rw [ct]; exact MoulinMajority.Witness.Keyed.hit_once _
    · intro y n (u : take 48 (g₁ (.h y)) ≠ P.ct)
      rw [ct] at u; exact MoulinMajority.Witness.Keyed.Beside.filter_once _ y n u
    · show 2 ^ 21 < size (centred (scale (sampleInBall (g₁ (.h P.ct))) (scaleUp (high key.t))))
      rw [ch, pc, hT]; exact MoulinMajority.Witness.Keyed.wider_key
    · show Correct.Refused g₁ (key.pk A₁) msg₁ P.ct (_ - scale (sampleInBall (g₁ (.h P.ct))) _)
      rw [ch]; exact less
  · obtain ⟨b, -, ⟨a, ma, sb⟩, ⟨run, y, y', step⟩, -, stopped⟩ := st.twin (by omega) i m nf
    obtain ⟨u, ev⟩ := stopped n mn two lt
    exact ⟨u, b.rid, b.age, by rw [sb.t.symm.trans (k.tasks i 0 a ma)] at ev; exact ev, fun gd => forks step ev nofun gd.2⟩
end MoulinMajority.Adaptive.Sealed.Witness
