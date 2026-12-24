import MoulinMajority.Witness.SigningOnBytes.All
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignReady
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignPhase
/-! # A key generation, a batch and a signing session, to a valid signature -/
open Common Shared.Gauss
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign.Falls
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Approvals MoulinMajority.Witness MoulinMajority.Witness.More
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.Ideal (table)

attribute [local irreducible] pickOffset least
/-- A state that meets End, in which each party holds a share and has sent the last message of a session, and the coordinator's signature is valid. -/
def Ends (End : Oracles → Wires Tri → GameState Tri → Prop) : Prop := ∃ (g : Oracles) (w : Wires Tri) (z : GameState Tri) (v : Correct.Phase Tri), End g w z ∧
  v.d.task.parties = univ ∧ (∀ y ∈ z.2.stored, y.2.1 = v.key) ∧ (∃ d : Transcript Tri, ∀ j, Sgn v.key.keyNo d v.msg z.2 j) ∧
  (∃ σ, Correct.Accepted g (v.key.pk (g (.a v.key.rho))) v.msg σ) ∧ (∀ j, (∃ x, (j, v.key, x) ∈ z.2.stored) ∧
    ∃ l ∈ w.links, l.party = j ∧ l.attempts ≠ 0 ∧ l.n = l.start + 5 ∧ ¬ l.isOpen ∧ l.last.toCoordinator = v.lz j) ∧
  fixed g (Correct.fails v v.Completed (fun z A a o p σ ok => ¬ (ok ∧ #{c | p.c c ≠ 0} = 49 ∧ v.TruePublic z a o ∧ v.Signs z A a o p σ ok)) z) = .pure true
theorem ends {End} (rig : Rigged End) : Ends End := by
  obtain ⟨rid, σ, tab, S, hg, L, T₁, T₂, rid₂, wd, κ, p, x, r₀, f₁, f₂, f₃, ν, parts, f, cl, pk, ⟨M, fin⟩, ht, hN, home, hT0, hκ, hfin, sto, bl, word, ⟨Ky, hK0, hKy⟩,
    hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, quiet, hq0, hp, rd, ρ₀, T₀, k2, k3, k4, d, w, m, r, ⟨-, b, A, inj, q⟩, g, rep⟩ := ready rig
  obtain ⟨S', rfl⟩ : ∃ S' : Sc, S = { S' with g := fineTable } := ⟨S, set_g hg⟩
  let S : Sc := { S' with g := fineTable }
  replace ht : S.t = tb S.key := ht
  replace hN : S.N = 2 := hN
  replace hκ : S.κ = fun _ => κ := hκ
  replace hfin : S.fin = fun j => some (p j) := hfin
  replace bl : S.before.length = 1 := bl
  replace word : (S.r 3).word = 0 := word
  replace q (j) := And.intro (show S.RunAt (L.core m) j 19 (A j) from (q j).1) (q j).2
  have kd : Script.Kind S.t := .inr ⟨_, home, ht⟩
  have pa : passAt S.t = 17 := by rw [ht]; rfl
  let msg := holdsOf (table rid) r₀
  let D₀ : Transcript Tri := ⟨S.t, S.past 19⟩
  let own (j : Sit) : ℕ × OutputShares := (1, S.own j)
  let j₀ : Sit := ⟨0, by decide⟩
  have late (j) : ∃ e, A j = .inr e ∧ S.Passed (L.core m) j ∧ ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ a.result = some (some (p j)) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, ps, -, -, a, b1, b2, b3, b4, -, b5⟩ := this
      exact ⟨c, rfl, ps, a, b1, b2, b3, b4.trans (congrArg (·, S.own j) bl), b5 (by rw [pa, hN]) _ (by rw [hfin]; rfl)⟩
  choose e he ps runs using late
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hK j _ (.inl rfl), hK j _ (.inr (.inl rfl)), hK j _ (.inr (.inr rfl)), (hKy j).1]
  have hold : D₀.task.parties = univ := kd.old
  have hf : D₀.task.f = 1 := kd.f
  have three : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [hold, hf, Finset.card_fin]; simp [trio]
  have pin : Set.InjOn Tri.point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have hgo : ∀ j, WaveGo fineTable own p D₀ [0] msg j := fun j => by
    refine wave_fits_fine D₀.task univ (fun j => (own j).2) p (fun j => muAt fineTable (p j) msg) msg (fun _ => rfl) (subset_univ _)
      pin (fun a _ => trio_point_le a) three (fun j => (hp j).2.1)
      (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) (fun j => (hp j).2.2.2 j₀)
      (fun j _ => by rw [hf]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ fineTable p D₀ [0] msg) (fun _ => rfl) j
    exact (gv_at _ _ _ hu0 hn0 hK0).trans h0
  obtain ⟨V⟩ := wave_values own p D₀ msg kd (fun j => (hp j).2.1) hq0 hgo
  let f₄ := chain rid 119 [] fun n => commonOf S.t (wf S.t n) (V.B n) fun _ => zeros 64
  let Kn (y : Bytes) : Prop := ((Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y) ∨ Tag rid 120 125 f₄ y
  obtain ⟨d₁, r₁, y₁, t₁⟩ := vouch_all (K := Kn) (msg := msg) r ⟨fun x m => .inl (g.seen x m), fun e m => (g.disk e m).1, fun j => (g.full j nofun).1,
    g.rosters, by simp, by simp⟩
  obtain ⟨d₂, w₂, m₂, r₂, y₂, ⟨c1, c2, c3, c4⟩, q₂⟩ := phase_all (V := V) M.sound kd M.next (fun n u => .inr (tag_view (by omega) (by omega)))
    (open_all (L := L) (V := V) (parts := parts) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ridOf ν (table rid) parts) M.sound kd rfl
      (fun i j u => inj (by rw [he, he, u])) rfl (fun _ => rfl) rfl (by simp only [msg, holdsOf, List.length_cons, hashOf_length]; norm_num)
      (hashOf_length ..) r₁ y₁ rfl ⟨g.wire.2.2.1, t₁ ▸ g.wire.2.2.2⟩ b.met (kn := S.key.keyNo) (fun j => by rw [(hp j).1]) fun j => by
        obtain ⟨l, hl, W, a, -⟩ := (q j).2
        obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
        exact ⟨t₁ ▸ g.traces j, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2 (show 1 ≤ 19 by decide)).1⟩,
          a', u1, u2, u3, u4, u5, (hp j).2.2.1⟩)
  obtain ⟨c0, hc0⟩ := fit_zero_some Tri.point D₀.task.parties D₀.task.f
  have z0 : c0 0 = 0 := fit_zero_at _ _ pin (fun a _ => trio_point_le a) _ three (fun _ _ => rfl) hc0
  have zl (j) (_ : j ∈ D₀.task.parties) : zPoints (own j).2 = curve D₀.task.f (fun m => zPoints (K' m)) (Tri.point j) := by
    rw [hf]; exact lin_keep lin_zPoints z_reads (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = zPoints (K' 0) := fit_unique pin (fun a _ => trio_point_le a) three hcz zl 0 (Nat.zero_le _)
  have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
    have e := fit_unique pin (fun a _ => trio_point_le a) three (c' := fun m => ofQ fun k => (K' m (.nonce 0) k).2) hc0
      (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
        have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
        rw [hf]; rw [vals_curve_snd] at this ⊢
        exact (hq0 j k).symm.trans this)) 0 (Nat.zero_le _)
    exact congrArg (fun v => (v k).2) (e.symm.trans z0)
  let v : Correct.Phase Tri := ⟨1, S.key, waveDg D₀ [0] msg, 0, κ.revealed, fun _ => 0, listOf S.t (wf S.t 4) (V.B 4), fun j => zPoints (own j).2, c0, V.cb, cz, 0⟩
  obtain ⟨pd, a, ma, adg, -, akept⟩ := ps j₀
  have arid : a.transcript.sid = some S.I := by rw [adg, pa]; exact S.past_rid 16
  have wd0 : (v.d.reply 4).word = 0 := by
    rw [← word, ← S.past_reply 19 3 (by decide)]
    simp only [v, waveDg, D₀, Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [S.past_length])]
  have img : v.image 0 0 = 0 := funext fun k => by
    simp only [Correct.Phase.image, wd0, show v.told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have H (pick) : v.Completed (L.core m₂) 0 pick a fun j => (own j).2 := ⟨⟨⟨by rw [adg]; exact (Task.after_plain kd.k).symm, _, _, ht⟩,
    ⟨j₀, c3 ▸ rep nofun j₀⟩, ⟨c1 ▸ ma, by rw [arid]; rfl, by rw [arid, c1, pd, List.map_append, List.getElem?_append_right (by simp [bl, v])]; simp [bl, v],
      κ, by rw [akept, hκ]; rfl, rfl⟩, by rw [show v.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩,
    fun j _ => by
      obtain ⟨-, -, y, hy, y1, y2, y3, y4, y5, _, _, -, y6, -⟩ := q₂ j
      exact ⟨y, List.mem_of_getElem? hy, y1, y2, by rw [y6]; rfl, y3, y4, _, _, _, _, _, _, y5, V.values j⟩,
    ⟨hc0, V.taken.1, hcz⟩⟩
  have dig : v.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (c0 0 (1536 * 0 + k)).2 + v.image 0 0 k) = _
    rw [img, z0]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk' : Correct.picksAt fineTable v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show fineTable (.a v.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [fine_h, Live.fine_ball, first_fine, Option.map_some]
  have tk : v.taken (Correct.picksAt fineTable v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt fineTable v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk'])
    rw [Correct.Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using V.taken.2)
  refine ⟨fineTable, w₂, L.core m₂, v, fin w₂ m₂ r₂, hold, fun y m => (b.recs.1 y (c2 ▸ m)).1, ⟨_, c4⟩,
    ⟨_, accepted_fine S.key hT0 S.t.row msg (Correct.offset (least S.t.row 0 (enc' 14 0) 0)) fun _ => rfl⟩, fun j => ?_, ?_⟩
  · obtain ⟨-, ⟨l, hl, W, last, op⟩, -⟩ := q₂ j
    exact ⟨⟨S.v j, by rw [c2]; exact b.recs.2 sto j⟩, l, List.mem_of_getElem? hl, W.seat, by rw [W.tries]; decide, by rw [W.n', W.start]; rfl,
      by rw [op]; simp [lvl], by rw [last]; exact (V.values j).2.2⟩
  · have zz (k) : v.z (Correct.picksAt fineTable v) ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ k =
        Correct.offset (least v.d.task.row 0 (enc' 14 0) 0) k := by
      show (cz 0 _).2 + Correct.offset _ k + 0 = _
      rw [cz0, z_at _ nx0 (show K' 0 .key = 0 from hK0), add_zero]; exact zero_add _
    suffices acc : _ from fails_of pk' dig (by rw [tk]; simp [v]) (H _) acc (not_not.2 ⟨trivial, Live.fine_weight,
      public_zero rfl (by rw [c1, adg]; exact b.quiet (by rw [pa]; decide) (by rw [ht]; nofun) ps quiet _) (fun k => by
        rw [Correct.Phase.x, show v.d.task = S.t from rfl, kd.old, kd.f, More.total_line fun j => onc j (.nonce 0) (by simp [read4])]; exact hn0 k),
      signs_zero (More.whole_zero _ hT0 hK0 fun j _ => by rw [c2, show v.key.committee = 0 from home, show Tri.f 0 = 1 from rfl, ← (hKy j).2]; exact b.recs.2 sto j) rfl (fun k => by
        rw [show v.d.task = S.t from rfl, kd.old, kd.f, More.total_line fun j => onc j (.nonce 0) (by simp [read4])]; exact nx0 k) zz⟩)
    exact accepted_fine _ hT0 _ _ _ zz
end MoulinMajority.ByteMove.Run.Sign.Falls
