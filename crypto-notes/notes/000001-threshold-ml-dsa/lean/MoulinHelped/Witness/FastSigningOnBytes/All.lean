import MoulinHelped.Witness.FastSigningOnBytes.Phase
import MoulinHelped.Witness.FastSigningOnBytes.Values
import MoulinHelped.Witness.SigningOnBytes.Ready
import MoulinHelped.Witness.Spec.FastSigningOnBytes
open Common Shared.Gauss Moulin MoulinMajority MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.Witness MoulinHelped.Witness.More
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.Ideal (table)

theorem fails_at {G : Setup} {v : Correct.Phase G} {held good} {g : Oracles} {z : GameState G} {p wt} (hp : Correct.picksAt g v v.τ = some p)
    (hw : v.digits (g (.a v.key.rho)) v.τ = some wt) (tk : v.τ ∈ v.taken (Correct.picksAt g v)) {a o} (H : held z (g (.a v.key.rho)) (Correct.picksAt g v) a o)
    (acc : Correct.Accepted g (v.key.pk (g (.a v.key.rho))) v.msg (Correct.assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (Correct.picksAt g v) p)))
    (bad : ¬ good z (g (.a v.key.rho)) a o p (Correct.assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (Correct.picksAt g v) p)) True) :
    fixed g (Correct.fails v held good z) = .pure true := by
  rw [Correct.fails_eq, hp, hw]
  dsimp only
  rw [Up.fixed_bind, acc, PMF.pure_bind, Up.fixed_pure]
  exact congrArg PMF.pure (decide_eq_true ⟨tk, a, o, H, bad⟩)
attribute [local irreducible] pickOffset least
theorem signsBrief : Wit.SignsBrief := by
  obtain ⟨rid, tab, S, hg, L, T₁, T₂, rid₂, wd, κ, p, x, r₀, f₁, f₂, f₃, ν, parts, f, cl, pk, M, ht, hN, home, hT0, hκ, hfin, sto, bl, word, ⟨Ky, hK0, hKy⟩, whole,
    hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, quiet, -, ⟨late0, zero⟩, hp, kp, rd, ρ₀, T₀, k2, k3, k4, d, w, m, r, ⟨-, b, A, inj, q⟩, g, rep⟩ := ready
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
  let own (j : Sit) : ℕ × OutputShares := (1, update (S.own j) .part (depositShare S.t j (p j) (S.own j)))
  have up (j) (x : Output) (u : x ≠ .part) : (own j).2 x = S.own j x := update_of_ne u _ _
  let j₀ : Sit := ⟨0, by decide⟩
  have late (j) : ∃ e, A j = .inr e ∧ S.Passed (L.core m) j ∧ ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ a.result = some (some (p j)) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, ps, -, -, a, b1, b2, b3, -, -, b5⟩ := this
      obtain ⟨b5, b4⟩ := b5 (by rw [pa, hN]) (p j) (by rw [hfin]; rfl)
      exact ⟨c, rfl, ps, a, b1, b2, b3, b4.trans (congrArg (·, (own j).2) bl), b5⟩
  choose e he ps runs using late
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals refine (up j _ (by simp)).trans ?_
    exacts [hK j _ (.inl rfl), hK j _ (.inr (.inl rfl)), hK j _ (.inr (.inr rfl)), hKy j]
  have ks : S.t.signers = univ := ht ▸ tb_keeps _
  have z (j) : (own j).2 .macKeys = 0 ∧ (own j).2 (.nonce 0) = 0 ∧ (own j).2 .part = 0 := by
    refine ⟨(up j _ (by simp)).trans (zero j).1, (up j _ (by simp)).trans (zero j).2.1, ?_⟩
    simp only [own, update_self, depositShare, deposited_zero (p j) (show S.own j .macKeys = 0 from (zero j).1), smul_zero, show S.own j .pad = 0 from (zero j).2.2, add_zero]
    funext k; simp [cut]
  let ρ := ridOf ν (table rid) parts
  let V := briefOf (t := S.t) (own := fun j => (own j).2) (p := p) (d := (p j₀).maskedKey) msg ρ z (decoded S.t (listOf S.t (at' S.t 18) (S.B 18))) fun j => (hp j).2.2.2 j₀
  let f₄ := chain rid 119 [] fun n => commonOf S.t (bf S.t n) (V.B n) fun _ => zeros 64
  have far := far_dgm rid (n := 203) (.inr rfl)
  let Kn (y : Bytes) : Prop := ((Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y) ∨ Tag rid 120 125 f₄ y
  obtain ⟨d₁, r₁, y₁, t₁⟩ := vouch_all (L := L) M.sound (K := Kn) r ⟨fun x m => .inl (g.seen x m), fun e m => (g.disk e m).1, fun j => (g.full j nofun).1,
    g.rosters, by simp, by simp⟩ rd ⟨.inl (.inl (.inr k2)), .inl (.inl (.inr k3)), .inl (.inl (.inr k4))⟩ univ
  obtain ⟨d₂, w₂, m₂, r₂, y₂, ⟨c1, c2, c3⟩, q₂⟩ := short_all (V := V) M.sound kd M.peek (fun l r p m e y z a b x c d v =>
      M.onward late0 l r p m e y z a b x (c ▸ kd.new) (d ▸ far.1) (d ▸ far.2) v) (fun _ => rfl)
      (fun n u => .inr (tag_view (by omega) (by omega)))
    (brief_all (L := L) (V := V) (parts := parts) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ρ) (D₀ := D₀) M.sound rfl
      (fun i j u => inj (by rw [he, he, u])) rfl (fun l e ts msg m y z a b v =>
        M.brief late0 l e ts msg m y z (a ▸ kd.new) (b ▸ far.1) (b ▸ far.2) v) (fun j => ks ▸ mem_univ j)
      (fun _ => ⟨rfl, rfl⟩) rfl (by simp only [msg, holdsOf, List.length_cons, hashOf_length]; norm_num)
      (hashOf_length ..) kp r₁ y₁ rfl ⟨g.wire.2.2.1, t₁ ▸ g.wire.2.2.2⟩ b.met fun j => by
        obtain ⟨l, hl, W, a, -, -, ow⟩ := (q j).2
        obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
        exact ⟨t₁ ▸ g.traces j, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2.1 (show 1 ≤ 19 by decide)).1, W.2.2.2.2.1,
          ow (by rw [ht]; exact (by decide : (4 : ℕ) ≠ 0)) rfl⟩,
          a', u1, u2, u3, u4, u5, (hp j).2.2.1⟩)
  let dw : Transcript Tri := ⟨S.t, { request := ([0], msg), fast := true } :: S.past 19⟩
  let bb : FastPhase Tri := ⟨1, S.key, dw, 0, κ.revealed, 0, V.r 0, V.r 1, V.r 2, fun j => (V.B 0 j).sum, fun j => (V.B 1 j).sum, fun j => (V.B 2 j).sum,
    fun j => (V.B 3 j).sum, 0, 0, 0, 0⟩
  let v := bb.phase
  have bz (j) := body_zero (t := S.t) (p := p) (d := (p j₀).maskedKey) z j
  have r0 : (V.r 0).sum = 0 := sumOf_zero (t := S.t) (n := 0) fun j => (bz j).1
  have r2 : (V.r 2).sum = 0 := sumOf_zero (t := S.t) (n := 2) fun j => (bz j).2
  have gv : ((V.r 1).sum 0).1 = ((2 ^ 41 : ℕ) : Fp) := (gv_sum (d := (p j₀).maskedKey) ks onc).trans ((gv_at _ _ _ hu0 hn0 hK0).trans h0)
  have shut := shut_sum (p := p) (d := (p j₀).maskedKey) ks z (X := (K' · .key)) hK0 fun j => onc j .key (by simp [read4])
  obtain ⟨pd, a, ma, adg, -, akept⟩ := ps j₀
  have arid : a.transcript.sid = some S.I := by rw [adg, pa]; exact S.past_rid 16
  have wd0 : (v.d.reply 4).word = 0 := by
    rw [← word, ← S.past_reply 19 3 (by decide)]
    simp only [v, bb, FastPhase.phase, dw, Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [S.past_length])]
  have img : v.image 0 0 = 0 := funext fun k => by
    simp only [Phase.image, wd0, show v.told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have R : v.Ready (L.core m₂) 0 a := ⟨⟨by rw [adg]; exact (Task.after_plain kd.k).symm, _, _, ht⟩,
    ⟨j₀, c3 ▸ rep nofun j₀⟩, ⟨c1 ▸ ma, by rw [arid]; rfl, by rw [arid, c1, pd, List.map_append, List.getElem?_append_right (by simp [bl, v, bb, FastPhase.phase])]; simp [bl, v, bb, FastPhase.phase],
      κ, by rw [akept, hκ]; rfl, rfl⟩, by rw [show v.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩
  have dig : v.digits 0 0 = some (enc' 14 0) := by
    have e : v.digits 0 0 = some (enc' 14 fun k => ((V.r 0).sum (1536 * 0 + k)).2 + v.image 0 0 k) := by
      simp only [v, bb]; generalize V.r 0 = r₁; generalize V.r 1 = r₂; generalize V.r 2 = r₃; rfl
    rw [e]
    rw [img, r0]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk' : Correct.picksAt fineTable v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show fineTable (.a v.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [fine_h, Live.fine_ball, first_fine, Option.map_some]
  have tk : v.taken (Correct.picksAt fineTable v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt fineTable v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk'])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (decide_eq_true rfl)
  have H : Wit.Shown bb (L.core m₂) 0 (Correct.picksAt fineTable v) a fun j => (own j).2 := by
    refine ⟨R, ⟨ks.trans kd.old.symm, rfl⟩, fun j _ => ?_, ⟨r0.trans (sum_eq_zero fun j _ => (bz j).1).symm, by
      rw [show bb.d.task.signers = univ from ks]; exact sumOf_gv ks, r2.trans (sum_eq_zero fun j _ => (bz j).2).symm⟩, ?_⟩
    · obtain ⟨-, -, ⟨y, hy, y1, y2, y3, y4, -⟩, -⟩ := q₂ j
      exact ⟨y, List.mem_of_getElem? hy, y1, y2, y3, (List.map_map ..).symm.trans (congrArg (List.map Message.sum) y4)⟩
    · have ha : Admitted S.t.row ((2 ^ 41 : ℕ) : Fp) 0 := by
        have := Chain.accepts0 (Tri.params S.t.committee)
        rwa [Accepts, ZMod.val_zero, Nat.zero_div] at this
      have tot (k) : (secretOf S.t.parties S.t.f (fun j => (own j).2) (.noise 0) (1 + k)).1 = hotOf 0 k := by
        rw [kd.old, kd.f, total_line fun j => onc j (.noise 0) (by simp [read4])]; exact hj k
      show ∑ j ∈ range 120 with Admitted S.t.row ((V.r 1).sum ((v.taken _).idxOf 0)).1 j, (secretOf S.t.parties S.t.f _ (.noise 0) (1 + j)).1 = 1
      rw [tk, show [0].idxOf 0 = 0 from rfl, gv, sum_congr rfl fun j _ => tot j, sum_eq_single 0]
      · simp [hotOf]
      · intro j _ h; simp [hotOf, Ne.symm h]
      · intro h; exact absurd (mem_filter.2 ⟨by simp, ha⟩) h
  have hh : Wit.hashAt kit tab = table rid := funext M.hash
  refine ⟨Tri, kit, tab, d₂, ((w₂, m₂.1), m₂.2), bb, r₀, kit_ok', M.fair, r₂, hh ▸ clean y₂.seen, hh ▸ rfl, fun j _ => ?_, ?_⟩
  · obtain ⟨-, ⟨l, hl, W, last, op⟩, -⟩ := q₂ j
    refine ⟨⟨y₂.has j, by rw [y₂.rosters, Ideal.home_zero]; exact List.mem_singleton.2 rfl, (j, S.key, S.v j), ?_, rfl, rfl, ρ₀.symm, T₀.symm⟩,
      (y₂.vouched j (mem_univ _)).1, y₂.opened j (mem_univ _), l, List.mem_of_getElem? hl, W.seat, W.short, by rw [W.n', W.start]; rfl,
      by rw [op]; simp [lvl], by rw [last]; rfl⟩
    show _ ∈ m₂.1.2.2.stored
    rw [← M.core, c2]; exact b.recs.2 sto j
  · show fixed _ (Correct.fails v _ _ m₂.1.2) = _
    rw [show Wit.signAt kit tab = fineTable from M.ora, ← M.core]
    have mem : v.τ ∈ v.taken (Correct.picksAt fineTable v) := by rw [tk]; exact List.mem_singleton.2 rfl
    have zz (k) : v.z (Correct.picksAt fineTable v) ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ k =
        Correct.offset (least v.d.task.row 0 (enc' 14 0) 0) k := by
      have cz (i) : (v.cz 0 i).2 = (((∑ j, (V.B 3 j).sum) i).1.val : Fq) := by
        simp only [v, FastPhase.phase, ofQ, bb, dw, ks, add_zero]
      simp only [Phase.z, tk, cz, show v.τ = 0 from rfl, show [0].idxOf 0 = 0 from rfl, mul_zero, zero_add, show v.pub = 0 from rfl]
      exact (congrArg (· + _ + _) (shut k)).trans ((add_zero _).trans (zero_add _))
    suffices acc : _ from fails_at (v := v) (held := Wit.Shown bb) (a := a) (o := fun j => (own j).2) pk' dig mem H acc (not_not.2 ⟨trivial,
      Live.fine_weight, public_zero rfl (by rw [c1, adg]; exact b.quiet (by rw [pa]; decide) (by rw [ht]; nofun) ps quiet _) (fun k => by
        rw [Phase.x, show v.d.task = S.t from rfl, kd.old, kd.f]
        exact (congrArg (fun y : Vals => (y k).1) (More.total_line fun j => onc j (.nonce 0) (by simp [read4]))).trans (hn0 k)),
      signs_zero (whole _ _ fun j => c2 ▸ b.recs.2 sto j) rfl (fun k => by
        have z0 (j) : (own j).2 (.nonce 0) = curve 1 (fun _ => 0) (Tri.point j) := ((up j _ (by simp)).trans (zero j).2.1).trans (curve_zero_vals ..).symm
        rw [show v.d.task = S.t from rfl, kd.old, kd.f]; exact congrArg (fun y : Vals => (y k).2) (More.total_line z0)) zz,
      certifies (z := (w₂, m₂)) M.sound y₂ rd (by rw [ρ₀, T₀]; exact acc)⟩)
    exact accepted_fine _ hT0 _ _ _ zz
end MoulinHelped.ByteMove.Run.Sign
