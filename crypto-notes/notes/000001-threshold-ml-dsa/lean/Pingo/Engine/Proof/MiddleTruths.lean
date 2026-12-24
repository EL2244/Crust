import Pingo.Engine.Proof.MiddleDone
import Pingo.Engine.Proof.Shows
/-! The middle game of proofs/pingo-coin.md makes the lazy draws (Lemma C3 (b) and (c), as the run goes). -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {s : Mid G} {i : G.Party} {ν : G.Nonce} {h : Entry G} {L : G.Lay} {v : G.View} {τ : G.Msg}

theorem inv_round (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < last h.L)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) (τ : G.Msg) :
    Inv (s.after i ν h (s.log.round s.table h.L h.j h.v τ 0).2) :=
  hs.after hr (ρ := ⟨fun _ _ _ _ => .pure τ, fun _ _ _ _ _ _ => false⟩) (by
    rw [Rules.send, if_pos lt, if_pos ho]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨τ, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩)

theorem done_round (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < last h.L)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) (τ₀ : G.Msg) :
    Done (s.after i ν h (s.log.round s.table h.L h.j h.v τ₀ 0).2) L v τ ↔ Done s L v τ ∨ (L = h.L ∧ v = h.v ∧ τ = τ₀) := by
  rw [Log.round, if_pos ho]; exact done_fix hs hr lt _ _

theorem send_defer {Ω : Type} [Fintype Ω] [Nonempty Ω] {ρ : Ω → Rules G} {K : Mid G → Ω → Prop} (hs : Inv s)
    (hr : Ready s i ν h) (b : G.Group → G.Bits)
    (plain : ∀ l : G.Log, l.drawn = s.log.drawn → Inv (s.after i ν h l) → ∀ ω, K (s.after i ν h l) ω ↔ K s ω)
    (done : h.v.len < last h.L → Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) → ∀ F : G.Msg → Ω → ℝ≥0∞,
      mean (given (unif Ω) (K s)) (fun ω => mean ((ρ ω).sum s.table s.log h.L h.v) (F · ω)) =
        mean ((unif G.Msg).map (keep h.L (h.v.len + 1))) fun τ =>
          mean (given (unif Ω) (K (s.after i ν h (s.log.round s.table h.L h.j h.v τ 0).2))) (F τ))
    (F : G.Out × G.Log → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean ((ρ ω).send s.table s.log h.L h.j h.v) (F · ω)) =
      mean ((lazyRules b).send s.table s.log h.L h.j h.v) fun o => mean (given (unif Ω) (K (s.after i ν h o.2))) (F o) := by
  have inv := fun o => hs.after hr (ρ := lazyRules b) (o := o)
  unfold Rules.send at inv ⊢
  split_ifs at inv ⊢ with lt ho
  · simp only [mean_map (lazyRules b |>.sum ..), mean_map ((ρ _).sum ..)]
    exact done lt ho fun τ ω => F (s.log.round s.table h.L h.j h.v τ 0) ω
  · rw [mean_comm]
    refine mean_congr _ fun o k => ?_
    have i1 := inv o k
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 k
    rw [on_congr (plain _ (by rw [Log.round, if_neg ho]; rfl) i1)]
  · rw [mean_comm]
    refine mean_congr _ fun o k => ?_
    have i1 := inv o k
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 k
    rw [on_congr (plain _ (by rfl) i1)]

/-- The table `w` with the streams under one name taken from `u`. -/
def putT (pid : G.Dg) (u w : G.Table) : G.Table :=
  { w with draw := update w.draw pid (u.draw pid), bits := update w.bits pid (u.bits pid) }

theorem putT_inv (pid : G.Dg) (u w : G.Table) : putT pid (putT pid u w) (putT pid w u) = u := by simp [putT]
theorem values_putT (L : G.Lay) (pid : G.Dg) (u w k : G.Table) :
    values L ((putT pid u w).mix k) pid = values L (u.mix k) pid :=
  inputs_congr _ (by simp [putT, Table.mix]) (by simp [putT, Table.mix])
theorem values_putT_ne (L : G.Lay) {pid pid' : G.Dg} (ne : pid' ≠ pid) (u w k : G.Table) :
    values L ((putT pid u w).mix k) pid' = values L (w.mix k) pid' :=
  inputs_congr _ (by simp [putT, Table.mix, ne]) (by simp [putT, Table.mix, ne])

theorem truth_cut (hR : G.circ.Reads) {r : ℕ} (le : r ≤ v.len) (I : G.Inputs) :
    truth L (r + 1) (cut v r).seen I = truth L (r + 1) v.seen I := by
  have k := term_append hR 1 L (r := r + 1) (v.seen.take r) (v.seen.drop r) I
    (by rw [List.length_take, seen_length]; omega)
  rw [List.take_append_drop] at k
  rw [cut_seen, truth, truth, k]

theorem truths_marginal (hR : G.circ.Reads) (hs : Inv s) (hl : Line s L v) {M : Type} (f : G.Table → M)
    (hf : ∀ u w, f (putT v.pid u w) = f u) (ne : ∃ hid, Truths s hid) : ∃ t : ℕ → G.Msg,
    (∀ r < v.len, s.log.drawn (r + 1) (v.digest r) = some (t r)) ∧
    (∃ hid : G.Table, ∀ r < v.len, t r = truth L (r + 1) v.seen (values L (hid.mix s.table) v.pid)) ∧
    (given (unif G.Table) (Truths s)).map f =
      (given (unif G.Table) fun hid => ∀ r < v.len, t r = truth L (r + 1) v.seen (values L (hid.mix s.table) v.pid)).map f := by
  obtain ⟨a, b⟩ := hl.marginal (truths_iff hs) (putT v.pid) (putT_inv _)
    (fun L v' τ u w e => by rw [e, values_putT]) (fun L v' τ u w e => by rw [values_putT_ne L e])
    (fun pid u w e => by simp [putT, e]) f hf ne
  choose! t ht using hl.all
  have dr : ∀ r < v.len, s.log.drawn (r + 1) (v.digest r) = some (t r) := fun r lt => by
    have := (ht r lt).2.2
    rwa [cut_len lt.le, cut_now lt.le] at this
  have iff : ∀ hid : G.Table, (∀ r < v.len, ∀ τ, Done s L (cut v r) τ →
      τ = truth L ((cut v r).len + 1) (cut v r).seen (values L (hid.mix s.table) (cut v r).pid)) ↔
      ∀ r < v.len, t r = truth L (r + 1) v.seen (values L (hid.mix s.table) v.pid) := fun hid =>
    forall₂_congr fun r lt => by
      rw [cut_len lt.le, truth_cut hR lt.le]
      exact ⟨fun k => k _ (ht r lt), fun k τ d => (Option.some.inj (d.2.2.symm.trans (ht r lt).2.2)).trans k⟩
  exact ⟨t, dr, a.imp fun hid => (iff hid).1, b.trans (by rw [on_congr iff])⟩

/-- The true reply of a round that completes is uniform given the past. -/
theorem truth_law (ok : G.Ok) (good : G.circ.Good) (hs : Inv s) (hl : Line s L v) (lt : v.len < last L) (hc : Clear L v.seen)
    (ne : ∃ hid, Truths s hid) :
    (given (unif G.Table) (Truths s)).map (fun hid => truth L (v.len + 1) v.seen (values L (hid.mix s.table) v.pid)) =
      (unif G.Msg).map (keep L (v.len + 1)) := by
  obtain ⟨t, -, ⟨hid, n⟩, e⟩ := truths_marginal good.1 hs hl
    (fun hid => truth L (v.len + 1) v.seen (values L (hid.mix s.table) v.pid)) (fun u w => by rw [values_putT]) ne
  rw [e]
  have sh := shows_replies ok good L v.seen v.pid s.table (by rwa [seen_length]) hc
  rw [← seen_length v] at n ⊢
  set Ψ := fun (hid : G.Table) (r : Fin (v.seen.length + 1)) => truth L (r + 1) v.seen (values L (hid.mix s.table) v.pid)
  let test : (Fin (v.seen.length + 1) → G.Msg) → Prop := fun y => ∀ r : Fin v.seen.length, t r = y r.castSucc
  have a : ∀ hid, (∀ r < v.seen.length, t r = truth L (r + 1) v.seen (values L (hid.mix s.table) v.pid)) ↔ test (Ψ hid) :=
    fun hid => ⟨fun k r => k r r.2, fun k r lt => k ⟨r, lt⟩⟩
  have b := congrArg (PMF.map fun y => y (Fin.last _)) (Nunatak.Engine.Tools.givenMap (unif G.Table) Ψ test)
  rw [sh, Nunatak.Engine.Tools.givenMap, PMF.map_comp, PMF.map_comp] at b
  rw [on_congr a]
  refine b.symm.trans (on_shift ⟨Ψ hid, fun r => (((a hid).1 n) r).trans (keep_term ..).symm⟩ _
    (fun (δ : G.Msg) m => update m (Fin.last _) (m (Fin.last _) + δ))
    (fun δ m => by simp [add_assoc, msg_add_self]) (fun δ m k r => by
      simpa only [update_of_ne (Fin.castSucc_lt_last r).ne] using k r) _ fun m _ => ?_)
  simp only [comp, update_self]
  exact unif_add' _ _

theorem defers_truths (ok : G.Ok) (good : G.circ.Good) : Defers (midRules (G := G)) Truths where
  static s s' a b c d := by unfold Truths Mid.table; rw [a, b, c, d]
  empty s a b ω := ⟨fun _ _ _ k => absurd k (a _ _ _), fun _ _ k => absurd k (b _ _)⟩
  step s ω c o a b d e := b.step a d e
  send s i ν h b hs hr ne := send_defer hs hr b
    (fun l e i1 ω => by
      rw [truths_iff i1, truths_iff hs]
      simp only [Done, Mid.after, e]; rfl)
    fun lt ho F => by
      simp only [midRules, mean_pure]
      rw [mean_on_split ne _ F, truth_law ok good hs (hr.line hs (by rw [Mid.Rest, if_pos lt]; exact ho)) lt hr.clear ne]
      refine mean_congr _ fun τ _ => by
        rw [on_congr fun ω => (truths_iff (inv_round hs hr lt ho τ) ω).trans ?_]
        rw [truths_iff hs, and_right_comm]
        simp only [done_round hs hr lt ho]
        refine and_congr_left' ⟨fun k => ⟨fun _ _ _ d => k _ _ _ (.inl d), (k _ _ _ (.inr ⟨rfl, rfl, rfl⟩)).symm⟩, ?_⟩
        rintro ⟨k, k'⟩ L v τ' (d | ⟨rfl, rfl, rfl⟩)
        · exact k _ _ _ d
        · exact k'.symm
  pass s i ν L j v y hs hl lt hp ne F := by
    refine pass_defer (b := fun pid hid => pick (hid.bits pid) (s.table.bits pid)) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) ne _
      (fun n => ?_) F
    obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
    obtain ⟨-, -, -, c, cl, -⟩ := hs.entry _ _ _ hx
    have e : v.len = last L := le_antisymm c.len_le (not_lt.1 lt)
    obtain ⟨t, dr, -, k⟩ := truths_marginal good.1 hs (show Line s L v from hs.line hx e hp.1 n) (fun hid => hid.bits v.pid)
      (fun u w => by simp [putT]) ne
    have rp : ∀ r < v.len, t r = reply v.seen (r + 1) := fun r a =>
      Option.some.inj ((dr r a).symm.trans (hp.2.1 (r + 1) (by omega) a))
    have iff : ∀ hid : G.Table, (∀ r < v.len, t r = truth L (r + 1) v.seen (values L (hid.mix s.table) v.pid)) ↔
        IsTrue L v.seen (values L (hid.mix s.table) v.pid) := fun hid => by
      unfold IsTrue
      rw [seen_length]
      refine ⟨fun k r h1 h2 => ?_, fun k r a => (rp r a).trans (k _ (by omega) a)⟩
      obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact (rp r h2).symm.trans (k r h2)
    rw [bitsLaw, ← posterior_bits ok good L v.seen v.pid s.table (by rwa [seen_length]) c.kept cl, ← on_congr iff, ← k,
      PMF.map_comp]
    rfl

end Pingo.Engine.Proof
