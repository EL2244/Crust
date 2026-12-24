import Refine.MoulinMajorityFull.Proof.PackedProgIs
open Common Moulin MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms mw' ms' : Prog} {c : packed.program.Packed} {k : ℕ}

theorem board_take_of_grows {pts : Bool → ℕ → Fp} (hg : mw.Grows mw' k) (hf : mw.Fine pts) (hcl : mw.claims <+: mw'.claims)
    (ys : ℕ → Fp) {L : ℕ} (hL : L ≤ mw.count) :
    (mw'.board (mw'.path ys)).take L = (mw.board (mw.path ys)).take L := by
  have hp : mw'.path ys = mw.path ys := by
    funext i; simp only [Prog.path, hg.same.2.2.2.2]
  obtain ⟨l, hl⟩ := hcl
  rw [hp]
  simp only [Prog.board, ← hl, List.map_append]
  rw [List.take_append_of_le_length (by simpa [Prog.count] using hL)]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨hpw, haw⟩ := hf.claims x hx
  have hv : ∀ w < mw.wires, mw'.val (mw.path ys) w = mw.val (mw.path ys) w := fun w hw => (hg.old w hw).2 _
  refine Prod.ext ?_ ?_
  · exact List.map_congr_left fun p hp' => by rw [hv _ (hpw p hp').1, hv _ (hpw p hp').2]
  · simp only [Prog.added]
    rcases hx' : x.add with _ | w
    · rfl
    · simp only [hv w (haw w (by simp [hx']))]

theorem Is.withWide (h : Is c t seat keeps V vq cov γ n mw ms) {c' : program.Program} (hi : Prog.Is c' mw')
    (hg : mw.Grows mw' k) (hf : mw'.Fine (ptsW t V)) (hcl : mw.claims <+: mw'.claims)
    (hrec : c.wide.claims.val <+: c'.claims.val ∧ c'.received = c.wide.received ∧ ∀ r ∈ c'.claims.val, 0 < r.len.val)
    (hext : Ext c.wide c') :
    Is { c with wide := c' } t seat keeps V vq cov γ n mw' ms := by
  have hc : mw.count ≤ mw'.count := by simpa [Prog.count] using hcl.length_le
  have hLc : mw.landed ≤ mw.count := by
    have h1 := h.wide.1.landed.2; have h2 := h.wide.1.claims
    rw [← h1]; simp only [Prog.count, ← List.length_map (f := CW.shape), ← h2]
    exact List.Sublist.length_le ((List.take_sublist _ _).flatMap _)
  have hlc : ∀ ys, (mw'.board (mw'.path ys)).take mw'.landed =
      (List.range' 3 (n - 3)).flatMap fun e => (showsAt t (γ 3) e).map (evalP V) := by
    intro ys
    rw [hg.same.2.2.2.1, board_take_of_grows hg h.wide.2.1 hcl ys hLc]
    exact h.landedClaims ys
  have hr : (∀ r ∈ c'.claims.val, 0 < r.len.val) ∧ c'.received.val = c.reveals.val.length ∧
      (c'.claims.val.take c'.received.val).map (·.len.val) = c.reveals.val.map (·.covers.val.length) := by
    obtain ⟨⟨l, hl⟩, hld, hpos⟩ := hrec
    obtain ⟨-, h2, h3⟩ := h.records
    have hle : c.wide.received.val ≤ c.wide.claims.val.length := h.wide.1.landed.1
    refine ⟨hpos, hld ▸ h2, ?_⟩
    rw [hld, ← hl, List.take_append_of_le_length hle]
    exact h3
  have hfo : mw'.follows = mw.follows := hg.same.1
  have hhp : (c'.claims.val.head?.map (·.per.val)) = some 1 := by
    obtain ⟨l, hl⟩ := hrec.1
    have h0 := h.headPer
    rw [← hl]
    cases hc0 : c.wide.claims.val with
    | nil => rw [hc0] at h0; simp at h0
    | cons a l0 => rw [hc0] at h0; simpa using h0
  have hl : mw'.landed = mw.landed := hg.same.2.2.2.1
  have hv : mw'.values = mw.values := hg.same.2.2.2.2
  have hw : mw'.follows = !seat := hfo.trans h.wide.2.2
  have hp : c.places.val = placesTo t n ∧ mw'.landed = placesTo t n ∧ mw'.values = landedTo t V (γ 3) n :=
    ⟨h.places.1, hl.trans h.places.2.1, hv.trans h.places.2.2⟩
  have hd : if n = 3 then c.delta.len.val = 0 else mw'.Has (wv c.delta) (roots t)
      (fun _ j => V false (place t false 3 + roots t + j)) := by
    have hd0 := h.delta
    by_cases h3 : n = 3
    · simpa [h3] using hd0
    · simp only [h3, if_false] at hd0 ⊢
      exact hd0.grows hg
  have hin : ∀ e ∈ c.named.val, 0 < e.2.1.covers.val.length ∧ e.1.val + e.2.1.covers.val.length ≤ mw'.count :=
    fun e he => ⟨(h.inWide e he).1, (h.inWide e he).2.trans hc⟩
  have hdl : mw'.dealt false = (count t false).1 ∧ mw'.dealt true = 0 ∧ ms.dealt false = 0 ∧ ms.dealt true = (count t true).1 := by
    rw [hg.same.2.2.1]; exact h.dealt
  have hm : ∀ e ∈ c.named.val, ∀ m, e.2.2 = .Mixed m → IsW c' m (wv m) ∧
      mw'.Has (wv m) e.2.1.covers.val.length (fun _ j => V false (e.2.1.covers.val.getD j 0#u32).val) ∧
      ∀ a ∈ e.2.1.covers.val, a.val < Packed.width t * mixing t := by
    intro e he m hem
    obtain ⟨h1, h2, h3⟩ := h.masks e he m hem
    exact ⟨h1.ext_of hext.1 hext.2.1, h2.grows hg, h3⟩
  exact { h with wide := ⟨hi, hf, hw⟩, places := hp, delta := hd, inWide := hin, landedClaims := hlc, records := hr, dealt := hdl, masks := hm, headPer := hhp }

def Keeps (m m' : Prog) : Prop := m'.follows = m.follows ∧ m'.dealt = m.dealt ∧ m.wires ≤ m'.wires ∧ (∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) ∧
  m.lists <+: m'.lists
theorem Keeps.of_grows (h : mw.Grows mw' k) : Keeps mw mw' :=
  ⟨h.same.1, h.same.2.2.1, h.wires.1, fun w hw => (h.old w hw).2, h.lists.1⟩
theorem Keeps.land (m : Prog) (s : List Fp) : Keeps m (m.land s) := ⟨rfl, rfl, le_rfl, fun _ _ _ => rfl, List.prefix_rfl⟩
theorem Keeps.trans {m m' m'' : Prog} (h : Keeps m m') (h' : Keeps m' m'') : Keeps m m'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h.2.2.1.trans h'.2.2.1, fun w hw ys => (h'.2.2.2.1 w (hw.trans_le h.2.2.1) ys).trans (h.2.2.2.1 w hw ys),
    h.2.2.2.2.trans h'.2.2.2.2⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.stays {v : Wv} {f : (ℕ → Fp) → ℕ → Fp} (h : ms.Has v k f) (g : Keeps ms ms') : ms'.Has v k f := by
  refine ⟨h.len, fun e => (h.listed e).trans g.2.2.2.2.length_le, fun i hi => ?_⟩
  have hget : v.get ms'.lists i = v.get ms.lists i := by
    unfold Wv.get
    split
    · rfl
    · next e =>
      obtain ⟨u, hu⟩ := g.2.2.2.2
      have := h.listed e
      rw [← hu, List.getD_append _ _ _ _ (by omega)]
  rw [hget]
  exact ⟨(h.val i hi).1.trans_le g.2.2.1, fun ys => (g.2.2.2.1 _ (h.val i hi).1 ys).trans ((h.val i hi).2 ys)⟩

theorem Is.withSummed (h : Is c t seat keeps V vq cov γ n mw ms) {c' : program.Program} (hi : Prog.Is c' ms')
    (hg : Keeps ms ms') (hf : ms'.Fine (ptsS t V)) :
    Is { c with summed := c' } t seat keeps V vq cov γ n mw ms' := by
  have hs : ms'.follows = !keeps := hg.1.trans h.summed.2.2
  have ho : ∀ e ∈ c.named.val, ∀ q, outNumber e.2.2 = some q → q < c.outs.val.length ∧
      if e.1.val < c.places.val then (∃ f, ms'.Has (wv (outW c q)) (t.slots * e.2.1.covers.val.length) f) ∧
        ((keeps = true ∨ e.2.1.kind ≠ .Tie) → ms'.Has (wv (outW c q)) (t.slots * e.2.1.covers.val.length) (fun _ y =>
        (outsOf t V γ e.2.1.kind (roundAt t e.1.val).1 (roundAt t e.1.val).2 e.2.1.covers.val.length).getD y 0))
      else (outW c q).len.val = 0 := by
    intro e he q hq
    obtain ⟨h1, h2⟩ := h.outs e he q hq
    refine ⟨h1, ?_⟩
    split_ifs at h2 ⊢
    · obtain ⟨⟨g, hg1⟩, hg2⟩ := h2
      exact ⟨⟨g, hg1.stays hg⟩, fun hk => (hg2 hk).stays hg⟩
    · exact h2
  have hdl : mw.dealt false = (count t false).1 ∧ mw.dealt true = 0 ∧ ms'.dealt false = 0 ∧ ms'.dealt true = (count t true).1 := by
    rw [hg.2.1]; exact h.dealt
  exact { h with summed := ⟨hi, hf, hs⟩, outs := ho, dealt := hdl }
end Refine.MoulinMajorityFull.Packed
