import Model.TR.TwA
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {s s' : RWorld K} {x y : SB K} {P Q : RProc K} {u : Msg} {ρ : Rec K}

theorem tw_stop_keygen {R : Par} (h : R.kind = .keygen) (i : Id) : R.stop i = 22 := by
  have p : ¬ R.pk := fun p => by have := p.1; rw [h] at this; cases this
  unfold Par.stop Par.k Par.lens
  rw [if_neg (by rw [h]; decide), if_neg fun q => p q.1, if_neg p, if_neg (by rw [h]; decide), List.length_map]; rfl
theorem tw_stop_batch {R : Par} (h : R.kind = .batch) (i : Id) : R.stop i = if R.pk ∧ i ∉ R.S then R.k + 6 else R.k + 7 := by
  unfold Par.stop; rw [if_neg (by rw [h]; decide)]
theorem tw_stop_ba {R : Par} (h : R.kind = .batch) (i : Id) : (R.keeps i → R.stop i = R.k + 7) ∧ (¬ R.keeps i → R.stop i = R.k + 6) ∧
    R.k + 6 ≤ R.stop i ∧ R.stop i ≤ R.k + 7 := by
  have nr : R.kind ≠ .reshare := by rw [h]; decide
  rw [tw_stop_batch h]
  refine ⟨fun k => if_neg k.2, fun k => if_pos (byContradiction fun q => k ⟨.inl nr, q⟩), ?_, ?_⟩ <;> split <;> omega
theorem keeps_S {R : Par} (ok : R.Ok) (h : R.kind = .batch) {i : Id} (hi : i ∈ R.places) : R.keeps i ↔ i ∈ R.S := by
  have nr : R.kind ≠ .reshare := by rw [h]; decide
  refine ⟨fun k => byContradiction fun n => ?_, fun m => ⟨.inl nr, fun q => q.2 m⟩⟩
  unfold Par.places at hi; rw [ok.N_nil nr fun p => k.2 ⟨p, n⟩, List.append_nil] at hi; exact n hi
theorem keeps_kg {R : Par} (h : R.kind = .keygen) (i : Id) : R.keeps i :=
  ⟨.inl (by rw [h]; decide), fun q => by have := q.1.1; rw [h] at this; cases this⟩
theorem keeps_rs {R : Par} (h : R.kind = .reshare) (i : Id) : R.keeps i ↔ i ∉ R.S :=
  ⟨fun k => k.1.resolve_left fun q => q h, fun n => ⟨.inr n, fun q => by have := q.1.1; rw [h] at this; cases this⟩⟩
theorem tw_stop_le (R : Par) (i : Id) : 4 ≤ R.stop i ∧ R.stop i ≤ 22 := by
  cases h : R.kind
  · rw [tw_stop_keygen h]; omega
  · have := tw_stop_ba h i; have := k_batchL h; omega
  · unfold Par.stop; rw [if_pos h]; split <;> omega
attribute [local irreducible] keygen keygenShape
theorem tw_upd {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : upd g a b a = b := if_pos rfl
theorem emit_msg {R : Par} {i : Id} {ω t J tr m} (h : ((alone R i).emit ω t J i tr).1 = .msg m) :
    m = R.send (view (alone R i).C ω i J) J.key i tr ∧ ¬ (tr.length = R.stop i ∧ R.keeps i) ∧
      ((alone R i).emit ω t J i tr).2 = { t with tr := upd t.tr i tr, tags := R.newTags J i tr m ++ t.tags } := by
  unfold Par.emit at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i n; rw [alone_send] at h; cases h; exact ⟨rfl, n, by rw [if_neg n, alone_send]; rfl⟩
theorem emit_pass {R : Par} {i : Id} {ω t J tr o cs f} (h : ((alone R i).emit ω t J i tr).1 = .pass o cs f) :
    cs = tr.map (·.com) ∧ tr.length = R.stop i ∧ R.keeps i ∧ o = R.out (view (alone R i).C ω i J) i tr ∧
      f = R.conv (view (alone R i).C ω i J) i o ∧ ((alone R i).emit ω t J i tr).2 = { t with tr := upd t.tr i tr } := by
  unfold Par.emit at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i n
    rw [alone_out, alone_conv] at h
    cases h; exact ⟨rfl, n.1, n.2, rfl, rfl, by rw [if_pos n]⟩
  · cases h
theorem step_join {R : Par} {i : Id} (hi : i ∈ R.places) (ω : Om) (J : Join) :
    (alone R i).step ω .init (.join i J) = (alone R i).emit ω { RunSt.init with join := upd RunSt.init.join i (some J) } J i [] := by
  unfold Par.step
  exact if_pos ⟨hi, by simp [alone], rfl⟩
theorem tw_stop_reshare {R : Par} (h : R.kind = .reshare) (i : Id) : R.stop i = if i ∈ R.S then 4 else 5 := by
  unfold Par.stop; rw [if_pos h]
theorem csOf_none (h : P.cs = none) : csOf P = (P.t.tr P.i).map (·.com) := by unfold csOf; rw [h]; rfl
theorem csOf_some {cs} (h : P.cs = some cs) : csOf P = cs := by unfold csOf; rw [h]; rfl
def SameTask (P P0 : RProc K) : Prop := P.p = P0.p ∧ P.hd = P0.hd ∧ P.name = P0.name ∧ P.i = P0.i ∧ P.nonce = P0.nonce ∧
  P.cts = P0.cts ∧ P.sv = P0.sv ∧ P.share = P0.share ∧ P.old = P0.old
def Shape (c : Cx) (P : RProc K) (u : Msg) (ρ : Rec K) : Prop :=
  (P.round = 2 ∧ ρ.x = none ∧ P.cs = none ∧ P.t.tr P.i = [] ∧ ρ.tl = [] ∧ ρ.seed = none ∧ P.key = none) ∨
  (3 ≤ P.round ∧ P.round ≤ lastRound (c.U.par P.hd) ∧ ρ.x ≠ none ∧ P.key = none ∧
    (P.cs ≠ none → P.hd.kind ≠ .reshare ∧ (c.U.par P.hd).stop P.i ≤ (csOf P).length) ∧
    (P.cs = none → (P.t.tr P.i).length < (c.U.par P.hd).stop P.i ∨ ¬ (c.U.par P.hd).keeps P.i)) ∨
  (P.round = lastRound (c.U.par P.hd) + 1 ∧ ρ.x = none ∧ P.hd.kind ≠ .batch ∧ (c.U.par P.hd).keeps P.i ∧ ¬ Old P ∧ u = {} ∧ P.cs ≠ none ∧
    ρ.tl = toG c.U P .stored ∧ ρ.seed = none ∧ P.key ≠ none)
structure Pr (c : Cx) (s : RWorld K) (x : SB K) (P : RProc K) (u : Msg) (ρ : Rec K) : Prop where
  root : ∃ P0 ns cts th0, Static c s x P0 ∧ KeysUp c x P0 ns cts P.rc ρ.rid th0 P.pk P.rk ∧ Seeds c x P0 th0 P.seeds ∧ SameTask P P0 ∧
    (csOf P = [] → P.th = th0)
  rid : P.rid = some ρ.rid ∧ ρ.rid ∈ s.rids
  entry : ρ.P = eraseP P
  round : P.round = 2 + (csOf P).length
  chain : csOf P ≠ [] → if ρ.x = none then ChainB x c.U ρ.rid P.hd (csOf P) P.th else Chain x c.U ρ.rid P.hd (csOf P) P.th
  fresh : P.dead = false ∧ P.t.dead P.i = false ∧ P.st = [] ∧ P.unused = [] ∧ P.phases = []
  ent : P.cs ≠ none → (csOf P).length ≠ 22 ∨ P.hd.kind ≠ .keygen → u.ent = P.sent
  join : ∃ J, P.t.join P.i = some J ∧ J.link = (fun _ => true) ∧ J.key = P.share ∧
    Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) J.known ∧ (P.cs = none →
      u = (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) P.share P.i (P.t.tr P.i) ∧
      (P.hd.kind = .batch → P.t.tr P.i ≠ [] → Dithers x.1 P ρ.rid (saltOf P) P.ω))
  tl : ∀ e ∈ ρ.tl, e.2 ∈ peers c.U P.hd P.i P.round
  shape : Shape c P u ρ
  keep : (P.cs ≠ none → (c.U.par P.hd).keeps P.i) ∧ (P.cs = none → (P.t.tr P.i).length ≤ (c.U.par P.hd).stop P.i)
theorem Pr.static (h : Pr c s x P u ρ) : Static c s x P := by
  obtain ⟨P0, ns, cts, th0, a, b, _, e, _⟩ := h.root
  exact a.congr e b.old
theorem Pr.others (h : SameTask P Q) (U : Setup) : others U P = others U Q := by unfold TR.others; rw [h.2.1, h.2.2.2.1]
theorem Pr.pk_lt (h : Pr c s x P u ρ) : ∀ j ∈ TR.others c.U P, P.pk j < x.1.names.length := by
  obtain ⟨P0, ns, cts, th0, a, b, _, e, _⟩ := h.root
  rw [Pr.others e]; exact b.pk_lt a
theorem Pr.seeds_lt (h : Pr c s x P u ρ) : ∀ a ∈ P.seeds, a < x.1.names.length :=
  let ⟨_, _, _, _, _, _, d, _⟩ := h.root; d.lt
theorem newTags_others (U : Setup) (P : RProc K) (tr : List Reply) (m : Msg) :
    ∀ g ∈ (alone (U.par P.hd) P.i).newTags J0 P.i tr m, g.j ∈ others U P := fun g hg => by
  rw [alone_newTags] at hg
  unfold Par.newTags at hg
  split at hg
  · rename_i el
    split at hg
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      have := List.mem_filter.1 hj
      exact List.mem_filter.2 ⟨(lst_sub el).2 this.1, by have := this.2; simp at this; simpa using this.1⟩
    · cases hg
  · cases hg
theorem WordAt.aux {U rid hd n} {a : Common} (h : WordAt x U rid hd n a) (l) : WordAt x U rid hd n { a with aux := l } := h
theorem Pr.chain' (h : Pr c s x P u ρ) (hn : P.round ≤ lastRound (c.U.par P.hd)) (e : csOf P ≠ []) : Chain x c.U ρ.rid P.hd (csOf P) P.th := by
  have := h.chain e
  rcases h.shape with a | a | a
  · have r := h.round; rw [a.1] at r; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) e
  · rwa [if_neg a.2.2.1] at this
  · omega
theorem Pr.next (h : Pr c s x P u ρ) (hn : P.round ≤ lastRound (c.U.par P.hd)) {r : RReply} {sum rc th} (g : Got c x P r sum rc th) {a : Common}
    (hw : WordAt x c.U ρ.rid P.hd (csOf P).length a) (h0 : (outer a).word = r.x.com.word)
    (ha : a = { r.x.com with aux := if (csOf P).length = 0 then [P.rc, rc] else [rc], word := a.word }) :
    Chain x c.U ρ.rid P.hd (csOf P ++ [a]) th := by
  have hth := g.hth
  have o : ∀ l, ({ outer a with aux := l } : Common) = { r.x.com with aux := l } := fun l => by
    have e1 : a.sum = r.x.com.sum := by rw [ha]
    have e2 : a.ents = r.x.com.ents := by rw [ha]
    show Common.mk a.sum a.ents (outer a).word l = Common.mk r.x.com.sum r.x.com.ents r.x.com.word l
    rw [e1, e2, h0]
  by_cases e : csOf P = []
  · obtain ⟨P0, ns, cts, th0, _, b, _, t, q⟩ := h.root
    rw [e] at hw ha ⊢
    refine .first (name := P0.name) (t.2.1 ▸ b.hrid) (t.2.1 ▸ b.hth) (by rw [ha]; rfl) hw ?_
    rw [← q e]; unfold outerAt; rw [if_pos rfl, o, show a.aux.tail = [rc] by rw [ha]; rfl]; exact hth
  · refine .view (h.chain' hn e) hw ?_
    have : (csOf P).length ≠ 0 := fun z => e (List.eq_nil_of_length_eq_zero z)
    have e2 : outer a = { outer a with aux := [rc] } := by
      rw [show [rc] = (outer a).aux by show _ = a.aux; rw [ha, if_neg this]]
    rw [e2, o]; exact hth
theorem Pr.pre_le (h : Pr c s x P u ρ) (hc : P.cs = none) : P.round ≤ lastRound (c.U.par P.hd) ∧ P.key = none := by
  rcases h.shape with a | a | a
  · exact ⟨by have := last_mid (c.U.par P.hd); omega, a.2.2.2.2.2.2⟩
  · exact ⟨a.2.1, a.2.2.2.1⟩
  · exact absurd hc a.2.2.2.2.2.2.1
theorem Pr.pre_ba (h : Pr c s x P u ρ) (k : P.hd.kind = .batch) (hc : P.cs = none) : P.round ≤ (c.U.par P.hd).k + 8 := by
  have r := h.round; rw [csOf_none hc, List.length_map] at r
  have b := tw_stop_ba (R := c.U.par P.hd) k P.i; have l := h.keep.2 hc
  rcases h.shape with a | a | a
  · omega
  · rcases a.2.2.2.2.2 hc with q | q
    · omega
    · have := b.2.1 q; omega
  · exact absurd hc a.2.2.2.2.2.2.1
theorem Pr.holder (h : Pr c s x P u ρ) (k : P.hd.kind = .batch) (hc : P.cs ≠ none) : P.i ∈ (c.U.par P.hd).S :=
  (keeps_S h.static.ok k h.static.place).1 (h.keep.1 hc)
theorem Pr.listed (h : Pr c s x P u ρ) : P.i ∈ listed c.U P.hd P.round := by
  by_cases q : P.hd.kind = .batch ∧ (c.U.par P.hd).k + 8 < P.round
  · exact S_listed (h.holder q.1 fun e => by have := h.pre_ba q.1 e; omega)
  · rw [listed_eq q]; exact h.static.place
theorem toG_peers {U : Setup} {r : Nat} (hk : P.hd.kind ≠ .reshare) (nm : Tn) : ∀ e ∈ toG U P nm, e.2 ∈ peers U P.hd P.i r := fun e he => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  have a := (List.mem_filter.1 hj).1
  unfold RProc.at at a; dsimp only at a; rw [if_neg hk] at a
  exact peers_S (fun q => hk q.1) a (by simpa using (List.mem_filter.1 hj).2)
theorem Pr.post_le (h : Pr c s x P u ρ) {cs} (hc : P.cs = some cs) (hl : cs.length + 2 ≤ lastRound (c.U.par P.hd)) :
    P.round ≤ lastRound (c.U.par P.hd) ∧ P.key = none := by
  have r := h.round; rw [csOf_some hc] at r
  rcases h.shape with a | a | a
  · rw [hc] at a; cases a.2.2.1
  · exact ⟨a.2.1, a.2.2.2.1⟩
  · omega

end E2E.TR
