import QuantumLedger.UncutCollisionProofs
/-! Valid keys and their witnesses, on the ledger with KeyClause. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par.Key
variable {W : Type} {P : Par W}

/-- sw: the witness less sigma, paths and reads. -/
abbrev Sw (P : Par W) := (P.VK × W × P.K × P.K × ℕ × ℕ × ℕ) × List ((Bool × P.K × P.K × P.K × P.K) × (ℕ × ℕ × ℕ × ℕ) × W × ℕ)
def sw (n : ℕ) (w : P.Wit) : Sw P := ((w.vk, w.uw, w.k, w.θ, w.w, w.cap, w.lmax), (List.range n).map fun i =>
  let u := w.ins i; ((u.real, u.bl, u.nk, u.rcm, u.s), (u.v, u.a, u.j, u.β), w.ow i, w.v' i))
/-- The call of KeyClause (tg, pad), the xor, and the bytes of sw, injective on those that fit (ranges, idle fields, unused bits). -/
structure KeyCall (P : Par W) where
  Ce : Type
  tg : P.K → P.K → W
  pad : P.K → P.K → Ce
  cx : Ce → Ce → Ce
  cx_cancel : ∀ a b, cx (cx a b) b = a
  fits : P.Form → Sw P → Prop
  rng : ∀ f w, fits f (sw f.sd.n w) → ∀ i < f.sd.n, (w.ins i).a < 2 ^ 256 ∧ (w.ins i).j < 2 ^ 8
  enc : Sw P → Ce
  enc_inj : ∀ f s s', fits f s → fits f s' → enc s = enc s' → s = s'
/-- A label: statement, the ports q and (tg, ce), the leaves by era and the sets F_f. -/
structure Label (S : KeyCall P) where
  x : P.Stmt
  q : P.Ports
  tg : W
  ce : S.Ce
  nt : ℕ → List P.Cm
  Fs : ℕ → List ℕ
  /-- the tables are those that branch, n, l fix -/
  ty : Prop
variable {S : KeyCall P} (u : Label S)
structure Label.Sound (G : Fm P) : Prop where
  ty : u.ty
  tx : G.tx u.x.f.sd
  a : u.x.f.sd.a < 2 ^ 256
  eras : P.ix u.x.f.l + 1 < 2 ^ P.dE
  top : ∀ g, ∀ y ∈ u.Fs g, y ≤ P.top
  pos : 0 < u.x.f.sd.n
  rt : u.x.rt = P.tn false (nl u.nt) (P.dE + P.dN) 0
  R : u.x.R = (List.range (P.ix u.x.f.l)).map fun g => P.fileRoot (u.Fs g)
  room : (∀ β, (u.nt β).length ≤ 2 ^ P.dN) ∧ ∀ g, (u.Fs g).length / 3 < 2 ^ P.dF
def Label.calls : List P.Cl :=
  P.tcalls false (nl u.nt) (P.dE + P.dN) 0 ++ (List.range (P.ix u.x.f.l)).flatMap fun g => P.fileCalls (u.Fs g)
def KeyClause (w : P.Wit) (ky : P.K) : Prop :=
  u.tg = S.tg ky u.q.ν ∧ S.fits u.x.f (sw u.x.f.sd.n w) ∧ u.ce = S.cx (S.enc (sw u.x.f.sd.n w)) (S.pad ky u.q.ν)
/-- The relation without KeyClause, with lookups for paths and reads. -/
structure Rel0 (w : P.Wit) : Prop where
  leaf : ∀ i < u.x.f.sd.n, (w.ins i).real = true → (w.ins i).β < 2 ^ P.dE ∧ (w.op i).cm ∈ u.nt (w.ins i).β
  gap : ∀ i < u.x.f.sd.n, (w.ins i).real = true → ∀ f, (w.ins i).β ≤ f → f < P.ix u.x.f.l → (w.op i).nf f ∉ u.Fs f
  y0 : ∀ i < u.x.f.sd.n, u.q.y0 i = P.h (w.ycall i (P.ix u.x.f.l))
  y1 : ∀ i < u.x.f.sd.n, u.q.y1 i = if P.pb u.x.f.l then P.h (w.ycall i (P.ix u.x.f.l + 1)) else P.zero
  dummy : ∀ i < u.x.f.sd.n, (w.ins i).real = false → (w.ins i).v = 0
  outs : u.x.f.cms = (List.range u.x.f.sd.n).map fun j => P.com (w.ow j) u.x.f.sd.a j (w.v' j)
  chg : w.v' 0 + u.x.f.fee = w.w
  fee : u.x.f.fee ≤ w.cap
  cap : w.cap ≤ w.w
  wlt : w.w < 2 ^ 51
  vlt : ∀ i < u.x.f.sd.n, (w.ins i).v < 2 ^ 51 ∧ w.v' i < 2 ^ 51
  last : u.x.f.l ≤ w.lmax
  lmx : w.lmax < 2 ^ 56
  bal : (∑ i ∈ Finset.range u.x.f.sd.n, (w.ins i).v : ℕ) =
    ((∑ j ∈ Finset.Ico 1 u.x.f.sd.n, w.v' j : ℕ) : ℤ) + w.w + u.x.f.sd.vbal
  B : u.q.B = (w.plan u.x.f.sd).B
  ver : P.Ver w.vk (P.tid u.x.f.sd) w.σ
  ct : u.q.ct = P.sxor w.σ (P.st w.k)
  wr : ∀ i < u.x.f.sd.n, (w.ins i).real = true → u.q.wr i = P.xor w.k ((w.op i).pad u.q.ν i)
/-- ky gives tg and unmasks ce to the bytes of an sw that meets the clauses. By yields and Rel0.congr that sw is
unique and the test reads nothing else. -/
def ValidKey (ky : P.K) : Prop := ∃ w, KeyClause u w ky ∧ Rel0 u w
variable {u} {G : Fm P}

theorem yields {w w' ky} (h : KeyClause u w ky) (h' : KeyClause u w' ky) : sw u.x.f.sd.n w = sw u.x.f.sd.n w' :=
  S.enc_inj _ _ _ h.2.1 h'.2.1 (by rw [← S.cx_cancel (S.enc _) (S.pad ky u.q.ν), ← h.2.2, h'.2.2, S.cx_cancel])
theorem Rel0.congr (n0 : 0 < u.x.f.sd.n) {w w'} (r : Rel0 u w) (e : sw u.x.f.sd.n w = sw u.x.f.sd.n w')
    (ct : u.q.ct = P.sxor w'.σ (P.st w'.k)) : Rel0 u w' := by
  simp only [sw, Prod.mk.injEq, List.map_inj_left, List.mem_range] at e
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, e⟩ := e
  have op : ∀ i < u.x.f.sd.n, w'.op i = w.op i := fun i hi => by simp only [Wit.op, a1, a2, e i hi]
  have yc : ∀ i < u.x.f.sd.n, ∀ f, w'.ycall i f = w.ycall i f := fun i hi f => by simp only [Wit.ycall, op i hi, e i hi]
  have dd : ∀ i ≤ u.x.f.sd.n, (w.plan u.x.f.sd).D i = (w'.plan u.x.f.sd).D i := fun i => by
    induction i with
    | zero => intro _; simp only [Plan.D, Wit.plan, a5, a6, a7, e 0 n0]
    | succ i ih => intro hi; rw [Plan.D, Plan.D, ih (by omega)]; simp only [Wit.plan, Wit.c, op i hi, e i hi]
  have sg : w'.σ = w.σ := by rw [← P.sxor_cancel w'.σ (P.st w'.k), ← ct, r.ct, a3, P.sxor_cancel]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => yc i hi _ ▸ r.y0 i hi, fun i hi => yc i hi _ ▸ r.y1 i hi, fun i hi => ?_,
    r.outs.trans (List.map_congr_left fun j hj => by simp only [e j (List.mem_range.mp hj)]), ?_, a6 ▸ r.fee, a5 ▸ a6 ▸ r.cap,
    a5 ▸ r.wlt, fun i hi => ?_, a7 ▸ r.last, a7 ▸ r.lmx, ?_, ?_, sg ▸ a1 ▸ r.ver, ct, fun i hi => ?_⟩
  · simpa only [op i hi, e i hi] using r.leaf i hi
  · simpa only [op i hi, e i hi] using r.gap i hi
  · simpa only [e i hi] using r.dummy i hi
  · simpa only [e 0 n0, a5] using r.chg
  · simpa only [e i hi] using r.vlt i hi
  · rw [← Finset.sum_congr rfl fun i hi => (e i (Finset.mem_range.mp hi)).2.1.1,
      ← Finset.sum_congr rfl fun i hi => (e i (Finset.mem_Ico.mp hi).2).2.2.2, ← a5]
    exact r.bal
  · exact r.B.trans (congrArg₂ (fun θ D => P.h (.B θ D u.x.f.sd.n)) a4 (dd _ le_rfl))
  · simpa only [op i hi, e i hi, a3] using r.wr i hi

theorem rel_gives_valid_key (s : u.Sound G) {w ky} (r : Rel u.x u.q w) (c : KeyClause u w ky) {C} (nc : NC P C)
    (h : w.calls u.x.f ++ u.calls ⊆ C) : ValidKey u ky := by
  simp only [Wit.calls, Label.calls, List.append_subset] at h
  have sub : ∀ i < u.x.f.sd.n, w.inCalls u.x.f i ⊆ C := fun i hi _ hc =>
    h.1.2 (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩)
  simp only [Wit.inCalls, List.append_subset] at sub
  refine ⟨w, c, fun i hi hr => ?_, fun i hi hr f f0 f1 => ?_, r.y0, r.y1, r.dummy, r.outs, r.chg, r.fee, r.cap, r.wlt, r.vlt,
    r.last, r.lmx, r.bal, r.B, r.ver, r.ct, r.wr⟩
  · obtain ⟨a, b, e⟩ := r.path i hi hr
    exact leaf_sound nc u.nt _ _ a _ b (e.trans s.rt) (sub i hi).1.2 h.2.1
  · obtain ⟨a, b, e⟩ := r.read i hi hr f f0 f1
    simp only [s.R, List.getElem?_map, List.getElem?_range f1, Option.map_some, Option.some.injEq] at e
    exact read_sound nc _ _ _ a b e.symm (fun _ hc => (sub i hi).2 (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr f1, hc⟩))
      fun _ hc => h.2.2 (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr f1, hc⟩)
theorem calls_in (s : u.Sound G) {w} (r : Rel u.x u.q w) (g : w.Rng u.x.f) : G.All (w.calls u.x.f ++ u.calls) := by
  refine G.app ?_ (G.app (G.tree _ _ _ _ G.dN) (G.flat fun f _ => G.app (G.tree _ _ _ _ G.dF) (G.maps fun j _ =>
    have k := fun j => (key_le (P := P) _ (s.top f) j).trans_lt G.top
    ⟨k _, k _, k _, k _⟩)))
  have n := G.tx_n _ s.tx
  have e := G.eras s.eras
  have dN := G.dN
  have dF := G.dF
  refine G.app (G.app (G.keys _ _) (G.plan n (G.tx_id _ s.tx) r.wlt r.cap r.lmx)) (G.flat fun i hi => ?_)
  have hi := List.mem_range.mp hi
  obtain ⟨a, j, p, rd⟩ := g i hi
  have y : ∀ f < 2 ^ 51, G.In (w.ycall i f) := fun f hf => by unfold Wit.ycall; split_ifs <;> exact hf
  refine G.app (G.app (G.app (G.opening ⟨(r.vlt i hi).1, a, j⟩) ?_) (G.climbs _ _ _ _ (by omega))) (G.flat fun f hf => ?_)
  · simp only [Fm.All, List.forall_mem_cons]
    exact ⟨y _ (by omega), y _ (by omega), ⟨s.a, by omega, (r.vlt i hi).2⟩, by simp⟩
  · obtain ⟨s, l⟩ := rd f (List.mem_range.mp hf)
    exact List.forall_mem_cons.mpr ⟨s, G.climbs _ _ _ _ (by omega)⟩

theorem valid_key_gives_rel (s : u.Sound G) {ky} (h : ValidKey u ky) : ∃ w, Rel u.x u.q w ∧ w.Rng u.x.f ∧ KeyClause u w ky := by
  obtain ⟨w, c, r⟩ := h
  have p : ∀ i, ∃ zs : List (Bool × W), zs.length ≤ P.dE + P.dN ∧ (i < u.x.f.sd.n → (w.ins i).real = true →
      zs.length = P.dE + P.dN ∧ P.climb false 0 (P.leaf (w.op i).cm (w.ins i).β) zs = u.x.rt) := fun i => by
    by_cases h : i < u.x.f.sd.n ∧ (w.ins i).real = true
    · obtain ⟨a, b⟩ := r.leaf i h.1 h.2
      exact (leaf_exists u.nt _ _ a b (s.room.1 _)).imp fun _ z => ⟨z.1.le, fun _ _ => s.rt ▸ z⟩
    · exact ⟨[], Nat.zero_le _, fun a b => absurd ⟨a, b⟩ h⟩
  have g : ∀ i f, ∃ ρ : Read W, (ρ.Small ∧ ρ.path.length ≤ P.dF) ∧ ((w.op i).nf f ∉ u.Fs f → ρ.Gap ((w.op i).nf f) ∧
      ρ.path.length = P.dF ∧ P.climb true 0 (P.h (P.rcall ρ)) ρ.path = P.fileRoot (u.Fs f)) := fun i f => by
    by_cases h : (w.op i).nf f ∈ u.Fs f
    · exact ⟨⟨0, 0, 0, 0, []⟩, by simp [Read.Small], fun c => absurd h c⟩
    · exact (read_exists _ _ (name_pos _) (name_lt _) h (s.room.2 f)).imp fun _ z =>
        have ⟨a, b, c, d⟩ := z.2.2.2.1 (s.top f)
        ⟨⟨⟨a.trans_lt G.top, b.trans_lt G.top, c.trans_lt G.top, d.trans_lt G.top⟩, z.2.1.le⟩, fun _ => ⟨z.1, z.2.1, z.2.2.1⟩⟩
  choose p pl hp using p
  choose g gl hg using g
  refine ⟨{ w with ins := fun i => { w.ins i with path := p i, read := g i } }, ⟨fun i hi hr =>
    ⟨(r.leaf i hi hr).1.trans_le P.X_ge, hp i hi hr⟩, r.y0, r.y1, r.dummy, fun i hi hr f f0 f1 => ?_, r.outs, r.chg, r.fee,
    r.cap, r.wlt, r.vlt, r.last, r.lmx, r.bal, r.B, r.ver, r.ct, r.wr⟩,
    fun i hi => ⟨(S.rng _ w c.2.1 i hi).1, (S.rng _ w c.2.1 i hi).2, pl i, fun f _ => gl i f⟩, c⟩
  obtain ⟨a, b, e⟩ := hg i f (r.gap i hi hr f f0 f1)
  exact ⟨a, b, by simp only [s.R, List.getElem?_map, List.getElem?_range f1, Option.map_some, e]⟩
end FlatLedger.Par.Key
