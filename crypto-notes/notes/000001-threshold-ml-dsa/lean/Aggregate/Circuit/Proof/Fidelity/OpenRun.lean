import Aggregate.Circuit.Proof.Fidelity.OpenEnd
open Aggregate.Iop.Fields Aggregate.Iop.Inner

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.InnerGame
open Aggregate.Iop.Fidelity.Walk hiding rounds val
open Aggregate.Iop.Fidelity.Top (Tied Vals IsClaim IsPoint PcsClaim)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

local notation "val" => Walk.val

variable (φ σ) in
def GrpIs {Row : Type} (G : RunQ Row) (g : Red R) (c : Open.Code) (kappa : ℕ) (ids : Finset ℕ) (a b : ℕ)
    (f : Row → Row → ℕ → K) : Prop :=
  G.h = val φ σ g.h ∧ RingIs φ σ g c.n kappa G.w ∧ G.code = c ∧ G.a = a ∧ G.b = b ∧
    ∀ ra rb, G.y ra rb = ∑ col ∈ ids, eqv kappa (vals φ σ g.col) col * algebraMap K E4 (f ra rb col)

theorem t_switch (H : Steps X σ) (HR : RoundClaims X σ) (S : Sched)
    (hu : ∀ i < 64, (S.unfrob i).length = 64 ∧ ∀ z : Fin 64, X.wd ((S.unfrob i).getD z 0) ^ 2 ^ i = β z)
    (kappa : ℕ) (hk : 0 < kappa) (pr pc s : List (Lc R)) :
    SpecT X σ (switch X.O S kappa (pr ++ pc) s) fun m r m' => r.rho = pr ++ pc ∧ r.col.length = kappa ∧
      ∀ (Row : Type) (c : Open.Code) ids a b (f : Row → Row → ℕ → K) (p q : ℕ → E4) (sl : Fin 64 → E4),
        s.length = 64 → pr.length = c.n → (∀ i < c.n, p i = vals φ σ pr i) →
        (∀ i < kappa, q i = vals φ σ pc i) → (∀ z, sl z = vals φ σ s z) →
        ∃ G, Runs X (switchQ c kappa ids a b f p q sl) (switchSteps X φ kappa) m (G, look X φ m') m' ∧
          GrpIs φ σ G r c kappa ids a b f := by
  refine monoT (bindT (liftT spec_flush) fun _ => bindT (t_chals H 2) fun ch =>
    bindT (liftT (bindM (spec_target φ β S.unfrob ch s hu) fun _ => bindM spec_flush fun _ => pureM _))
      fun _ => bindT (t_plain (φ := φ) H HR _ _) fun _ => pureT _) ?_
  rintro - m r m' ⟨_, _, ⟨-, rfl⟩, ch, m₁, ⟨hl, hd⟩, _, _, ⟨⟨t, ht, _, -, rfl⟩, rfl⟩, o, _, ho, rfl, rfl⟩
  refine ⟨rfl, ho.length, fun Row c ids a b f p q sl h64 hp e1 e2 e3 => ⟨⟨val φ σ o.1, fun r =>
    ringWeight (c.n + kappa) (vals φ σ ch 0, vals φ σ ch 1) (Open.mix c.n p fun b => q (b - c.n))
      (Open.mix c.n r (shift c.n (vals φ σ o.2))), c, a, b, fun ra rb => ∑ col ∈ ids,
    eqv kappa (drop c.n (shift c.n (vals φ σ o.2))) col * algebraMap K E4 (f ra rb col)⟩,
    hd.runs (φ := φ) hl ?_, ?_⟩⟩
  · rw [← List.append_nil (roundSteps X φ kappa), show sl = fun z : Fin 64 => vals φ σ s z from funext e3]
    rw [ht h64] at ho
    exact ho.runs hk c.n (runs_ret rfl)
  refine ⟨rfl, fun r => ?_, rfl, rfl, rfl, fun ra rb => by rw [drop_shift]⟩
  simp only [ringWeight]
  refine sum_congr rfl fun i _ => congrArg₂ _ rfl (eqPt_congr (fun k hk' => ?_) fun _ _ => rfl)
  rw [V.vals_append, hp, Open.mix]
  split_ifs with h
  · rw [e1 k h]
  · rw [e2 _ (by omega)]

theorem Listed.runs {S M : Type} {k : M → Prot S} {parse : (ℕ → E4) → M} {m n l m₁ ss s m'}
    (h : Listed X φ σ m n l m₁)
    (hk : ∀ v : ℕ → E4, (∀ i < n, v i = vals φ σ l i) → Runs X (k (parse v)) ss m₁ s m') :
    Runs X (.send M k) (listed n parse :: ss) m s m' := by
  obtain ⟨-, ws, hw, rfl, hv⟩ := h
  exact .msg ws (by simp [hw, Op.len]) (hk _ hv)

theorem t_reduce0 (T : Tied X φ lb) (H : Steps X σ) (HR : RoundClaims X σ) (S : Sched)
    (hu : ∀ i < 64, (S.unfrob i).length = 64 ∧ ∀ z : Fin 64, X.wd ((S.unfrob i).getD z 0) ^ 2 ^ i = β z)
    (hk : 0 < S.g0.kappa) (pcol pbit prow : List (Lc R)) (v : Lc R) :
    SpecT X σ (reduce0 X.O S pcol pbit prow v) fun m r m' =>
      r.rho.length = S.g0.logMsg + S.g0.kappa ∧ r.col.length = S.g0.kappa ∧
      ∀ (Row : Type) (c : Open.Code) ids (f : Row → Row → ℕ → K) (a : PointClaim E4), c.n = S.g0.logMsg →
        (∀ i < S.g0.kappa, a.pcol i = vals φ σ pcol i) → (∀ i < 6, a.pbit i = vals φ σ pbit i) →
        (∀ i < c.n, a.prow i = vals φ σ prow i) → a.val = val φ σ v →
        ∃ G, Runs X (send (Fin 64 → E4) fun sl => check (∑ b : Fin 64, eqv 6 a.pbit b * sl b = a.val) <|
          switchQ c S.g0.kappa ids 1 1 f a.prow a.pcol sl)
          (.more 4 :: listed 64 (vec 64) :: switchSteps X φ S.g0.kappa) m (G, look X φ m') m' ∧
          GrpIs φ σ G r c S.g0.kappa ids 1 1 f := by
  refine monoT (bindT (liftT (spec_need _)) fun _ => bindT (t_chal H) fun _ => bindT (liftT spec_flush)
    fun _ => bindT (t_readList T H 64) fun s => bindT (liftT (spec_aligned φ HR s pbit v)) fun _ =>
      t_switch (φ := φ) H HR S hu _ hk prow pcol s) ?_
  rintro - m r m' ⟨_, _, ⟨hn, rfl⟩, u, m₁, hd, _, _, ⟨-, rfl⟩, s, m₂, hs, _, _, ⟨ha, rfl⟩, e1, e2, h⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hn
  refine ⟨by rw [e1, List.length_append, hn.2, hn.1.1], e2, fun Row c ids f a hc a1 a2 a3 a4 => ?_⟩
  obtain ⟨G, hG, hI⟩ := h Row c ids 1 1 f a.prow a.pcol (fun z => vals φ σ s z) hs.1 (hn.2.trans hc.symm) a3 a1
    fun _ => rfl
  obtain ⟨ws, hw⟩ := (look_eq (φ := φ) hd).2
  refine ⟨G, .more hw (hs.runs fun w hw => ?_), hI⟩
  rw [show vec 64 w = fun z : Fin 64 => vals φ σ s z from funext fun z => hw z z.2]
  refine Runs.check ?_ hG
  rw [a4, ← ha hn.1.2]
  exact sum_congr rfl fun b _ => by rw [V.eqv_congr a2]

noncomputable def second {Row : Type} (g : Inner.Group) (c : Open.Code) (ids : Finset ℕ) (f : Row → Row → ℕ → K)
    (cs : Fin 9 → Inner.Claim E4) (u : E4) : Prot (RunQ Row × E4) :=
  Open.rounds 0 (6 + g.kappa + g.logMsg) (∑ t : Fin 9, u ^ (t : ℕ) * (cs t).val) 0 0
    fun h pt _ => send (Fin 64 → E4) fun sl₁ =>
    check (h = (∑ t : Fin 9, u ^ (t : ℕ) * eqPt g.logMsg (cs t).prow (drop (6 + g.kappa) pt) *
      Open.ext g.kappa (cs t).wcol (drop 6 pt) * Open.ext 6 (cs t).wbit pt) *
        ∑ b : Fin 64, eqv 6 pt b * sl₁ b) <|
    switchQ c g.kappa ids 2 3 f (drop (6 + g.kappa) pt) (drop 6 pt) sl₁

theorem ext_point {n : ℕ} (f : ℕ → E4) {p q : ℕ → E4} (h : ∀ b < n, p b = q b) :
    Open.ext n f p = Open.ext n f q := sum_congr rfl fun j _ => by rw [V.eqv_congr h]

theorem t_reduce1 (T : Tied X φ lb) (H : Steps X σ) (HR : RoundClaims X σ) (S : Sched)
    (hu : ∀ i < 64, (S.unfrob i).length = 64 ∧ ∀ z : Fin 64, X.wd ((S.unfrob i).getD z 0) ^ 2 ^ i = β z)
    (hk : 0 < S.g1.kappa) (cs : List (PcsClaim R)) (g : Inner.Group) (g1 : g.kappa = S.g1.kappa)
    (g2 : g.logMsg = S.g1.logMsg) :
    SpecT X σ (reduce1 X.O S cs) fun m r m' =>
      r.rho.length = S.g1.logMsg + S.g1.kappa ∧ r.col.length = S.g1.kappa ∧
      ∀ (Row : Type) (c : Open.Code) ids (f : Row → Row → ℕ → K) (cl : Fin 9 → Inner.Claim E4),
        c.n = g.logMsg → List.Forall₂ (IsClaim φ σ g) cs (List.ofFn cl) →
        ∃ G, Runs X (second g c ids f cl (look X φ m)) (.more 4 :: roundSteps X φ (6 + g.kappa + g.logMsg) ++
          listed 64 (vec 64) :: switchSteps X φ g.kappa) m (G, look X φ m') m' ∧
          GrpIs φ σ G r c g.kappa ids 2 3 f := by
  refine monoT (bindT (liftT (spec_need _)) fun _ => bindT (t_chal H) fun u =>
    bindT (liftT (spec_batch φ u _)) fun _ => bindT (t_plain (φ := φ) H HR _ _) fun pr =>
    bindT (t_plain (φ := φ) H HR _ _) fun pc => bindT (t_plain (φ := φ) H HR _ _) fun ps =>
    bindT (t_readList T H 64) fun s => bindT (liftT (spec_alignment φ HR u _ _ _ _ s cs g)) fun _ =>
      t_switch (φ := φ) H HR S hu _ hk pr.2 pc.2 s) ?_
  rintro - m r m' ⟨_, _, ⟨-, rfl⟩, u, m₁, hd, h0, _, ⟨hh, rfl⟩, pr, m₂, hr, pc, m₃, hc, ps, m₄, hs, s, m₅, hl,
    _, _, ⟨ha, rfl⟩, e1, e2, h⟩
  have lr := hr.length
  have lc := hc.length
  have ls := hs.length
  refine ⟨by rw [e1, List.length_append, lr, lc], e2, fun Row c ids f cl hn hcl => ?_⟩
  rw [← g1, ← g2] at *
  have all := hr.append (hc.append hs)
  set pt := shift 0 (vals φ σ (ps.2 ++ pc.2 ++ pr.2)) with hpt
  have p0 : ∀ b < 6, pt b = vals φ σ ps.2 b := fun b hb => by
    simp [hpt, shift, V.vals_append, ls, hb]
  have p1 : ∀ b < g.kappa, drop 6 pt b = vals φ σ pc.2 b := fun b hb => by
    simp [hpt, drop, shift, V.vals_append, ls, lc, hb]
  have p2 : ∀ b, drop (6 + g.kappa) pt b = vals φ σ pr.2 b := fun b => by
    simp [hpt, drop, shift, V.vals_append, ls, lc, add_assoc]
  obtain ⟨G, hG, hI⟩ := h Row c ids 2 3 f (drop (6 + g.kappa) pt) (drop 6 pt) (fun z => vals φ σ s z) hl.1
    (lr.trans hn.symm) (fun i _ => p2 i) p1 fun _ => rfl
  obtain ⟨eu, ws, hw⟩ := look_eq (φ := φ) hd
  refine ⟨G, .more hw ?_, hI⟩
  have len : cs.length = 9 := by simpa using hcl.length_eq
  have e0 : ∑ t : Fin 9, val φ σ u ^ (t : ℕ) * (cl t).val = val φ σ h0 := by
    rw [hh, List.length_map, len, Finset.sum_range]
    refine sum_congr rfl fun t _ => ?_
    have ht : (t : ℕ) < cs.length := by rw [len]; exact t.2
    have := (List.forall₂_iff_get.1 hcl).2 t ht (by simp)
    rw [V.vals_map φ _ _ _ ht]
    exact congrArg _ (by simpa only [List.get_eq_getElem, List.getElem_ofFn] using this.2.2.2)
  rw [second, eu, e0]
  refine all.runs (by omega) 0 (hl.runs fun w hw => ?_)
  rw [show vec 64 w = fun z : Fin 64 => vals φ σ s z from funext fun z => hw z z.2]
  refine Runs.check ?_ hG
  rw [ha cl hcl lr lc ls]
  refine congrArg₂ (· * ·) (sum_congr rfl fun t _ => ?_) (sum_congr rfl fun b _ => ?_)
  · rw [← hpt, ext_point _ p0, ext_point _ p1, eqPt_congr (fun _ _ => rfl) fun k _ => p2 k]
  · rw [← hpt, V.eqv_congr p0]

variable (X φ σ) in
def CommitOk (n pow t r : ℕ) (m : Mach K) (b : Commit R) (m' : Mach K) : Prop :=
  b.cap.length = 7 * n ∧ ∃ m₂, Runs X (draw E4 fun zd => send E4 fun vd => ret (zd, vd))
    [drawE X φ 1 first, msgE X φ 1 false first] (m.digests X n (b.cap.map (vk σ)))
    (val φ σ b.z, val φ σ b.v) m₂ ∧ DrawnOk X φ σ pow t r m₂ b.d m'

theorem t_commit (L : Laws X lb) (H : Steps X σ) (J : Joins X σ) (lv : Lvl) (tot pow t : ℕ) (hp : 0 < pow) :
    SpecT X σ (commit X.O lv tot pow t)
      (CommitOk X φ σ (2 ^ capBits lv.queries (tot - lv.fold + lv.rate)) pow t lv.fold) := by
  refine monoT (bindT (H.readDigests _) fun _ => bindT (t_chal H) fun _ => bindT (t_readE H) fun _ =>
    bindT (t_drawn (φ := φ) L H J pow t lv.fold hp) fun _ => pureT _) ?_
  rintro - m b m' ⟨cap, _, ⟨hl, -, rfl⟩, z, m₁, hz, v, m₂, hv, d, _, hd, rfl, rfl⟩
  exact ⟨hl, m₂, hz.runs (φ := φ) rfl (hv.runs rfl (runs_ret rfl)), hd⟩

section
variable {Row T : Type} [Inhabited Row] {e : Trees K Row}

theorem CommitOk.runs {n pow t r m b m'} (h : CommitOk X φ σ n pow t r m b m') {i : ℕ}
    (hc : e.cap i = b.cap.map (vk σ)) : ∃ m₃, Played X φ m₃ (b.d.ms.map (tv φ σ)) m' ∧
      ∀ (k : E4 × E4 → (ℕ → ℕ) × E4 → Iop Row T) ss s m'',
        RunsQ X e (k (val φ σ b.z, val φ σ b.v) (fldOf X σ b.d.words t, val φ σ b.d.gamma)) ss m₃ s m'' →
        RunsQ X e (.commit i Unit fun _ => .after (draw E4 fun zd => send E4 fun vd => ret (zd, vd)) fun z =>
          .after (queries pow t fun fld gq => ret (fld, gq)) fun d => k z d)
          (.cap i n :: drawE X φ 1 first :: msgE X φ 1 false first :: .skip [.k 1] ::
            .draw (1 :: List.replicate ((t + 2) / 3) 1 ++ [4]) [] (fields X φ t) :: ss) m s m'' := by
  obtain ⟨hl, m₂, h1, -, -, m₃, hp, h2⟩ := h
  exact ⟨m₃, hp, fun k ss s m'' hk => .cap (by rw [hc, List.length_map, hl])
    (hc ▸ Runs.after h1 (Runs.after h2 hk))⟩

theorem runs_opened (G : RunQ Row) (q₀ : ℕ) (fld : ℕ → ℕ) {k : Open.Run E4 → Iop Row T} {ss m s m'}
    (hs : ∀ j < G.code.queries, e.seen G.a (G.code.pos j (fld (q₀ + j))) ∧
      e.seen G.b (G.code.pos j (fld (q₀ + j))))
    (hk : ∀ y : ℕ → E4, (∀ j < G.code.queries, y (G.code.pos j (fld (q₀ + j))) =
      G.y (e.row G.a (G.code.pos j (fld (q₀ + j)))) (e.row G.b (G.code.pos j (fld (q₀ + j))))) →
      RunsQ X e (k ⟨G.h, G.w, y, G.code⟩) ss m s m') : RunsQ X e (G.opened q₀ fld k) ss m s m' := by
  refine .read (fun h => (hs h h.2).1) (.read (fun h => (hs h h.2).2) (hk _ fun j hj => ?_))
  have h : ∃ i : Fin G.code.queries, G.code.pos i (fld (q₀ + i)) = G.code.pos j (fld (q₀ + j)) :=
    ⟨⟨j, hj⟩, rfl⟩
  simp only [dif_pos h, h.choose_spec]

theorem Played.checked {S : Type} {m ms m'} (h : Played X φ m ms m') {n : ℕ} (hn : ms.length = n) (h0 : 0 < n)
    (low : ℕ) (c : E4) {A : E4 → (ℕ → E4) → Prop} {inst : ∀ h pt, Decidable (A h pt)}
    {o : E4 → (ℕ → E4) → E4 → S} {f : S → Iop Row T} {ts s m''}
    (hA : A (after ms c) (bindPt low (ms.map (·.2.2)) 0))
    (hk : RunsQ X e (f (o (after ms c) (bindPt low (ms.map (·.2.2)) 0) (look X φ m'))) ts m' s m'') :
    RunsQ X e (.after (Open.rounds low n c 0 0 fun h pt x => @check _ (A h pt) (inst h pt) (ret (o h pt x))) f)
      (roundSteps X φ n ++ ts) m s m'' := by
  subst hn
  rw [← List.append_nil (roundSteps X φ ms.length)]
  refine Runs.after (h.runs low c 0 0 ?_) hk
  rw [if_neg (List.ne_nil_of_length_pos h0)]
  exact @Runs.check _ _ _ _ _ _ _ _ (inst _ _) _ _ _ _ _ hA (runs_ret rfl)

theorem Lie.seen {wd : Row → ℕ → K} {c q₀ fld} {qs : List (Qv R)} (h : Lie σ c q₀ fld qs) {i tr : ℕ}
    (hs : ∀ v ∈ qs, let o := (v.opn i tr).read σ
      e.seen o.tree o.x ∧ ∀ k, wd (e.row o.tree o.x) k = o.row.getD k 0) {j : ℕ} (hj : j < c.queries) :
    e.seen tr (c.pos j (fld (q₀ + j))) ∧
      wd (e.row tr (c.pos j (fld (q₀ + j)))) = fun k => (rowAt σ qs i j).getD k 0 := by
  have := hs (qs.getD j {}) (by rw [List.getD_eq_getElem _ _ (h.1 ▸ hj)]; exact List.getElem_mem _)
  simp only [Opn.read, Qv.opn, h.2 j hj] at this
  exact ⟨this.1, funext this.2⟩

end

end Aggregate.Iop.Fidelity.Opening
