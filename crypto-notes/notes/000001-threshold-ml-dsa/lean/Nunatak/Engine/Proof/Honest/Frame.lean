import Nunatak.Engine.Proof.Honest.State
/-! # Two engines that agree after an erasure, step by step

The two engines run over two tables of seeds that differ at most in the streams of the signers' proofs, and over two ways of
computing for the runs whose other signer is honest. If the taking of a part and of a body agree after the erasure, then so
does each step (`frame_step`). -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

/-- The kind of the first slip of a state. -/
def first (u : U F M) : Option SlipKind := u.1.1.slips.head?
theorem first_none {u : U F M} : first u = none ↔ u.1.1.Live := List.head?_eq_none_iff
theorem first_of_prefix {u u' : U F M} (h : u.1.1.slips <+: u'.1.1.slips) {k} (hk : first u = some k) : first u' = some k := by
  obtain ⟨t, ht⟩ := h
  unfold first at *
  rw [← ht, List.head?_append, hk]; rfl
/-- The hidden keys, if `cut` holds. -/
def ends (cut : Prop) (st : EagerState F M) : B32 → Prop := fun k => cut ∧ k ∈ st.hiddenKeys
/-- The table with the ends under hidden keys dropped, if `cut` holds. -/
abbrev dropEnds (cut : Prop) (st : EagerState F M) (T : Table F M) : Table F M := dropAt (EndIn (ends cut st)) T
/-- The state with the values of runs erased and, if `cut` holds, the ends under hidden keys dropped. -/
def Eraser.abs (e : Eraser F M) (c : Corruption) (cut : Prop) (u : U F M) : U F M :=
  ((e.state c u.1.1, u.1.2), dropEnds cut u.1.2 u.2)
/-- A test that reads of a state with a slip only the kind of the first slip, and is zero on the states of `Off`. -/
def Test (g : SlipKind → ℝ≥0∞) (Off : U F M → Prop) {α : Type} (Φ : α × U F M → ℝ≥0∞) : Prop :=
  Marked first g Φ ∧ ∀ r, Off r.2 → Φ r = 0
/-- Two tables differ at most in the streams of the signers' proofs, and not at all if no party is corrupt. -/
def Alike (c : Corruption) (Θ Θ' : SeedTable F M) : Prop :=
  (∀ n, ({ Θ n with proof := 0 } : Seed F M) = { Θ' n with proof := 0 }) ∧ (c.active = false → Θ = Θ')

namespace Setup
variable [EarlyRule] (S : Setup F M) (e : Eraser F M) (cut : Prop)
/-- Two programs give the test one mean, the first after the erasure. -/
def Sim {α : Type} (Φ : α × U F M → ℝ≥0∞) (p p' : S.Prog (α × RState F M × EagerState F M)) (T T' : Table F M) : Prop :=
  mean (S.lo p T) (fun r => Φ (r.1.1, e.abs S.c cut (r.1.2, r.2))) = mean (S.lo p' T') fun r => Φ (r.1.1, r.1.2, r.2)
variable {S e cut} {Θ Θ' : SeedTable F M} {π π' : Play F M} {α β γ : Type} {Φ : α × U F M → ℝ≥0∞} {z z' : RState F M}
  {st : EagerState F M} {T T' : Table F M} {g : SlipKind → ℝ≥0∞} {Off : U F M → Prop}
omit [EarlyRule] in
theorem Sim.pure {a a' : α} (ha : a = a') (hz : e.state S.c z = z') :
    S.Sim e cut Φ (pure (a, z, st)) (pure (a', z', st)) T (dropEnds cut st T) := by
  subst ha hz; simp only [Sim, lo, mean_lawWith_pure]; rfl
omit [EarlyRule] in
theorem Sim.const {p p' : S.Prog (α × RState F M × EagerState F M)} (k : ℝ≥0∞)
    (h : ∀ r ∈ (S.lo p T).support, Φ (r.1.1, e.abs S.c cut (r.1.2, r.2)) = k)
    (h' : ∀ r ∈ (S.lo p' T').support, Φ (r.1.1, r.1.2, r.2) = k) : S.Sim e cut Φ p p' T T' :=
  (mean_eq_const _ h).trans (mean_eq_const _ h').symm
omit [EarlyRule] in
theorem Sim.dead {p p' : S.Prog (α × RState F M × EagerState F M)} (hΦ : Test g Off Φ) (hl : ¬ z.Live)
    (h : ∀ r ∈ (S.lo p T).support, z.slips <+: r.1.2.1.slips) (h' : ∀ r ∈ (S.lo p' T').support, z.slips <+: r.1.2.1.slips) :
    S.Sim e cut Φ p p' T T' := by
  obtain ⟨k, hk⟩ : ∃ k, z.slips.head? = some k := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hl)
  exact .const (g k) (fun r hr => hΦ.1 _ k (first_of_prefix (u := ((z, r.1.2.2), r.2)) (h r hr) hk))
    fun r hr => hΦ.1 _ k (first_of_prefix (u := ((z, r.1.2.2), r.2)) (h' r hr) hk)
theorem mean_run_seq (p : Ask F M β) (k : β × EagerState F M → S.Prog γ) (G : γ × Table F M → ℝ≥0∞) :
    mean (S.lo ((S.hook Θ).run p st >>= k) T) G = mean (lr p T) fun r => mean (S.lo (k (r.1, st)) r.2) G := by
  rw [lo, mean_lawWith_seq, ← lo, lo_run, mean_map]
theorem Sim.run {f : β → γ} {p : Ask F M β} {p' : Ask F M γ} {k : β × EagerState F M → S.Prog _}
    {k' : γ × EagerState F M → S.Prog _} (hp : Agree (EndIn (ends cut st)) f p p' T)
    (hk : ∀ r ∈ (lr p T).support, S.Sim e cut Φ (k (r.1, st)) (k' (f r.1, st)) r.2 (dropEnds cut st r.2)) :
    S.Sim e cut Φ ((S.hook Θ).run p st >>= k) ((S.hook Θ').run p' st >>= k') T (dropEnds cut st T) := by
  unfold Sim
  rw [mean_run_seq, mean_run_seq, ← hp]
  exact mean_congr _ hk
theorem Sim.ora {q : Call F M} {k k' : q.Reply F M × EagerState F M → S.Prog _} (hq : ¬ EndIn (ends cut st) q)
    (hk : ∀ r ∈ (ro (ν F M) q T).support, S.Sim e cut Φ (k (r.1, st)) (k' (r.1, st)) r.2 (dropEnds cut st r.2)) :
    S.Sim e cut Φ ((S.hook Θ).ora (.inr q) st >>= k) ((S.hook Θ').ora (.inr q) st >>= k') T (dropEnds cut st T) := by
  unfold Sim
  rw [lo, lo, mean_lawWith_seq, mean_lawWith_seq, ← lo, ← lo, lo_ora, lo_ora, mean_map, mean_map, ← mean_ro_drop _ hq]
  exact mean_congr _ hk

/-! ## Two tables that are alike -/
omit [EarlyRule] in
theorem alike_strip (h : Alike S.c Θ Θ') (rq : Request) (sd : Sid) (K : Piece) :
    strip (S.seeds Θ rq sd K) = strip (S.seeds Θ' rq sd K) := by
  funext s
  simp only [strip, fetched, cutAt, SeedView.of, tableView]
  split_ifs <;> first | rfl | exact h.1 _
omit [EarlyRule] in
theorem alike_known (h : Alike S.c Θ Θ') (rq : Request) (sd : Sid) (K : Piece) (hK : K ≠ hiddenPiece S.c rq.plan.roles) :
    S.seeds Θ rq sd K = S.seeds Θ' rq sd K := by
  rcases hc : S.c.active with _ | _
  · rw [h.2 hc]
  · have : ¬ hiddenKey S.c (rq.plan.roles (lacking K)) := fun hh => hK (by
      simp only [hiddenPiece, Corruption.role, ← hh hc, Equiv.symm_apply_apply, lackedBy, lacking, Fin.rev_rev])
    funext s
    simp only [fetched, cutAt, SeedView.of, tableView, this, if_false]
omit [EarlyRule] in
theorem alike_keys (h : Alike S.c Θ Θ') (K : Piece) (n : Party × Sid) : keysOf K (Θ n) = keysOf K (Θ' n) :=
  show keysOf K ({ Θ n with proof := 0 } : Seed F M) = keysOf K ({ Θ' n with proof := 0 } : Seed F M) from
    congrArg (keysOf K) (h.1 n)
omit [EarlyRule] in
theorem alike_fetch (h : Alike S.c Θ Θ') (rq : Request) (sd : Sid) : st.fetch S.c Θ' rq sd = st.fetch S.c Θ rq sd := by
  have (p : Party) (st : EagerState F M) : st.noteAt S.c Θ' p (some rq) sd = st.noteAt S.c Θ p (some rq) sd := by
    simp only [EagerState.noteAt, EagerState.note, alike_keys h]
  simp only [EagerState.fetch, this]
omit [EarlyRule] in
theorem alike_readZ (h : Alike S.c Θ Θ') (rq : Request) (sd : Sid) :
    S.readZ Θ' rq sd (e.state S.c z) st = e.state S.c (S.readZ Θ rq sd z st) := by
  have k (K : Piece) : keysOf K (S.seeds Θ' rq sd K sd) = keysOf K (S.seeds Θ rq sd K sd) :=
    congrArg (fun f => keysOf K (f sd)) (alike_strip h rq sd K).symm
  unfold readZ
  rw [alike_fetch h, ← Eraser.state_keyCheck]
  simp only [RState.known, k]; rfl
theorem settle_frame (hκ : S.κ.Reads S.c) (h : Alike S.c Θ Θ') (he : S.c.active → e.part = id) (rq : Request) (sd : Sid)
    (p : Protocol.State M) : S.settleLaw (S.seeds Θ' rq sd) rq sd (e.state S.c z) p = S.settleLaw (S.seeds Θ rq sd) rq sd z p := by
  unfold settleLaw
  rw [hκ (S.seeds Θ' rq sd) (S.seeds Θ rq sd) rq sd (e.state S.c z) z p
    (fun s' _ => congrArg (fun f => (f s').fields) (alike_strip h rq sd _).symm) (fun _ K hK => (alike_known h rq sd K hK).symm) rfl]
  refine congrArg (PMF.map · _) (funext fun ω => (ideal_frame e he _ _ (fun K => funext fun s => ?_) rq sd z p).symm)
  have := congrFun (alike_strip h rq sd K) s
  simp only [strip, seedsWith] at this ⊢
  split_ifs
  · exact congrArg (Seed.withFields · ω) this
  · exact this
/-- On a live state, a read of seeds drops no more ends. -/
theorem drop_fetch (hk : cut → Keyed Θ ((z, st), T)) (rq : Request) (sd : Sid) (hz : z.forgerKeys ⊆ z'.forgerKeys)
    (hl : (S.readZ Θ rq sd z' st).Live) : dropEnds cut (st.fetch S.c Θ rq sd) T = dropEnds cut st T := by
  funext x
  unfold dropEnds dropAt
  by_cases h : EndIn (ends cut st) x
  · rw [if_pos h, if_pos]
    rcases x with _ | _ | _ | _ | ⟨k, _ | _ | _ | _⟩ <;> first | exact h.elim | exact ⟨h.1, (fetch_keys ..).subset h.2⟩
  · rw [if_neg h]
    split_ifs with h'
    · rcases x with _ | _ | _ | _ | ⟨k, _ | _ | ⟨i, tr⟩ | _⟩ <;> try exact h'.elim
      rcases hT : T (.mac k (.fin i tr)) with _ | v
      · rfl
      · rcases (hk h'.1).1 k i tr (by simp [hT]) with a | a
        · exact absurd ⟨h'.1, a⟩ h
        · exact absurd h'.2 ((fetched_readZ rq sd).2.2 hl k ((S.readZ_frame Θ rq sd z' st).2.2 (hz a)))
    · rfl
/-- A read of seeds, followed by parts that agree on live states and only add slips. -/
theorem Sim.fetch (hΦ : Test g Off Φ) (h : Alike S.c Θ Θ') {z₀ : RState F M} (hk : cut → Keyed Θ ((z₀, st), T))
    (hz : z₀.forgerKeys ⊆ z.forgerKeys) (rq : Request) (sd : Sid)
    {k k' : (Piece → Sid → Seed F M) × RState F M × EagerState F M → S.Prog _}
    (hs : ∀ r ∈ (S.lo (k (S.seeds Θ rq sd, S.readZ Θ rq sd z st, st.fetch S.c Θ rq sd)) T).support,
      (S.readZ Θ rq sd z st).slips <+: r.1.2.1.slips)
    (hs' : ∀ r ∈ (S.lo (k' (S.seeds Θ' rq sd, S.readZ Θ' rq sd (e.state S.c z) st, st.fetch S.c Θ' rq sd))
      (dropEnds cut st T)).support, (S.readZ Θ' rq sd (e.state S.c z) st).slips <+: r.1.2.1.slips)
    (hl : (S.readZ Θ rq sd z st).Live → S.Sim e cut Φ (k (S.seeds Θ rq sd, S.readZ Θ rq sd z st, st.fetch S.c Θ rq sd))
      (k' (S.seeds Θ' rq sd, e.state S.c (S.readZ Θ rq sd z st), st.fetch S.c Θ rq sd)) T
      (dropEnds cut (st.fetch S.c Θ rq sd) T)) :
    S.Sim e cut Φ ((S.hook Θ).seedsZ S.c rq sd z st >>= k) ((S.hook Θ').seedsZ S.c rq sd (e.state S.c z) st >>= k') T
      (dropEnds cut st T) := by
  rw [seedsZ_eq, seedsZ_eq, pure_bind, pure_bind]
  by_cases hl' : (S.readZ Θ rq sd z st).Live
  · rw [alike_readZ h, alike_fetch h, ← drop_fetch hk rq sd hz hl']; exact hl hl'
  · refine .dead hΦ hl' hs fun r hr => ?_
    have := hs' r hr
    rwa [alike_readZ h] at this

/-! ## Parts and bodies -/
omit [EarlyRule] in
theorem leaves_partCore {W : World} {Q : Type} {R : Q → Type} {σ : Type} (π : Play F M) (h : Hook F M W Q R σ) (c : Corruption)
    (I : Inputs F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (w : MacIn F M) (giv : Prop) (mac : B32)
    (z : RState F M) (s : σ) (z₀ : RState F M) (hz : z₀.slips <+: z.slips) :
    Leaves (fun y => z₀.slips <+: y.2.1.slips) (partCore π h c I i r rq sd x w giv mac z s) := by
  unfold partCore
  refine leaves_bind_all _ fun ⟨mac', s⟩ => ?_
  have := hz.trans (RState.slips_slip z .part (mac = mac' ∧ ¬ giv))
  dsimp only
  split
  · refine leaves_bind_all _ fun ⟨gs, s⟩ => ?_
    dsimp only
    split
    · exact leaves_bind_all _ fun _ => leaves_pure this
    · exact leaves_pure this
  · exact leaves_pure this
omit [EarlyRule] in
theorem leaves_partAfter {W : World} {Q : Type} {R : Q → Type} {σ : Type} (π : Play F M) (h : Hook F M W Q R σ) (A : Mat)
    (c : Corruption) (v : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32)
    (z : RState F M) (s : σ) : Leaves (fun y => z.slips <+: y.2.1.slips) (π.partAfter h A c v i r rq sd x mac z s) := by
  rw [partAfter_eq]; exact leaves_partCore _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (List.prefix_refl _)
theorem part_frame {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {x : Part F M} {w : MacIn F M}
    {giv : Prop} {mac : B32} {I I' : Inputs F M} {ρ ρ' : Play F M} (hp : rq.plan = r.plan)
    (hw : ∀ ks k, ¬ EndIn ks (.mac k w)) (hk : (I.seedD sd).linkMac = (I'.seedD sd).linkMac) (ho : I.other = I'.other)
    (hplain : giv → ρ'.plain I' x = (ρ.plain I x).map (e.pick S.c r.plan.roles).part)
    (hdig : giv → ∀ P, ρ.plain I x = some P → ∀ T₁, Extends T T₁ → Agree (EndIn (ends cut st)) (e.pick S.c r.plan.roles).gs
      (ρ.digests I P) (ρ'.digests I' ((e.pick S.c r.plan.roles).part P)) T₁)
    (hnext : giv → ∀ P, ρ.plain I x = some P → r.me = 0 → ∀ T₁, Extends T T₁ → Agree (EndIn (ends cut st))
      (e.pick S.c r.plan.roles).body (ρ.next I P { r.st with part := some P })
      (ρ'.next I' ((e.pick S.c r.plan.roles).part P) ((e.pick S.c r.plan.roles).st { r.st with part := some P })) T₁)
    {Ψ : Option (Option (Body F) × Bool) × U F M → ℝ≥0∞} (hΨ : Test g Off Ψ) :
    S.Sim e cut Ψ (partCore ρ (S.hook Θ) S.c I i r rq sd x w giv mac z st)
      (partCore ρ' (S.hook Θ') S.c I' i (e.run S.c r) rq sd x w giv mac (e.state S.c z) st) T (dropEnds cut st T) := by
  unfold partCore
  rw [← hk]
  refine .run (Agree.of_avoids (avoids_call (hw _ _))) fun ⟨mac', T₁⟩ hr => ?_
  have hT := grows hr
  simp only [id, Eraser.state_slip]
  generalize hb : (mac = mac' ∧ ¬ giv) = bad
  by_cases hm : mac = mac'
  · simp only [if_pos hm]
    by_cases hg : giv
    · rw [hplain hg]
      rcases hP : ρ.plain I x with _ | P
      · exact .pure rfl (e.state_setRun _ i { r with st := { r.st with failed := true } }).symm
      · refine .run (hdig hg P hP T₁ hT) fun ⟨gs, T₂⟩ hr₂ => ?_
        by_cases hme : r.me = 0
        · have hme' : (r.me : ℕ) = 0 := congrArg Fin.val hme
          simp only [Eraser.run, hme, if_true]
          refine .run (send_agree _ (hnext hg P hP hme T₂ (extends_trans hT (grows hr₂)))) fun ⟨⟨o, s'⟩, T₃⟩ _ => ?_
          refine .pure ?_ ?_
          · rw [← hp, e.seen_body _ _ ho]
          · rw [← e.state_setRun]; simp only [Eraser.run, hme, Option.map_some]
        · have hme' : ¬ (r.me : ℕ) = 0 := fun h => hme (Fin.ext h)
          simp only [Eraser.run, hme', if_false]
          refine .pure rfl ?_
          rw [← e.state_setRun]; rfl
    · have hl : ¬ (z.slip .part bad).Live := fun hl => (RState.live_of_slip hl).1 (hb ▸ ⟨hm, hg⟩)
      refine .dead hΨ hl (fun y hy => lawWith_leaves (P := fun y => (z.slip .part bad).slips <+: y.2.1.slips) ?_ _ y hy)
        fun y hy => lawWith_leaves (P := fun y => (z.slip .part bad).slips <+: y.2.1.slips) ?_ _ y hy
      all_goals
        split
        · refine leaves_bind_all _ fun ⟨gs, s⟩ => ?_
          dsimp only
          split
          · exact leaves_bind_all _ fun _ => leaves_pure (List.prefix_refl _)
          · exact leaves_pure (List.prefix_refl _)
        · exact leaves_pure (List.prefix_refl _)
  · simp only [if_neg hm]
    exact .pure rfl (e.state_setRun _ i { r with st := { r.st with failed := true } }).symm

omit [EarlyRule] in
theorem falseDealer_frame (he : S.c.active → e.part = id) {v v' : Piece → Sid → Seed F M}
    (hv : S.c.active → strip (v 0) = strip (v' 0) ∧ strip (v 1) = strip (v' 1)) (rq : Request) (sd : Sid) (r : Run F M)
    (P : Part F M) (s : RunState F M) :
    falseDealerAt S.c S.a.2 (e.state S.c z) v' rq sd { e.run S.c r with st := (e.pick S.c r.plan.roles).st s }
      ((e.pick S.c r.plan.roles).part P) ↔ falseDealerAt S.c S.a.2 z v rq sd { r with st := s } P := by
  unfold falseDealerAt
  refine and_congr_right fun hc => ?_
  have hp (roles : Roles) : (e.pick S.c roles).part = id := by
    unfold Eraser.pick; split_ifs
    · exact he hc.1
    · rfl
  have ht (r r' : Run F M) (h : r.me = r'.me) (P : Part F M) (s s' : RunState F M) :
      (Run.inputs F M S.a.2 r' rq sd v').dealerTables P s' = (Run.inputs F M S.a.2 r rq sd v).dealerTables P s := by
    have h₁ : strip (v' (pieceOf r'.me)) = strip (v (pieceOf r.me)) := by
      rw [← h]
      rcases r.me with ⟨_ | _ | _, hlt⟩
      · exact (hv hc.1).1.symm
      · exact (hv hc.1).2.symm
      · omega
    rw [dealerTables_st _ P s' s, ← dealerTables_blind _ (v 0) 0, ← dealerTables_blind (Run.inputs F M S.a.2 r rq sd v) (v 0) 0]
    refine congrFun (congrFun (strip_dealerTables ?_) P) s
    simp only [stripI, Run.inputs, h₁, h]
  simp only [Eraser.state, List.mem_map, exists_exists_and_eq_and, hp, id]
  refine exists_congr fun r' => and_congr_right fun _ => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have : (e.run S.c r').st.part = r'.st.part := by simp [Eraser.run, Eraser.st, hp]
  rw [this]
  refine exists_congr fun P' => and_congr_right fun _ => ?_
  rw [ht r' (e.run S.c r') rfl P' r'.st, ht { r with st := s } { e.run S.c r with st := (e.pick S.c r.plan.roles).st s } rfl P s]
  rfl
omit [EarlyRule] in
theorem falseSigner_frame {v v' : Piece → Sid → Seed F M} {rq : Request} {r : Run F M} (hp : rq.plan = r.plan)
    (hv : ¬ BothHonest S.c r.plan.roles → ∀ K, strip (v K) = strip (v' K)) (sd : Sid) (s : RunState F M) :
    falseSignerAt S.c S.a.2 v' rq sd { e.run S.c r with st := (e.pick S.c r.plan.roles).st s } ↔
      falseSignerAt S.c S.a.2 v rq sd { r with st := s } := by
  unfold falseSignerAt
  refine and_congr_right fun hc => ?_
  have hb : ¬ BothHonest S.c r.plan.roles := fun hb => both_other hb _ (hp ▸ hc)
  have h₁ (a b : Sid → Seed F M) : localAtDealer S.a.2 rq sd (strip a) (strip b) = localAtDealer S.a.2 rq sd a b := rfl
  rw [e.run_not hb, e.pick_not hb, Eraser.keepAll_st, ← h₁ (v 0), ← h₁ (v' 0), hv hb 0, hv hb 1,
    strip_secondTables (I := Run.inputs F M S.a.2 { r with st := s } rq sd v')
      (I' := Run.inputs F M S.a.2 { r with st := s } rq sd v) (by simp only [stripI, Run.inputs, hv hb])]
  rfl
theorem take_frame (hκ : S.κ.Reads S.c) (h : Alike S.c Θ Θ') (he : S.c.active → e.part = id) {i : ℕ} {r : Run F M}
    {rq : Request} {sd : Sid} {P : Part F M} {b : Body F} {ρ ρ' : Play F M} {v v' : Piece → Sid → Seed F M}
    (hp : rq.plan = r.plan) (hv : S.c.active → strip (v 0) = strip (v' 0) ∧ strip (v 1) = strip (v' 1))
    (hv' : ¬ BothHonest S.c r.plan.roles → ∀ K, strip (v K) = strip (v' K))
    (hpl : ∀ r' ∈ z.runs, r'.sid = some sd → r'.plan = r.plan)
    (htake : Agree (EndIn (ends cut st)) (fun x => ((e.pick S.c r.plan.roles).out x.1, (e.pick S.c r.plan.roles).st x.2))
      (ρ.take (Run.inputs F M S.a.2 r rq sd v) (r.otherInputs S.a.2 rq sd v) P (z.otherPart r sd P) r.st b)
      (ρ'.take (Run.inputs F M S.a.2 (e.run S.c r) rq sd v') ((e.run S.c r).otherInputs S.a.2 rq sd v')
        ((e.pick S.c r.plan.roles).part P) ((e.pick S.c r.plan.roles).part (z.otherPart r sd P))
        ((e.pick S.c r.plan.roles).st r.st) ((e.pick S.c r.plan.roles).body b)) T)
    (hcoin : ρ'.trueCoin (Run.inputs F M S.a.2 (e.run S.c r) rq sd v') ((e.run S.c r).otherInputs S.a.2 rq sd v')
        ((e.pick S.c r.plan.roles).st r.st) ((e.pick S.c r.plan.roles).body b) ↔
      ρ.trueCoin (Run.inputs F M S.a.2 r rq sd v) (r.otherInputs S.a.2 rq sd v) r.st b)
    (hg : ∀ s k, (e.pick S.c r.plan.roles).g (ρ.g (Run.inputs F M S.a.2 r rq sd v) s k) =
      ρ'.g (Run.inputs F M S.a.2 (e.run S.c r) rq sd v') ((e.pick S.c r.plan.roles).st s) k)
    {Ψ : Option (Option (Body F) × Bool) × U F M → ℝ≥0∞} :
    S.Sim e cut Ψ (ρ.takeAfter (S.hook Θ) S.a.2 S.c v (S.seeds Θ rq sd) i r rq sd P b z st)
      (ρ'.takeAfter (S.hook Θ') S.a.2 S.c v' (S.seeds Θ' rq sd) i (e.run S.c r) rq sd ((e.pick S.c r.plan.roles).part P)
        ((e.pick S.c r.plan.roles).body b) (e.state S.c z) st) T (dropEnds cut st T) := by
  unfold Play.takeAfter
  rw [e.state_otherPart z r sd P hpl]
  refine .run htake fun ⟨⟨out, s'⟩, T₁⟩ _ => ?_
  have ho : ((e.pick S.c r.plan.roles).out out).isSome = out.isSome := by simp [Eraser.out]
  have hs : (e.run S.c r).st = (e.pick S.c r.plan.roles).st r.st := rfl
  have hf : ((e.pick S.c r.plan.roles).st s').failed = s'.failed := rfl
  simp only [hs, ho, hcoin, Eraser.delivered_st, falseDealer_frame he hv, falseSigner_frame hp hv', Eraser.state_slip, hf,
    Eraser.mine_nil]
  generalize RState.slip (RState.slip (RState.slip z _ _) _ _) _ _ = z₁
  have hr := e.state_setRun (c := S.c) z₁ i { r with st := s', done := decide (s'.delivered ∧ ¬ s'.failed) }
  rcases out with _ | o
  · refine .pure rfl ?_
    split_ifs
    · exact hr.symm
    · exact (congrArg (RState.drop · r.party r.plan) hr).symm
  · have hk := (congrArg (RState.keepWith · (e.run S.c { r with st := s', done := decide (s'.delivered ∧ ¬ s'.failed) }) sd _)
      hr).trans (e.state_keepWith _ { r with st := s', done := decide (s'.delivered ∧ ¬ s'.failed) } sd (hg s'))
    have ha : (some (o.1.map (z₁.seen S.c rq (Run.inputs F M S.a.2 r rq sd v)), o.2) : Option (Option (Body F) × Bool)) =
        some ((o.1.map (e.pick S.c r.plan.roles).body).map
          ((e.state S.c z₁).seen S.c rq (Run.inputs F M S.a.2 (e.run S.c r) rq sd v')), o.2) := by
      rw [Option.map_map, ← hp]
      exact congrArg (fun f => some (o.1.map f, o.2)) (funext fun b => (e.seen_body z₁ (e.state S.c z₁) rfl b).symm)
    simp only [Eraser.out, Option.map_some]
    by_cases hd : s'.delivered
    · simp only [if_pos hd]
      erw [hk]
      rw [Eraser.state_ready]
      split_ifs
      · unfold Sim
        rw [lo, lo, mean_lawWith_seq, mean_lawWith_seq, ← lo, ← lo, lo_settle, lo_settle, mean_map, mean_map,
          settle_frame hκ h he]
        exact mean_congr _ fun w _ => Sim.pure (st := { st with proto := w.1 }) ha rfl
      · exact .pure ha rfl
    · simp only [if_neg hd]
      exact .pure ha hr.symm
omit [EarlyRule] in
theorem leaves_takeAfter {W : World} {Q : Type} {R : Q → Type} {σ : Type} (π : Play F M) (h : Hook F M W Q R σ) (A : Mat)
    (c : Corruption) (v v' : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M)
    (b : Body F) (z : RState F M) (s : σ) :
    Leaves (fun y => z.slips <+: y.2.1.slips) (π.takeAfter h A c v v' i r rq sd P b z s) := by
  unfold Play.takeAfter
  refine leaves_bind_all _ fun ⟨⟨out, s'⟩, s⟩ => ?_
  dsimp only
  generalize hz : RState.slip (RState.slip (RState.slip z _ _) _ _) _ _ = z₁
  have : z.slips <+: z₁.slips := hz ▸ ((RState.slips_slip ..).trans (RState.slips_slip ..)).trans (RState.slips_slip ..)
  rcases out with _ | o
  · dsimp only; split_ifs <;> exact leaves_pure this
  · dsimp only; split_ifs
    · exact leaves_bind_all _ fun _ => leaves_pure this
    · exact leaves_pure this
    · exact leaves_pure this

/-! ## A step -/
variable (S e cut Θ Θ' π π' g Off z st T) in
/-- What the two engines must agree on, from one state: the relay compares digests alike; the honest dealer answers alike,
unless the name clashes or the test is zero once the name is given; and the taking of a part or a body agrees. -/
structure Agrees : Prop where
  gs : ∀ r ∈ z.runs, ∀ r' ∈ z.runs, ∀ sd, r.sid = some sd → r'.sid = some sd → r'.me = 1 - r.me → r'.st.mine ≠ [] →
    ((e.run S.c r').gs = (e.run S.c r).gs ↔ r'.gs = r.gs)
  deal : ∀ rq sd, ¬ S.c.At rq.plan.roles 0 → S.deal Θ rq sd = S.deal Θ' rq sd ∨ ¬ (z.named rq sd).Live ∨
    ∀ u : U F M, (rq, sd) ∈ u.1.1.names → Off u
  part : ∀ i r rq sd x mac, z.runs[i]? = some r → r.request = some rq → r.sid = some sd → r.st.part = none →
    r.st.failed = false → (x.isLeft ↔ r.me = 0) → (S.readZ Θ rq sd z st).Live →
    ∀ Ψ : Option (Option (Body F) × Bool) × U F M → ℝ≥0∞, Test g Off Ψ → S.Sim e cut Ψ
      ((π.pick S.c r).partAfter (S.hook Θ) S.a.2 S.c ((π.pick S.c r).view (S.seeds Θ rq sd)) i r rq sd x mac
        (S.readZ Θ rq sd z st) (st.fetch S.c Θ rq sd))
      ((π'.pick S.c r).partAfter (S.hook Θ') S.a.2 S.c ((π'.pick S.c r).view (S.seeds Θ' rq sd)) i (e.run S.c r) rq sd x mac
        (e.state S.c (S.readZ Θ rq sd z st)) (st.fetch S.c Θ rq sd)) T (dropEnds cut (st.fetch S.c Θ rq sd) T)
  take : ∀ i r rq sd P b, z.runs[i]? = some r → r.request = some rq → r.sid = some sd → r.st.part = some P →
    r.st.failed = false → r.done = false → (BothHonest S.c r.plan.roles → Relayed z r sd b) → (S.readZ Θ rq sd z st).Live →
    ∀ Ψ : Option (Option (Body F) × Bool) × U F M → ℝ≥0∞, Test g Off Ψ → S.Sim e cut Ψ
      ((π.pick S.c r).takeAfter (S.hook Θ) S.a.2 S.c ((π.pick S.c r).view (S.seeds Θ rq sd)) (S.seeds Θ rq sd) i r rq sd P b
        (S.readZ Θ rq sd z st) (st.fetch S.c Θ rq sd))
      ((π'.pick S.c r).takeAfter (S.hook Θ') S.a.2 S.c ((π'.pick S.c r).view (S.seeds Θ' rq sd)) (S.seeds Θ' rq sd) i
        (e.run S.c r) rq sd ((e.pick S.c r.plan.roles).part P) ((e.pick S.c r.plan.roles).body b)
        (e.state S.c (S.readZ Θ rq sd z st)) (st.fetch S.c Θ rq sd)) T (dropEnds cut (st.fetch S.c Θ rq sd) T)

theorem opTake_frame (h : Alike S.c Θ Θ') (hk : cut → Keyed Θ ((z, st), T)) (ha : S.Agrees e cut Θ Θ' π π' z st T g Off)
    {i : ℕ} {r : Run F M} {b : Body F} (hi : z.runs[i]? = some r)
    (ho : ∀ sd, r.sid = some sd → BothHonest S.c r.plan.roles → Relayed z r sd b)
    {Ψ : Option (Option (Body F) × Bool) × U F M → ℝ≥0∞} (hΨ : Test g Off Ψ) :
    S.Sim e cut Ψ ((S.ops Θ π).take i r b (z, st))
      ((S.ops Θ' π').take i (e.run S.c r) ((e.pick S.c r.plan.roles).body b) (e.state S.c z, st)) T (dropEnds cut st T) := by
  simp only [ops, Ops.play, Eraser.request_run]
  have e₁ : (e.run S.c r).sid = r.sid := rfl
  have e₂ : (e.run S.c r).st.part = r.st.part.map (e.pick S.c r.plan.roles).part := rfl
  have e₃ : (e.run S.c r).st.failed = r.st.failed := rfl
  have e₄ : (e.run S.c r).done = r.done := rfl
  have e₅ (π : Play F M) : π.pick S.c (e.run S.c r) = π.pick S.c r := rfl
  rw [e₁, e₂, e₃, e₄, e₅]
  rcases hq : r.request with _ | rq <;> rcases hs : r.sid with _ | sd <;> rcases hp : r.st.part with _ | P <;>
    try exact .pure rfl rfl
  simp only [Option.map_some]
  split_ifs with hc
  · exact .fetch hΨ h hk (fun _ x => x) rq sd (lawWith_leaves (leaves_takeAfter ..) _) (lawWith_leaves (leaves_takeAfter ..) _)
      fun hl => ha.take i r rq sd P b hi hq hs hp (by simpa using hc.1) (by simpa using hc.2) (ho sd hs) hl Ψ hΨ
  · exact .pure rfl rfl

/-- **Each step agrees after the erasure**, from a live state of the structural invariant. -/
theorem frame_step (h : Alike S.c Θ Θ') (hz : z.Good S.c) (hl : z.Live) (hk : cut → Keyed Θ ((z, st), T))
    (ha : S.Agrees e cut Θ Θ' π π' z st T g Off) (x : FCall S.W F M) {Φ : FReply S.W F M x × U F M → ℝ≥0∞}
    (hΦ : Test g Off Φ) : mean (S.host Θ π x ((z, st), T)) (fun r => Φ (r.1, e.abs S.c cut r.2)) =
      mean (S.host Θ' π' x (e.abs S.c cut ((z, st), T))) Φ := by
  suffices S.Sim e cut Φ (engineWith S.c (S.ops Θ π) x (z, st)) (engineWith S.c (S.ops Θ' π') x (e.state S.c z, st)) T
      (dropEnds cut st T) by
    simp only [host, hostPlay, under, mean_map]; exact this
  have tag (rq : Request) (sd : Sid) (K : Piece) : (S.seeds Θ rq sd K sd).requestTag = (S.seeds Θ' rq sd K sd).requestTag :=
    congrArg (fun f => (f sd).requestTag) (alike_strip h rq sd K)
  have keyed {q : Call F M} (hq : ¬ IsEnd q) {y} (hy : y ∈ (ro (ν F M) q T).support) : cut → Keyed Θ ((z, st), y.2) :=
    fun hc => ⟨fun k i tr e => (hk hc).1 k i tr (by
      rwa [show y.2 = _ from (mem_ro _ hy).1, update_of_ne (by rintro rfl; exact hq trivial)] at e), (hk hc).2⟩
  rcases x with (y | q) | x
  · exact y.elim
  · by_cases hq : EndIn (ends cut st) q
    · rcases q with _ | _ | _ | _ | ⟨k, _ | _ | ⟨i, tr⟩ | _⟩ <;> try exact hq.elim
      have hd : ¬ (RState.keyCheck { z with forgerKeys := z.forgerKeys ++ [k] } st.hiddenKeys).Live := fun hl =>
        (RState.live_of_slip hl).1 (.inl ⟨k, by simp, hq.2⟩)
      refine .dead hΦ hd (fun r hr => ?_) fun r hr => ?_
      · obtain ⟨v, T₁, -, hr⟩ := mem_ora_seq (Θ := Θ) hr
        rw [mem_lawWith_pure.1 hr]; exact List.prefix_refl _
      · obtain ⟨v, T₁, -, hr⟩ := mem_ora_seq (Θ := Θ') hr
        rw [mem_lawWith_pure.1 hr]
        exact (congrArg RState.slips (e.state_keyCheck { z with forgerKeys := z.forgerKeys ++ [k] } _)) ▸ List.prefix_refl _
    · refine Sim.ora (Θ := Θ) (Θ' := Θ') hq fun r _ => .pure rfl ?_
      cases q with
      | sid rq => exact ((congrArg (RState.keyCheck · _) (e.state_named z rq _)).trans (e.state_keyCheck ..)).symm
      | digest salt => exact (e.state_keyCheck { z with forgerKeys := z.forgerKeys ++ [salt] } _).symm
      | mac k => exact (e.state_keyCheck { z with forgerKeys := z.forgerKeys ++ [k] } _).symm
      | _ => exact (e.state_keyCheck ..).symm
  cases x with
  | start plan =>
    simp only [engineWith, Eraser.state_takes, Eraser.state_own, Eraser.state_slip]
    split_ifs with hc
    · unfold Sim
      rw [lo, lo, mean_lawWith_sample_seq, mean_lawWith_sample_seq]
      refine mean_congr _ fun n _ => Sim.pure rfl ?_
      have := e.state_gOf ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan)
        ((hz.slip ..).congr rfl rfl (List.subset_append_left _ _) rfl rfl rfl) (plan.roles 1) plan
        fun o ho => by simpa [RState.reads] using (hc.2.2 o ho).1
      simp only [Eraser.state, List.map_append, List.map_cons, List.map_nil, Eraser.run, ← this]
      rfl
    · exact .pure rfl rfl
  | join plan n₁ =>
    simp only [engineWith, Eraser.state_takes, Eraser.state_own, Eraser.state_slip, Eraser.state_named]
    split_ifs with hc
    · unfold Sim
      rw [lo, lo, mean_lawWith_sample_seq, mean_lawWith_sample_seq]
      refine mean_congr _ fun n _ => Sim.ora (Θ := Θ) (Θ' := Θ') id fun y hy => Sim.fetch hΦ h (keyed id hy)
        (by rewrite [named_keys, slip_keys]; exact fun _ x => x) _ _
        (fun r hr => by rw [mem_lawWith_pure.1 hr]) (fun r hr => by rw [mem_lawWith_pure.1 hr]) fun hl' => .pure (by rw [tag]) ?_
      obtain ⟨f, -, -⟩ := S.readZ_frame Θ ⟨plan, n₁, n⟩ y.1 ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ y.1) st
      have := e.state_gOf _ (f.good ((hz.slip ..).named _ _ (f.live hl'))) (plan.roles 2) plan
        fun o ho => by rw [f.2.2.2.1]; simpa using (hc.2.2 o ho).1
      simp only [Eraser.state, List.map_append, List.map_cons, List.map_nil, Eraser.run, ← this]
      rfl
    · exact .pure rfl rfl
  | adopt i n₂ =>
    simp only [engineWith, Eraser.state_get, Eraser.state_named]
    rcases hr : z.runs[i]? with _ | r
    · exact .pure rfl rfl
    simp only [Option.map_some]
    by_cases hc : r.me = 0 ∧ r.other = none
    · rw [if_pos hc, if_pos (show (e.run S.c r).me = 0 ∧ (e.run S.c r).other = none from hc)]
      exact Sim.ora (Θ := Θ) (Θ' := Θ') id fun y hy => Sim.fetch hΦ h (keyed id hy)
        (by rewrite [named_keys]; exact fun _ x => x) _ _
        (fun r hr => by rw [mem_lawWith_pure.1 hr]; exact List.prefix_refl _)
        (fun r hr => by rw [mem_lawWith_pure.1 hr]; exact List.prefix_refl _) fun hl' => .pure (by rw [tag])
        (e.state_setRun _ i { r with other := some n₂, sid := some y.1 }).symm
    · rw [if_neg hc, if_neg (show ¬ ((e.run S.c r).me = 0 ∧ (e.run S.c r).other = none) from hc)]
      exact .pure rfl rfl
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs with hc
    swap; · exact .pure rfl rfl
    refine Sim.ora (Θ := Θ) (Θ' := Θ') id fun y hy => ?_
    dsimp only
    rw [Eraser.state_named]
    have lv (Θ : SeedTable F M) (z : RState F M) (T : Table F M) (seed : Piece → Sid → Seed F M) (st : EagerState F M) : ∀ r ∈ (S.lo
        (if t₁ = (seed 0 y.1).requestTag 0 ∧ t₂ = (seed 1 y.1).requestTag 1 then do
          let (out, s) ← (S.hook Θ).run (dealer S.a.2 rq y.1 (seed 0) (seed 1) (keyPieceAt S.pc rq.plan.roles 0)
            (keyPieceAt S.pc rq.plan.roles 1)) st
          Pure.pure (some out, ({ z with dealt := z.dealt ++ [(rq, y.1, out)] }, s))
        else Pure.pure (none, (z, st))) T).support, r.1.2.1.slips = z.slips ∧ r.1.2.1.names = z.names := by
      intro r hr
      split_ifs at hr
      · obtain ⟨_, _, -, hr⟩ := mem_run_seq hr
        rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
      · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
    refine Sim.fetch hΦ h (keyed id hy) (by rewrite [named_keys]; exact fun _ x => x) _ _
      (fun r hr => (lv _ _ _ _ _ r hr).1 ▸ List.prefix_refl _) (fun r hr => (lv _ _ _ _ _ r hr).1 ▸ List.prefix_refl _)
      fun hl' => ?_
    obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq y.1 (z.named rq y.1) st
    rcases ha.deal rq y.1 hc.1 with hd | hd | hd
    · dsimp only
      rw [← tag, ← tag]
      split_ifs
      · refine Sim.run (f := id) ?_ fun r _ => .pure rfl rfl
        show Agree _ id (S.deal Θ rq y.1) (S.deal Θ' rq y.1) _
        rw [← hd]; exact Agree.of_avoids (avoids_end (plain_dealer ..).2)
      · exact .pure rfl rfl
    · exact absurd (f.live hl') hd
    · have hn : (rq, y.1) ∈ (S.readZ Θ rq y.1 (z.named rq y.1) st).names := f.2.1 ▸ RState.named_names ..
      exact .const 0 (fun r hr => hΦ.2 _ (hd _ ((lv _ _ _ _ _ r hr).2 ▸ hn))) fun r hr => hΦ.2 _ (hd _ ((lv _ _ _ _ _ r hr).2 ▸ hn))
  | part i x mac =>
    simp only [engineWith, Eraser.state_get]
    rcases hr : z.runs[i]? with _ | r
    · exact .pure rfl rfl
    simp only [Option.map_some, Eraser.request_run, show (e.run S.c r).sid = r.sid from rfl]
    rcases hq : r.request with _ | rq <;> rcases hs : r.sid with _ | sd <;> try exact .pure rfl rfl
    have e₁ : (e.run S.c r).st.part = none ↔ r.st.part = none := Option.map_eq_none_iff
    simp only [e₁, show (e.run S.c r).st.failed = r.st.failed from rfl, show (e.run S.c r).me = r.me from rfl]
    split_ifs with hc
    · refine Sim.fetch hΦ h hk (fun _ x => x) rq sd
        (lawWith_leaves (leaves_partAfter ..) _)
        (lawWith_leaves (leaves_partAfter ..) _)
        fun hl' => ha.part i r rq sd x mac hr hq hs hc.1 (by simpa using hc.2.1) ?_ hl' Φ hΦ
      have := hc.2.2
      rcases x with p | p
      · exact ⟨fun _ => this, fun _ => rfl⟩
      · exact ⟨fun h => by simp at h, fun h => by simp [show r.me = 1 from this] at h⟩
    · exact .pure rfl rfl
  | body i b =>
    simp only [engineWith, Eraser.state_get]
    rcases hr : z.runs[i]? with _ | r
    · exact .pure rfl rfl
    simp only [Option.map_some, Eraser.request_run, show (e.run S.c r).me = r.me from rfl]
    rcases hq : r.request with _ | rq
    · exact .pure rfl rfl
    dsimp only
    split_ifs with hc
    · have hb : ¬ BothHonest S.c r.plan.roles := fun hb => both_other hb _ ((Run.request_some hq).1 ▸ hc)
      have := opTake_frame h hk ha (b := b) hr (fun _ _ hb' => absurd hb' hb) hΦ
      rwa [e.pick_not hb] at this
    · exact .pure rfl rfl
  | relay i =>
    simp only [engineWith, Eraser.state_get]
    rcases hr : z.runs[i]? with _ | r
    · exact .pure rfl rfl
    simp only [Option.map_some, Eraser.request_run, show (e.run S.c r).me = r.me from rfl, show (e.run S.c r).sid = r.sid from rfl]
    rcases hq : r.request with _ | rq <;> rcases hs : r.sid with _ | sd <;> try exact .pure rfl rfl
    dsimp only
    split_ifs with hc
    · exact .pure rfl rfl
    rw [e.state_find z _ fun _ => rfl]
    rcases hr' : z.runs.find? _ with _ | r'
    · exact .pure rfl rfl
    have hp := List.find?_some hr'
    simp only [decide_eq_true_eq] at hp
    have hm := List.mem_of_getElem? hr
    have hm' := List.mem_of_find?_eq_some hr'
    have hpl : r'.plan = r.plan := (plan_eq hz hm' (named_of_run hz hm hq hs) hp.2).2.trans (Run.request_some hq).1
    have e₁ : (e.run S.c r').st.mine[(e.run S.c r).st.theirs.length]? =
        (r'.st.mine[r.st.theirs.length]?).map (e.pick S.c r.plan.roles).body := by
      simp [Eraser.run, Eraser.st, hpl]
    simp only [Option.map_some, e₁]
    rcases hb : r'.st.mine[r.st.theirs.length]? with _ | b
    · exact .pure rfl rfl
    simp only [Option.map_some, ha.gs r hm r' hm' sd hs hp.2 hp.1 (fun h0 => by simp [h0] at hb)]
    split_ifs with hg
    · refine opTake_frame h hk ha hr (fun sd' e _ => ?_) hΦ
      obtain rfl : sd = sd' := Option.some.inj (hs.symm.trans e)
      exact ⟨r', hm', hp.1, hp.2, hb, hg⟩
    · exact .pure rfl (e.state_failRun ..).symm
  | sign x =>
    have sg (x : Protocol.Ask M) {Φ : x.Reply × U F M → ℝ≥0∞} : S.Sim e cut Φ ((fun r => (r.1, (z, r.2))) <$> (S.hook Θ).sign x st)
        ((fun r => (r.1, (e.state S.c z, r.2))) <$> (S.hook Θ').sign x st) T (dropEnds cut st T) := by
      unfold Sim
      rw [lo, lo, mean_lawWith_map, mean_lawWith_map, ← lo, ← lo, lo_sign, lo_sign, mean_map, mean_map]
      rfl
    cases x with
    | batch => exact .pure rfl rfl
    | nonce => exact .pure rfl rfl
    | prepare => exact .pure rfl rfl
    | _ => exact sg _
  | spoil i =>
    simp only [engineWith, Eraser.state_get]
    rcases hr : z.runs[i]? with _ | r
    · exact .pure rfl rfl
    have e₁ : (e.run S.c r).st.part.isSome = r.st.part.isSome := Option.isSome_map
    simp only [Option.map_some, e₁, show (e.run S.c r).st.failed = r.st.failed from rfl, show (e.run S.c r).done = r.done from rfl]
    split_ifs
    · exact .pure rfl (e.state_failRun ..).symm
    · exact .pure rfl rfl
  | view i =>
    refine .pure ?_ rfl
    rw [Eraser.state_get]
    rcases z.runs[i]? with _ | r
    · rfl
    · exact (e.view_run r).symm
  | onlineKey i =>
    simp only [engineWith, Eraser.state_get]
    rcases hr : z.runs[i]? with _ | r
    · exact .pure rfl rfl
    simp only [Option.map_some, Eraser.request_run, show (e.run S.c r).sid = r.sid from rfl]
    rcases hq : r.request with _ | rq <;> rcases hs : r.sid with _ | sd <;> try exact .pure rfl rfl
    exact Sim.fetch hΦ h hk (fun _ x => x) rq sd (fun r hr => by rw [mem_lawWith_pure.1 hr])
      (fun r hr => by rw [mem_lawWith_pure.1 hr]) fun _ =>
      .pure (congrArg (fun f => some (f sd).onlineMac) (alike_strip h rq sd 2)) rfl
end Setup
end Nunatak.Engine.Honest
