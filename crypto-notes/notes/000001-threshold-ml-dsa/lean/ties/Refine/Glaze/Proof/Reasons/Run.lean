import Refine.Glaze.Proof.Reasons.Tools
import Refine.Glaze.Proof.Carried.Top.Run
import Refine.Glaze.Proof.Carried.Start
/-! # One move of listen over the host -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type} (K : Calls Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)

theorem law_bind {Q σ : Type} {A : Q → Type} (h : (x : Q) → σ → PMF (A x × σ)) (p : Prog Q A α) (f : α → Prog Q A β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind _ _ _).symm
theorem Yields.law {p : Above₅ Y α} {v} (h : Yields g p v) (s : Hosted Y) : lawWith (host K g dealt) p s = .pure (v, s) := by
  induction p with
  | ret a => cases h; rfl
  | draw => exact h.elim
  | ask x k ih =>
    rcases x with z | m
    · exact (PMF.pure_bind _ _).trans (ih _ h)
    · exact h.elim
theorem bind_same {γ E : Type} {μ : PMF γ} {u v : γ → PMF E} (e : ∀ a ∈ μ.support, u a = v a) : μ.bind u = μ.bind v := by
  ext z
  refine tsum_congr fun a => ?_
  by_cases c : a ∈ μ.support
  · rw [e a c]
  · simp [(PMF.apply_eq_zero_iff _ _).2 c]
/-- The state of the host is one that the game behind the front mirrors. -/
def Mirrored (s : Hosted Y) : Prop := ∃ t c, Sim g pub dealt s t c
/-- On the move y, listen over the host has the law of the host with reasons. -/
def Heeded (y : Y.Point ⊕ Move Y) : Prop := ∀ s w, Mirrored g pub dealt s → Watches w s →
  ∃ p : PMF (Tells Y y × Watch Y × Hosted Y), hostTold K g dealt y s = p.map (fun a => (a.1, a.2.2)) ∧
    lawWith (host K g dealt) (listen K.φ pub.1 y w) s = p.map (fun a => ((a.1, a.2.1), a.2.2)) ∧
    ∀ a ∈ p.support, Mirrored g pub dealt a.2.2 ∧ Watches a.2.1 a.2.2
variable {K g pub dealt}
theorem Coupled.keeps {y} (h : Coupled K g pub dealt y) {s} (m : Mirrored g pub dealt s) {r} (hr : r ∈ (host K g dealt y s).support) :
    Mirrored g pub dealt r.2 := by
  obtain ⟨t, c, m⟩ := m
  obtain ⟨p, e, -, hp⟩ := h s t c m
  rw [e] at hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨_, _, hp a ha⟩
/-- A move that is passed on, after which listen calls oracles alone. -/
theorem heeded_of {y : Move Y} (h : Coupled K g pub dealt (.inr y)) (forget : y.Told → y.Reply)
    (e : ∀ s, host K.toFuns g dealt (.inr y) s = (hostTold K.toFuns g dealt (.inr y) s).map fun a => (forget a.1, a.2))
    (rest : Watch Y → y.Reply → Above₅ Y (y.Told × Watch Y))
    (l : ∀ w, listen K.φ pub.1 (.inr y) w = call (R := Replies Y) (.inr y) >>= rest w)
    (H : ∀ s w, Mirrored g pub dealt s → Watches w s → ∀ a ∈ (hostTold K.toFuns g dealt (.inr y) s).support, Mirrored g pub dealt a.2 →
      ∃ w', Yields g (rest w (forget a.1)) (a.1, w') ∧ Watches w' a.2) : Heeded K g pub dealt (.inr y) := by
  unfold Heeded
  intro s w m ws
  have keep (a) (ha : a ∈ (hostTold K.toFuns g dealt (.inr y) s).support) : Mirrored g pub dealt a.2 :=
    Coupled.keeps (K := K) h m (r := (forget a.1, a.2)) (by rw [e]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩)
  choose W hW using fun a ha => H s w m ws a ha (keep a ha)
  let W' (a) := if c : a ∈ (hostTold K.toFuns g dealt (.inr y) s).support then W a c else w
  refine ⟨(hostTold K.toFuns g dealt (.inr y) s).map fun a => (a.1, W' a, a.2), ?_, ?_, fun a ha => ?_⟩
  · rw [PMF.map_comp]
    generalize hostTold K.toFuns g dealt (.inr y) s = u
    exact (PMF.map_id u).symm
  · have one : lawWith (host K.toFuns g dealt) (call (R := Replies Y) (.inr y)) s = (host K.toFuns g dealt (.inr y) s).bind fun r => .pure (r.1, r.2) := by
      rw [call, lawWith]; rfl
    rw [l, law_bind, PMF.map_comp, one, PMF.bind_bind, e, PMF.bind_map]
    refine bind_same fun a ha => ?_
    simp only [Function.comp, PMF.pure_bind, W', dif_pos ha]
    exact Yields.law K g dealt (hW a ha).1 a.2
  · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    simp only [W', dif_pos hb]
    exact ⟨keep b hb, (hW b hb).2⟩

theorem heeded_oracle (z : Y.Point) : Heeded K g pub dealt (.inl z) := fun s w m ws =>
  couple_one (g z, w, s) rfl (PMF.pure_bind _ _) ⟨m, ws⟩
theorem serves_iff {w : Watch Y} {s : Hosted Y} (h : Watches w s) (i id S B) :
    w.Serves i id S B ↔ ∃ p, s.ideal.coins id = some p ∧ p.set = S ∧ p.blocks = B ∧ i ∈ S ∧ i ∉ p.taken := by
  unfold Watch.Serves
  rw [h.coins]
  cases s.ideal.coins id <;> simp
theorem take_law {w : Watch Y} {s : Hosted Y} (h : Watches w s) {i id S B r}
    (hr : r ∈ (ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S B) s.ideal).support) :
    (¬ w.Serves i id S B ∧ r = (none, s.ideal)) ∨ (w.Serves i id S B ∧ (∃ v : ℕ → Party Y.ρ → _, r.1 = some (v · i)) ∧ ¬ Took s.ideal i id ∧
      ∀ id', (w.took i id).coins id' = (r.2.coins id').map fun p => (p.set, p.blocks, p.taken)) := by
  rw [serves_iff h]
  unfold ideal₂ at hr
  rcases e : s.ideal.coins id with _ | p <;> simp only [e] at hr
  · exact .inl ⟨nofun, (PMF.mem_support_pure_iff _ _).1 hr⟩
  split at hr
  · rename_i c
    obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv
    refine .inr ⟨⟨p, rfl, c⟩, ⟨v, rfl⟩, fun ⟨q, a, b⟩ => c.2.2.2 (by rwa [Option.mem_unique a e] at b), fun id' => ?_⟩
    by_cases n : id' = id
    · subst n; simp [Watch.took, h.coins, e]
    · simp [Watch.took, h.coins, n]
  · rename_i c
    exact .inl ⟨fun ⟨q, a, b⟩ => c (by cases a; exact b), (PMF.mem_support_pure_iff _ _).1 hr⟩
theorem heeded_coins (c : Option (Party Y.ρ)) (x : Ask₃ Y.G) : Heeded K g pub dealt (.inr (.coins c x)) := by
  refine heeded_of (coupled_coins K g pub dealt c x) id (fun s => (PMF.map_id _).symm) _ (fun w => rfl) fun s w _ ws a ha _ => ⟨_, rfl, ?_⟩
  rw [hostTold, host] at ha
  split at ha
  swap
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
    obtain ⟨x, hx⟩ := x
    cases c <;> cases x <;> exact ws
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  obtain ⟨x, hx⟩ := x
  cases x <;> try cases hx
  · rename_i id S B last named _
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    cases c
    swap; · exact ⟨ws.pools, by simpa using ws.coins, ws.caps⟩
    have : w.coins id = none ↔ s.ideal.coins id = none := by rw [ws.coins, Option.map_eq_none_iff]
    simp only [_root_.id, this, true_and]
    by_cases c : s.ideal.coins id = none ∧ S.card = Y.ρ.T ∧ B * Y.ρ.K < 2 ^ 16 ∧ last ∈ S ∧ last ∉ Y.C <;> [rw [if_pos c, if_pos c]; rw [if_neg c, if_neg c]]
    · refine ⟨ws.pools, fun id' => ?_, ws.caps⟩
      by_cases n : id' = id
      · subst n; simp
      · simp [n, ws.coins]
    · exact ws
  · cases c
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ws
    rcases take_law ws hr with ⟨n, rfl⟩ | ⟨y, -, -, e⟩
    · simp only [_root_.id, if_neg n]; exact ws
    · simp only [_root_.id, if_pos y]; exact ⟨ws.pools, e, ws.caps⟩

/-! ## Calls of a signer -/
theorem runs_told (i S x seed B σ s) : runs K g dealt i S x seed B σ s =
    (runsTold K g dealt i S x seed B σ s).map fun a => (a.1.bind Except.toOption, a.2) := by
  unfold runs runsTold
  dsimp only
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
theorem host_told (i S x s) : host K g dealt (.inr (.send i S x)) s =
    (hostTold K g dealt (.inr (.send i S x)) s).map fun a => (a.1.bind Except.toOption, a.2) := by
  rw [host, hostTold]
  split
  · rw [PMF.pure_map]; rfl
  rw [PMF.map_bind]
  refine congrArg _ (funext fun seed => ?_)
  cases x <;> dsimp only <;> try exact runs_told ..
  · rcases opening₁ S _ with _ | ⟨id, B⟩ <;> dsimp only
    · exact runs_told ..
    · split
      · rw [PMF.map_bind]; exact congrArg _ (funext fun _ => runs_told ..)
      · rw [PMF.pure_map]; rfl
  · split
    · exact runs_told ..
    · rw [PMF.pure_map]; rfl
/-- The host after a call that ended. -/
def after₅ (s : Hosted Y) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (x : Request) (y : Except Abort Bytes) (σ : Signer) : Hosted Y :=
  { s with
    signers := update s.signers i (update (s.signers i) S σ)
    answered := match x, y with | .answer m, .ok _ => (m.take 32, blockIn m) :: s.answered | _, _ => s.answered }
theorem tail_support {S : Flow → Option α} {v} (h : v ∈ (overTail S).support) : v = none ∨ ∃ f, S f = v := by
  by_cases c : HasSum (fun v => flows {f | S f = v}) 1
  · rw [show overTail S = (⟨_, c⟩ : PMF _) from dif_pos c] at h
    refine .inr (by_contra fun n => h ?_)
    show flows _ = 0
    rw [show {f | S f = v} = ∅ from Set.eq_empty_of_forall_notMem fun f e => n ⟨f, e⟩, measure_empty]
  · rw [show overTail S = .pure none from dif_neg c] at h
    exact .inl ((PMF.mem_support_pure_iff _ _).1 h)
theorem told_support {i S x seed B σ s a} (h : a ∈ (runsTold K g dealt i S x seed B σ s).support) (sound : a.2.broke = false) :
    ∃ f y σ', σ.step (programsFor (K.X g B) (dealt i) i S f) (Y.numbers (K.X g B) (dealt i).1) (keyFor (K.X g B) (dealt i) i S)
      (x.call (str seed)) = some (y, σ') ∧ a = (some y, after₅ s i S x y σ') := by
  unfold runsTold at h
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rcases v with _ | ⟨y, σ'⟩
  · cases sound
  refine (?_ : ∃ f, _).imp fun f e => ⟨y, σ', e, rfl⟩
  split_ifs at hv
  · exact (tail_support hv).resolve_left nofun
  · exact ⟨_, ((PMF.mem_support_pure_iff _ _).1 hv).symm⟩
theorem Watches.put {w : Watch Y} {s s' : Hosted Y} (h : ∀ j S', HasSigner j S' → Option.Rel Shadows (w.pool j S') (s.signers j S').pool)
    {i S a σ} (e : s'.signers = update s.signers i (update (s.signers i) S σ)) (r : Option.Rel Shadows a σ.pool) :
    ∀ j S', HasSigner j S' → Option.Rel Shadows ((w.put i S a).pool j S') (s'.signers j S').pool := fun j S' hj => by
  rw [e, Watch.put]
  by_cases c : j = i
  · subst c
    by_cases d : S' = S
    · subst d; simpa using r
    · simpa [d] using h j S' hj
  · simpa [c] using h j S' hj
theorem Watches.still {w : Watch Y} {s s' : Hosted Y} (h : ∀ j S', HasSigner j S' → Option.Rel Shadows (w.pool j S') (s.signers j S').pool)
    {i S σ} (hi : HasSigner i S) (e : s'.signers = update s.signers i (update (s.signers i) S σ)) (r : σ.pool = (s.signers i S).pool) :
    ∀ j S', HasSigner j S' → Option.Rel Shadows (w.pool j S') (s'.signers j S').pool := by
  have := Watches.put h (a := w.pool i S) e (r ▸ h i S hi)
  simpa only [Watch.put, update_eq_self] using this

/-- What listen does after the reply to a request that starts no pool. -/
def later (φ : Form) (k : Public) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (x : Request) (t : Watch Y) (y : Option Bytes) :
    Above₅ Y (Option (Except Abort Bytes) × Watch Y) :=
  if ∃ m, x = .answer m ∧ Y.n.Qs < (insert (m.take 32, blockIn m) t.answered.toFinset).card then pure (none, t) else
  (t.pool i S).elim (pure (some (.error .coordinator), t)) fun p => do
    let y ← y.elim (.error <$> reason φ S p i x) fun out => pure (.ok out)
    let t := t.put i S (← watched k S p x y)
    pure (some y, match x, y with | .answer m, .ok _ => { t with answered := (m.take 32, blockIn m) :: t.answered } | _, _ => t)
theorem listen_later (φ k) {i S} (hi : HasSigner i S) {x : Request} (hx : ¬ (x matches .start _)) (t : Watch Y) :
    listen φ k (.inr (.send i S x)) t = call (R := Replies Y) (.inr (.send i S x)) >>= later φ k i S x t := by
  unfold listen
  dsimp only
  rw [if_neg (not_not.2 hi)]
  cases x <;> first | exact (hx rfl).elim | rfl
theorem heeded_later (hs : Sees fun x => ¬ (x matches .start _)) (hg : Y.Drawn g) (hk : Keys dealt) {i S} (hi : HasSigner i S) {x : Request}
    (hx : ¬ (x matches .start _)) (h : Coupled K g pub dealt (.inr (.send i S x))) : Heeded K g pub dealt (.inr (.send i S x)) := by
  refine heeded_of h (·.bind Except.toOption) (host_told i S x) (later K.φ pub.1 i S x) (listen_later _ _ hi hx) fun s w ⟨t, c, sim⟩ ws a ha ⟨_, _, sim'⟩ => ?_
  have split : (a = (none, s) ∧ ∃ m, x = .answer m ∧ Y.n.Qs < (insert (m.take 32, blockIn m) s.answered.toFinset).card) ∨
      (¬ ∃ m, x = .answer m ∧ Y.n.Qs < (insert (m.take 32, blockIn m) s.answered.toFinset).card) ∧ ∃ seed l,
        a ∈ (runsTold K g dealt i S x seed 0 (s.signers i S) { s with approved := l }).support := by
    rw [hostTold, if_neg (not_not.2 hi)] at ha
    obtain ⟨seed, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    cases x <;> first | exact (hx rfl).elim | exact .inr ⟨nofun, seed, _, ha⟩ | skip
    dsimp only at ha
    split at ha
    · rename_i cap
      exact .inr ⟨fun ⟨_, e, b⟩ => by cases e; omega, seed, _, ha⟩
    · exact .inl ⟨(PMF.mem_support_pure_iff _ _).1 ha, _, rfl, by omega⟩
  unfold later
  rw [ws.caps.2]
  rcases split with ⟨rfl, cap⟩ | ⟨cap, seed, l, ha⟩
  · exact ⟨w, by rw [if_pos cap]; rfl, ws⟩
  rw [if_neg cap]
  obtain ⟨f, y, σ', e, rfl⟩ := told_support ha sim'.sound
  have pools := ws.pools i S hi
  rcases ep : (s.signers i S).pool with _ | p <;> rw [ep] at pools <;> rcases ea : w.pool i S with _ | b <;> rw [ea] at pools <;> cases pools
  · obtain ⟨rfl, rfl⟩ : y = .error .coordinator ∧ σ' = s.signers i S := by
      cases x <;> first | exact (hx rfl).elim | skip
      all_goals
        simp only [Request.call, Signer.step, Signer.onPool, Signer.ready, ep, Option.some.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.symm⟩
    exact ⟨w, rfl, Watches.still ws.pools hi rfl rfl, ws.coins, ws.caps.1, by rw [ws.caps.2]; cases x <;> rfl⟩
  rename_i sh
  obtain ⟨why, b', seen, rel⟩ := hs Y K g pub dealt s t c hg hk sim i S x hx hi p ep b sh seed f y σ' e
  refine ⟨_, Yields.bind (a := y) ?_ (seen.bind rfl), ?_⟩
  · cases y
    · exact (why _ rfl).map rfl
    · exact rfl
  have base := Watches.put ws.pools (s' := after₅ { s with approved := l } i S x y σ') rfl rel
  cases x <;> cases y <;> first | exact ⟨base, ws.coins, ws.caps⟩ | exact ⟨base, ws.coins, ws.caps.1, congrArg (_ :: ·) ws.caps.2⟩

end Refine.Glaze.Play
