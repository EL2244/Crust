import Sylvanite.Proof.Math.Final.ClientSym
import Sylvanite.Proof.Math.Final.ClientCanon
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Spec.Final.Batch
/-! In the exact simulation the world that the clients run is hidden. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  {S : Scheme Q R Leak} {X : S.ClientSim} {H : ∀ q, R q} {lim : ℕ∞}

section comp
variable {σ : Type} (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ))

def batchC (m b : ℕ) : ∀ q : Batch, Ledger × σ → Comp Q R (q.Ans Leak × Ledger × σ)
  | .load l, s => (fun o => (o.1, { s.1 with refs := s.1.refs ++ [o.1.2] }, o.2)) <$> h (.load l) s.2
  | .start ref t a, s => if ¬ FairStart m s.1.refs ref a then .pure (([], none), s) else
      (fun o => (o.1, { s.1 with sessions := s.1.sessions ++ [(ref, t, a)] }, o.2)) <$>
        h (.start (a b).1 t (a b).2) s.2
  | .finish j r, s => (fun o => ((o.1.1, o.1.2.isSome), { s.1 with
        outs := if o.1.2.isSome then Function.update s.1.outs j o.1.2 else s.1.outs }, o.2)) <$>
      h (.finish j r) s.2
  | .reveal p, s =>
    .pure (if FairReveal m s.1 p then (s.1.outs (p b).1).bind (·[(p b).2]?) else none, s)

theorem serve_batch {β} (f : σ → β) (m b) (A : M.Adv Batch (Batch.Ans Leak) α) (s : σ) :
    (fun o => (o.1, f o.2)) <$> serve h (Prod.fst <$> wrap (batch m b) A {}) s =
      (fun o => (o.1, f o.2.2)) <$> serve (batchC h m b) A ({}, s) := by
  rw [serve_map, serve_wrap_of _ h (batchC h m b)]
  · simp
  · rintro (l | ⟨ref, t, a⟩ | ⟨j, r⟩ | g) s <;> simp only [batch, batchC, loadRef]
    · simp
    · split_ifs <;> simp [map_def]
    · simp
    · rfl
end comp

theorem load_tbl {e} (l : Load) (s : SimCanon X) (o) (ho : May H (simCanon X e lim (.load l) s) o) :
    s.tbl <+: o.2.tbl := by
  cases l <;> simp only [May, simCanon, canon] at ho
  · rw [eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨a, -, rfl⟩ := ho; exact List.prefix_append ..
  · split_ifs at ho
    · rw [eval_map, PMF.mem_support_map_iff] at ho
      obtain ⟨a, -, rfl⟩ := ho; exact List.prefix_rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; exact List.prefix_rfl

/-- The ledger fits the clients of world `b`. -/
structure Booked (H : ∀ q, R q) (b : ℕ) (g : Ledger) (s : SimCanon X) : Prop where
  refs : g.refs = s.refs
  len : g.sessions.length = s.sessions.length
  inp : ∀ j a, info s j = some a → ∃ x, g.sessions[j]? = some x ∧
    (s.tbl.lookup x.1).map (·.2) = some a.1 ∧ a.2 = (x.2.1, (x.2.2 b).2)
  exact : Exact H s g.outs

theorem Booked.load {b g} {s n : SimCanon X} (h : Booked H b g s) {r} (e : n.refs = s.refs ++ [r])
    (u : n.sessions = s.sessions) (t : s.tbl <+: n.tbl) :
    Booked H b { g with refs := g.refs ++ [r] } n := by
  have i : ∀ j, info n j = info s j := fun j => by simp only [info, u]
  refine ⟨by rw [e, h.refs], u ▸ h.len, fun j a ha => ?_, h.exact.of_info fun j _ e => (i j).trans e⟩
  obtain ⟨x, p, q, r⟩ := h.inp j a (i j ▸ ha)
  obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨w, hw⟩ := t
  exact ⟨x, p, by rw [← hw, lookup_append_of hy]; exact congrArg some ey, r⟩

theorem Booked.start {b g} {s n : SimCanon X} (h : Booked H b g s) {ref t} {a : Plan}
    (k : g.refs.getD (a b).1 none = some ref) (e : Started s (a b).1 t (a b).2 n) :
    Booked H b { g with sessions := g.sessions ++ [(ref, t, a)] } n := by
  obtain ⟨l, i, c⟩ := e.info
  refine ⟨h.refs.trans e.1.symm, by simp [l, h.len], fun j u hu => ?_,
    h.exact.of_info fun j _ x => e.keeps _ _ x⟩
  rw [e.2.1]
  by_cases d : j = s.sessions.length
  · subst d
    obtain ⟨p, q⟩ := c u hu
    rw [Canon.key, ← h.refs, k] at p
    exact ⟨(ref, t, a), by simp [← h.len], p, q⟩
  · rw [i j d] at hu
    obtain ⟨x, p, q⟩ := h.inp j u hu
    exact ⟨x, by rw [List.getElem?_append_left (h.len ▸ info_lt hu), p], q⟩

theorem Booked.finish {b g} {s n : SimCanon X} (h : Booked H b g s) {j y}
    (f : Finished H true s j y n) :
    Booked H b { g with outs := if y.isSome then Function.update g.outs j y else g.outs } n :=
  ⟨h.refs.trans f.1.symm, h.len.trans f.2.2.1.symm,
    fun i a ha => f.2.1 ▸ h.inp i a (f.2.2.2.1 i ▸ ha), h.exact.finish f⟩

/-- An accepted output is the value at its place. -/
theorem Booked.out {b g} {s : SimCanon X} (h : Booked H b g s) {p : ℕ × ℕ} {c}
    (o : (g.outs p.1).isSome) (e : g.place b p = some c) : ∃ ck,
    (s.tbl.lookup c.1).map (·.2) = some ck ∧
      (g.outs p.1).bind (·[p.2]?) = some (fnAt X H ck X.one c.2.1 c.2.2) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 o
  obtain ⟨a, ha, rfl⟩ := h.exact _ _ hv
  obtain ⟨x, q, k, r⟩ := h.inp _ _ ha
  rw [Ledger.place, q, Option.bind_some] at e
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨a.1, k, ?_⟩
  simp only [hv, Option.bind_some, exactOut, r, List.getElem?_map, hz, Option.map_some]

structure Across (H : ∀ q, R q) (b b' : ℕ) (g g' : Ledger) (s s' : SimCanon X) : Prop where
  twin : Twin H s s'
  fits : Booked H b g s
  fits' : Booked H b' g' s'
  plans : g.sessions = g'.sessions
  some : ∀ j, (g.outs j).isSome = (g'.outs j).isSome

theorem across_step (hX : SimLaws X H) {m b b' : ℕ} (hb : b < m) (hb' : b' < m) (q : Batch)
    (s s' : Ledger × SimCanon X) (h : Across H b b' s.1 s'.1 s.2 s'.2) :
    Lift (fun o o' => o.1 = o'.1 ∧ Across H b b' o.2.1 o'.2.1 o.2.2 o'.2.2) 0
      ((batchC (simCanon X true lim) m b q s).eval H)
      ((batchC (simCanon X true lim) m b' q s').eval H) := by
  obtain ⟨g, s⟩ := s; obtain ⟨g', s'⟩ := s'
  obtain ⟨tw, f, f', pl, is⟩ := h
  dsimp only at tw f f' pl is
  have rf : g'.refs = g.refs := f'.refs.trans (tw.refs.symm.trans f.refs.symm)
  rcases q with l | ⟨ref, t, a⟩ | ⟨j, r⟩ | p <;> simp only [batchC]
  · simp only [eval_map]
    refine Lift.map_iff ((twin_load l tw).mono_support ?_)
    rintro x hx y hy ⟨p, q, r, u, u'⟩
    exact ⟨p, q, f.load r u (load_tbl l s x hx),
      f'.load (by rw [← q.refs, r, tw.refs, p]) u' (load_tbl l s' y hy), pl, is⟩
  · rw [rf]
    by_cases c : FairStart m g.refs ref a
    swap
    · rw [if_pos c, if_pos c]; exact Lift.pure ⟨rfl, tw, f, f', pl, is⟩
    rw [if_neg (not_not.2 c), if_neg (not_not.2 c)]
    simp only [eval_map]
    refine Lift.map_iff ((twin_start hX tw (tw.key (f.refs ▸ (c b hb).1.trans (c b' hb').1.symm))
      ((c b hb).2.trans (c b' hb').2.symm)).mono ?_ le_rfl)
    rintro x y ⟨p, q, r, r'⟩
    exact ⟨p, q, f.start (c b hb).1 r, rf ▸ f'.start (rf ▸ (c b' hb').1) r', by simp [pl], is⟩
  · simp only [eval_map]
    refine Lift.map_iff ((twin_finish hX j r tw).mono ?_ le_rfl)
    rintro x y ⟨p, p', q, r, r'⟩
    exact ⟨Prod.ext p p', q, f.finish r, f'.finish r', pl, isSome_update is p'⟩
  · refine Lift.pure ⟨?_, tw, f, f', pl, is⟩
    have e : ∀ i u, g'.place i u = g.place i u := fun i u => by simp only [Ledger.place, pl]
    have c : FairReveal m g' p ↔ FairReveal m g p := by simp only [FairReveal, e, is]
    dsimp only
    rw [if_congr c rfl rfl]
    split_ifs with d
    swap; · rfl
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (d b hb).2.1
    obtain ⟨k, k1, k2⟩ := f.out (d b hb).1 hz
    obtain ⟨k', k1', k2'⟩ := f'.out (is _ ▸ (d b' hb').1)
      ((e ..).trans ((d b' hb').2.2.trans ((d b hb).2.2.symm.trans hz)))
    rw [← tw.tbl, k1] at k1'
    rw [k2, k2', Option.some.inj k1']

variable {ok : (∀ q, R q) → Prop}

/-- All worlds give the same game in the exact simulation. -/
theorem batch_canonSt (hM : M.Pointwise ok) (hX : ∀ H, ok H → SimLaws X H) {m b b' : ℕ} (hb : b < m)
    (hb' : b' < m) (A : M.Adv Batch (Batch.Ans Leak) α) :
    canonSt X true lim (Prod.fst <$> wrap (batch m b) A {}) =
      canonSt X true lim (Prod.fst <$> wrap (batch m b') A {}) := by
  rw [canonSt_sim, canonSt_sim, serve_batch _ xsOf, serve_batch _ xsOf]
  have i : ∀ H b, Booked (X := X) H b {} {} := fun H b =>
    ⟨rfl, rfl, fun _ _ h => by simp [info] at h, fun _ _ h => by cases h⟩
  exact map_eq hM (fun H (s s' : Ledger × SimCanon X) => Across H b b' s.1 s'.1 s.2 s'.2)
    (fun H o => across_step (hX H o) hb hb') A (fun H _ => ⟨.init, i .., i .., rfl, fun _ => rfl⟩)
    fun _ _ _ _ _ h => congrArg _ h.twin.xs

/-! ### Costs -/

theorem calls_batch (m b) (w : Cli (List Bytes) → ℕ) (v : Batch → ℕ)
    (h1 : ∀ l, w (.load l) ≤ v (.load l)) (h2 : ∀ k t xs r a, w (.start k t xs) ≤ v (.start r t a))
    (h3 : ∀ j r, w (.finish j r) ≤ v (.finish j r)) (q : Batch) (s : Ledger) :
    Calls (batch m b q s : Env M Leak _) w (v q) := by
  rcases q with l | ⟨ref, t, a⟩ | ⟨j, r⟩ | n <;> simp only [batch]
  · exact (((Calls.call w _).map _).map _).mono (h1 l)
  · split_ifs
    exacts [((Calls.call w _).map _).mono (h2 ..), Calls.pure ..]
  · exact ((Calls.call w _).map _).mono (h3 j r)
  · exact Calls.pure ..

theorem envBound_batch (m b) {A : M.Adv Batch (Batch.Ans Leak) α} {qH qL qS qF}
    (hH : Hashes A qH) (hL : Calls A Batch.wLoad qL) (hS : Calls A Batch.wStart qS)
    (hF : Calls A Batch.wFinish qF) :
    EnvBound (Prod.fst <$> wrap (batch m b) A {} : Env M Leak α) qH qL qS qF where
  hash := (Hashes.wrap (w := fun _ => 0) (fun q s => by
    rcases q with l | ⟨ref, t, a⟩ | ⟨j, r⟩ | n <;> simp only [batch]
    · exact ((Hashes.call _).map _).map _
    · split_ifs
      exacts [(Hashes.call _).map _, Hashes.pure ..]
    · exact (Hashes.call _).map _
    · exact Hashes.pure ..) hH (Calls.zero A) _).map _
  load := (Calls.wrap (calls_batch m b _ _ (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    fun _ _ => le_rfl) hL _).map _
  start := (Calls.wrap (calls_batch m b _ _ (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    fun _ _ => le_rfl) hS _).map _
  finish := (Calls.wrap (calls_batch m b _ _ (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    fun _ _ => le_rfl) hF _).map _

end Sylvanite.Final.Scheme
