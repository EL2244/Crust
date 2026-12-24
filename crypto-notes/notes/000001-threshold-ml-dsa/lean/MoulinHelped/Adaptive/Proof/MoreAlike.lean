import MoulinHelped.Adaptive.Proof.MoreAlikeKey
/-! # Quiet calls of the ideal signer, and the order of its lists of μ -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)
variable {G : Setup} {g : Oracles} {l l' l₁ l₁' : List KeyState} {τ : Calls} {S Sp : ℕ → Fin 4 → Prop} {α : Type}

/-! ## All keys -/
theorem box_under (κ : ℕ) (x : IdealSigner.Step) (l : List KeyState) : box G g (.under κ x) l = l[κ]?.elim (PMF.pure (none, l)) fun k =>
    (fixed g (IdealSigner.step G.caps x k)).map fun o => o.elim (none, l) fun r => (some r.1, l.set κ r.2) := by
  simp only [box, IdealSigner.answer]
  cases l[κ]? with
  | none => rfl
  | some k => simp only [fixed_map, Option.elim]; congr 1; funext o; cases o <;> rfl
theorem box_key (c : Moulin.Proof.Class) (l : List KeyState) : box G g (.key c) l = if l.length < G.caps.keys then
    keyLaw.map fun s => (some l.length, l ++ [⟨c, s, [], none, none, ⟨[], []⟩⟩]) else PMF.pure (none, l) := by
  simp only [box, IdealSigner.answer]
  split_ifs
  · rw [fixed_map, fixed_sample]
  · rfl
theorem box_ora (z : Ora) (l : List KeyState) : box G g (.ora z) l = PMF.pure (g z, l) := rfl
theorem call_cases (c : IdealSigner.Call) : (∃ z, c = .ora z) ∨ (∃ κ u b i m, c = .under κ (.use u) ∧ spot u = some (b, i, m)) ∨
    ¬ Quiet c ∧ ((∃ s, c = .key s) ∨ ∃ κ x, c = .under κ x ∧ ∀ u, x = .use u → spot u = none) := by
  rcases c with z | s | ⟨κ, x⟩
  · exact .inl ⟨z, rfl⟩
  · exact .inr (.inr ⟨id, .inl ⟨s, rfl⟩⟩)
  cases x
  case use u =>
    cases u
    case block => exact .inr (.inr ⟨id, .inr ⟨_, _, rfl, fun _ e => by cases e; rfl⟩⟩)
    all_goals exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl⟩)
  all_goals exact .inr (.inr ⟨id, .inr ⟨_, _, rfl, nofun⟩⟩)
theorem quiet_spot {κ b m : ℕ} {i : Fin 4} {u : IdealSigner.Use} (e : spot u = some (b, i, m)) : Quiet (.under κ (.use u)) := by
  cases u <;> trivial
theorem bare_get (l : List KeyState) (κ : ℕ) : (bare l)[κ]? = l[κ]?.map bareKey := List.getElem?_map
theorem bare_set (l : List KeyState) (κ : ℕ) (k : KeyState) : bare (l.set κ k) = (bare l).set κ (bareKey k) := List.map_set
theorem map_on {β γ : Type} {p : PMF β} {f f' : β → γ} (h : ∀ a ∈ p.support, f a = f' a) : p.map f = p.map f' := by
  ext c
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases m : a ∈ p.support
  · rw [h a m]
  · rw [(PMF.apply_eq_zero_iff _ _).2 m, ite_self, ite_self]
theorem hush : Hush (box G g) Quiet bare := by
  refine ⟨fun c l q => ?_, fun c l q => ?_, fun c l q r m r' m' e e' => ?_⟩
  · rcases call_cases c with ⟨z, rfl⟩ | ⟨κ, u, b, i, n, rfl, e⟩ | ⟨n, -⟩
    · exact ⟨_, box_ora z l, rfl⟩
    · rw [box_under]
      rcases hk : l[κ]? with _ | k
      · exact ⟨_, rfl, rfl⟩
      obtain ⟨res, h, run⟩ := step_quiet (G := G) (g := g) e k
      rw [Option.elim, show fixed g (IdealSigner.step G.caps (.use u) k) = _ from run _ rfl, PMF.pure_map]
      refine ⟨_, rfl, ?_⟩
      rcases res with _ | y
      · rfl
      obtain ⟨T, x, hT, ey⟩ := h y rfl
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
      simp only [Option.map_some, Option.elim, bare_set, ey, bare_staged hT]
      rw [← bare_set, List.set_getElem_self]
    · exact absurd q n
  · rcases call_cases c with ⟨z, rfl⟩ | ⟨κ, u, b, i, n, rfl, e⟩ | ⟨-, ⟨s, rfl⟩ | ⟨κ, x, rfl, loud⟩⟩
    · exact absurd trivial q
    · exact absurd (quiet_spot e) q
    · rw [box_key, box_key, show (bare l).length = l.length from List.length_map _]
      split_ifs
      · rw [PMF.map_comp]; congr 1; funext s; simp only [Function.comp, bare, List.map_append]; rfl
      · rw [PMF.pure_map]
    · rw [box_under, box_under, bare_get]
      rcases l[κ]? with _ | k
      · simp only [Option.map_none, Option.elim, PMF.pure_map]
      simp only [Option.map_some, Option.elim]
      rw [(step_loud loud k).1, PMF.map_comp, PMF.map_comp]
      refine map_on fun o m => ?_
      rcases o with _ | y
      · rfl
      · simp only [Function.comp, Option.map_some, bare_set, (step_loud loud k).2 y m]
  · rcases call_cases c with ⟨z, rfl⟩ | ⟨κ, u, b, i, n, rfl, hs⟩ | ⟨-, ⟨s, rfl⟩ | ⟨κ, x, rfl, loud⟩⟩
    · exact absurd trivial q
    · exact absurd (quiet_spot hs) q
    · rw [box_key] at m m'
      split_ifs at m m'
      · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
        obtain ⟨a', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
        simp only [bare, List.map_append, List.append_cancel_left_eq, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e'
        rw [show a' = a from congrArg KeyState.s e']
      · exact ((PMF.mem_support_pure_iff ..).1 m').trans ((PMF.mem_support_pure_iff ..).1 m).symm
    · rw [box_under] at m m'
      rcases hk : l[κ]? with _ | k <;> rw [hk] at m m'
      · exact ((PMF.mem_support_pure_iff ..).1 m').trans ((PMF.mem_support_pure_iff ..).1 m).symm
      simp only [Option.elim] at m m'
      rw [(step_loud loud k).1, PMF.map_comp, PMF.mem_support_map_iff] at m m'
      obtain ⟨o, m, rfl⟩ := m
      obtain ⟨o', m', rfl⟩ := m'
      rcases o with _ | y <;> rcases o' with _ | y'
      · rfl
      · cases e
      · cases e
      simp only [Function.comp, Option.map_some, bare_set, (step_loud loud k).2 y m, (step_loud loud k).2 y' m', Option.some.injEq] at e e' ⊢
      have lt : κ < (bare l).length := by rw [bare, List.length_map]; exact (List.getElem?_eq_some_iff.1 hk).1
      have := congrArg (·[κ]?) e'
      simp only [List.getElem?_set_self lt, Option.some.injEq] at this
      rw [e, this]
/-- Oracle code runs on each state. -/
theorem goes_via (p : X α) {a : α} (h : fixed g p = PMF.pure a) (nd : NoDraw p) (l : List KeyState) :
    ∃ τ, Goes (box G g) (viaIdeal p) l τ a l ∧ seen τ = [] := by
  induction p with
  | ret b =>
    have : b ∈ (PMF.pure a).support := h ▸ (PMF.mem_support_pure_iff ..).2 rfl
    exact ⟨[], (PMF.mem_support_pure_iff ..).1 this ▸ .ret _ _, rfl⟩
  | draw => exact nd.elim
  | ask z k ih =>
    obtain ⟨τ, go, e⟩ := ih (g z) h (nd _)
    exact ⟨_, .ask (c := IdealSigner.Call.ora z) ((PMF.mem_support_pure_iff ..).2 rfl) go, (seen_quiet (c := IdealSigner.Call.ora z) trivial _ _).trans e⟩
theorem Goes.via_seen {p : X α} {a : α} (h : Goes (box G g) (viaIdeal p) l τ a l₁) : seen τ = [] ∧ ∀ e ∈ τ, ∃ z, e.1 = .ora z := by
  induction p generalizing l τ with
  | ret b => obtain ⟨rfl, -⟩ := goes_ret.1 h; exact ⟨rfl, nofun⟩
  | draw => cases h
  | ask z k ih =>
    cases h with
    | ask m h =>
      obtain ⟨e, all⟩ := ih _ h
      exact ⟨(seen_quiet (c := IdealSigner.Call.ora z) trivial _ _).trans e, fun y hy => (List.mem_cons.1 hy).elim (fun q => ⟨z, q ▸ rfl⟩) (all y)⟩
theorem tryAt_bare (l : List KeyState) (key b : ℕ) (i : Fin 4) :
    tryAt (bare l) key b i = (tryAt l key b i).map fun y => (y.1, y.2.1, y.2.2.1, { y.2.2.2 with stage := .made }) := by
  simp only [tryAt, bare_get]
  rcases l[key]? with _ | k
  · rfl
  simp only [Option.map_some, Option.bind_some, get_bare, show (bareKey k).live = k.live from rfl]
  cases k.live <;> cases k.tries.get b i <;> rfl

/-! ## The lists of μ -/
/-- The keys agree but for the lists of μ. -/
def Akin (k k' : KeyState) : Prop := k' = { k with tries := ⟨k.tries.blocks, k'.tries.mus⟩ } ∧
  k'.tries.mus.length = k.tries.mus.length ∧ k'.tries.mus ⊆ k.tries.mus
theorem alike_iff : Alike l l' ↔ l.length = l'.length ∧ ∀ (κ : ℕ) k k', l[κ]? = some k → l'[κ]? = some k' → Akin k k' := by
  rw [Alike, List.forall₂_iff_get]
  refine and_congr_right fun _ => ⟨fun h κ k k' e e' => ?_, fun h κ a b => h κ _ _ (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b)⟩
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 e'
  exact h κ a b
theorem Alike.get (h : Alike l l') (κ : ℕ) : l[κ]? = none ∧ l'[κ]? = none ∨ ∃ k k', l[κ]? = some k ∧ l'[κ]? = some k' ∧ Akin k k' := by
  obtain ⟨len, all⟩ := alike_iff.1 h
  by_cases lt : κ < l.length
  · exact .inr ⟨_, _, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (len ▸ lt),
      all κ _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (len ▸ lt))⟩
  · exact .inl ⟨List.getElem?_eq_none (not_lt.1 lt), List.getElem?_eq_none (len ▸ not_lt.1 lt)⟩
theorem Alike.set (h : Alike l l') (κ : ℕ) {k k' : KeyState} (e : Akin k k') : Alike (l.set κ k) (l'.set κ k') := by
  obtain ⟨len, all⟩ := alike_iff.1 h
  refine alike_iff.2 ⟨by simpa using len, fun m a b ha hb => ?_⟩
  rw [List.getElem?_set] at ha hb
  split_ifs at ha hb
  · cases ha; cases hb; exact e
  · exact all m a b ha hb
theorem lookup_of_nodup {β : Type} {L : List (ℕ × β)} (nd : (L.map (·.1)).Nodup) {b : ℕ × β} (h : b ∈ L) : L.lookup b.1 = some b.2 := by
  induction L with
  | nil => cases h
  | cons c L ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 h with rfl | h
    · exact List.lookup_cons_self
    · have : b.1 ≠ c.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem h)
      rw [List.lookup_cons, beq_false_of_ne this]; exact ih nd.2 h
theorem Lag.alike (lag : Lag (fun _ _ => True) l l') (tame : Tame Sp l) (tame' : Tame Sp l') : Alike l l' := by
  refine alike_iff.2 ⟨by simpa [More.bare] using (congrArg List.length lag.bare).symm, fun κ k k' e e' => ?_⟩
  have mem := List.mem_of_getElem? e
  have mem' := List.mem_of_getElem? e'
  have eq : bareKey k' = bareKey k := by
    have := congrArg (·[κ]?) lag.bare
    simpa only [bare_get, e, e', Option.map_some, Option.some.injEq] using this
  have live : k'.live = k.live := (congrArg KeyState.live eq :)
  have keys : k'.tries.blocks.map (·.1) = k.tries.blocks.map (·.1) := by
    have := congrArg (fun k : KeyState => k.tries.blocks.map (·.1)) eq
    simpa only [bareKey, List.map_map, Function.comp_def] using this
  have blocks : k'.tries.blocks = k.tries.blocks := by
    rcases hl : k.live with _ | pk
    · rw [(tame.signer k mem).2 hl, (tame'.signer k' mem').2 (live.trans hl)]
    have get (b i) : k'.tries.get b i = k.tries.get b i := by
      have := lag.same κ b i trivial
      simp only [tryAt, e, e', live, hl, Option.bind_some] at this
      cases h' : k'.tries.get b i <;> cases h : k.tries.get b i <;> simp_all
    refine List.ext_getElem (by simpa using congrArg List.length keys) fun n a' a => ?_
    have one : k'.tries.blocks[n].1 = k.tries.blocks[n].1 := by
      have := congrArg (·[n]?) keys
      simpa [a, a'] using this
    refine Prod.ext one (funext fun i => ?_)
    have := get k.tries.blocks[n].1 i
    rw [Attempts.get, Attempts.get, lookup_of_nodup (tame.keys k mem).1 (List.getElem_mem a), ← one,
      lookup_of_nodup (tame'.keys k' mem').1 (List.getElem_mem a')] at this
    exact Option.some.inj this
  refine ⟨?_, by rw [(tame.keys k mem).2, (tame'.keys k' mem').2, blocks], by simpa only [musAt, e, e', Option.elim] using lag.mus κ⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := k
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := k'
  simp only [bareKey, KeyState.mk.injEq] at eq blocks ⊢
  simp only [eq, blocks, and_self]
section
variable (h : Alike l l')
include h
theorem box_alike (c : IdealSigner.Call) {F F' : c.Reply × List KeyState → ℝ≥0∞} (le : ∀ a l l', Alike l l' → F (a, l) ≤ F' (a, l')) :
    avg (box G g c l) F ≤ avg (box G g c l') F' := by
  have one {a} : avg (PMF.pure (a, l)) F ≤ avg (PMF.pure (a, l')) F' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  rcases call_cases c with ⟨z, rfl⟩ | ⟨κ, u, b, i, n, rfl, e⟩ | ⟨-, ⟨s, rfl⟩ | ⟨κ, x, rfl, loud⟩⟩
  · exact one
  · rw [box_under, box_under]
    rcases h.get κ with ⟨e, e'⟩ | ⟨k, k', hk, hk', ek, len, sub⟩
    · rw [e, e']; exact one
    obtain ⟨res, -, run⟩ := step_quiet (G := G) (g := g) e k
    rw [hk, hk', Option.elim, Option.elim, show fixed g (IdealSigner.step G.caps (.use u) k) = _ from run _ rfl, ek, run _ len,
      PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    rcases res with _ | y
    · exact le _ _ _ h
    · exact le _ _ _ (h.set κ ⟨rfl, by simp [len], List.append_subset.2 ⟨List.subset_append_left _ _, List.Subset.trans sub (List.subset_append_right _ _)⟩⟩)
  · rw [box_key, box_key, h.length_eq]
    split_ifs
    · rw [Hop.avg_map, Hop.avg_map]
      exact Hop.avg_le_avg fun a _ => le _ _ _ (List.rel_append h (.cons ⟨rfl, rfl, fun _ => id⟩ .nil))
    · exact one
  · rw [box_under, box_under]
    rcases h.get κ with ⟨e, e'⟩ | ⟨k, k', hk, hk', ek, len, sub⟩
    · rw [e, e']; exact one
    have b : bareKey k' = bareKey k := by rw [ek]; rfl
    rw [hk, hk', Option.elim, Option.elim, (step_loud loud k).1, (step_loud loud k').1, b, PMF.map_comp, PMF.map_comp, Hop.avg_map, Hop.avg_map]
    refine Hop.avg_le_avg fun o _ => ?_
    rcases o with _ | y
    · exact le _ _ _ h
    · exact le _ _ _ (h.set κ ⟨by rw [ek]; rfl, len, sub⟩)
theorem law_alike (p : OverIdeal α) {F F' : α × List KeyState → ℝ≥0∞} (le : ∀ a l l', Alike l l' → F (a, l) ≤ F' (a, l')) :
    avg (lawWith (box G g) p l) F ≤ avg (lawWith (box G g) p l') F' := by
  induction p generalizing l l' with
  | ret a => rw [lawWith, lawWith, avg_pure, avg_pure]; exact le _ _ _ h
  | draw q k ih => rw [lawWith, lawWith, avg_bind, avg_bind]; exact Hop.avg_le_avg fun b _ => ih b h
  | ask c k ih => rw [lawWith, lawWith, avg_bind, avg_bind]; exact box_alike h c fun a _ _ e => ih a e
theorem verdict_alike (o : Box.Output) : fixed g (verdict o l) true ≤ fixed g (verdict o l') true := by
  have found (e : ∃ y ∈ o.guesses, ∃ k ∈ l[y.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 y.2) :
      ∃ y ∈ o.guesses, ∃ k ∈ l'[y.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 y.2 := by
    obtain ⟨y, hy, k, hk, x, hx, f⟩ := e
    rcases h.get y.1 with ⟨e, -⟩ | ⟨k₁, k', e, e', ek, -⟩ <;> cases hk.symm.trans e
    exact ⟨y, hy, k', e', x, by rw [ek]; exact hx, f⟩
  have last {b b' : Bool} (e : b = true → b' = true) :
      PMF.pure (b || decide (∃ y ∈ o.guesses, ∃ k ∈ l[y.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 y.2)) true ≤
        PMF.pure (b' || decide (∃ y ∈ o.guesses, ∃ k ∈ l'[y.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 y.2)) true := by
    rw [PMF.pure_apply, PMF.pure_apply]
    split_ifs with p q
    · exact le_rfl
    · refine absurd ?_ q
      simp only [Bool.true_eq, Bool.or_eq_true, decide_eq_true_eq] at p ⊢
      exact p.imp e found
    · exact zero_le
    · exact le_rfl
  unfold verdict
  rcases o.forgery with _ | ⟨κ, m, σ⟩
  · exact last id
  dsimp only
  rcases h.get κ with ⟨e, e'⟩ | ⟨k, k', e, e', ek, -, sub⟩ <;> rw [e, e']
  · exact last id
  rw [ek]
  obtain ⟨a₁, a₂, a₃, a₄, _ | ⟨pk, T⟩, a₆⟩ := k
  · exact last id
  simp only [forges, fixed_bind, fixed_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun ok => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun mu => mul_le_mul' le_rfl (last fun q => ?_))
  rw [decide_eq_true_eq] at q ⊢
  exact ⟨q.1, fun n => q.2 (sub n)⟩
end
/-- The order of the μ plays no part, and fewer μ help the adversary. -/
theorem val_alike {Q σ : Type} {R : Q → Type} (M : Machine R IdealSigner.Call.Reply σ) (fin : α → σ × List KeyState → ℝ≥0∞)
    (mono : ∀ a s l l', Alike l l' → fin a (s, l) ≤ fin a (s, l')) (A : Prog Q R α) (s : σ) (h : Alike l l') :
    Hop.val (beside (box G g) M) fin A (s, l) ≤ Hop.val (beside (box G g) M) fin A (s, l') := by
  induction A generalizing s l l' with
  | ret a => rw [Hop.val_ret, Hop.val_ret]; exact mono _ _ _ _ h
  | draw q k ih => rw [Hop.val_draw, Hop.val_draw]; exact Hop.avg_le_avg fun b _ => ih b s h
  | ask x k ih => rw [val_beside, val_beside]; exact law_alike h _ fun a _ _ e => ih a.1 a.2 e
theorem simWin_alike (o : Win) (z : Stand G) (n : Notes G) (h : Alike l l') : simWin g o (z, n, l) ≤ simWin g o (z, n, l') := by
  unfold simWin
  dsimp only
  split_ifs
  · rw [onBox_eq, onBox_eq]; exact law_alike h _ fun a _ _ e => verdict_alike e a
  · exact le_rfl
end MoulinHelped.Adaptive.More
