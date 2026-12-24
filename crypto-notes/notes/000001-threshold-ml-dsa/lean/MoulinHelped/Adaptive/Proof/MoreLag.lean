import MoulinHelped.Adaptive.Proof.MoreAlike
import MoulinHelped.Adaptive.Proof.MoreLagLoud
/-! # Calls on two states of the ideal signer, of which one lags on some attempts -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l l' l₁ l₁' : List KeyState} {τ : Calls} {S Sp : ℕ → Fin 4 → Prop} {α : Type}

variable {key b m : ℕ} {i : Fin 4} {u : IdealSigner.Use} {c : IdealSigner.Call}
theorem new_zero (c : IdealSigner.Call) : New 0 c := by
  unfold New; split
  exacts [Nat.zero_le _, trivial]
theorem call_frame {a} (h : (a, l₁) ∈ (box G g c l).support) (tame : Tame Sp l) (sub : ∀ b i, S b i → Sp b i) (touch : Touch S c) (new : New m c) :
    Tame Sp l₁ ∧ (∀ key, musAt l key ⊆ musAt l₁ key) ∧ (∀ key b i, ¬ S b i → b < m → tryAt l₁ key b i = tryAt l key b i) ∧
    (∀ key b i, b < m → tryAt (bare l₁) key b i = tryAt (bare l) key b i) ∧
    ∀ key b i, ¬ S b i → ∀ y ∈ tryAt l₁ key b i, y.2.2.2.stage = .made ∨ tryAt l key b i = some y := by
  have same (e : l₁ = l) : Tame Sp l₁ ∧ (∀ key, musAt l key ⊆ musAt l₁ key) ∧ (∀ key b i, ¬ S b i → b < m → tryAt l₁ key b i = tryAt l key b i) ∧
      (∀ key b i, b < m → tryAt (bare l₁) key b i = tryAt (bare l) key b i) ∧
      ∀ key b i, ¬ S b i → ∀ y ∈ tryAt l₁ key b i, y.2.2.2.stage = .made ∨ tryAt l key b i = some y :=
    e ▸ ⟨e ▸ tame, fun _ _ h => h, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ h => .inr h⟩
  rcases call_kinds c with ⟨z, rfl⟩ | ⟨key, u, b, i, n, rfl, e, -, iff⟩ | loud
  · exact same (ora_same h).1
  · rcases act_cases e h with ⟨-, e'⟩ | ⟨y, v, hy, hv, -, rfl⟩
    · exact same e'
    have s := (iff S).1 touch
    have off (key' b' i') (n : ¬ S b' i') : tryAt (putAt l key b i v.2.1 v.2.2) key' b' i' = tryAt l key' b' i' := by
      rw [tryAt_put hy, if_neg fun q : _ ∧ b' = b ∧ i' = i => n (q.2.1 ▸ q.2.2 ▸ s)]
    refine ⟨tame.put hy (act_facts hv).1 (act_facts hv).2.1 (sub _ _ s), fun key' => ?_, fun _ _ _ n _ => off _ _ _ n, fun _ _ _ _ => by rw [bare_put],
      fun _ _ _ n y' hy' => .inr (off _ _ _ n ▸ hy')⟩
    rw [musAt_put hy]
    split_ifs with q
    exacts [q ▸ List.subset_append_right _ _, fun _ h => h]
  · obtain ⟨t₁, mus, fresh⟩ := loud_facts loud tame h
    have old (key b i) (lt : b < m) : tryAt l₁ key b i = tryAt l key b i := (fresh key b i).resolve_right fun q => lt.not_ge (q.2.1 m new)
    refine ⟨t₁, fun key => by rw [mus], fun _ _ _ _ lt => old _ _ _ lt, fun _ _ _ lt => by rw [tryAt_bare, tryAt_bare, old _ _ _ lt],
      fun key b i _ y hy => ?_⟩
    rcases fresh key b i with e | ⟨-, -, y', e, made⟩
    · exact .inr (e ▸ hy)
    · cases e.symm.trans hy; exact .inl made
/-- The cap refuses no call on an attempt that meets Sp. -/
theorem box_free (e : spot u = some (b, i, m)) (tame : Tame Sp l) (few : Few G Sp) (sp : Commits u → Sp b i) :
    box G g (.under key (.use u)) l = PMF.pure (((tryAt l key b i).bind (act g u)).elim (none, l) fun v => (some v.1, putAt l key b i v.2.1 v.2.2)) := by
  rw [box_act e]
  split_ifs with full
  swap
  · rfl
  rcases q : (tryAt l key b i).bind (act g u) with _ | v
  · rfl
  obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.1 q
  exact absurd full.2 (tame.room few hy ((act_facts hv).2.1.1 ((act_facts hv).2.2.2 full.1)) (sp full.1)).not_ge
theorem call_lag {a} (h : (a, l₁) ∈ (box G g c l).support) (lag : Lag S l l') (tame : Tame Sp l) (tame' : Tame Sp l') (few : Few G Sp)
    (sub : ∀ b i, S b i → Sp b i) (touch : Touch S c) : ∃ l₁', (a, l₁') ∈ (box G g c l').support ∧ Lag S l₁ l₁' := by
  rcases call_kinds c with ⟨z, rfl⟩ | ⟨key, u, b, i, n, rfl, e, -, iff⟩ | loud
  · obtain ⟨rfl, h'⟩ := ora_same h
    exact ⟨l', h' l', lag⟩
  · have s := (iff S).1 touch
    rw [box_free e tame few fun _ => sub _ _ s, PMF.mem_support_pure_iff] at h
    simp only [box_free e tame' few fun _ => sub _ _ s, PMF.mem_support_pure_iff, lag.same key b i s]
    rcases q : (tryAt l key b i).bind (act g u) with _ | v <;> rw [q] at h <;> cases h
    · exact ⟨l', rfl, lag⟩
    obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.1 q
    have hy' := (lag.same key b i s).trans hy
    refine ⟨_, rfl, by rw [bare_put, bare_put, lag.bare], fun key' b' i' s' => by rw [tryAt_put hy, tryAt_put hy', lag.same _ _ _ s'], fun key' => ?_⟩
    rw [musAt_put hy, musAt_put hy']
    split_ifs
    exacts [List.append_subset.2 ⟨List.subset_append_left _ _, List.Subset.trans (lag.mus key) (List.subset_append_right _ _)⟩, lag.mus key']
  · have m : (a, bare l₁) ∈ (box G g c (bare l')).support := by
      rw [lag.bare, hush.loud c l loud, PMF.mem_support_map_iff]; exact ⟨_, h, rfl⟩
    rw [hush.loud c l' loud, PMF.mem_support_map_iff] at m
    obtain ⟨⟨a', l₁'⟩, h', e⟩ := m
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    replace e : bare l₁' = bare l₁ := e'
    obtain ⟨-, mus, fresh⟩ := loud_facts loud tame h
    obtain ⟨-, mus', fresh'⟩ := loud_facts loud tame' h'
    refine ⟨l₁', h', e, fun key b i s => ?_, fun key => by rw [mus, mus']; exact lag.mus key⟩
    have eq := congrArg (tryAt · key b i) e
    simp only [tryAt_bare] at eq
    have old := lag.same key b i s
    have back {l : List KeyState} {y : Try} (hy : tryAt l key b i = some y) (made : y.2.2.2.stage = .made) :
        ((tryAt l key b i).map fun y => (y.1, y.2.1, y.2.2.1, { y.2.2.2 with stage := .made })) = tryAt l key b i := by
      rw [hy, Option.map_some, ← made]
    rcases fresh key b i with e₁ | ⟨n₁, -, y, e₁, made⟩ <;> rcases fresh' key b i with e₂ | ⟨n₂, -, y', e₂, made'⟩
    · rw [e₁, e₂, old]
    · rw [e₂, e₁, ← old, n₂] at eq; cases eq
    · rw [e₂, e₁, old, n₁] at eq; cases eq
    · rwa [back e₁ made, back e₂ made'] at eq
/-- Calls keep the invariant, add μ alone, and leave alone the attempts that they do not name. -/
theorem Goes.frame {p : OverIdeal α} {a : α} {m : ℕ} (h : Goes (box G g) p l τ a l₁) (tame : Tame Sp l) (sub : ∀ b i, S b i → Sp b i)
    (calls : ∀ e ∈ τ, Touch S e.1 ∧ New m e.1) : Tame Sp l₁ ∧ (∀ key, musAt l key ⊆ musAt l₁ key) ∧
    (∀ key b i, ¬ S b i → b < m → tryAt l₁ key b i = tryAt l key b i) ∧
    (∀ key b i, b < m → tryAt (bare l₁) key b i = tryAt (bare l) key b i) ∧
    ∀ key b i, ¬ S b i → ∀ y ∈ tryAt l₁ key b i, y.2.2.2.stage = .made ∨ tryAt l key b i = some y := by
  induction h with
  | ret => exact ⟨tame, fun _ _ h => h, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ h => .inr h⟩
  | ask mem _ ih =>
    obtain ⟨t, a1, a2, a3, a4⟩ := call_frame mem tame sub (calls _ List.mem_cons_self).1 (calls _ List.mem_cons_self).2
    obtain ⟨t', b1, b2, b3, b4⟩ := ih t fun e he => calls e (List.mem_cons_of_mem _ he)
    exact ⟨t', fun key => List.Subset.trans (a1 key) (b1 key), fun key b i n lt => (b2 key b i n lt).trans (a2 key b i n lt),
      fun key b i lt => (b3 key b i lt).trans (a3 key b i lt), fun key b i n y hy => (b4 key b i n y hy).elim .inl (a4 key b i n y)⟩
/-- A program that names no attempt outside S runs on the lagging state as on the other one. -/
theorem Goes.lag {p : OverIdeal α} {a : α} (h : Goes (box G g) p l τ a l₁) (lag : Lag S l l') (tame : Tame Sp l) (tame' : Tame Sp l') (few : Few G Sp)
    (sub : ∀ b i, S b i → Sp b i) (calls : ∀ e ∈ τ, Touch S e.1) :
    ∃ τ' l₁', Goes (box G g) p l' τ' a l₁' ∧ seen τ' = seen τ ∧ τ'.map (·.1) = τ.map (·.1) ∧ Lag S l₁ l₁' := by
  induction h generalizing l' with
  | ret => exact ⟨[], l', .ret _ _, rfl, rfl, lag⟩
  | @ask c k l a l₂ τ b l₃ mem _ ih =>
    have touch := calls _ List.mem_cons_self
    obtain ⟨l₂', mem', lag'⟩ := call_lag mem lag tame tame' few sub touch
    obtain ⟨τ', l₃', go, e, e', last⟩ := ih lag' (call_frame mem tame sub touch (new_zero c)).1 (call_frame mem' tame' sub touch (new_zero c)).1
      fun e he => calls e (List.mem_cons_of_mem _ he)
    refine ⟨_, l₃', .ask mem' go, ?_, by simp only [List.map_cons, e'], last⟩
    simp only [seen, Talk.seen, List.filter_cons] at e ⊢
    split_ifs
    · simp only [List.map_cons, e, lag'.bare]
    · exact e
theorem goes_loop {β : Type} : ∀ (n : ℕ) (f : Fin n → OverIdeal β) (P : ℕ → List KeyState → Prop) (v : Fin n → β) (l : List KeyState), P 0 l →
    (∀ (i : Fin n) l, P i l → ∃ τ l', Goes (box G g) (f i) l τ (v i) l' ∧ seen τ = [] ∧ P (i + 1) l') →
    ∃ τ l', Goes (box G g) (each n f) l τ v l' ∧ seen τ = [] ∧ P n l'
  | 0, _, _, v, l, h, _ => ⟨[], l, goes_pure.2 ⟨rfl, Subsingleton.elim _ _, rfl⟩, rfl, h⟩
  | n + 1, f, P, v, l, h, s => by
    obtain ⟨τ₁, l₁, g₁, e₁, h₁⟩ := s 0 l h
    obtain ⟨τ₂, l₂, g₂, e₂, h₂⟩ := goes_loop n (fun i => f i.succ) (fun m => P (m + 1)) (fun i => v i.succ) l₁ h₁ fun i => s i.succ
    refine ⟨τ₁ ++ (τ₂ ++ []), l₂, ?_, by rw [List.append_nil, seen, Talk.seen_append, show Talk.seen Quiet bare τ₁ = [] from e₁]; exact e₂, h₂⟩
    simp only [each]
    exact g₁.bind (g₂.bind (goes_pure.2 ⟨rfl, (Fin.cons_self_tail v).symm, rfl⟩))
theorem Goes.cast {p : OverIdeal α} {a a' : α} (h : Goes (box G g) p l τ a l₁) (e : a' = a) : Goes (box G g) p l τ a' l₁ := e ▸ h
theorem use_eval (e : spot u = some (b, i, m)) (tame : Tame Sp l) (few : Few G Sp) (sp : Commits u → Sp b i) :
    ∃ τ, Goes (box G g) (under key (.use u)) l τ (((tryAt l key b i).bind (act g u)).map (·.1))
      (((tryAt l key b i).bind (act g u)).elim l fun v => putAt l key b i v.2.1 v.2.2) ∧ seen τ = [] := by
  refine ⟨_, goes_call.2 ⟨rfl, ?_⟩, ?_⟩
  · rw [box_free e tame few sp, PMF.mem_support_pure_iff]
    cases (tryAt l key b i).bind (act g u) <;> rfl
  · have : Quiet (.under key (.use u)) := by cases u <;> first | trivial | cases e
    simp [seen, Talk.seen, this]
/-- The call for one attempt. -/
def branch (key : KeyInfo) (a : OnlineRun G) (req : List ℕ × Bytes) (σ : OutputShares) (x : Step) (M : Mat) (τ : Fin 32) : OverIdeal OutputShares :=
  let b := 8 * a.own.1 + τ / 4; let i := Fin.ofNat 4 τ
  match x with
    | .w A img => if τ.val ∈ req.1 then (·.elim 0 fun w => Pi.single (.nonce τ) (ofQ (flat (0, w)))) <$>
        under key.keyNo (.use (.commit b i req.2 (imageOf A (fun n => (σ (.nonce τ) n).2) + img τ))) else pure 0
    | .testValue c => (c τ).elim (pure 0) fun c => (·.elim 0 fun testVal => Pi.single (.noise τ) (ofP (Pi.single 0 testVal))) <$>
        under key.keyNo (.use (.test b i c))
    | .accept testVal => (testVal τ).elim (pure 0) fun testVal => (·.join.elim 0 fun z => Pi.single (.nonce τ) (ofQ (flat (z, -M.app z))) +
        ((List.range 120).find? (Admitted a.transcript.task.row testVal ·)).elim 0 fun n => Pi.single (.noise τ) (ofP (Pi.single (1 + n) 1))) <$>
        under key.keyNo (.use (.release b i))
    | _ => pure (0 : OutputShares)
theorem step_branch (key : KeyInfo) (a : OnlineRun G) (req : List ℕ × Bytes) (σ : OutputShares) (x : Step) (M : Mat) :
    Sim.step key a req σ x M = each 32 (branch key a req σ x M) >>= fun v => pure (∑ τ, v τ) := rfl
theorem branch_eval (key : KeyInfo) (a : OnlineRun G) (req : List ℕ × Bytes) (σ : OutputShares) (x : Step) (M : Mat) (k : Fin 32) (tame : Tame Sp l)
    (few : Few G Sp) (sp : k.val ∈ req.1 → Sp (8 * a.own.1 + k / 4) (.ofNat 4 k)) :
    let b := 8 * a.own.1 + k / 4; let i := Fin.ofNat 4 k; let o := tryAt l key.keyNo b i; let f := one g a.transcript.task.row M req σ k x
    let W (y : Try) := (∃ A img, x = .w A img) ∧ k.val ∈ req.1 ∧ y.2.2.2.stage = .made
    ∃ τ l₁, Goes (box G g) (branch key a req σ x M k) l τ ((o.map f).elim 0 (·.1)) l₁ ∧ seen τ = [] ∧
      (l₁ = l ∧ (o.map f).map (·.2) = o ∧ (∀ y ∈ o, ¬ W y) ∨ ∃ y st mu, o = some y ∧ l₁ = putAt l key.keyNo b i st mu ∧
        (f y).2 = (y.1, y.2.1, y.2.2.1, { y.2.2.2 with stage := st }) ∧ st ≠ .made ∧ (mu.isSome ↔ y.2.2.2.stage = .made) ∧ Sp b i ∧
        ∀ μ, μ ∈ mu.toList ↔ W y ∧ μ = Up.Table.mu g y.2.2.1 req.2) := by
  intro b i o f W
  have idle (h : ∀ y ∈ o, f y = (0, y) ∧ ¬ W y) {p : OverIdeal OutputShares} {τ} (go : Goes (box G g) p l τ 0 l) (e : seen τ = []) :
      ∃ τ l₁, Goes (box G g) p l τ ((o.map f).elim 0 (·.1)) l₁ ∧ seen τ = [] ∧
      (l₁ = l ∧ (o.map f).map (·.2) = o ∧ (∀ y ∈ o, ¬ W y) ∨ ∃ y st mu, o = some y ∧ l₁ = putAt l key.keyNo b i st mu ∧
        (f y).2 = (y.1, y.2.1, y.2.2.1, { y.2.2.2 with stage := st }) ∧ st ≠ .made ∧ (mu.isSome ↔ y.2.2.2.stage = .made) ∧ Sp b i ∧
        ∀ μ, μ ∈ mu.toList ↔ W y ∧ μ = Up.Table.mu g y.2.2.1 req.2) := by
    refine ⟨τ, l, ?_, e, .inl ⟨rfl, ?_, fun y hy => (h y hy).2⟩⟩ <;> rcases q : o with _ | y
    · exact go
    · rw [Option.map_some, (h y q).1]; exact go
    · rfl
    · rw [Option.map_some, (h y q).1]; rfl
  have spent (y) (hy : o = some y) (ne : y.2.2.2.stage ≠ .made) : Sp b i := tame.spent _ _ _ y hy ne
  cases x with
  | other | commit | release | tag => exact idle (fun y _ => ⟨rfl, fun w => by obtain ⟨_, _, e⟩ := w.1; cases e⟩) (.ret _ _) rfl
  | w A img =>
    by_cases n : k.val ∈ req.1
    swap
    · refine idle (fun y _ => ⟨?_, fun w => n w.2.1⟩) (by rw [branch, if_neg n]; exact .ret _ _) rfl
      obtain ⟨r, s, pk, x, gn, gr, a', d, y, st⟩ := y
      cases st <;> simp only [f, one, if_neg n]
    obtain ⟨τ, go, e⟩ := use_eval (g := g) (key := key.keyNo) (u := .commit b i req.2 (imageOf A (fun n => (σ (.nonce k) n).2) + img k)) rfl tame few fun _ => sp n
    have go' := go.map (·.elim 0 fun w => (Pi.single (.nonce k) (ofQ (flat (0, w))) : OutputShares))
    rw [branch, if_pos n]
    change Goes _ _ _ _ (Option.elim (Option.map _ (o.bind _)) _ _) (Option.elim (o.bind _) _ _) at go'
    rcases q : o with _ | ⟨r, s, pk, x, gn, gr, a', d, y, st⟩ <;> rw [q] at go'
    · exact q ▸ idle (by simp [q]) go' e
    cases st
    case made =>
      simp only [Option.bind_some, act, Option.map_some, Option.elim_some] at go'
      exact ⟨τ, _, go'.cast (by simp only [f, one, if_pos n, Option.map_some, Option.elim_some]), e,
        .inr ⟨_, _, _, rfl, rfl, by simp only [f, one, if_pos n], nofun, by simp, sp n, fun μ => by simp [W, n]⟩⟩
    all_goals exact q ▸ idle (fun y hy => by cases q.symm.trans hy; exact ⟨rfl, fun w => by cases w.2.2⟩) go' e
  | testValue c =>
    have nw (y) : ¬ W y := fun w => by obtain ⟨_, _, e⟩ := w.1; cases e
    rcases n : c k with _ | c'
    · refine idle (fun y _ => ⟨?_, nw y⟩) (by simp only [branch, n]; exact .ret _ _) rfl
      obtain ⟨r, s, pk, x, gn, gr, a', d, y, st⟩ := y
      cases st <;> simp only [f, one, n, Option.elim_none]
    obtain ⟨τ, go, e⟩ := use_eval (g := g) (key := key.keyNo) (u := .test b i c') rfl tame few False.elim
    have go' := go.map (·.elim 0 fun v => (Pi.single (.noise k) (ofP (Pi.single 0 v)) : OutputShares))
    simp only [branch, n, Option.elim_some]
    change Goes _ _ _ _ (Option.elim (Option.map _ (o.bind _)) _ _) (Option.elim (o.bind _) _ _) at go'
    rcases q : o with _ | ⟨r, s, pk, x, gn, gr, a', d, y, st⟩ <;> rw [q] at go'
    · exact q ▸ idle (by simp [q]) go' e
    cases st
    case opened =>
      simp only [Option.bind_some, act, Option.map_some, Option.elim_some] at go'
      exact ⟨τ, _, go'.cast (by simp only [f, one, n, Option.map_some, Option.elim_some]), e,
        .inr ⟨_, _, _, rfl, rfl, by simp only [f, one, n, Option.elim_some], nofun, by simp, spent _ q nofun, fun μ => by simp [nw]⟩⟩
    all_goals exact q ▸ idle (fun y hy => by cases q.symm.trans hy; exact ⟨rfl, nw _⟩) go' e
  | accept tv =>
    have nw (y) : ¬ W y := fun w => by obtain ⟨_, _, e⟩ := w.1; cases e
    rcases n : tv k with _ | v
    · refine idle (fun y _ => ⟨?_, nw y⟩) (by simp only [branch, n]; exact .ret _ _) rfl
      obtain ⟨r, s, pk, x, gn, gr, a', d, y, st⟩ := y
      rcases st with _ | _ | ⟨_, _, _ | _, _⟩ | _ <;> simp only [f, one, n, Option.elim_none]
    obtain ⟨τ, go, e⟩ := use_eval (g := g) (key := key.keyNo) (u := .release b i) rfl tame few False.elim
    have go' := go.map (·.join.elim 0 fun z => (Pi.single (.nonce k) (ofQ (flat (z, -M.app z))) +
      ((List.range 120).find? (Admitted a.transcript.task.row v ·)).elim 0 fun n => Pi.single (.noise k) (ofP (Pi.single (1 + n) 1)) : OutputShares))
    simp only [branch, n, Option.elim_some]
    change Goes _ _ _ _ (Option.elim (Option.join (Option.map _ (o.bind _))) _ _) (Option.elim (o.bind _) _ _) at go'
    rcases q : o with _ | ⟨r, s, pk, x, gn, gr, a', d, y, st⟩ <;> rw [q] at go'
    · exact q ▸ idle (by simp [q]) go' e
    rcases st with _ | _ | ⟨mu, w, _ | p, c, t⟩ | _
    case gated.some =>
      by_cases pc : p.c = c
      · simp only [Option.bind_some, act, if_pos pc, Option.map_some, Option.join_some, Option.elim_some] at go'
        refine ⟨τ, _, ?_, e, .inr ⟨_, .done, none, rfl, rfl, by simp only [f, one, n, Option.elim_some, if_pos pc], nofun, by simp,
          spent _ q nofun, fun μ => by simp [nw]⟩⟩
        simp only [f, one, n, Option.map_some, Option.elim_some, if_pos pc]
        split_ifs at go' ⊢ <;> exact go'
      · simp only [Option.bind_some, act, if_neg pc] at go'
        exact q ▸ idle (fun y hy => by cases q.symm.trans hy; exact ⟨by simp only [f, one, n, Option.elim_some, if_neg pc], nw _⟩) go' e
    all_goals exact q ▸ idle (fun y hy => by cases q.symm.trans hy; exact ⟨rfl, nw _⟩) go' e
/-- The calls before a step, attempt by attempt. -/
theorem step_eval (key : KeyInfo) (a : OnlineRun G) (req : List ℕ × Bytes) (σ : OutputShares) (x : Step) (M : Mat) (tame : Tame Sp l) (few : Few G Sp)
    (sp : ∀ k ∈ req.1, k < 32 → Sp (8 * a.own.1 + k / 4) (.ofNat 4 k)) :
    let f (k : ℕ) := (tryAt l key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k)).map (one g a.transcript.task.row M req σ k x)
    ∃ τ l₁, Goes (box G g) (Sim.step key a req σ x M) l τ (∑ k : Fin 32, (f k).elim 0 (·.1)) l₁ ∧ seen τ = [] ∧ Tame Sp l₁ ∧ bare l₁ = bare l ∧
      (∀ k < 32, tryAt l₁ key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k) = (f k).map (·.2)) ∧
      (∀ key' b i, key' ≠ key.keyNo ∨ b / 8 ≠ a.own.1 → tryAt l₁ key' b i = tryAt l key' b i) ∧
      ∀ key' mu, mu ∈ musAt l₁ key' ↔ mu ∈ musAt l key' ∨ key' = key.keyNo ∧ (∃ A img, x = .w A img) ∧ ∃ k ∈ req.1, k < 32 ∧
        ∃ y ∈ tryAt l key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k), y.2.2.2.stage = .made ∧ mu = Up.Table.mu g y.2.2.1 req.2 := by
  intro f
  let P (m : ℕ) (l₁ : List KeyState) : Prop := Tame Sp l₁ ∧ bare l₁ = bare l ∧
    (∀ k < 32, tryAt l₁ key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k) =
      if k < m then (f k).map (·.2) else tryAt l key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k)) ∧
    (∀ key' b i, key' ≠ key.keyNo ∨ b / 8 ≠ a.own.1 → tryAt l₁ key' b i = tryAt l key' b i) ∧
    ∀ key' mu, mu ∈ musAt l₁ key' ↔ mu ∈ musAt l key' ∨ key' = key.keyNo ∧ (∃ A img, x = .w A img) ∧ ∃ k ∈ req.1, k < m ∧
      ∃ y ∈ tryAt l key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k), y.2.2.2.stage = .made ∧ mu = Up.Table.mu g y.2.2.1 req.2
  suffices step : ∀ (k : Fin 32) l₂, P k l₂ → ∃ τ l', Goes (box G g) (branch key a req σ x M k) l₂ τ ((f k).elim 0 (·.1)) l' ∧ seen τ = [] ∧ P (k + 1) l' by
    obtain ⟨τ, l₁, go, e, t, br, at', off, mus⟩ := goes_loop (g := g) 32 (branch key a req σ x M) P (fun k => (f k).elim 0 (·.1)) l
      ⟨tame, rfl, fun _ _ => (if_neg (Nat.not_lt_zero _)).symm, fun _ _ _ _ => rfl, fun _ _ => by simp⟩ step
    exact ⟨τ ++ [], l₁, step_branch key a req σ x M ▸ go.bind (.ret _ _), by rwa [List.append_nil], t, br,
      fun k lt => (at' k lt).trans (if_pos lt), off, mus⟩
  rintro k l₂ ⟨t, br, at', off, mus⟩
  have now := (at' k k.2).trans (if_neg (lt_irrefl _))
  obtain ⟨τ, l₃, go, e, h⟩ := branch_eval (g := g) key a req σ x M k t few fun h => sp k h k.2
  rw [now] at go h
  refine ⟨τ, l₃, go, e, ?_⟩
  have split (p : ℕ → Prop) : (∃ n ∈ req.1, n < k + 1 ∧ p n) ↔ (∃ n ∈ req.1, n < k ∧ p n) ∨ k.val ∈ req.1 ∧ p k :=
    ⟨fun ⟨n, hn, lt, h⟩ => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (fun q => .inl ⟨n, hn, q, h⟩) fun q => .inr (q ▸ ⟨hn, h⟩),
      fun h => h.elim (fun ⟨n, hn, lt, h⟩ => ⟨n, hn, Nat.lt_succ_of_lt lt, h⟩) fun h => ⟨k, h.1, Nat.lt_succ_self _, h.2⟩⟩
  rcases h with ⟨rfl, same, idle⟩ | ⟨y, st, mu, hy, rfl, fy, ne, spends, s, mem⟩
  · refine ⟨t, br, fun n lt => ?_, off, fun key' μ => ?_⟩
    · by_cases q : n = k
      · rw [q, now, if_pos (Nat.lt_succ_self _)]; exact same.symm
      · rw [at' n lt]; exact if_congr (by omega) rfl rfl
    · rw [mus, split]
      refine or_congr_right (and_congr_right fun _ => and_congr_right fun w => ⟨.inl, fun h => h.resolve_right ?_⟩)
      rintro ⟨hk, y, hy, made, -⟩
      exact idle y hy ⟨w, hk, made⟩
  have hy₂ := now.trans hy
  refine ⟨t.put hy₂ ne spends s, bare_put.trans br, fun n lt => ?_, fun key' b i h => ?_, fun key' μ => ?_⟩
  · rw [tryAt_put hy₂]
    by_cases q : n = k
    · rw [q, if_pos ⟨rfl, rfl, rfl⟩, if_pos (Nat.lt_succ_self _)]
      simp only [f, hy, Option.map_some, fy]
    · rw [if_neg, at' n lt]
      · exact if_congr (by omega) rfl rfl
      rintro ⟨-, e₁, e₂⟩
      have := congrArg Fin.val e₂
      simp only [Fin.val_ofNat] at this
      omega
  · rw [tryAt_put hy₂, if_neg, off key' b i h]
    rintro ⟨rfl, rfl, -⟩
    have := k.2
    rcases h with h | h
    exacts [h rfl, h (by omega)]
  · rw [musAt_put hy₂, split]
    split_ifs with q
    · subst q
      rw [List.mem_append, mem, mus, hy]
      simp only [true_and, Option.mem_def, Option.some.injEq, exists_eq_left']
      exact ⟨fun h => h.elim (fun ⟨⟨w, hk, made⟩, e⟩ => .inr ⟨w, .inr ⟨hk, made, e⟩⟩) (Or.imp_right (And.imp_right .inl)),
        fun h => h.elim (.inr ∘ .inl) fun ⟨w, h⟩ => h.elim (fun h => .inr (.inr ⟨w, h⟩)) fun ⟨hk, made, e⟩ => .inl ⟨⟨w, hk, made⟩, e⟩⟩
    · rw [mus]; simp only [q, false_and]
end MoulinHelped.Adaptive.More
