import Sylvanite.Proof.Math.Uc.RefuseT13Inv
/-! Each step of the bookkeeper keeps the invariant. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.T13
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A}
variable {T : Tools Q A F Leak} {s : Desk Q O F × Wd S}

theorem lookup_zip {i : ℕ} {t : Bytes} {xs ys : List Bytes} (h : ys.length = xs.length) (w) : ∀ x ∈ xs,
    (((xs.zip ys).map (fun xy => ((i, t, xy.1), xy.2)) ++ w).lookup (i, t, x)).isSome := fun x hx => by
  rw [List.lookup_isSome_iff]
  rw [← List.map_fst_zip (l₂ := ys) h.ge] at hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩), by simp⟩

theorem paid_some {i t e} : paid i t (some e) = decide ((e.i, e.tag) = (i, t) ∧ e.honest.isSome) := rfl

theorem Cnt.finish {b : BV F} (h : Cnt P bytes H b (view s)) (hs : b.short = none) {j j' i : ℕ} {r t req resp o}
    (hj : b.fs[j]? = some (some (r, t, req))) (hn : b.number[j]? = some (some j'))
    (hi : b.keys[i]? = some (some r)) (hd : Does H P bytes T (.finish j' resp) s o)
    {tk : ℕ → Bytes → ℕ} {sh} (ht : (tk = b.tickets ∧ sh = none) ∨
      ((∃ d ∈ o.1.2, ∀ δ ∈ d, δ = 1) ∧ ¬ Served S b.answers (i, t, S.reqId req) ∧
        ((sh = none ∧ ∀ k u, k ∉ b.corrupt → b.tickets k u ≤ tk k u + if (i, t) = (k, u) then S.nOut else 0) ∨
          (tk = b.tickets ∧ sh = some (i, t) ∧ i ∉ b.corrupt ∧ b.tickets i t < S.nOut)))) :
    Cnt P bytes H { b with tickets := tk, short := sh } (view o.2) := by
  obtain ⟨-, j'', a, c⟩ := h.sess j r t req hj
  cases hn.symm.trans a
  obtain ⟨pk, xs, c⟩ := c i hi
  obtain ⟨x, hx, c⟩ := mem_of_cores c
  simp only [core, Prod.mk.injEq] at c
  obtain ⟨rfl, -, rfl, rfl, -⟩ := c
  have xm := List.mem_of_getElem? hx
  rcases does_finish hd (h.len₂) with ⟨z, e⟩ | ⟨y, hy, z⟩
  · rcases ht with ⟨rfl, rfl⟩ | ⟨⟨d, g, -⟩, -⟩
    · rw [e, ← hs]; exact h
    · simp [z] at g
  cases hx.symm.trans hy
  have same : tk = b.tickets → sh = none → Cnt P bytes H { b with tickets := tk, short := sh }
      { view s with sessions := (view s).sessions.set j' (some { x with done := true }) } := by
    rintro rfl rfl
    exact h.close (won := []) hx rfl rfl id (by simp) (h.forged x xm) (fun _ => id) (h.honest x xm)
      fun k u N e => ⟨fun g => by
        have := h.count k u g
        rwa [show N = _ from Nat.add_right_cancel e], nofun⟩
  rcases z with ⟨z, e⟩ | ⟨z, ys, l, vl, e⟩ | ⟨z, g, e⟩
  · rw [e]
    rcases ht with ⟨c, c'⟩ | ⟨⟨d, g, -⟩, g', -⟩
    · exact same c c'
    · exact absurd (h.waiting x xm (z.resolve_left (by simp [show o.1.2 = _ from g])).1
        (z.resolve_left (by simp [show o.1.2 = _ from g])).2) g'
  · rw [e]
    refine h.close hx rfl rfl (fun _ => rfl) (fun a ha => ?_) (fun _ => ⟨rfl, lookup_zip l _⟩) (fun _ => id)
      (fun c => absurd rfl c) fun k u N e => ?_
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      exact vl a ha'
    rw [paid_some, paid_some, z] at e
    simp only [Option.isSome_none, Option.isSome_some, and_true,
      Bool.false_eq_true, and_false, decide_false, if_false, add_zero, decide_eq_true_eq] at e
    have c := h.count k u
    subst e
    rcases ht with ⟨rfl, rfl⟩ | ⟨-, -, ⟨rfl, g⟩ | ⟨rfl, rfl, g, g'⟩⟩
    · exact ⟨fun y => by have := c y; rw [Nat.mul_add]; omega, nofun⟩
    · refine ⟨fun y => ?_, nofun⟩
      have := c y; have := g k u y
      rw [Nat.mul_add]; split_ifs at * <;> omega
    · refine ⟨fun y => by have := c y; rw [Nat.mul_add]; omega, fun y => ?_⟩
      cases y
      have := c g
      rw [if_pos rfl, Nat.mul_add]
      exact ⟨g, by omega⟩
  · obtain ⟨rfl, rfl⟩ : tk = b.tickets ∧ sh = none := ht.resolve_right fun ⟨⟨d, c, c'⟩, _⟩ => by
      obtain ⟨δ, y, y'⟩ := g d c
      exact y' (c' δ y)
    rcases e with e | ⟨a, sk, pk, l, k, m, e⟩
    · rw [e]; exact same rfl rfl
    rw [e]
    have nf : ¬ x.forged := fun f => by simpa [z] using (h.forged x xm f).1
    refine h.close (won := []) (e' := { x with honest := a, done := true }) hx rfl rfl id (by simp)
      (fun f => absurd f nf) (fun p hp => ?_) (fun _ c hc => ⟨?_, sk, pk, _, l, k, rfl, by cases hc; exact m⟩)
      fun k u N e => ⟨fun y => ?_, nofun⟩
    · simp only [View.answer]; split_ifs <;> simp [hp]
    · simp only [View.answer]; split_ifs <;> simp [*]
    rw [paid_some, paid_some, z] at e
    simp only [Option.isSome_none, Option.isSome_some, and_true,
      Bool.false_eq_true, and_false, decide_false, if_false, add_zero, decide_eq_true_eq] at e
    have c := h.count k u y
    subst e
    simp only [View.answer, Nat.mul_add]
    split_ifs with c₁ c₂ c₂
    · omega
    · exact absurd c₁.2.symm c₂
    all_goals omega

theorem run_ite {G σ α : Type} {RG : G → Type} {h : ∀ q, σ → Comp Q (fun _ => A) (RG q × σ)} {c : Prop}
    [Decidable c] {a b : (Rom Q A).Adv G RG α} {s o} (e : Run H h (if c then a else b) s o) :
    Run H h a s o ∨ Run H h b s o := by
  split at e
  exacts [.inl e, .inr e]

theorem search_view {p r g l a s'} (h : Run H (opH P bytes T) (search p r g l) s (a, s')) :
    view s' = view s := by
  induction l generalizing s with
  | nil => cases run_pure.1 h; rfl
  | cons x l ih =>
    obtain ⟨c, s₁, m, h⟩ := run_bind.1 h
    have := (does_test m).1
    split at h
    · cases run_pure.1 h; exact this
    · exact (ih h).trans this

/-- The step changes nothing that the count depends on. -/
def Quiet (b : Books F) (s : Desk Q O F × Wd S) (b' : Books F) (s' : Desk Q O F × Wd S) : Prop :=
  bv b' = bv b ∧ view s' = view s

theorem bookOut_quiet {n p r δ b y b' s'} (h : Run H (opH P bytes T) (bookOut P bytes n p r δ b) s ((y, b'), s')) :
    Quiet b s b' s' := by
  have file : ∀ {n c s}, Run H (opH P bytes T) ((fun y => (bytes y, c)) <$> op (.out p δ n)) s ((y, b'), s') →
      b' = c ∧ view s' = view s := fun h => by
    obtain ⟨a, m, e⟩ := run_map.1 h
    exact ⟨(Prod.mk.inj e).2.symm, does_out m⟩
  unfold bookOut at h
  dsimp only at h
  split_ifs at h
  · obtain ⟨rfl, e⟩ := file h; exact ⟨rfl, e⟩
  · split at h <;> (obtain ⟨rfl, e⟩ := file h; exact ⟨rfl, e⟩)
  · obtain ⟨rfl, e⟩ := file h; exact ⟨rfl, e⟩
  · obtain ⟨a, s₁, m, h⟩ := run_bind.1 h
    split at h <;> (obtain ⟨rfl, e⟩ := file h; exact ⟨rfl, e.trans (search_view m)⟩)

theorem bookOuts_quiet {n i r t l b o s'} (h : Run H (opH P bytes T) (bookOuts P bytes n i r t l b) s (o, s')) :
    Quiet b s o.2 s' := by
  induction l generalizing b s o with
  | nil => cases run_pure.1 h; exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨⟨y, c⟩, s₁, m, h⟩ := run_bind.1 h
    obtain ⟨a, h, rfl⟩ := run_map.1 h
    exact ⟨(ih h).1.trans (bookOut_quiet m).1, (ih h).2.trans (bookOut_quiet m).2⟩

theorem bookValue_quiet {i r t x b o s'} (h : Run H (opH P bytes T) (bookValue P bytes i r t x b) s (o, s')) :
    Quiet b s o.2 s' := by
  obtain ⟨⟨l, ok⟩, s₁, m, e⟩ := run_bind.1 h
  obtain rfl : s₁ = s := (run_pub.1 m).2
  dsimp only at e
  split at e
  · obtain ⟨a, e, rfl⟩ := run_map.1 e
    exact bookOut_quiet e
  · cases run_pure.1 e; exact ⟨rfl, rfl⟩

theorem key_of_owner {f : Fn} {r i} (h : f.owner r = some i) : f.keys[i]? = some (some r) := by
  obtain ⟨a, b, -⟩ := List.idxOf?_eq_some_iff.1 h
  exact List.getElem?_eq_some_iff.2 ⟨a, b⟩

theorem spend_some {f g : Fn} {i t n} (h : f.spend i t n = some g) : g = { f with tickets := g.tickets } ∧
    ∀ j u, f.tickets j u ≤ g.tickets j u + if (i, t) = (j, u) then n else 0 := by
  unfold Fn.spend at h
  split_ifs at h with c c' <;> cases h
  · exact ⟨rfl, fun _ _ => Nat.le_add_right ..⟩
  · refine ⟨rfl, fun j u => ?_⟩
    by_cases e : (j, u) = (i, t)
    · simp only [e, if_true]; omega
    · simp [e, Ne.symm e]

theorem spend_none {f : Fn} {i t n} (h : f.spend i t n = none) : i ∉ f.corrupt ∧ f.tickets i t < n := by
  unfold Fn.spend at h
  split_ifs at h with c c'
  exact ⟨c, c'⟩

theorem served_iff {f : Fn} {i t p} : f.served S.reqId i t p ↔ Served S f.answers (i, t, p) := by
  simp [Fn.served, Served]

variable (P bytes H) in
/-- The forger gave up with no ticket missing, or the invariant holds. -/
def Top (b : Books F) (s : Desk Q O F × Wd S) : Prop :=
  (b.dead ∧ b.short = none) ∨ Cnt P bytes H (bv b) (view s)

variable {b : Books F} (h : Cnt P bytes H (bv b) (view s)) (hs : b.short = none)
include h

theorem Quiet.top {b' s'} (q : Quiet b s b' s') : Top P bytes H b' s' := .inr (q.1 ▸ q.2 ▸ h)

include hs in
theorem top_hash {q o} (e : Run H (opH P bytes T) (bookHash P q b) s o) : Top P bytes H o.1.2 o.2 := by
  have pb : Run H (opH P bytes T) ((·, b) <$> pub (ask q)) s o → Top P bytes H o.1.2 o.2 := fun e => by
    obtain ⟨a, m, e⟩ := run_map.1 e
    exact .inr (by rw [← e, (run_pub.1 m).2]; exact h)
  unfold bookHash at e
  split at e
  swap
  · exact pb e
  rename_i r t x v _
  split at e
  swap
  · exact pb e
  rename_i i hi
  obtain ⟨c, s₁, m, e⟩ := run_bind.1 e
  obtain ⟨v₁, v₂⟩ := does_test m
  split at e
  · rename_i hc
    obtain ⟨a, m', e⟩ := run_map.1 e
    refine .inr ?_
    rw [← e, (does_last m').trans v₁]
    dsimp only
    split
    · exact h
    rename_i hk
    split
    · rename_i f hf
      obtain ⟨e₁, e₂⟩ := spend_some hf
      rw [e₁]
      exact h.found (sh := b.short) (Option.not_isSome_iff_eq_none.1 hk) (key_of_owner hi) (v₂ hc) (fun j u _ => e₂ j u)
        fun j u z => nomatch hs.symm.trans z
    · rename_i hf
      exact h.found (tk := b.f.tickets) (Option.not_isSome_iff_eq_none.1 hk) (key_of_owner hi) (v₂ hc)
        (fun _ _ _ => Nat.le_add_right ..) fun j u z => by cases z; exact ⟨rfl, spend_none hf⟩
  · obtain ⟨δ, s₂, m₂, e⟩ := run_bind.1 e
    obtain ⟨a, m', e⟩ := run_map.1 e
    refine .inr ?_
    rw [← e, ((does_last m').trans (search_view m₂)).trans v₁]
    exact h

omit h in
theorem grant_eq (f : Fn) (n i t req) : f.grant S.reqId n i t req =
      { f with tickets := (f.grant S.reqId n i t req).tickets } ∧
    (∀ j u, f.tickets j u ≤ (f.grant S.reqId n i t req).tickets j u) ∧
    (f.served S.reqId i t (S.reqId req) ∨ (∃ r, f.keys[i]? = some (some r) ∧
      f.started S.reqId r t (S.reqId req)) ∨ f.tickets i t + n ≤ (f.grant S.reqId n i t req).tickets i t) := by
  unfold Fn.grant
  split_ifs with c
  · refine ⟨rfl, fun _ _ => le_rfl, (Bool.or_eq_true_iff.1 c).imp_right fun c => .inl ?_⟩
    obtain ⟨r, a, b⟩ := (Option.any_eq_true ..).1 c
    exact ⟨r, Option.join_eq_some_iff.1 a, b⟩
  · exact ⟨rfl, fun _ _ => Nat.le_add_right .., .inr (.inr (by simp))⟩

omit h in
theorem bv_close {j : ℕ} {e : Session} (he : b.f.sessions[j]? = some (some e)) :
    bv { b with f.sessions := b.f.sessions.set j (some { e with isOpen := false }) } = bv b := by
  simp only [bv, BV.mk.injEq, true_and, and_true, List.map_set]
  obtain ⟨a, z⟩ := List.getElem?_eq_some_iff.1 he
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_set]
  split_ifs with c c'
  · subst c; simp [he]
  · simp at c'; omega
  · rfl

omit h in
theorem Cnt.top {a : Type} {x : a} {o : (a × Books F) × _} (h : Cnt P bytes H (bv b) (view s))
    (e : o = ((x, b), s)) : Top P bytes H o.1.2 o.2 := .inr (by subst e; exact h)

variable (hL : Laws U bytes H) {free : Q → Prop} {lim : ℕ∞} {n m : ℕ}
include hs hL

theorem top_hash' {q hq} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.hash q hq) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  obtain ⟨a, m, e⟩ := run_map.1 e
  exact .inr (by rw [← e, (run_pub.1 m).2]; exact h)

theorem top_key' {src} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.key src) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  obtain ⟨r, s₁, m₁, e⟩ := run_bind.1 e
  obtain ⟨k, ms, v₁, hm, hr, mk⟩ := does_key hL m₁ h.masters
  dsimp only at v₁ hr
  rcases k with _ | ⟨sk, pk⟩ <;> simp only [hr, Option.map_none, Option.map_some] at e
  · cases run_pure.1 e
    exact .inr (v₁ ▸ h.key (k := none) (o := none) hm h.loads (fun _ _ => id) nofun)
  obtain ⟨_, s₂, m₂, e⟩ := run_bind.1 e
  cases run_pure.1 e
  obtain ⟨ck, v₂, hc⟩ := does_load m₂ (v₁ ▸ h.len₂)
  by_cases c : some (S.ref sk) ∈ b.f.keys ∨ some (S.ref sk) ∈ b.f.held
  · exact .inl ⟨decide_eq_true c, hs⟩
  obtain ⟨l, hc⟩ := hc _ _ rfl
  obtain ⟨sd, g₁, l₀, g₂⟩ := mk _ rfl
  obtain ⟨l', ck', g, -⟩ := hL.honest.loads sd g₁ l₀ sk pk g₂
  cases hc.of_gives g
  refine .inr ?_
  dsimp only at v₂ ⊢
  rw [v₂, v₁]
  refine h.key (k := some (sk, pk)) hm (congrArg (· + 1) h.loads |>.trans (by simp))
    (fun _ _ => get_snoc) ?_
  rintro _ ⟨⟩
  exact ⟨mk _ rfl, fun z => c (.inl z), fun z => c (.inr z), _, ck', _, rfl,
    by simp [show b.loads = _ from h.loads], g⟩

theorem top_corrupt' {i} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.corrupt i) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  split at e
  · exact h.top (run_pure.1 e)
  obtain ⟨a, m, e⟩ := run_map.1 e
  obtain ⟨c, v₁, hc⟩ := does_corrupt m
  exact .inr (by rw [← e, v₁]; exact h.corrupt' hs hc)

theorem top_upkeep' {i} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.upkeep i) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  obtain ⟨a, m, e⟩ := run_map.1 e
  exact .inr (by rw [← e, does_upkeep m]; exact h)

theorem top_eval' {i t req} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.eval i t req) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  obtain ⟨r, m, e⟩ := run_map.1 e
  obtain ⟨g₁, g₂, g₃⟩ := grant_eq (S := S) b.f S.nOut i t req
  refine .inr ?_
  rw [← e]
  rcases does_eval m with ⟨v₁, z⟩ | ⟨a, sk, pk, l, z, nf, hk, hm, v₁⟩ <;> rw [v₁]
  · cases y : r.2 with
    | none => exact h
    | some a =>
      simp only [Option.elim]; rw [g₁]
      exact h.again g₂ (z.resolve_left (by simp [y]))
  · dsimp only at z
    simp only [z, Option.elim]; rw [g₁]
    refine h.eval hs g₂ (g₃.imp served_iff.1 (.imp_left fun ⟨r, a, c⟩ => ?_)) nf hk hm
    obtain ⟨x, hx, c⟩ := List.any_eq_true.1 c
    obtain ⟨y, rfl, c⟩ := (Option.any_eq_true ..).1 c
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have c := of_decide_eq_true c
    simp only [Prod.mk.injEq] at c
    exact ⟨j, r, y.req, a, by simp [bv, hj, c], c.2.2⟩

theorem top_value' {i t x} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.value i t x) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  split at e
  · exact h.top (run_pure.1 e)
  obtain ⟨a, m, e⟩ := run_map.1 e
  rw [← e]; exact (bookValue_quiet m).top h

theorem top_check' {i t x y} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.check i t x y) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  split at e
  · exact h.top (run_pure.1 e)
  obtain ⟨⟨⟨l, y⟩, c⟩, s₁, m, e⟩ := run_bind.1 e
  obtain ⟨a, m', e⟩ := run_map.1 e
  rw [← e, (run_pub.1 m').2]; exact (bookValue_quiet m).top h

theorem top_load' {ld} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.cli (.load ld)) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  rcases run_ite e with e | e
  · cases run_pure.1 e
    exact .inr (h.load h.loads fun _ _ => id)
  obtain ⟨a, m, e⟩ := run_map.1 e
  obtain ⟨ck, v₁, -⟩ := does_load m h.len₂
  exact .inr (by
    rw [← e, v₁]
    exact h.load (congrArg (· + 1) h.loads |>.trans (by simp)) fun _ _ => get_snoc)

theorem top_start' {k t xs} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.cli (.start k t xs)) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  split at e
  swap
  · cases run_pure.1 e
    exact .inr (by simpa [bv] using h.start₀)
  rename_i r k' hr _
  have hr := List.mem_of_getElem? (Option.join_eq_some_iff.1 hr)
  have own : ∀ i : ℕ, b.f.keys[i]? = some (some r) → b.f.owner r = some i ∧ ∃ sk pk k ck l,
      (view s).keys[i]? = some (some (sk, pk)) ∧ b.own[i]? = some (some (pk, k)) ∧
      (view s).cks[k]? = some (some ck) ∧ Gives H (S.validate pk (some (S.ref sk))) (l, some ck) :=
    fun i hi => by
    constructor
    · cases z : b.f.owner r with
      | none => exact absurd (List.mem_of_getElem? hi) (List.idxOf?_eq_none_iff.1 z)
      | some j => rw [h.uniq _ _ _ (key_of_owner z) hi]
    · rw [show b.f.keys = _ from h.keys, List.getElem?_map] at hi
      obtain ⟨_, a, c⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨⟨sk, pk⟩, rfl, -⟩ := Option.map_eq_some_iff.1 c
      obtain ⟨k, ck, l, c⟩ := h.own i sk pk a
      exact ⟨sk, pk, k, ck, l, a, c⟩
  split at e
  · rename_i i pk k z
    obtain ⟨a, s₁, m, e⟩ := run_bind.1 e
    cases run_pure.1 e
    obtain ⟨i', z₁, z₂⟩ := Option.bind_eq_some_iff.1 z
    obtain ⟨-, sk, pk', k₁, ck, l, c₁, c₂, c₃, c₄⟩ := own _ (key_of_owner z₁)
    simp only [c₂, Option.join_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at z₂
    obtain ⟨rfl, rfl, rfl⟩ := z₂
    obtain ⟨ys, st, v₁, g⟩ := does_start m h.len₂
    refine .inr ?_
    dsimp only at v₁ g ⊢
    rw [v₁]
    have := h.start (r := r) (t := t) (req := a.2) (st := st)
      (o := a.2.map fun req => { i := i', pk := pk', tag := t, req, lens := xs.map List.length, inputs := ys })
      hr (fun q hq i hi => ⟨pk', ys, by
        cases z₁.symm.trans (own i hi).1; rw [show a.2 = _ from hq]; rfl⟩) fun x hx => by
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hx
        obtain ⟨g₁, ck', st', l', g₂, g₃⟩ := g q hq
        cases c₃.symm.trans g₂
        exact ⟨rfl, rfl, g₁, sk, ck, st', l, l', c₁, c₄, g₃⟩
    convert this using 1
    cases a.2 <;> simp [bv]
  · rename_i z
    obtain ⟨a, s₁, m, e⟩ := run_bind.1 e
    cases run_pure.1 e
    obtain ⟨st, v₁⟩ := does_start' m h.len₂
    refine .inr ?_
    dsimp only at v₁ ⊢
    rw [v₁]
    have := h.start (r := r) (t := t) (req := a.2) (st := st) (o := none) hr (fun q hq i hi => by
      obtain ⟨c, _, _, _, _, _, -, c', -⟩ := own i hi
      simp [c, c'] at z) nofun
    convert this using 1
    cases a.2 <;> simp [bv]

theorem top_finish' {j resp} {o} (e : Run H (opH P bytes T)
    (bookCall (free := free) P bytes lim n m (.cli (.finish j resp)) b) s o) : Top P bytes H o.1.2 o.2 := by
  unfold bookCall at e
  dsimp only at e
  split at e
  swap
  · exact h.top (run_pure.1 e)
  rename_i x j' hx hj
  split at e
  · exact h.top (run_pure.1 e)
  have hx := Option.join_eq_some_iff.1 hx
  let c : Books F := { b with f.sessions := b.f.sessions.set j (some { x with isOpen := false }) }
  have bc : bv c = bv b := bv_close hx
  have fs : (bv b).fs[j]? = some (some (x.ref, x.tag, x.req)) := by simp [bv, hx]
  have hj : (bv b).number[j]? = _ := Option.join_eq_some_iff.1 hj
  have hs' : (bv b).short = none := hs
  rw [← bc] at h fs hj hs'
  split at e
  · obtain ⟨a, m, e⟩ := run_map.1 e
    refine .inr ?_
    rw [← e, does_finish' m h.len₂]
    dsimp only; split <;> exact h
  rename_i i hi
  obtain ⟨⟨l, d⟩, s₁, m₁, e⟩ := run_bind.1 e
  have fin := @Cnt.finish (h := h) (hs := hs') (hj := fs) (hn := hj) (hi := key_of_owner hi) (hd := m₁)
  have keep : Cnt P bytes H (bv c) (view s₁) := by
    have := fin (.inl ⟨rfl, rfl⟩)
    rwa [← hs'] at this
  dsimp only at e
  split at e
  swap
  · cases run_pure.1 e; exact .inr keep
  rename_i d
  split at e
  · rename_i hd
    by_cases sv : c.f.served S.reqId i x.tag (S.reqId x.req)
    · erw [if_pos sv] at e
      obtain ⟨a, m, e⟩ := run_map.1 e
      rw [← e]; exact (bookOuts_quiet m).top keep
    erw [if_neg sv] at e
    split at e
    · rename_i z
      cases run_pure.1 e
      exact .inr (fin (.inr ⟨⟨d, rfl, hd⟩, mt served_iff.2 sv, .inr ⟨rfl, rfl, spend_none (f := c.f) z⟩⟩))
    · rename_i f z
      obtain ⟨a, m, e⟩ := run_map.1 e
      obtain ⟨z₁, z₂⟩ := spend_some z
      rw [← e]
      refine (bookOuts_quiet m).top ?_
      have := fin (.inr ⟨⟨d, rfl, hd⟩, mt served_iff.2 sv, .inl ⟨rfl, fun k u _ => z₂ k u⟩⟩)
      rw [← hs'] at this
      rw [z₁]; exact this
  split at e
  · cases run_pure.1 e; exact .inl ⟨rfl, hs'⟩
  · obtain ⟨a, m, e⟩ := run_map.1 e
    rw [← e]; exact (bookOuts_quiet m).top keep

theorem top_call {q : Call free} {o}
    (e : Run H (opH P bytes T) (bookCall P bytes lim n m q b) s o) : Top P bytes H o.1.2 o.2 := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  exacts [top_hash' h hs hL e, top_key' h hs hL e, top_corrupt' h hs hL e, top_upkeep' h hs hL e,
    top_eval' h hs hL e, top_value' h hs hL e, top_check' h hs hL e, top_load' h hs hL e,
    top_start' h hs hL e, top_finish' h hs hL e]

omit h hs in
theorem top_books {α} {Z : Env (Rom Q A) free Leak α} {o}
    (e : Run H (opH P bytes T) (books P bytes lim n m Z) ({}, {}) o) : Top P bytes H o.1 o.2 := by
  obtain ⟨a, e, e'⟩ := run_map.1 e
  rw [← e']
  refine run_sim (Top P bytes H) (fun q b s o h e => ?_) Z (.inr ?_) e
  · have live : ¬ b.over → Cnt P bytes H (bv b) (view s) ∧ b.short = none := fun c => by
      simp only [Books.over, Bool.or_eq_true, not_or] at c
      exact ⟨h.resolve_left fun z => c.1 z.1, Option.not_isSome_iff_eq_none.1 c.2⟩
    rcases q with (q | q) | q
    · exact q.elim
    all_goals
      rw [bookStep] at e
      split at e
      · cases run_pure.1 e; exact h
    exacts [top_hash (live ‹_›).1 (live ‹_›).2 e, top_call (live ‹_›).1 (live ‹_›).2 hL e]
  · constructor <;> simp [bv, view, cores, Served]

end Sylvanite.Final.Uc.T13
