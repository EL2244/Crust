import Sylvanite.Proof.Impl.Tokens.DeskRealGive
/-! The result of a step arrives. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Impl.Tok.Shape
open Visits (reading)

theorem nameB_inj {c r x r' x'} (h : nameB c r x = nameB c r' x') : r = r' ∧ (r = 2#u8 → x = x') := by
  simp only [nameB, List.cons.injEq] at h
  obtain rfl := U8.bv_eq_imp_eq _ _ h.1
  exact ⟨rfl, fun e => U8.bv_eq_imp_eq _ _ (by simpa [e] using h.2.1)⟩

theorem nameB_zero (c x) {r} (h : r ≠ 2#u8) : nameB c r x = nameB c r 0#u8 := by simp [nameB, h]

theorem reading_val {t a j : ℕ} (h : t + a + j < 2 ^ 64) : (reading t a j).val = t + a + j := Nat.mod_eq_of_lt h
theorem reading_self (x : U64) : reading x.val 0 0 = x := UScalar.eq_of_val_eq (reading_val x.bv.isLt)

theorem enc_inj {x y : ℕ × ℕ} (a : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (b : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (h : enc x = enc y) : x = y := by
  unfold enc at h
  split at h <;> split at h
  · simp [*]
  · cases congrArg List.length h ▸ (by simp : (be 8 y.1 ++ be 8 y.2).length = 16)
  · cases (congrArg List.length h).symm ▸ (by simp : (be 8 x.1 ++ be 8 x.2).length = 16)
  · obtain ⟨p, q⟩ := List.append_inj h (by simp)
    exact Prod.ext (be_inj (n := 8) a.1 b.1 p) (be_inj (n := 8) a.2 b.2 q)

theorem vV_lt {v u : ℕ} (a : v < 2 ^ 64) (b : u < 2 ^ 64) : vV (lt v u) = be 8 v ++ be 8 u :=
  (lease_text_eq (.ofNatCore v a) (.ofNatCore u b)).2

theorem ofBytes_short {b : Bytes} (h : b.length ≤ 16) : ∃ v, ofBytes (some b) = .Bytes v ∧ vV v = b := by
  have : b.length ≤ Usize.max := by scalar_tac
  refine ⟨_, by simp only [ofBytes, Option.bind_some, toVec, dif_pos this]; rfl, ?_⟩
  simp [bytesV, Function.comp_def]

theorem ioOf_coins (cf kk a s m) : ioOf cf kk a s ≠ .Coins m := by
  cases s <;> simp only [ioOf] <;> (try split) <;> nofun

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} {l : Limits} {D P : ℕ} {k : Kind}
  {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8} {N N' : ℕ} {Λ : Keys.Lists}

theorem Stock.own {c s g} {u : Ind.User K St} (h : Stock N c s g u) {g' : Shelf} (r : U8) (hr : r = 4#u8 ∨ r = 5#u8) (b : Bytes)
    (l₁ : if r = 4#u8 then b = enc g'.lease ∧ g'.bar = g.bar else g'.lease = g.lease ∧ b = if g'.bar then [1] else [])
    (l₂ : g'.lease.1 ≤ N' ∧ g'.lease.2 < 2 ^ 64 ∧ (g'.lease.1 = 0 → g'.lease.2 = 0)) :
    Stock N' c (Function.update s (nameB c r 0#u8) b) g' u := by
  have ne {r' x} (e : r' ≠ r) : Function.update s (nameB c r 0#u8) b (nameB c r' x) = s (nameB c r' x) :=
    Function.update_of_ne (fun y => e (nameB_inj y).1) ..
  refine ⟨fun y a e => (ne ?_).trans (h.recs y a e), fun y a => (ne ?_).trans (h.shelf y a), ?_, l₂, ?_⟩
  · rintro rfl; rcases hr with rfl | rfl <;> simp at a
  · rintro rfl; simp at hr
  all_goals rcases hr with rfl | rfl
  · simpa using l₁.1
  · rw [ne (by decide), h.lease, l₁.1]
  · rw [ne (by decide), h.bar, l₁.2]
  · simpa using l₁.2

/-- Writing the bytes `b` to record `r` of shelf `x` keeps `Stock`, with that record and shelf updated. -/
theorem Stock.put {c s g} {u : Ind.User K St} (h : Stock N c s g u) {x : U8} (hx : x.val < 3) {r : U8} (hr : r.val < 4) (b : Bytes) :
    let y := Function.update (Function.update u.records 2#u8 (u.shelves x.val)) r b
    s (nameB c r x) = Function.update u.records 2#u8 (u.shelves x.val) r ∧
    Stock N c (Function.update s (nameB c r x) b) g { u with records := y, shelves := Function.update u.shelves x.val (y 2#u8) } := by
  have ne {r' z} (e : r' ≠ r) : Function.update s (nameB c r x) b (nameB c r' z) = s (nameB c r' z) :=
    Function.update_of_ne (fun y => e (nameB_inj y).1) ..
  refine ⟨?_, fun y a e => ?_, fun y a => ?_, (ne ?_).trans h.lease, h.small, (ne ?_).trans h.bar⟩
  · by_cases q : r = 2#u8
    · simp [q, h.shelf x hx]
    · rw [nameB_zero _ _ q, h.recs r hr q, Function.update_of_ne q]
  · by_cases q : y = r
    · subst q; simp [nameB_zero _ x e]
    · simp [ne q, Function.update_of_ne q, Function.update_of_ne e, h.recs y a e]
  · by_cases q : r = 2#u8
    · subst q
      by_cases z : y = x
      · simp [z]
      · rw [Function.update_of_ne fun w => z ((nameB_inj w).2 rfl), h.shelf y a]
        exact (Function.update_of_ne (fun w => z (UScalar.eq_of_val_eq w)) ..).symm
    · simp [ne (Ne.symm q), Function.update_of_ne (Ne.symm q), h.shelf y a]
  all_goals rintro rfl; simp at hr

/-- Taking shelf `x` for the wallet, without a write, keeps `Stock`. -/
theorem Stock.keep {c s g} {u : Ind.User K St} (h : Stock N c s g u) (x : ℕ) : let y := Function.update u.records 2#u8 (u.shelves x)
    Stock N c s g { u with records := y, shelves := Function.update u.shelves x (y 2#u8) } :=
  ⟨fun y a e => by simp [Function.update_of_ne e, h.recs y a e], fun y a => by simp [h.shelf y a], h.lease, h.small, h.bar⟩

variable [sylvanite_core.Hasher]

theorem work_ok (b now f) {io d} (h : ∀ m, io ≠ .Coins m) : work (M := M) I b now f (.ok (io, d)) = pure (some (io, d)) := by
  unfold work; rw [Impl.Tok.Engine.val_ok]; split
  · rename_i e; cases e; exact (h _ rfl).elim
  · rfl

variable [Secrets] {w : World Λ K St} {g g₀ : Hall Λ} {s : Below K St}

/-- What is known when a result arrives, in time or late. -/
structure At' (N : ℕ) (w : World Λ K St) (g : Hall Λ) (s : Below K St) (h : ℕ) (t : Tab K St) (c : Clerk) (cf : accept.Config) (lead : Fin 3001) (no : ℕ)
    (c₀ : engine.Client K St) (io : desk.Io) (a : Action) (now : U64) : Prop where
  rel : Bound D P k I code N w g s
  own : t.owner = c.owner ∧ t.dead = false ∧ c.dead = false
  cfg : (w.users c.owner).cfg = some (cf, lead, no) ∧ (g.users c.owner).cfg = some (cf, lead) ∧
    (s.1 c.owner).cfg = some (cf, lead.val) ∧ (s.1 c.owner).no = no
  key : (w.users c.owner).key = (g.users c.owner).key
  born : Born D P k I code cf lead no c₀
  stock : Stock N (completed cf) (w.users c.owner).store (g.users c.owner) (s.1 c.owner)
  still : Still N cf c₀ t.d c (seats (s.1 c.owner) h)
  act : Act cf t.d c (seats (s.1 c.owner) h c.shelf) io a
  clock : Ind.Reads 300 s.2.time lead now ∧ now.val < 2 ^ 63
  room : N < 2 ^ 63

variable {h : ℕ} {t : Tab K St} {c : Clerk} {cf : accept.Config} {lead : Fin 3001} {no : ℕ} {c₀ : engine.Client K St} {io : desk.Io} {a : Action}
  {now : U64} (z : At' (D := D) (P := P) (k := k) (I := I) (code := code) N w g₀ s h t c cf lead no c₀ io a now)
include z

abbrev Goal (N : ℕ) (o : Option Out × World Λ K St) (o' : (Option Out × Hall Λ) × Below K St) : Prop :=
  o.1 = o'.1.1 ∧ Bound D P k I code N o.2 o'.1.2 o'.2

/-- The engine is not called. -/
theorem At'.quiet {store gu io' d' c' o} (S : Stock (N + 18) (completed cf) store gu (s.1 c.owner))
    (gk : gu.cfg = (g₀.users c.owner).cfg ∧ gu.key = (g₀.users c.owner).key) (hg : g = g₀.store c.owner gu)
    (cl : d'.client = t.d.client) (nc : ∀ m, io' ≠ .Coins m) (se : seen now io' = some o)
    (Tb : TRel k I code (N + 18) (some (cf, lead, no)) (seats (s.1 c.owner) h)
      { t with d := d', todo := if o.ends then none else some io', dead := false } c') (b) :
    Bis (Goal (D := D) (P := P) (k := k) (I := I) (code := code) (N + 18))
      ({ w with users := Function.update w.users c.owner { w.users c.owner with store } }.enter P h t now <$> work (M := M) I b now 17 (.ok (io', d')))
      (pure ((some o, g.set h c'), s)) := by
  rw [work_ok _ _ _ nc, map_pure, enter_some, se, cl, show news P t.d.client.at t.d.client.at = none by cases t.d.client.at <;> rfl, hg]
  refine .pure ⟨rfl, z.rel.put (Nat.le_add_right ..) rfl rfl z.own.1 (fun j q => ?_) (by simp) (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    z.rel.keys ?_ (z.cfg.1 ▸ Tb)⟩
  · simp [Hall.set, Hall.store, Function.update_of_ne q]
  · simp only [Hall.set, Hall.store, Function.update_self]
    exact ⟨z.key.trans gk.2.symm, .inr ⟨cf, lead, no, c₀, z.cfg.1, gk.1.trans z.cfg.2.1, z.cfg.2.2.1, z.cfg.2.2.2, z.born, S⟩⟩

omit [sylvanite_core.Hasher] in
theorem At'.idle {k' td} (e : Same k' c) : TRel k I code (N + 18) (some (cf, lead, no)) (seats (s.1 c.owner) h)
    { t with d := { t.d with clerk := k', todo := td }, todo := none, dead := false } { c with stage := .idle } :=
  ⟨z.own.1, z.own.2.2.symm, fun _ => rfl, fun _ => rfl, cf, lead, no, c₀, rfl, z.born.made, fun _ =>
    ⟨{ z.still with same := ⟨e.1, e.2, e.3, e.4, e.5⟩, small := ⟨z.still.small.1, z.still.small.2.1, by have := z.still.small.2.2; dsimp only; omega⟩ },
      fun x => (x rfl).elim⟩⟩

/-- One of the clerk's own stages: it goes on, or the action fails. -/
theorem At'.goes {store gu lz vz hd tl st} {fine : Prop} {x : Reply} {_ : Decidable (x.fault = none ∧ fine)} {ok' : Bool} (inT : ¬ c.last < now.val)
    (S : Stock (N + 18) (completed cf) store gu (s.1 c.owner))
    (gk : gu.cfg = (g₀.users c.owner).cfg ∧ gu.key = (g₀.users c.owner).key) (hg : g = g₀.store c.owner gu)
    (s₁ : c.stage ≠ .pass ∧ c.stage ≠ .release ∧ c.stage ≠ .list) (s₂ : st ≠ .idle ∧ st ≠ .release ∧ Suits st a) (vb : UScalar.val vz ≤ N + 18)
    (tk : st = .take → ok' → vV lz = enc (vz.val, tl) ∧ tl < 2 ^ 64 ∧ (vz.val = 0 → tl = 0)) (e : ok' ↔ x.fault = none ∧ fine)
    {c' k'} (hc : c' = { c with version := vz.val, till := tl, holds := hd }) (hk : k' = { t.d.clerk with lease := lz, version := vz, holds := hd }) :
    Bis (Goal (D := D) (P := P) (k := k) (I := I) (code := code) (N + 18))
      ({ w with users := Function.update w.users c.owner { w.users c.owner with store } }.enter P h t now <$> work (M := M) I x.broken now 17
        (desk.goes k' ok' (stg st) >>= fun y => desk.follow I { t.d with clerk := y.2 } y.1 now))
      (below l k I code (if x.fault = none ∧ fine then pure ({ c' with stage := st }.emit now, g.set h { c' with stage := st })
        else give P g h c' failed (some false) x.broken now) s) := by
  subst hc hk
  let c' := { c with version := vz.val, till := tl, holds := hd }
  have ta := z.act.todo.2 s₁.1
  have sm := z.still.same
  have rs : (∃ r, a = .Read r) ∨ ∃ r o n, a = .Swap r o n := by
    have := z.act.shape
    generalize c.stage = y at this s₁
    cases y <;> cases a <;> simp_all [Suits]
  obtain ⟨sh, y, ty, y₁, y₂, y₃⟩ := z.act.tab s₁.2.1
  have sm' : Same { t.d.clerk with lease := lz, version := vz, holds := hd } c' := ⟨sm.1, sm.2, sm.3, rfl, rfl⟩
  have st' : Still (N + 18) cf c₀ { t.d with clerk := { t.d.clerk with lease := lz, version := vz, holds := hd } } c' (seats (s.1 c.owner) h) :=
    { z.still with same := sm', small := ⟨z.still.small.1, z.still.small.2.1, vb⟩ }
  have rm := z.room
  unfold desk.goes
  split <;> rename_i q
  · rw [if_pos (e.1 q), bind_tc_ok, desk.follow, below_pure, emit_eq I _ (s := st) rfl (z.still.kept.2 ▸ z.born.sound)
      (sm.began ▸ z.still.small.2.1) (by dsimp only; omega)]
    dsimp only
    rw [z.still.kept.2, ta]
    have se := seen_ioOf (cfg := completed cf) (k := { t.d.clerk with lease := lz, version := vz, holds := hd, stage := stg st })
      (c := { c' with stage := st }) now z.born.sound z.act.todo.1 z.act.stage.2 fun _ => by
        rcases rs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, nofun⟩
    obtain ⟨o, eo, ne⟩ : ∃ o, { c' with stage := st }.emit now = some o ∧ o.ends = false := by
      have := z.act.todo.1
      cases st <;> rcases rs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> (try rw [shown_swap] at this) <;>
        simp [Clerk.emit, c', this, Ind.shown, redact, passed, Out.ends, Suits] at s₂ ⊢
    rw [eo]
    refine z.quiet (c' := { c' with stage := st }) S gk hg (by rfl) (ioOf_coins _ _ _ _) (se.trans eo) ?_ _
    exact ⟨z.own.1, z.own.2.2.symm, fun p => (s₂.1 p).elim,
      (fun p => by cases z.own.2.2.symm.trans p), cf, lead, no, c₀, rfl, z.born.made, fun _ => ⟨{ st' with
        kept := st'.kept, same := ⟨sm.1, sm.2, sm.3, rfl, rfl⟩ }, fun _ => ⟨_, a, by rw [ne]; rfl, rfl,
        ⟨z.act.todo.1, fun p => if_neg (not_or.2 ⟨s₂.1, p⟩)⟩, ⟨rfl, z.act.stage.2⟩, z.act.pair, s₂.2.2,
        ⟨z.act.started.1, fun p => .inl ((z.act.started.2 p).resolve_right s₁.2.1)⟩, fun _ => ⟨sh, y, ty, y₁, y₂, y₃⟩, fun p => tk p q⟩⟩⟩
  · rw [if_neg (mt e.2 q)]
    simp only [desk.refuse, bind_tc_ok, desk.follow]
    have ou : outer (Function.update (s.1 c.owner).records 2#u8 ((s.1 c.owner).shelves c.shelf)) failed (some false) a =
        (.Failed .Store, Function.update (s.1 c.owner).records 2#u8 ((s.1 c.owner).shelves c.shelf)) := by
      rcases rs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [outer, access]
    have := give_bis (M := M) (l := l) (g := g) (c := c') (ev := failed) (fault := some false) (broken := x.broken)
      (wu := { w.users c.owner with store }) (h := h) (t := t)
      (d := { t.d with clerk := { t.d.clerk with lease := lz, version := vz, holds := hd } }) z.rel (Nat.le_add_right _ 18) (by omega) z.own.1 rfl
      (by rw [hg]; simp [Hall.store, c']) z.cfg.1 z.cfg.1 z.cfg.2.2.1 z.born.made z.born.sound st'
      ⟨z.act.started.1, fun p => (z.act.started.2 p).resolve_right s₁.2.1⟩ sh ty y₁ y₂ z.act.todo.1 z.act.pair
      (by rcases rs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl) (by rcases rs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
      (by rcases rs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl) z.clock.1 z.clock.2 (fun p => by have := y₃ p.1 p.2.1; have := p.2.2; omega) (by
        dsimp only [c']
        rw [ou, hg]
        simp only [Hall.store, Function.update_self]
        refine ⟨?_, .inr ⟨cf, lead, no, c₀, z.cfg.1, gk.1.trans z.cfg.2.1, z.cfg.2.2.1, z.cfg.2.2.2, z.born,
          let S' := S.keep c.shelf; ⟨S'.1, S'.2, S'.3, S'.4, S'.5⟩⟩⟩
        unfold rekey; split <;> simp [z.key, gk.2])
    dsimp only [c'] at this
    rw [ou] at this
    exact this

end Sylvanite.Tok.Desk
