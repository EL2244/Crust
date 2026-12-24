import Sylvanite.Proof.Impl.Tokens.DeskRealGo
/-! `answer` is what desk.rs and the store do. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Impl.Tok.Shape
open Visits (reading)

theorem heard_late (c k ev now) (h : k.last < now) : desk.heard c k ev now = .ok (.Quit, { k with stage := 0#u8 }) := by
  simp [desk.heard, h, nums]

theorem heard_eq (c) {k : desk.Clerk} (ev now) (h : ¬ k.last < now) {s} (e : k.stage = stg s) : desk.heard c k ev now = match (generalizing := false) s with
    | .idle => .ok (.Quit, { k with stage := 0#u8 })
    | .pass => .ok (.Give ev, k)
    | .list => desk.filed c k.began ev >>= fun y => .ok (.Give y, k)
    | .peek => desk.peeked k ev now
    | .take => desk.yes ev >>= fun b => desk.goes { k with holds := b } b (stg .unbar)
    | .barred => desk.unbarred ev >>= fun b => desk.goes k b (stg .pass)
    | .release => .ok (.Next, { k with stage := 0#u8 })
    | .barring | .unbar => desk.yes ev >>= fun b => desk.goes k b (stg .pass) := by
  cases s <;> simp [desk.heard, h, nums, e, stg]

theorem ioOf_last {cf k a s r l o n} (h : ioOf cf k a s = .Swap r l o n) : l = k.last := by
  revert h
  cases s <;> simp only [ioOf] <;> (try split) <;> rintro ⟨⟩ <;> rfl

theorem yes_access (cur fault old new) : desk.yes (access cur fault (some (old, new))).1 = .ok (decide (fault = none ∧ cur = old)) := by
  cases fault <;> simp [access, desk.yes]

theorem access_put (cur fault new) : (access cur fault (some (cur, new))).2 = if fault ≠ some false then new else cur := by simp [access]

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} {l : Limits} {D P : ℕ} {k : Kind}
  {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8} {N : ℕ} {Λ : Keys.Lists} [sylvanite_core.Hasher] [Secrets]
  {w : World Λ K St} {g : Hall Λ} {s : Below K St}
  {h : ℕ} {t : Tab K St} {c : Clerk} {cf : accept.Config} {lead : Fin 3001} {no : ℕ} {c₀ : engine.Client K St} {io : desk.Io} {a : Action}
  {now : U64} (z : At' (D := D) (P := P) (k := k) (I := I) (code := code) N w g s h t c cf lead no c₀ io a now)

open _root_.Classical in
/-- The note of the game on the stored key. -/
noncomputable def noted (u : User) (p : At) (io : desk.Io) (x : Reply) (now : U64) : Option Bytes :=
  match p, io with
  | .KeySwap _ e, .Swap r last old _ => if now ≤ last ∧ u.store (vV r) = vV old ∧ x.fault ≠ some false then vV e.key else u.key
  | _, _ => u.key

noncomputable def arrives (P : ℕ) (I : sylvanite_core.scheme.Scheme T K St Sk E) (w : World Λ K St) (h : ℕ) (t : Tab K St) (n : ℕ) (io : desk.Io)
    (x : Reply) (now : U64) : M.Adv Empty Empty.elim (Option Out × World Λ K St) :=
  { w with users := Function.update w.users n { w.users n with
      store := (stored (w.users n).store x now io).2, key := noted (w.users n) t.d.client.at io x now } }.enter P h t now <$>
    work I x.broken now 17 (desk.resume I t.d (stored (w.users n).store x now io).1 now)

include z

omit [sylvanite_core.Hasher] in
theorem At'.noted (x : Reply) (e : c.stage ≠ .pass) : noted (w.users c.owner) t.d.client.at io x now = (w.users c.owner).key := by
  have p := z.act.pair.2.2
  have q := z.act.shape
  rw [z.act.io]
  unfold Desk.noted
  split
  swap; · rfl
  rename_i b₁ b₂
  rw [b₁] at p
  generalize c.stage = y at *
  cases a <;> simp [keyed] at p
  subst p
  cases y <;> simp [Suits, ioOf, ended] at q b₂ e
  
theorem At'.late (x : Reply) (e : c.last < now.val) : Bis (Goal (D := D) (P := P) (k := k) (I := I) (code := code) (N + 18))
    (arrives (M := M) P I w h t c.owner io x now) (below l k I code (answer P g h c cf x now) s) := by
  have lt : t.d.clerk.last < now := by rw [UScalar.lt_equiv, z.act.stage.2]; exact e
  have a₁ : stored (w.users c.owner).store x now io = (x.ev, (w.users c.owner).store) ∧
      Desk.noted (w.users c.owner) t.d.client.at io x now = (w.users c.owner).key := by
    have : ¬ now ≤ t.d.clerk.last := by scalar_tac
    rw [z.act.io]
    refine ⟨by cases c.stage <;> simp only [ioOf] <;> (try split) <;> simp [stored, lt], ?_⟩
    unfold Desk.noted
    split
    swap; · rfl
    rename_i b
    rw [if_neg fun y => this (ioOf_last b ▸ y.1)]
  simp only [arrives, a₁, answer, if_pos e, below_pure, desk.resume, bind_tc_ok, heard_late _ _ _ _ lt, uncurry,
    desk.follow]
  refine z.quiet (g := g) (gu := g.users c.owner) (io' := .Fail .Store) { z.stock with small := ⟨by have := z.stock.small.1; omega, z.stock.small.2⟩ }
    ⟨rfl, rfl⟩ (by simp [Hall.store]) (by rfl) nofun rfl ?_ _
  exact z.idle ⟨z.still.same.1, z.still.same.2, z.still.same.3, z.still.same.4, z.still.same.5⟩

theorem At'.answer (x : Reply) : Bis (Goal (D := D) (P := P) (k := k) (I := I) (code := code) (N + 18))
    (arrives (M := M) P I w h t c.owner io x now) (below l k I code (Desk.answer P g h c cf x now) s) := by
  by_cases e : c.last < now.val
  · exact z.late x e
  have lt : ¬ t.d.clerk.last < now := by rw [UScalar.lt_equiv, z.act.stage.2]; exact e
  have nm := fun r y => (name_eq z.born.sound r y).2
  have S₀ : Stock (N + 18) (completed cf) (w.users c.owner).store (g.users c.owner) (s.1 c.owner) :=
    { z.stock with small := ⟨by have := z.stock.small.1; omega, z.stock.small.2⟩ }
  have sp := z.act.shape
  have g₀ : g = g.store c.owner (g.users c.owner) := by simp [Hall.store]
  have gi (p : Prop) [Decidable p] (u) : (if p then g.store c.owner u else g) = g.store c.owner (if p then u else g.users c.owner) := by
    split; exacts [rfl, g₀]
  have hd := fun ev => heard_eq t.d.client.config ev now lt z.act.stage.1
  have ⟨v₁, v₂, v₃⟩ := z.still.small
  have ⟨l₁, l₂, l₃⟩ := z.stock.small
  have rm := z.room
  have ⟨m₁, m₂, m₃, m₄, m₅⟩ := z.still.same
  have io := z.act.io
  have nt := z.noted x
  have ck : c = { c with version := t.d.clerk.version.val, till := c.till, holds := t.d.clerk.holds } := by rw [m₄, m₅]
  unfold arrives Desk.answer
  rw [if_neg e]
  cases st : c.stage <;> simp only [st, ioOf, ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hd io nt sp ⊢
  case idle => exact sp.elim
  case barring | unbar =>
    subst io
    simp only [nt, stored, if_neg lt, nm, Prod.map, id, desk.resume, hd, yes_access, access_put, bind_tc_ok, gi, Bool.false_eq_true, if_false]
    refine z.goes (st := .pass) e (S₀.own 5#u8 (.inr rfl) _ ⟨by split <;> rfl, ?_⟩ (by split <;> exact S₀.small))
      (by split <;> exact ⟨rfl, rfl⟩) rfl (by simp [st]) ⟨nofun, nofun, by cases a <;> trivial⟩ (by omega) nofun (by simp) ck rfl
    rw [z.stock.bar]; split <;> rfl
  case barred =>
    subst io
    obtain ⟨v, e₁, e₂⟩ := ofBytes_short (b := if (g.users c.owner).bar then [1] else []) (by split <;> simp)
    have ub : desk.unbarred (access (if (g.users c.owner).bar then [1] else []) x.fault none).1 =
        .ok (decide (x.fault = none ∧ (g.users c.owner).bar = false)) := by
      cases x.fault <;> simp only [access, e₁, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true, desk.unbarred]
      · have := congrArg List.length e₂
        congr 1; rw [Bool.eq_iff_iff]
        clear * - this
        generalize (g.users c.owner).bar = y at this
        cases y <;> simp at this ⊢
        · simp [this]; scalar_tac
        · exact fun e => by simp [e] at this
      · simp
    simp only [nt, stored, if_neg lt, nm, z.stock.bar, desk.resume, hd, ub, bind_tc_ok, Bool.false_eq_true, if_false]
    exact z.goes (st := .pass) e S₀ ⟨rfl, rfl⟩ g₀ (by simp [st]) ⟨nofun, nofun, by cases a <;> trivial⟩ (by omega) nofun
      (by simp) ck rfl
  case peek =>
    subst io
    obtain ⟨v, e₁, e₂⟩ := ofBytes_short (b := enc (g.users c.owner).lease) (by unfold enc; split <;> simp)
    obtain ⟨_, e₃, ve, un, rfl, p₁, p₂⟩ := WP.spec_imp_exists (read_lease_spec v.deref (x := (g.users c.owner).lease)
      (by simpa [alloc.vec.Vec.deref] using e₂) ⟨by omega, l₂⟩)
    simp only [nt, stored, if_neg lt, nm, z.stock.lease, desk.resume, hd, Bool.false_eq_true, if_false]
    have pk : ∃ lz vz, vz.val = x.fault.elim (g.users c.owner).lease.1 (fun _ => c.version) ∧ (x.fault = none → lz = v) ∧
        desk.peeked t.d.clerk (access (enc (g.users c.owner).lease) x.fault none).1 now = desk.goes { t.d.clerk with lease := lz, version := vz }
          (decide (x.fault = none ∧ (g.users c.owner).lease.2 < now.val)) (stg .take) := by
      rcases x.fault with _ | f
      · exact ⟨v, ve, p₁, fun _ => rfl, by simp [access, e₁, desk.peeked, e₃, nums, ← p₂, stg]⟩
      · exact ⟨t.d.clerk.lease, _, m₅, nofun, by simp [access, desk.peeked, desk.goes]⟩
    obtain ⟨lz, vz, q₁, q₂, q₃⟩ := pk
    rw [q₃]
    refine z.goes (st := .take) (vz := vz) (hd := c.holds) (tl := (g.users c.owner).lease.2) e S₀ ⟨rfl, rfl⟩ g₀ (by simp [st])
      ⟨nofun, nofun, by cases a <;> exact sp⟩ (by rw [q₁]; cases x.fault <;> simp <;> omega) (fun _ y => ?_) (by simp)
      (by rw [q₁, st]) (by rw [← m₄])
    have fl := (of_decide_eq_true y).1
    rw [q₁, q₂ fl, fl, e₂]
    exact ⟨rfl, l₂, l₃⟩
  case take =>
    subst io
    obtain ⟨t₁, t₂, t₃⟩ := z.act.take st
    have hit : (w.users c.owner).store (nameB (completed cf) 4#u8 0#u8) = vV t.d.clerk.lease ↔ (g.users c.owner).lease = (c.version, c.till) := by
      rw [z.stock.lease, t₁]; exact ⟨enc_inj ⟨by omega, l₂⟩ ⟨by dsimp only; omega, t₂⟩, congrArg _⟩
    simp only [nt, stored, if_neg lt, nm, Prod.map, id, desk.resume, hd, yes_access, bind_tc_ok, gi, Bool.false_eq_true, if_false, hit]
    refine z.goes (st := .unbar) (vz := t.d.clerk.version) (tl := c.till) e (S₀.own 4#u8 (.inl rfl) _ ⟨?_, by split <;> rfl⟩ ?_)
      (by split <;> exact ⟨rfl, rfl⟩) rfl (by simp [st]) ⟨nofun, nofun, by cases a <;> exact sp⟩ (by omega) nofun (by simp)
      (by rw [m₅, st]) rfl
    · simp only [access, hit, m₃, m₅]
      split
      · rw [vV_lt (by omega) (by omega), enc, if_neg (by simp)]
      · exact z.stock.lease
    · split
      · dsimp only; omega
      · exact S₀.small
  case release =>
    subst io
    have ta := z.act.todo.2 (by simp [st])
    obtain ⟨o, o₁, o₂, o₃⟩ : ∃ o, passed (c.last - now.val) c.todo = some o ∧ o.ends = true ∧
        seen now (ioOf t.d.client.config { t.d.clerk with stage := 0#u8 } t.d.todo .idle) = some o := by
      rw [z.act.todo.1, ta]
      cases a <;> first | exact ⟨_, rfl, rfl, rfl⟩ | cases sp
    simp only [nt, stored, if_neg lt, nm, Prod.map, id, desk.resume, hd, access_put, bind_tc_ok, gi, Bool.false_eq_true, if_false, uncurry,
      desk.follow, below_pure, o₁]
    rw [emit_eq I _ (s := .idle) rfl (z.still.kept.2 ▸ z.born.sound) (by dsimp only; omega) (by dsimp only; omega)]
    refine z.quiet (S₀.own 4#u8 (.inl rfl) _ ⟨?_, by split <;> rfl⟩ ?_) (by split <;> exact ⟨rfl, rfl⟩) rfl (by rfl) (ioOf_coins _ _ _ _) o₃ ?_ _
    · split
      · rw [m₅, vV_lt (by omega) (by omega), enc, if_neg (by simp)]
      · exact z.stock.lease
    · split
      · dsimp only; omega
      · exact S₀.small
    · rw [o₂]; exact z.idle ⟨m₁, m₂, m₃, m₄, m₅⟩
  all_goals
    obtain ⟨sh, y, ty, y₁, y₂, y₃⟩ := z.act.tab (by simp [st])
    have gb := fun ev fault wu => give_bis (M := M) (l := l) (g := g) (c := c) (ev := ev) (fault := fault) (broken := x.broken) (wu := wu) (h := h) (t := t)
      (d := t.d) (a := a) (now := now) (x := y) (c₀ := c₀) z.rel (Nat.le_add_right _ 18) (by omega) z.own.1 rfl g₀ z.cfg.1
    have gc := fun ev fault (wu : User) (p : wu.cfg = _) => gb ev fault wu p z.cfg.2.2.1 z.born.made z.born.sound
      { z.still with small := ⟨v₁, v₂, by omega⟩ } ⟨z.act.started.1, fun p => (z.act.started.2 p).resolve_right (by simp [st])⟩ sh ty y₁ y₂
      z.act.todo.1 z.act.pair (by cases a <;> first | rfl | cases sp) (by cases a <;> first | rfl | cases sp) (by cases a <;> first | rfl | cases sp)
      z.clock.1 z.clock.2 (fun p => by have := y₃ p.1 p.2.1; have := p.2.2; omega)
    have ur {store key r sv} (S : Stock (N + 18) (completed cf) store (g.users c.owner) { s.1 c.owner with records := r, shelves := sv }) :
        URel D P k I code (N + 18) { w.users c.owner with store, key } { g.users c.owner with key } { s.1 c.owner with records := r, shelves := sv } :=
      ⟨rfl, .inr ⟨cf, lead, no, c₀, z.cfg.1, z.cfg.2.1, z.cfg.2.2.1, z.cfg.2.2.2, z.born, ⟨S.1, S.2, S.3, S.4, S.5⟩⟩⟩
  case list =>
    obtain rfl : a = .List := by cases a <;> first | rfl | cases sp
    have rk : ∀ ev, _ := fun ev => gc ev none { w.users c.owner with key := (g.users c.owner).key } z.cfg.1 (by
      have : ∀ p u f k, rekey p .List u f k = k := fun p _ _ _ => by cases p <;> rfl
      simp only [this]; exact ur (S₀.keep _))
    simp only [outer] at rk
    rw [← m₃, reading_self, nt, z.key]
    subst io
    simp only [stored, desk.resume, hd]
    obtain ⟨ev, fe⟩ := filed_total z.born.sound t.d.clerk.began (by omega) x.ev
    simp only [z.still.kept.2, fe, bind_tc_ok, uncurry, desk.follow, Impl.Tok.Engine.val_ok, Option.getD_some]
    exact rk ev
  case pass =>
    clear nt
    have pr := z.act.pair
    have kk := z.key
    rw [z.act.todo.1]
    cases a <;> first | cases sp; done | skip
    all_goals
      dsimp only at io
      subst io
      try rw [shown_swap]
      simp only [Ind.shown, redact, stored, if_neg lt, nm, Prod.map, id, desk.resume, hd, bind_tc_ok, uncurry, desk.follow, Bool.false_eq_true,
        if_false, if_true]
    case Swap r old new =>
      have sp := fun b => S₀.put (x := t.d.clerk.shelf) (by omega) (r := r) pr.2.1 b
      rw [sh] at sp
      have := gc x.ev x.fault { w.users c.owner with
        store := _, key := rekey t.d.client.at (.Swap r old new) ((s.1 c.owner).records 1#u8) x.fault (g.users c.owner).key } z.cfg.1 (ur (sp _).2)
      rw [(sp []).1]
      suffices e : Desk.noted (w.users c.owner) t.d.client.at (.Swap (Desk.nm (completed cf) r t.d.clerk.shelf) t.d.clerk.last old new) x now =
        rekey t.d.client.at (.Swap r old new) ((s.1 c.owner).records 1#u8) x.fault (g.users c.owner).key by rw [e]; exact this
      unfold Desk.noted rekey
      have kd := pr.2.2
      generalize t.d.client.at = p at kd
      cases p <;> first | exact kk | skip
      obtain rfl : r = 1#u8 := kd
      have : now ≤ t.d.clerk.last := not_lt.1 lt
      simp only [nm, this, (sp []).1, kk, true_and, Function.update_of_ne (show (1#u8 : U8) ≠ 2#u8 by decide)]
    all_goals
      have nk : ∀ i, (∀ r l o n, i ≠ .Swap r l o n) → Desk.noted (w.users c.owner) t.d.client.at i x now = (g.users c.owner).key := fun i q => by
        unfold Desk.noted; split
        · exact (q _ _ _ _ rfl).elim
        · exact kk
      rw [nk _ fun _ _ _ _ e => by cases e]
    case Read r =>
      rw [(S₀.put (x := t.d.clerk.shelf) (by omega) (r := r) pr.2.1 []).1, sh]
      exact gc x.ev x.fault { w.users c.owner with key := (g.users c.owner).key } z.cfg.1 (by
        have : ∀ p u f k, rekey p (.Read r) u f k = k := fun p _ _ _ => by cases p <;> rfl
        simp only [this]; exact ur (S₀.keep _))
    all_goals
      refine gc x.ev none { w.users c.owner with key := (g.users c.owner).key } z.cfg.1 ?_
      cases t.d.client.at <;> exact ur (S₀.keep _)

end Sylvanite.Tok.Desk
