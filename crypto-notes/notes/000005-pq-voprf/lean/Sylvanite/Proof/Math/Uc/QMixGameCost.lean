import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Uc.QMixPlain
import Sylvanite.Proof.Math.Uc.QPhysCost
import Sylvanite.Proof.Math.Uc.Defs
/-! The calls of the middle game, from those of its engine once the keys are made. -/
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Comp
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {w v : Q → ℕ} {w' : Q' → ℕ} {n m : ℕ}
  {P : α → Prop} {P' : β → Prop} {c : Comp Q R α}

/-- Cost at most `n`, and a result in `P`. -/
def Paid (w : Q → ℕ) (P : α → Prop) (c : Comp Q R α) (n : ℕ) : Prop := c.Cost w n ∧ c.Ends P

theorem Ends.and' {P₂ : α → Prop} (h : c.Ends P) (h' : c.Ends P₂) : c.Ends fun a => P a ∧ P₂ a := by
  induction h with
  | pure a ha => cases h' with | pure _ hb => exact .pure _ ⟨ha, hb⟩
  | query q k _ ih => cases h' with | query _ _ hb => exact .query _ _ fun r => ih r (hb r)
  | sample p k _ ih => cases h' with | sample _ _ hb => exact .sample _ _ fun r => ih r (hb r)

namespace Paid
theorem pure {a : α} (h : P a) : Paid w P (Pure.pure a : Comp Q R α) n := ⟨.pure _ _, .pure _ h⟩
theorem bind {f : α → Comp Q R β} (h : Paid w P c n) (hf : ∀ a, P a → Paid w P' (f a) m) :
    Paid w P' (c >>= f) (n + m) :=
  ⟨h.1.bind_ends h.2 fun a e => (hf a e).1, h.2.bind fun a e => (hf a e).2⟩
theorem mono (h : Paid w P c n) (e : n ≤ m) : Paid w P c m := ⟨h.1.mono e, h.2⟩
theorem map {f : α → β} (h : Paid w P c n) (e : ∀ a, P a → P' (f a)) : Paid w P' (f <$> c) n :=
  ⟨h.1.map _, (h.2.mono e).mapOf⟩
theorem of (h : c.Cost w n) : Paid w (fun _ => True) c n := ⟨h, .triv _⟩
theorem ofMap {f : α → β} (h : c.Cost w n) (e : ∀ a, P' (f a)) : Paid w P' (f <$> c) n :=
  (of h).map fun a _ => e a
theorem subst {g : ∀ q, Comp Q' R' (R q)} (h : Paid w P c n) (hg : ∀ q, (g q).Cost w' (w q)) :
    Paid w' P (c.subst g) n := ⟨h.1.subst hg, h.2.subst' _⟩

/-- A handler that keeps `I`. -/
theorem sim {k : ∀ q, σ → Comp Q' R' (R q × σ)} {I : σ → Prop} (h : Paid w P c n)
    (hk : ∀ q s, I s → Paid w' (I ·.2) (k q s) (w q)) {s} (hs : I s) :
    Paid w' (fun o => P o.1 ∧ I o.2) (c.sim k s) n := by
  obtain ⟨h, e⟩ := h
  induction h generalizing s with
  | pure a n => cases e with | pure _ e => exact pure ⟨e, hs⟩
  | query q f n _ ih => cases e with | query _ _ e => exact (hk q s hs).bind fun o ho => ih _ ho (e _)
  | sample p f n _ ih =>
    cases e with
    | sample _ _ e => exact ⟨.sample _ _ _ fun b => (ih b hs (e b)).1, .sample _ _ fun b => (ih b hs (e b)).2⟩
end Paid
end Comp

namespace Final.Uc
open Quantum Model Mix
open Sylvanite.Comp hiding pure
variable {Q O Leak α β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q}

omit [DecidableEq Q] in
theorem settle_keeps {f : Fn} {pre v s resp l is g} (e : f.settle pre v s resp l = some (is, g)) :
    g.sessions = f.sessions := by
  have sp : ∀ {f g : Fn} {i t n}, f.spend i t n = some g → g.sessions = f.sessions := fun e => by
    unfold Fn.spend at e; split_ifs at e <;> cases e <;> rfl
  unfold Fn.settle at e
  dsimp only at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, _, _, e⟩ := e
    split at e
    · split_ifs at e <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at e <;> obtain ⟨_, e, _, rfl⟩ := e
      exacts [e ▸ rfl, sp e]
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, rfl, _, rfl⟩ := e; rfl

def wCorrupts {free : Q → Prop} : Call free → ℕ | .corrupt _ => 1 | _ => 0

/-- Bounds on the calls of each kind. -/
structure Prices where
  (hash key corrupt upkeep accept respond permit verdict load start finish note : ℕ)

def Prices.of (p : Prices) : SimQ → ℕ
  | .key _ => p.key | .corrupt _ => p.corrupt | .upkeep _ => p.upkeep | .accept .. => p.accept
  | .respond .. => p.respond | .permit .. => p.permit | .verdict .. => p.verdict | .load _ => p.load
  | .start .. => p.start | .finish .. => p.finish

section
variable {W : World Q R O} (Y : Engine M W Leak) (w : W.M.E ⊕ (Q ⊕ Point) → ℕ) (y : ℕ)

/-- An engine whose first key costs `b` and leads to states `Up`, in which the prices hold. -/
structure Priced (Up : Y.σ → Prop) (b : ℕ) (p : Prices) : Prop where
  gate : ∀ L e, (W.gate L e).Cost w (w (.inl e))
  point : ∀ x, w (.inr (.inr x)) ≤ y
  first : ∀ s, Paid (Sum.elim w fun _ => y) (Up ·.2) (Y.step (.inr (.key none)) s) b
  act : ∀ I s, Up s → Paid (Sum.elim w fun _ => y) (Up ·.2) (Y.step (.inl (.inl (.act I))) s) 0
  query : ∀ q s, Up s → Paid (Sum.elim w fun _ => y) (Up ·.2) (Y.step (.inl (.inl (.query q))) s) p.hash
  hash : ∀ q s, Up s → Paid (Sum.elim w fun _ => y) (Up ·.2) (Y.step (.inl (.inr q)) s) p.hash
  call : ∀ q s, Up s → Paid (Sum.elim w fun _ => y) (Up ·.2) (Y.step (.inr q) s) (p.of q)
  names : ∀ l s, Up s → Paid (Sum.elim w fun _ => y) Up (Y.note (.names l) s) 0
  note : ∀ pk s, Up s → Paid (Sum.elim w fun _ => y) Up (Y.note (.accepted pk) s) p.note

/-- Sessions have `n` inputs. -/
def Sized (n : ℕ) (f : Fn) : Prop := ∀ e, some e ∈ f.sessions → e.inputs.length = n

variable {Y w y} {Up : Y.σ → Prop} {b : ℕ} {p : Prices} (h : Priced Y w y Up b p)
include h

theorem Priced.read (x) : (read (W := W) x).Cost w y := (Cost.query (w := w) _ _ 0 fun _ => .pure _ _).mono (h.point x)

theorem Priced.access {n} (q) (f) (hf : Sized n f) :
    Paid w (Sized n ·.2) (access (W := W) q f) (Sum.elim w (fun _ => y) q) := by
  rcases q with (e | q | x) | ⟨i, t, x⟩
  · exact .ofMap (h.gate _ e) fun _ => hf
  · exact .ofMap (Cost.query (w := w) _ _ 0 fun _ => .pure _ _) fun _ => hf
  · dsimp only [Uc.access]; split
    exacts [.pure hf, .ofMap (Cost.query (w := w) _ _ 0 fun _ => .pure _ _) fun _ => hf]
  · dsimp only [Uc.access]; split
    · rename_i g e
      refine .ofMap (h.read _) fun _ => ?_
      unfold Fn.spend at e; split_ifs at e <;> cases e <;> exact hf
    · exact .pure hf

variable (Up) in
abbrev Ok (n : ℕ) (t : Mix.Low Y) : Prop := Up t.1 ∧ Sized n t.2

theorem Priced.sim {n m} {q t} (e : Paid (Sum.elim w fun _ => y) (Up ·.2) (Y.step q t.1) m) (ht : Sized n t.2) :
    Paid w (Ok Up n ·.2) (sim Y.toSimulator q t) m :=
  (e.sim h.access ht).map fun _ e => e

/-- The price of a call of the functionality. -/
def fnPrice (p : Prices) (n y : ℕ) : Call (fun _ : Q => False) → ℕ
  | .hash .. => 0
  | .key _ => p.key
  | .corrupt _ => p.corrupt
  | .upkeep _ => p.upkeep
  | .eval .. => p.accept + p.respond
  | .value .. | .check .. => p.permit + (y + p.verdict)
  | .cli (.load _) => p.load
  | .cli (.start ..) => p.start
  | .cli (.finish ..) => p.finish + n * y

theorem Priced.fn (v q t) (ht : Ok Up S.nOut t) :
    Paid w (Ok Up S.nOut ·.2) (fn (S := S) Y v q t) (fnPrice p S.nOut y q) := by
  obtain ⟨t, f⟩ := t
  have sm := fun q t (e : Ok Up S.nOut t) => h.sim (h.call q t.1 e.1) e.2
  unfold Mix.fn
  rcases q with ⟨_, e⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | ⟨j, r⟩)
  · exact e.elim
  · exact (sm _ _ ht).bind (m := 0) fun _ e => .pure e
  · dsimp only [functionality]; split
    exacts [.pure ht, sm _ _ ht]
  · dsimp only [functionality]; split
    exacts [.pure ht, sm _ _ ht]
  · dsimp only [functionality]; split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    split
    · exact .pure e
    refine Paid.bind (m := 0) (sm (.respond ..) _ ⟨e.1, ?_⟩) fun _ e => .pure e
    unfold Fn.grant; split <;> exact e.2
  · dsimp only [functionality]; split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    split
    exacts [.pure e, Paid.mono (.ofMap (h.read _) fun _ => by exact e) (Nat.le_add_right ..)]
  · dsimp only [functionality]; split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    split
    · exact (Paid.of ((h.read _).map _)).bind fun _ _ => (sm _ _ e).map fun _ e => e
    · exact Paid.mono (Paid.map (sm (.verdict ..) _ e) fun _ e => by exact e) (Nat.le_add_left ..)
  · exact (sm _ _ ht).bind (m := 0) fun _ e => .pure e
  · dsimp only [functionality]; split
    · exact .pure ⟨ht.1, fun e he => ht.2 e (by simpa using he)⟩
    refine (sm _ _ ht).bind (m := 0) fun o e => .pure ⟨e.1, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact e.2 x hx
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.mem_singleton.1 hx).symm
      simpa using (of_decide_eq_true (Option.filter_eq_some_iff.1 ha).2).2
  · dsimp only [functionality]; split
    · exact .pure ht
    rename_i s hs
    have ls : s.inputs.length = S.nOut := ht.2 s (List.mem_of_getElem? (Option.join_eq_some_iff.1 hs))
    split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    have st : ∀ x, some x ∈ o.2.2.sessions.set j (some { s with isOpen := false }) → x.inputs.length = S.nOut :=
      fun x hx => (List.mem_or_eq_of_mem_set hx).elim (e.2 x) fun e => by cases e; exact ls
    split
    · exact .pure ⟨e.1, st⟩
    · rename_i is g e'
      refine .ofMap ((Wrap.cost_mapM' (fun _ => (h.read _).map _) _).mono
        (Nat.mul_le_mul_right _ (by simp [ls]))) fun _ => ⟨e.1, ?_⟩
      split at e'
      swap; · cases e'
      exact fun x hx => st x (by have := settle_keeps e'; rw [show g.sessions = _ from this] at hx; exact hx)

theorem Priced.onOracle {n m} (P) {c : Comp Q R β} {E} (hc : Paid (fun _ => 1) E c m) (t) (ht : Ok Up n t) :
    Paid w (fun o => E o.1 ∧ Ok Up n o.2) (onOracle Y P c t) (m * p.hash) :=
  (Paid.sim (⟨hc.1.smul p.hash, hc.2⟩ : Paid _ E c _) (fun q t e => by
    cases P.get q
    exacts [(h.sim (h.hash q t.1 e.1) e.2).mono (mul_one _).ge, .pure e]) ht).mono (mul_comm ..).le

variable {D : Dummy S} {out : Y.σ → Site → W.M.Prog (Option O)} {o cLoad cStart cFin : ℕ}

variable (D) in
/-- The hash queries of the clients in front. -/
structure FrontCosts (cLoad cStart cFin : ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).QBound cLoad
  stored : ∀ sh r, (S.stored sh r).QBound cLoad
  start : ∀ k t l, (D.start k t l).QBound cStart
  finish : ∀ st r, Paid (fun _ => 1) (fun o => ∀ ls ∈ o.1.2, ls.length ≤ S.nOut) (D.finish st r) cFin

/-- The price of a call of the environment. -/
def stepPrice (p : Prices) (n y o cLoad cStart cFin : ℕ) : (Op R M ⊕ Q) ⊕ Call (fun _ : Q => False) → ℕ
  | .inl (.inl (.act _)) => 0
  | .inl _ => p.hash
  | .inr (.key _) => 0
  | .inr (.cli (.load _)) => cLoad * p.hash + (p.note + p.load)
  | .inr (.cli (.start ..)) => cStart * p.hash + p.start
  | .inr (.cli (.finish ..)) => cFin * p.hash + (p.finish + S.nOut * (y + o))
  | .inr q => fnPrice p n y q

theorem Priced.step (hD : FrontCosts D cLoad cStart cFin) (ho : ∀ s x, (out s x).Cost w o) (v made lim q s)
    (hs : Ok Up S.nOut s.2) : Paid w (Ok Up S.nOut ·.2.2) (step D Y v out made lim q s)
      (stepPrice (S := S) p S.nOut y o cLoad cStart cFin q) := by
  obtain ⟨s, t⟩ := s
  have fn := fun q => h.fn (S := S) v q t hs
  have live : ∀ q i d, Paid w (Ok Up S.nOut ·.2.2) (onLive D Y v q i d (s, t)) (fnPrice p S.nOut y q) :=
    fun q i d => by
      unfold onLive; split
      exacts [(fn q).map fun _ e => e, .pure hs]
  rcases q with ((I | q) | q) | ⟨_, e⟩ | _ | _ | _ | _ | _ | _ | ((⟨pk, r⟩ | ⟨sh, r⟩) | _ | ⟨j, r⟩)
  · exact (h.sim (h.act I _ hs.1) hs.2).map fun _ e => e
  · exact (h.sim (h.query _ _ hs.1) hs.2).map fun _ e => e
  · exact Paid.mono (Paid.map (f := Prod.map id (s, ·)) (h.onOracle _ (.of (Cost.ask q)) t hs) fun _ e => e.2)
      (one_mul _).le
  · exact e.elim
  · exact .pure hs
  · exact live (.corrupt _) ..
  · exact live (.upkeep _) ..
  · exact live (.eval ..) ..
  · exact live (.value ..) ..
  · exact live (.check ..) ..
  · refine (h.onOracle _ (.of (hD.validate ..)) t hs).bind fun ⟨⟨l, ck⟩, t⟩ e => ?_
    cases ck
    · exact .pure e.2
    dsimp only; split_ifs
    · exact Paid.mono (Paid.map (h.fn v (.cli (.load _)) t e.2) fun _ e => by exact e) (Nat.le_add_left ..)
    · exact .pure e.2
    · exact Paid.mono (Paid.map ((h.note _ _ e.2.1).sim h.access e.2.2) fun _ e => by exact e) (Nat.le_add_right ..)
  · dsimp only [Mix.step, answer]; split_ifs
    · exact Paid.mono (Paid.map (fn (.cli (.load _))) fun _ e => by exact e) (by simp [stepPrice, fnPrice]; omega)
    · exact Paid.mono (Paid.map (h.onOracle _ (.of (hD.stored ..)) t hs) fun _ e => by exact e.2) (Nat.le_add_right ..)
    · exact .pure hs
  · dsimp only [Mix.step, answer]; split
    · exact .pure hs
    · exact Paid.mono (Paid.map (fn (.cli (.start ..))) fun _ e => by exact e) (Nat.le_add_left ..)
    · exact Paid.mono (Paid.map (h.onOracle _ (.of (hD.start ..)) t hs) fun _ e => by exact e.2) (Nat.le_add_right ..)
  · dsimp only [Mix.step, answer]; split
    · exact .pure hs
    split
    · exact .pure hs
    refine Paid.map (P := (Ok Up S.nOut ·.2.2)) ?_ fun _ e => e
    split
    · exact Paid.mono (Paid.map (fn (.cli (.finish ..))) fun _ e => by exact e) (by simp [stepPrice, fnPrice, mul_add]; omega)
    refine (h.onOracle _ (hD.finish ..) t hs).bind fun ⟨⟨⟨l, ls⟩, st⟩, t⟩ e => ?_
    cases ls with
    | none => exact .pure e.2
    | some ls =>
      refine Paid.mono (Paid.bind (m := 0) (.of (Wrap.cost_mapM' (fun _ => ho _ _) _)) fun _ _ => .pure e.2) ?_
      refine (Nat.mul_le_mul_right o (le_trans (by simp) (e.1 ls rfl))).trans ?_
      rw [mul_add]; omega

/-- All calls of the game. -/
def gamePrice (p : Prices) (b n y o cLoad cStart cFin u qH qC qU qE qV qL qS qF : ℕ) : ℕ :=
  b + u * p.key + (p.hash * qH + p.corrupt * qC + p.upkeep * qU + (p.accept + p.respond) * qE +
    (p.permit + (y + p.verdict)) * qV + (cLoad * p.hash + (p.note + p.load)) * qL +
    (cStart * p.hash + p.start) * qS + (cFin * p.hash + (p.finish + n * (y + o))) * qF)

variable {Z : Env (qrom R M) (fun _ => False) Leak α} {u u' qH qC qU qE qV qL qS qF : ℕ}

omit h in
theorem env_price (hZ : Bound Z qH u' qU qE qV qL qS qF) (hC : Calls Z wCorrupts qC) :
    Z.Cost (stepPrice (S := S) p S.nOut y o cLoad cStart cFin)
      (p.hash * qH + p.corrupt * qC + p.upkeep * qU + (p.accept + p.respond) * qE +
      (p.permit + (y + p.verdict)) * qV + (cLoad * p.hash + (p.note + p.load)) * qL +
      (cStart * p.hash + p.start) * qS + (cFin * p.hash + (p.finish + S.nOut * (y + o))) * qF) :=
  ((((((((hZ.hash.smul _).add (Cost.smul _ hC)).add (Cost.smul _ hZ.upkeep)).add (Cost.smul _ hZ.eval)).add
    (Cost.smul _ hZ.value)).add (Cost.smul _ hZ.load)).add (Cost.smul _ hZ.start)).add
    (Cost.smul _ hZ.finish)).mono_weight (by
    rintro (((_ | _) | _) | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;>
      simp [stepPrice, fnPrice, wCorrupts, qrom, Model.extend, Cli.wLoad, Cli.wStart, Cli.wFinish])

omit h in
theorem step_asked (v made lim q) (s : Mid D × Mix.Low Y) : (step D Y v out made lim q s).Ends fun o =>
    o.2.1.asked.length ≤ s.1.asked.length + Sum.elim (fun _ => 0) (fun | .cli q => q.wStart | _ => 0) q := by
  obtain ⟨s, t⟩ := s
  rcases q with ((I | q) | q) | ⟨_, e⟩ | _ | _ | _ | _ | _ | _ | ((⟨pk, r⟩ | ⟨sh, r⟩) | _ | ⟨j, r⟩)
  case inr.hash => exact e.elim
  case inr.cli.finish =>
    dsimp only [Mix.step, answer]; split
    · exact .pure _ le_rfl
    split
    · exact .pure _ le_rfl
    refine Ends.mapOf ?_
    split
    · exact Ends.mapOf ((Ends.triv _).mono fun _ _ => le_rfl)
    refine Ends.bind' _ fun ⟨⟨⟨l, ls⟩, st⟩, t⟩ => ?_
    cases ls
    exacts [.pure _ le_rfl, Ends.bind' _ fun _ => .pure _ le_rfl]
  case inr.cli.load.short =>
    dsimp only [Mix.step, answer]; split_ifs
    · exact Ends.mapOf ((Ends.triv _).mono fun _ _ => le_rfl)
    · exact Ends.mapOf ((Ends.triv _).mono fun ⟨⟨_, o⟩, _⟩ _ => by cases o <;> exact le_rfl)
    · exact .pure _ le_rfl
  case inr.cli.load.full =>
    refine Ends.bind' _ fun ⟨⟨l, ck⟩, t⟩ => ?_
    cases ck
    · exact .pure _ le_rfl
    dsimp only; split_ifs <;>
      first | exact .pure _ le_rfl | exact Ends.mapOf ((Ends.triv _).mono fun _ _ => le_rfl)
  case inr.cli.start =>
    dsimp only [Mix.step, answer]; split
    exacts [.pure _ (Nat.le_succ _), Ends.mapOf ((Ends.triv _).mono fun _ _ => Nat.le_succ _),
      Ends.mapOf ((Ends.triv _).mono fun _ _ => le_rfl)]
  all_goals
    simp only [Mix.step, answer, onLive]
    try split
    all_goals first | exact .pure _ le_rfl | exact Ends.mapOf ((Ends.triv _).mono fun _ _ => le_rfl)

end

end Final.Uc
end Sylvanite
