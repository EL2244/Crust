import Gyre.Async.Proof.Keygen.Acts
import Gyre.Async.Proof.Keys.Agree
import Gyre.Async.Proof.Keys.RelHide
open Gyre.Async.Fallback Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

abbrev Env.go (E : Env L) (ω : Ω I) (a : Act ℕ (V L)) (σ : State ℕ (V L)) := E.p.move ω.τ ω.ς ((E.c ω).step .none) a σ
abbrev Env.goSim (E : Env L) (ω' : Ω I) (m : Rec L) (a : Act ℕ (V L)) (σ : State ℕ (V L)) :=
  E.p.move ω'.τ (E.p.open ω'.ς) (E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m) a σ
def Starts (a : Act ℕ (V L)) (pid : ℕ) (s : Sd L) (st : Step) : Prop :=
  a = .loc pid (.arith (.showPts s st)) ∨ a = .loc pid (.arith (.toKings s st))

theorem running_move (μ : Both.Move₃ Fq (V L) ℕ) (pid : ℕ) : (μ.state σ).running pid = (σ.running pid).map μ.proc :=
  Both.Moved.running pid
theorem hide_state (h : OnRun E ω ω' σ σf msf Δ) : E.p.hide ((E.move ω Δ).state σ) = E.p.hide σ :=
  hide_moved (fun _ _ => rfl) h.now.addressed fun y hy s j v e hc => h.link.still s j (.inl fun k => by
    obtain ⟨x, -, -, hok⟩ := Basic.net_reach _ σ h.now.reach y hy
    obtain ⟨pid, q', q, msg⟩ := y
    obtain rfl : msg = .give s j v := e
    have k' : (s.party' j).any (fun z => !E.p.cor z) = true := k
    rw [hok.2] at k'
    have hc' : E.p.cor q = true := hc
    simp [hc'] at k')
theorem move_eq (p : Game.Setup L) (τ ς step a) (σ : State ℕ (V L)) : p.move τ ς step a σ =
    ((p.resolve τ ς σ a).bind (step · σ)).filter fun σ' => p.Capped σ' := rfl
theorem move_some {p : Game.Setup L} {τ ς a} {c : Ctx Fq (V L) ℕ} (h : p.move τ ς (c.step .none) a σ = some σ') :
    ∃ b, p.resolve τ ς σ a = some b ∧ c.step .none b σ = some σ' := by
  simp only [move_eq, Option.filter_eq_some_iff, Option.bind_eq_some_iff] at h
  exact h.1
theorem resolve_start (p : Game.Setup L) (τ ς) {a pid s st} (ha : Starts a pid s st) (σ : State ℕ (V L)) :
    p.resolve τ ς σ a = some a := by rcases ha with rfl | rfl <;> rfl
theorem Starts.calc {a pid} {s : Sd L} {st} (ha : Starts a pid s st) : ∃ b : Calc ℕ (V L), a = .loc pid (.arith b) ∧
    (b = .showPts s st ∨ b = .toKings s st) := ha.elim (fun e => ⟨_, e, .inl rfl⟩) fun e => ⟨_, e, .inr rfl⟩
theorem below_go (a : Act ℕ (V L)) (σ : State ℕ (V L)) : Below σ ((E.go ω a σ).getD σ) := by
  cases hm : E.go ω a σ with
  | none => exact Below.refl σ
  | some σ₁ => exact let ⟨_, _, hs⟩ := move_some hm; below_step hs
theorem go_news {a : Act ℕ (V L)} (hσ : E.go ω a σ = some σ') :
    (∀ s, σ'.Joined s → σ.Joined s ∨ ∃ pid, a = .loc pid (.join s)) ∧
    ∀ s st run pub, (∃ r, st = .w r) ∨ st = .coms ∨ st = .rho → σ'.Had (.used s st run pub) →
      σ.Had (.used s st run pub) ∨ ∃ pid, Starts a pid s st := by
  obtain ⟨b, hb, hs⟩ := move_some hσ
  obtain ⟨h1, h2⟩ := resolve_same hb
  exact ⟨fun s k => (Both.step_joined hs k).imp id fun ⟨pid, e⟩ => ⟨pid, (h1 _ _ e).trans e⟩,
    fun s st run pub hst k => (Both.step_used_start hs hst k).imp id fun ⟨pid, e⟩ => ⟨pid, h2 _ _ _ e ▸ e⟩⟩
theorem go_start {a pid s st} (ha : Starts a pid s st) (hσ : E.go ω a σ = some σ') : ∃ x j sh pub z tl,
    σ.running pid = some x ∧ (E.c ω).live x s = some (j, sh) ∧ (E.c ω).gate .none x s st 1 = some pub ∧
      σ' = σ.add pid x z ∧ z.facts = .used s st 1 pub :: tl ∧ ∀ s' st' run pub', .used s' st' run pub' ∉ tl := by
  obtain ⟨b, hb, hs⟩ := move_some hσ
  rw [resolve_start _ _ _ ha] at hb
  cases hb
  obtain ⟨b, rfl, hb⟩ := ha.calc
  generalize E.c ω = c at hs ⊢
  obtain ⟨x, z, hx, hz, e⟩ := Basic.step_loc hs
  obtain ⟨⟨j, sh⟩, pub, tl, hl, hg, ez, ht⟩ := Both.start_facts hb (show c.actCalc .none (c.auth σ) x b = some z from hz)
  exact ⟨x, j, sh, pub, z, tl, hx, hl, hg, e, ez, ht⟩

section
attribute [local irreducible] Setup.own Rec.circ Setup.circuit Ctx.act Ctx.auth Ctx.step mine Setup.lag
theorem play_loc (pid : ℕ) (b : Local ℕ (V L)) (σ : State ℕ (V L)) :
    E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m (.loc pid b) σ = (σ.running pid).bind fun x => ((E.simFor ω' m x b).act (flagsOf b)
      ((E.own ω' (E.p.circuit E.u ω'.H)).auth σ) x b).map (σ.add pid x) := by
  cases b <;> rfl
theorem play_other {a : Act ℕ (V L)} (ha : ∀ pid b, a ≠ .loc pid b) (σ : State ℕ (V L)) :
    E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m a σ = (E.own ω' (E.p.circuit E.u ω'.H)).step .none a σ := by
  cases a
  case loc => exact (ha _ _ rfl).elim
  all_goals rfl
theorem simFor_join (x : Proc ℕ (V L)) (s : Sd L) : E.simFor ω' m x (.join s) = E.own ω' (E.p.circuit E.u ω'.H) := rfl
end
section
variable {c c' : Ctx Fq (V L) ℕ} {μ : Both.Move₃ Fq (V L) ℕ}
theorem auth_moved (h : Both.Same₃ c c') : c'.auth (μ.state σ) = c.auth σ := by
  have e : c'.cor = c.cor := (congrArg Ctx.cor (show c' = _ from h) :)
  funext q b
  simp only [Ctx.auth, e]
  rfl
theorem act_flags {x au b} (h : Both.Agrees₃ c c' μ x) (hv : (c.act .none au x b).isSome → Both.Values₃ c c' μ x b) :
    c'.act (flagsOf (μ.toMove₂.act x b)) au (μ.proc x) (μ.toMove₂.act x b) = (c.act .none au x b).map (μ.res x) := by
  have := Both.act_twin₃ h hv
  cases b with
  | arith a => cases a <;> exact this
  | _ => exact this
theorem values_join {x s} : Both.Values₃ c c' μ x (.join s) := by
  constructor <;> intros <;> simp_all
theorem filter_moved {p : Game.Setup L} {u : Option (State ℕ (V L))} : (u.map μ.state).filter (fun σ' => p.Capped σ') =
    (u.filter fun σ' => p.Capped σ').map μ.state := by
  cases u with
  | none => rfl
  | some u => simp only [Option.map_some, Option.filter_some, capped_congr used_moved]; split <;> rfl
theorem other_twin (hs : Both.Same₃ c c') (hon : ∀ s j, c.honest s j = false → μ.hon s j = false)
    (ht : ∀ x ∈ σ.procs, ∀ s j, x.approvesTask s → s.party' j = some x.party →
      positionIn s.hd.target x.party = some j ∨ μ.Γ s j = 0 ∧ μ.Γ s ((positionIn s.hd.target x.party).getD 0) = 0)
    (hq : ∀ q, ∀ x ∈ σ.procs, ∀ s, x.approvesTask s → q ∈ s.committee.ps → c.cor q → μ.lag s ((positionIn s.committee q).getD 0) = 0)
    {b : Act ℕ (V L)} (hl : ∀ pid y, b ≠ .loc pid y) : (∀ pid y, imageOf μ.toMove₂ σ b ≠ .loc pid y) ∧
      c'.step .none (imageOf μ.toMove₂ σ b) (μ.state σ) = (c.step .none b σ).map μ.state := by
  unfold imageOf
  split
  · exact (hl _ _ rfl).elim
  · exact ⟨fun _ _ e => (nomatch e), Both.inject_twin₃ hs (hq _) (.inr ⟨_, _, rfl, rfl, fun _ => rfl⟩)⟩
  · rename_i h1 h2
    refine ⟨hl, ?_⟩
    by_cases hi : ∀ pid q y, b ≠ .inject pid q y
    · exact Both.step_twin₃ hs hl hi ht
    · push Not at hi
      obtain ⟨pid, q, y, rfl⟩ := hi
      refine Both.inject_twin₃ hs (hq _) ?_
      cases y with
      | frame fr =>
        refine .inr ⟨fr, fr.pay, rfl, rfl, fun hc => ?_⟩
        obtain ⟨s, i, x, l, b, y⟩ := fr
        have := hon s i hc
        cases y <;> simp only [Both.Move₂.pay, μ.toMove₂.entry_corrupt this, μ.toMove₂.proof_corrupt this]
        exact (h2 _ _ _ _ _ _ _ _ _ _ _ rfl).elim
      | _ => exact .inl ⟨rfl, fun _ e => nomatch e⟩
theorem start_pair {x au s st} {b : Calc ℕ (V L)} (h : Both.Agrees₃ c c' μ x) (hb : b = .showPts s st ∨ b = .toKings s st) :
    c.actCalc .none au x b = none ∧ c'.actCalc .none au (μ.proc x) b = none ∨ ∃ z z' pub tl tl',
      c.actCalc .none au x b = some z ∧ c'.actCalc .none au (μ.proc x) b = some z' ∧ c.gate .none x s st 1 = some pub ∧
      c'.gate .none (μ.proc x) s st 1 = some pub ∧ z.facts = .used s st 1 pub :: tl ∧ z'.facts = .used s st 1 pub :: tl' ∧
      (∀ s st run pub, .used s st run pub ∉ tl) ∧ ∀ s st run pub, .used s st run pub ∉ tl' := by
  have k := Both.start_used₃ (au := au) h s st b hb
  cases h1 : c.actCalc .none au x b with
  | none =>
    rw [h1, Option.map_none, Option.map_eq_none_iff] at k
    exact .inl ⟨rfl, k⟩
  | some z =>
    cases h2 : c'.actCalc .none au (μ.proc x) b with
    | none => rw [h1, h2] at k; cases k
    | some z' =>
      obtain ⟨_, pub, tl, -, g1, e, ht⟩ := Both.start_facts hb h1
      obtain ⟨_, pub', tl', -, g2, e', ht'⟩ := Both.start_facts hb h2
      rw [h1, h2] at k
      have hp := congrArg (Option.map (·.1)) k
      simp only [Option.map_some, e, e', List.head?_cons, Option.some.injEq, Fact.used.injEq, true_and] at hp
      subst hp
      exact .inr ⟨z, z', _, tl, tl', rfl, rfl, g1, g2, e, e', ht, ht'⟩
theorem start_add {x au pid s st} {b : Calc ℕ (V L)} (h : Both.Agrees₃ c c' μ x) (hb : b = .showPts s st ∨ b = .toKings s st) :
    ((c'.act (flagsOf (.arith b)) au (μ.proc x) (.arith b)).map ((μ.state σ).add pid (μ.proc x))).map used =
      ((c.act .none au x (.arith b)).map (σ.add pid x)).map used := by
  show ((c'.actCalc .none au (μ.proc x) b).map _).map _ = ((c.actCalc .none au x b).map _).map _
  rcases start_pair (au := au) h hb with ⟨h1, h2⟩ | ⟨z, z', pub, tl, tl', h1, h2, -, -, e, e', ht, ht'⟩
  · rw [h1, h2]
    rfl
  · rw [h1, h2]
    exact congrArg some (Both.Moved.found_start usedOf usedOf_fact usedOf_none e e' ht ht')
theorem start_bind (F : Proc ℕ (V L) → Ctx Fq (V L) ℕ) (ha : ∀ x ∈ σ.procs, Both.Agrees₃ c (F (μ.proc x)) μ x) {pid s st}
    {b : Calc ℕ (V L)} (hb : b = .showPts s st ∨ b = .toKings s st) :
    (((μ.state σ).running pid).bind fun x => ((F x).act (flagsOf (.arith b)) (c.auth σ) x (.arith b)).map
      ((μ.state σ).add pid x)).map used = (c.step .none (.loc pid (.arith b)) σ).map used := by
  rw [step_loc_eq, Both.Moved.running]
  cases hx : σ.running pid with
  | none => simp only [Option.map_none, Option.bind_none]
  | some x =>
    simp only [Option.map_some, Option.bind_some]
    exact start_add (ha x (List.mem_of_getElem? (Basic.running_some.1 hx).1)) hb
theorem start_play (hs : Both.Same₃ c (E.own ω' (E.p.circuit E.u ω'.H)))
    (ha : ∀ x ∈ σ.procs, ∀ b, Both.Agrees₃ c (E.simFor ω' m (μ.proc x) b) μ x) {a pid s st} (hst : Starts a pid s st) :
    (E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m a (μ.state σ)).map used = (c.step .none a σ).map used := by
  obtain ⟨b, e, hb⟩ := hst.calc
  rw [e, play_loc, auth_moved hs]
  exact start_bind (fun x => E.simFor ω' m x (.arith b)) (fun x hx => ha x hx _) hb
theorem none_of_used {p : Game.Setup L} {u v : Option (State ℕ (V L))} (h : u.map used = v.map used) :
    (u.filter fun σ' => p.Capped σ').isNone = (v.filter fun σ' => p.Capped σ').isNone := by
  cases u <;> cases v <;> simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at h
  · rfl
  · simp only [Option.filter_some, capped_congr h]
    split <;> rfl
theorem loc_twin (hs : Both.Same₃ c (E.own ω' (E.p.circuit E.u ω'.H)))
    (ha : ∀ x ∈ σ.procs, ∀ b, Both.Agrees₃ c (E.simFor ω' m (μ.proc x) b) μ x) {pid y}
    (hv : ∀ x z, σ.running pid = some x → c.act .none (c.auth σ) x y = some z →
      Both.Values₃ c (E.simFor ω' m (μ.proc x) (μ.toMove₂.act x y)) μ x y) :
    E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m (imageOf μ.toMove₂ σ (.loc pid y)) (μ.state σ) =
      (c.step .none (.loc pid y) σ).map μ.state := by
  rw [imageOf, play_loc, step_loc_eq, Both.Moved.running, auth_moved hs]
  cases hx : σ.running pid with
  | none => rfl
  | some x =>
    have hm := List.mem_of_getElem? (Basic.running_some.1 hx).1
    simp only [Option.map_some, Option.bind_some, Option.getD_some]
    rw [act_flags (ha x hm _) fun k => ?_]
    · cases hz : c.act .none (c.auth σ) x y with
      | none => rfl
      | some z => simp only [Option.map_some, Both.add_twin₃ (ha x hm y) hx hz]
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 k
      exact hv x z hx hz
end
theorem go_none (h : OnRun E ω ω' σ σf msf Δ) (hf : Follows E ω ω' σ ms m g) {a : Act ℕ (V L)}
    (ha : (∃ pid s, a = .loc pid (.join s)) ∨ ∃ pid s st, Starts a pid s st) :
    (E.goSim ω' m a ((E.move ω Δ).state σ)).isNone = (E.go ω a σ).isNone := by
  have hs := same_own h
  have hb x hx b := agrees h h (Below.refl σ) hf (x := x) hx b
  unfold Env.goSim Env.go
  rw [move_eq, move_eq]
  rcases ha with ⟨pid, s, rfl⟩ | ⟨pid, s, st, hst⟩
  · have := loc_twin hs hb (pid := pid) (y := .join s) fun _ _ _ _ => values_join
    rw [image_fixed _ fun _ => rfl] at this
    refine none_of_used ?_
    show (E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m (.loc pid (.join s)) _).map used = ((E.c ω).step .none (.loc pid (.join s)) σ).map used
    rw [this, Option.map_map]
    exact congrArg (Option.map · _) (funext fun _ => used_moved)
  · rw [resolve_start _ _ _ hst, resolve_start _ _ _ hst]
    exact none_of_used (start_play hs hb hst)
theorem gate_own (h : OnRun E ω ω' σ σf msf Δ) (hf : Follows E ω ω' σ ms m g) {a pid s st x pub} (ha : Starts a pid s st)
    (hσ : E.go ω a σ = some σ') (hx : σ.running pid = some x) (hg : (E.c ω).gate .none x s st 1 = some pub) :
    (E.own ω' (E.p.circuit E.u ω'.H)).gate .none ((E.move ω Δ).proc x) s st 1 = some pub := by
  have hA := agrees h h (Below.refl σ) hf (List.mem_of_getElem? (Basic.running_some.1 hx).1) (.join s)
  rw [simFor_join] at hA
  obtain ⟨b', hb', hs⟩ := move_some hσ
  rw [resolve_start _ _ _ ha] at hb'
  cases hb'
  obtain ⟨b, rfl, hb⟩ := ha.calc
  generalize E.c ω = c at hA hs hg
  obtain ⟨x', z, hx', hz, -⟩ := Basic.step_loc hs
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  rcases start_pair (au := c.auth σ) hA hb with ⟨h1, -⟩ | ⟨_, _, pub', _, _, -, -, g1, g2, -⟩
  · exact nomatch h1.symm.trans (show c.actCalc .none (c.auth σ) x b = some z from hz)
  · rw [g2, ← g1, hg]
theorem move_twin (h : OnRun E ω ω' σ σf msf Δ) (a : Act ℕ (V L)) (h' : OnRun E ω ω' ((E.go ω a σ).getD σ) σf msf Δ)
    (hf : Follows E ω ω' ((E.go ω a σ).getD σ) ms m g) (hm : ∀ z, z ∈ ms ↔ z ∈ pairs E ((E.go ω a σ).getD σ)) :
    E.goSim ω' m a ((E.move ω Δ).state σ) = (E.go ω a σ).map (E.move ω Δ).state := by
  have hs := same_own h
  have ha x hx b := agrees h h' (below_go a σ) hf (x := x) hx b
  have hv pid x b r := values (pid := pid) (x := x) (b := b) (r := r) h h' hf hm
  have hcap := h.now.cap
  have hon : ∀ s j, (E.c ω).honest s j = false → (E.move ω Δ).hon s j = false := fun s j hc =>
    decide_eq_false fun hp => by
      have : (E.c ω).honest s j = true := hp j List.mem_cons_self
      rw [hc] at this
      cases this
  have ht : ∀ x ∈ σ.procs, ∀ s j, x.approvesTask s → s.party' j = some x.party → positionIn s.hd.target x.party = some j ∨
      (E.move ω Δ).Γ s j = 0 ∧ (E.move ω Δ).Γ s ((positionIn s.hd.target x.party).getD 0) = 0 := fun x hx s j h1 h2 => by
    by_cases k : s.hd.kind = .sign
    · exact .inr ⟨h.link.still s _ (.inr (.inl k)), h.link.still s _ (.inr (.inl k))⟩
    · exact .inl ((ha x hx (.join s)).target s j h1 k h2)
  have hq : ∀ q, ∀ x ∈ σ.procs, ∀ s, x.approvesTask s → q ∈ s.committee.ps → (E.c ω).cor q →
      (E.move ω Δ).lag s ((positionIn s.committee q).getD 0) = 0 := fun q x hx s h1 h2 h3 =>
    ((ha x hx (.join s)).cor s q h3).resolve_right fun k => k.elim (· h2) (· h1)
  have hk : keys ω'.τ = keys ω.τ := by
    funext s b i
    simp only [keys, fun l => h.link.rest (.key s b i l) fun _ _ _ _ _ _ e => nomatch e]
  unfold Env.goSim Env.go at *
  rw [move_eq, move_eq] at *
  rw [h.link.kept.2, resolve_moved (μ := E.move ω Δ) hk fun _ _ => rfl]
  clear h h' hf hm
  generalize E.c ω = c at *
  generalize E.move ω Δ = μ at *
  cases h0 : E.p.resolve ω.τ ω.ς σ a with
  | none => rfl
  | some b =>
    rw [h0] at hv
    simp only [Option.map_some, Option.bind_some] at hv ⊢
    by_cases hl : ∀ pid y, b ≠ .loc pid y
    · rw [play_other (other_twin hs hon ht hq hl).1, (other_twin hs hon ht hq hl).2, filter_moved]
    · push Not at hl
      obtain ⟨pid, y, rfl⟩ := hl
      by_cases hc : ∀ σ₁, c.step .none (.loc pid y) σ = some σ₁ → E.p.Capped σ₁
      · rw [← filter_moved, loc_twin hs ha fun x z hx hz => ?_]
        have e : c.step .none (.loc pid y) σ = some (σ.add pid x z) := by rw [step_loc_eq, hx]; simp [hz]
        refine hv pid x y z hx hz ?_
        rw [e, Option.filter_some, if_pos (by simpa using hc _ e)]
        rfl
      · push Not at hc
        obtain ⟨σ₁, e, hgt⟩ := hc
        have : ∃ s st, Starts (.loc pid y) pid s st := by
          by_contra hn
          refine hgt (capped_mono hcap fun s st run pub hst k => (Both.step_used_start e hst k).resolve_right ?_)
          rintro ⟨pid', e' | e'⟩ <;> cases e'
          · exact hn ⟨s, st, .inl rfl⟩
          · exact hn ⟨s, st, .inr rfl⟩
        obtain ⟨s, st, hst⟩ := this
        have hp := none_of_used (p := E.p) (start_play hs ha hst)
        have ei : imageOf μ.toMove₂ σ (.loc pid y) = .loc pid y :=
          image_fixed _ fun _ => by rcases hst with e | e <;> cases e <;> rfl
        have hn : ((c.step .none (.loc pid y) σ).filter fun σ' => E.p.Capped σ') = none := by
          rw [e, Option.filter_some, if_neg (by simpa using hgt)]
        rw [hn] at hp
        rw [ei, hn, Option.isNone_iff_eq_none.1 hp]
        rfl
end Gyre.Async.Coupling
