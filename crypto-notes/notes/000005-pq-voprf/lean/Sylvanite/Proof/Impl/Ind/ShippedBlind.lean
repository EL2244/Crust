import Sylvanite.Proof.Impl.Ind.ShippedRel
/-! Blind. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Hold Tok Tok.Engine Impl.Tok Impl.Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
open scoped Classical
variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {g : Config} {sh : sylvanite_core.scheme.Shape}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} {M : Model Q R}
  {short : Bytes → Comp Q R (Option Bytes)} {ρ : Serves I g sh S short H}
  {c c' : S.Clients} {p : Client K St} {d : Ideal g} {out : ℕ → List Bytes} {v num : ℕ} {h h₁ h' : holder.Holder K St}
  {k k₁ : Link} {x x₁ : Seat} {e : Host} {n : U64} {t : V} {xs₀ : alloc.vec.Vec V} {now : U64}

theorem Here.blinded (a : Here p d out) (q : p.obj v = some (some h)) (st : Stage (List Bytes)) (z : Stage Unit)
    (f : z = st.forget) (ok : st = p.job n.val ∨ st = .over ∨ ∃ r t, st = .sent v r t) :
    Here { p with obj := update p.obj v (some (some h')), job := update p.job n.val st }
      { d with link := update d.link v (some (some k₁)), job := update d.job n.val z } (update out n.val (out n.val)) := by
  subst f
  rw [update_eq_self]
  refine { a with job := fun w => ?_, names := fun w => ?_, home := fun w v' r t e => ?_, out := fun w r t y e => ?_ } <;>
    simp only [update_apply] at *
  · split; exacts [rfl, a.job w]
  · split; exacts [rfl, a.names w]
  · split
    · exact ⟨_, rfl⟩
    · split at e
      · rcases ok with rfl | rfl | ⟨_, _, rfl⟩
        exacts [a.home _ _ _ _ e, (nomatch e), by cases e; exact (‹¬ _› rfl).elim]
      · exact a.home _ _ _ _ e
  · split at e
    · rcases ok with rfl | rfl | ⟨_, _, rfl⟩
      exacts [‹w = _› ▸ a.out _ _ _ _ e, (nomatch e), nomatch e]
    · exact a.out _ _ _ _ e

/-- A refusal. -/
theorem blind_refused (a : Here p d out) (q : p.obj v = some (some h))
    (ek : k₁ = if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k)
    (t₁ : Paired ρ c p.job d.period v h₁ k₁ num x₁) (ph : x₁.phase = x.phase) (ld : x₁.loaded = x.loaded) {y} (ny : y ≠ .Blind) :
    Afterwards ρ c p d out v h k num x (.Blind n t xs₀ now) e (some (0, .Fail y, h₁, p.record))
      ((((0, some (.error y)), (false, false), x₁, c.sessions.length), c.keys.length, out n.val), c) := by
  have nt : p.note v h.key_ref (.Blind n t xs₀ now) (.Fail y) = update p.job n.val (p.job n.val) := by
    rw [update_eq_self]; cases y <;> first | rfl | exact (ny rfl).elim
  refine ⟨_, _, _, _, k₁, rfl, rfl, ?_⟩
  simp only [nt, Ideal.act, ← ek, jobOf]
  refine ⟨a.blinded q _ _ (by rw [← a.job]; cases d.job n.val <;> rfl) (.inl rfl), trivial, by subst ek; split <;> rfl, trivial, ?_,
    fun _ _ _ _ _ => by rw [update_eq_self], trivial, trivial,
    { Grows.refl (x := x) with sent := ⟨0, fun _ _ z => .inl (by simpa only [Sent, ph] using z)⟩ }⟩
  rw [update_eq_self, ← ld]
  exact { t₁ with obj := t₁.obj.renum _ }

/-- The job begins, or Blind fails. -/
theorem blind_made (a : Here p d out) (q : p.obj v = some (some h))
    (ek : k₁ = if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k)
    (t₁ : Paired ρ c p.job d.period v h₁ k₁ num x₁) (ph : x₁.phase = x.phase) (ld : x.loaded = true)
    (rf : b h.key_ref = k.ref) (fr : p.job n.val = .fresh) (w : WF h') {y jb m} {pn : Phase Unit} {ok : Bool} (pt : Puts h₁ n jb h')
    (hk : c'.keys = c.keys) (hv : c'.valid = c.valid) (len : c'.sessions.length = c.sessions.length + m)
    (hs : ∀ (j : ℕ) z, c.sessions[j]? = some z → c'.sessions[j]? = some z)
    (cs : ok = false ∧ y = .Fail .Blind ∧ pn = .over ∧ jb = none ∨ ok = true ∧ ∃ rq j κ ac σ, y = .Request rq ∧
      pn = .sent c.sessions.length k.ref (b t) ∧ jb = some j ∧ h₁.key = some κ ∧
      c'.sessions[c.sessions.length]? = some (some (ac, σ)) ∧ ρ.st κ j.state σ) :
    Afterwards ρ c p d out v h k num x (.Blind n t xs₀ now) e (some (0, y, h', p.record))
      ((((0, some (shown y)), (true, ok), { x₁ with phase := update x₁.phase n.val pn }, c.sessions.length + m),
        c.keys.length, out n.val), c') := by
  obtain ⟨st, est⟩ : ∃ st : Stage (List Bytes), st = if ok then .sent v k.ref (b t) else .over := ⟨_, rfl⟩
  have nt : p.note v h.key_ref (.Blind n t xs₀ now) y = update p.job n.val st := by
    rcases cs with ⟨rfl, rfl, -⟩ | ⟨rfl, _, _, _, _, _, rfl, -⟩ <;> simp [Client.note, est, rf]
  have df : d.job n.val = .fresh := by rw [a.job, fr]; rfl
  have o := t₁.obj
  have ns : (x₁.phase n.val).isSent = false := by
    cases z : x₁.phase n.val <;> try rfl
    have := (t₁.jobs _ _ _).2 ⟨_, z⟩; rw [fr] at this; cases this
  have ne : ∀ d' : U64, d'.val = n.val ↔ d' = n := fun d' => ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩
  obtain ⟨e₁, jo, op⟩ := pt
  obtain ⟨fi, su⟩ := sent_set o.fin n.val pn
  refine ⟨_, _, _, _, k₁, rfl, rfl, ?_⟩
  simp only [nt, Ideal.act, ← ek, jobOf, df, ld, if_true]
  refine ⟨a.blinded q _ _ (by subst est; cases ok <;> rfl) (.inr (by subst est; cases ok; exacts [.inl rfl, .inr ⟨_, _, rfl⟩])),
    trivial, by subst ek; split <;> rfl, trivial, ⟨⟨w, by rw [e₁]; exact o.same, by rw [e₁]; exact o.calm, by rw [e₁]; exact o.named,
      hv ▸ o.gate, by rw [e₁]; exact o.loaded, by rw [e₁, hk]; exact o.key, fun d' j r t' z => ?_, fun d' z => ?_, fi, ?_,
      by rw [e₁]; exact o.spent⟩, fun d' r t' => ?_, by rw [e₁]; exact t₁.era, t₁.due⟩, fun d' v' r t' nv => ?_, by rw [hk], len.symm,
    ⟨hk ▸ fun _ _ e => e, hv ▸ fun _ e => e, by omega, fun j z _ => hs j z, n.val, fun d' j ⟨r, t', z⟩ => ?_⟩⟩
  · have kk : h'.key = h₁.key := by rw [e₁]
    simp only [update_apply, ne, jo, kk] at z ⊢
    split at z
    · rcases cs with ⟨-, -, rfl, -⟩ | ⟨-, _, j', κ, ac, σ, -, rfl, rfl, z'⟩ <;> cases z
      exact ⟨j', κ, ac, σ, by rw [if_pos ‹_›], z'⟩
    · obtain ⟨y, κ, ac, σ, a₁, a₂, a₃, a₄⟩ := o.sent d' j r t' z
      exact ⟨y, κ, ac, σ, by rw [if_neg ‹_›]; exact a₁, a₂, hs _ _ a₃, a₄⟩
  · simp only [update_apply, ne, jo] at z ⊢
    split at z
    · rw [if_pos ‹_›]
      rcases cs with ⟨-, -, -, rfl⟩ | ⟨-, _, j', κ, ac, σ, -, rfl, -⟩
      exacts [rfl, nomatch z]
    · rw [if_neg ‹_›]; exact o.idle d' z
  · have := o.opened
    rw [o.idle n ns] at op
    rw [ns] at su
    dsimp only
    rcases cs with ⟨-, -, rfl, rfl⟩ | ⟨-, _, j', κ, ac, σ, -, rfl, rfl, -⟩ <;> simp [Phase.isSent] at op su <;> omega
  · simp only [update_apply]
    split
    · rcases cs with ⟨rfl, -, rfl, -⟩ | ⟨rfl, _, j', κ, ac, σ, -, rfl, -⟩ <;> simp [est]
    · exact t₁.jobs d' r t'
  · simp only [update_apply]
    split
    · subst d'; rw [fr]; subst est; cases ok <;> simp [nv.symm]
    · rfl
  · simp only [update_apply] at z
    split at z
    · rcases cs with ⟨-, -, rfl, -⟩ | ⟨-, _, j', κ, ac, σ, -, rfl, -, -, z', -⟩ <;> cases z
      exact .inr ⟨rfl, (List.getElem?_eq_some_iff.1 z').1, ‹_›⟩
    · exact .inl ⟨r, t', ph ▸ z⟩

set_option linter.unusedSimpArgs false in
theorem steps_blind (O : Ops I Bridge.once) (hM : M.Fixed H) (n t xs₀ now e) : Matches ρ M (.Blind n t xs₀ now) e := by
  intro c p d out v h k num x u a q l pr bar _
  have o := pr.obj
  obtain ⟨xs, exs⟩ : ∃ xs, (p.inputs n.val).getD (.new _) = xs := ⟨_, rfl⟩
  have ins : (d.inputs n.val).getD [] = xs.val.map b := by
    rw [a.inputs, ← exs]; cases p.inputs n.val <;> simp
  obtain ⟨x₁, ex⟩ : ∃ x₁, x₁ = if k.era < d.period then { x with spent := 0 } else x := ⟨_, rfl⟩
  obtain ⟨k₁, ek⟩ : ∃ k₁, k₁ = if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k := ⟨_, rfl⟩
  have ph : x₁.phase = x.phase := by subst ex; split <;> rfl
  have ld : x₁.loaded = x.loaded := by subst ex; split <;> rfl
  have st : ∀ y ∈ (draw (need I h)).support, ∃ s h' G', val (begin I Bridge.once h (if e.read then some p.record else none)
      (.Blind n t xs p.clock) (if e.coins then some y else none)) = some (s, h', G') ∧ WF h' ∧
      if e.read then ∃ z h₁, z.count.val = d.count.val ∧ h₁.key = h.key ∧ Paired ρ c p.job d.period v h₁ k₁ num x₁ ∧
        Starts I Bridge.once h₁ z n t xs (if e.coins then some y else none) s h' G'
      else s = .End (.Fail .Store) ∧ h' = h := fun y my => by
    obtain ⟨s, h', G', rec, eb, w, rd, bg⟩ := begin_ok (y := .Blind n t xs p.clock) (e := e) (rc := p.record)
      (G := if e.coins then some y else none) O o.wf o.calm fun κ z => by
        obtain ⟨ck, -, rk⟩ := o.key κ z
        obtain ⟨cm, em, μ, m₁, -, m₂⟩ := ρ.blind κ ck xs t.deref rk
        have nd : need I h = cm := by simp [need, z, em, val_ok]
        split
        · rw [nd, ← m₁] at my
          obtain ⟨⟨y, r⟩, mr, rfl⟩ := (PMF.mem_support_map_iff ..).1 my
          obtain ⟨_, ey, -⟩ := m₂ _ mr
          exact ⟨_, Bridge.with_some em (Bridge.draw_len (m₁ ▸ my)) ey⟩
        · exact ⟨_, Bridge.with_none em⟩
    refine ⟨s, h', G', eb, w, ?_⟩
    have rd := a.read rd
    split <;> rename_i rr
    · rw [if_pos rr] at rd
      obtain ⟨z, rfl, hz⟩ := rd
      obtain ⟨y', h₁, rn, bg⟩ := bg
      obtain ⟨-, r₂, -, r₄, r₅⟩ := pr.renew a hz rn
      exact ⟨y', h₁, r₂, by rw [r₄], by simpa only [ek, ex, rr, Bool.true_and, decide_eq_true_eq] using r₅, bg⟩
    · rw [if_neg rr] at rd; subst rd; exact ⟨bg.1, bg.2.1⟩
  have all : ∀ {o' : _ × M.σ}, o'.2 = u → (∀ y ∈ (draw (need I h)).support, ∀ s h' G',
      val (begin I Bridge.once h (if e.read then some p.record else none)
        (.Blind n t xs p.clock) (if e.coins then some y else none)) = some (s, h', G') →
      Afterwards ρ c p d out v h k num x (.Blind n t xs₀ now) e (finish I [e.first, e.second] (s, h') p.record) o'.1) →
      Lift (fun o o' => Afterwards ρ c p d out v h k num x (.Blind n t xs₀ now) e o o'.1 ∧ o'.2 = u) 0
        ((run (Q := Q) (R := R) I h p.record (.Blind n t xs p.clock) e).eval H) (PMF.pure o') := fun {o'} eu f => by
    simp only [run, eval_map, eval_coin]
    refine Lift.of_forall fun _ m₁ _ m₂ => ?_
    obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m₂
    obtain ⟨s, h', G', eb, -⟩ := st y my
    rw [eb]; exact ⟨f y my _ _ _ eb, eu⟩
  simp only [given, exs, jobOf, Ideal.see, ins, Shipped.serve, decide_eq_true_eq, ← ex]
  cases rr : e.read
  · simp only [Bool.not_false, if_true, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp]
    refine all rfl fun y my s h' G' eb => ?_
    obtain ⟨_, _, _, eb', -, z⟩ := st y my
    cases eb.symm.trans eb'
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa only [rr, Bool.false_eq_true, if_false] using z
    exact blind_refused a q (k₁ := k) (by simp [rr]) pr rfl rfl nofun
  have st' : ∀ y ∈ (draw (need I h)).support, ∀ s h' G', val (begin I Bridge.once h (if e.read then some p.record else none)
      (.Blind n t xs p.clock) (if e.coins then some y else none)) = some (s, h', G') → WF h' ∧ ∃ h₁, h₁.key = h.key ∧
      Paired ρ c p.job d.period v h₁ k₁ num x₁ ∧
      if ¬ Fits sh ((xs.val.map b).map List.length) t then s = .End (.Fail .Input) ∧ h' = h₁
      else if (!x₁.loaded || (x₁.phase n.val).isSent) = true then s = .End (.Fail .Unknown) ∧ h' = h₁
      else if (!decide (d.count.val < g.limit.val)) = true ∨ g.burst.val ≤ x₁.spent ∨ 64 ≤ {c | (x₁.phase c).isSent}.ncard
        then s = .End (.Fail .Limit) ∧ h' = h₁
      else ∃ κ z, h₁.key = some κ ∧ sylvanite_core.scheme.blind_with I Bridge.once κ xs t.deref
          (if e.coins then some y else none) = .ok (z, G') ∧ match z with
        | .Ok r => s = .End (.Request r.1) ∧ Puts h₁ n (some ⟨n, r.2⟩) h'
        | .Err _ => s = .End (.Fail .Blind) ∧ h' = h₁ := fun y my s h' G' eb => by
    obtain ⟨_, _, _, eb', w, z⟩ := st y my
    cases eb.symm.trans eb'
    rw [if_pos rr] at z
    obtain ⟨z, h₁, ec, eκ, t₁, bg⟩ := z
    have o₁ := t₁.obj
    have f₁ : Fits sh ((xs.val.map b).map List.length) t ↔ Fit h₁.shape t xs := by simp [Fits, Fit, o₁.same.2.1, b, bytesV]
    have f₂ : (!x₁.loaded || (x₁.phase n.val).isSent) = true ↔ h₁.key = none ∨ job h₁ n ≠ none := by
      rw [o₁.loaded, o₁.isSent]; cases h₁.key <;> cases job h₁ n <;> simp
    have f₃ : ((!decide (d.count.val < g.limit.val)) = true ∨ g.burst.val ≤ x₁.spent ∨ 64 ≤ {c | (x₁.phase c).isSent}.ncard) ↔
        Spent h₁ z ∨ 64 ≤ Hold.opened h₁ := by
      simp only [Spent, o₁.same.2.2.1, o₁.same.2.2.2.1, ec, o₁.opened, o₁.spent, sent, or_assoc]; simp
    refine ⟨w, h₁, eκ, t₁, ?_⟩
    simp only [f₁, f₂, f₃]
    simp only [Starts] at bg
    split_ifs at bg ⊢
    all_goals first | exact ⟨bg.1, bg.2.1⟩ | exact bg
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  by_cases c₁ : ¬ Fits sh ((xs.val.map b).map List.length) t <;> simp only [if_pos, if_neg, c₁, not_false_eq_true] at st' ⊢
  · simp only [pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp]
    refine all rfl fun y my s h' G' eb => ?_
    obtain ⟨-, h₁, -, t₁, rfl, rfl⟩ := st' y my _ _ _ eb
    exact blind_refused a q ek t₁ ph ld nofun
  by_cases c₂ : (!x₁.loaded || (x₁.phase n.val).isSent) = true
  · simp only [if_pos c₂] at st' ⊢
    simp only [pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp]
    refine all rfl fun y my s h' G' eb => ?_
    obtain ⟨-, h₁, -, t₁, rfl, rfl⟩ := st' y my _ _ _ eb
    exact blind_refused a q ek t₁ ph ld nofun
  simp only [if_neg c₂] at st' ⊢
  by_cases c₃ : (!decide (d.count.val < g.limit.val)) = true ∨ g.burst.val ≤ x₁.spent ∨ 64 ≤ {c | (x₁.phase c).isSent}.ncard
  · simp only [if_pos c₃] at st' ⊢
    simp only [pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp]
    refine all rfl fun y my s h' G' eb => ?_
    obtain ⟨-, h₁, -, t₁, rfl, rfl⟩ := st' y my _ _ _ eb
    exact blind_refused a q ek t₁ ph ld nofun
  simp only [if_neg c₃] at st' ⊢
  obtain ⟨lo, ns⟩ : x.loaded = true ∧ (x.phase n.val).isSent = false := by simpa [ld, ph] using c₂
  have fr : p.job n.val = .fresh := by
    simp only [Barred] at bar
    cases z : p.job n.val <;> simp only [z, not_true_eq_false, ne_eq, not_not] at bar
    · rfl
    · subst bar; obtain ⟨_, z⟩ := (pr.jobs _ _ _).1 z; rw [z] at ns; cases ns
  obtain ⟨κ, eκ⟩ := Option.isSome_iff_exists.1 (o.loaded ▸ lo)
  obtain ⟨ck, ec, rk⟩ := o.key κ eκ
  obtain ⟨cm, em, cp⟩ := ρ.blind κ ck xs t.deref rk
  have nd : need I h = cm := by simp [need, eκ, em, val_ok]
  have flat : ∀ {h₁ : holder.Holder K St}, Paired ρ c p.job d.period v h₁ k₁ num x₁ → Puts h₁ n none h₁ := fun t₁ =>
    have z := t₁.obj.idle n (ph ▸ ns)
    ⟨rfl, fun d' => by split; exacts [‹d' = n› ▸ z, rfl], by simp [z]⟩
  cases cn : e.coins
  · simp only [Bool.false_eq_true, if_false, Holder.simJob, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp]
    refine all rfl fun y my s h' G' eb => ?_
    obtain ⟨w, h₁, e₁, t₁, κ', z, e₂, bw, fin⟩ := st' y my _ _ _ eb
    cases (e₁.trans eκ).symm.trans e₂
    simp only [cn, Bool.false_eq_true, if_false] at bw
    cases Result.ok_injective (bw.symm.trans (Bridge.with_none em))
    obtain ⟨rfl, rfl⟩ := fin
    exact blind_made (m := 0) a q ek t₁ ph lo o.named fr w (flat t₁) rfl rfl rfl (fun _ _ e => e) (.inl ⟨rfl, rfl, rfl, rfl⟩)
  rw [bv_deref] at cp
  simp only [if_true, Holder.simJob, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, run, nd, eval_map, eval_coin, Scheme.clients, ec, hM.hon, eval_bind, eval_pure, bind_pure_map]
  refine Lift.map_iff (cp.lift.mono_support ?_)
  rintro cs mm ⟨lk, o'⟩ - ⟨y, ey, rel⟩
  obtain ⟨s, h', G', eb, -⟩ := st cs (nd ▸ mm)
  obtain ⟨w, h₁, e₁, t₁, κ', z, e₂, bw, fin⟩ := st' cs (nd ▸ mm) _ _ _ eb
  cases (e₁.trans eκ).symm.trans e₂
  simp only [cn, if_true] at bw
  cases Result.ok_injective (bw.symm.trans (Bridge.with_some em (Bridge.draw_len mm) ey))
  refine ⟨?_, rfl⟩
  simp only [comp_apply, eb, Option.bind_some]
  rcases y with ⟨rq, ss⟩ | er <;> cases rel
  · rename_i bb hb
    obtain ⟨rq', σ⟩ := bb
    obtain ⟨rfl, rs⟩ := hb
    obtain ⟨rfl, pt⟩ := fin
    exact blind_made (m := 1) a q ek t₁ ph lo o.named fr w pt rfl rfl (by simp) (fun _ _ e => snoc_get e)
      (.inr ⟨rfl, _, _, κ, _, σ, rfl, rfl, rfl, e₂, List.getElem?_concat_length, rs⟩)
  · obtain ⟨rfl, rfl⟩ := fin
    exact blind_made (m := 1) a q ek t₁ ph lo o.named fr w (flat t₁) rfl rfl (by simp) (fun _ _ e => snoc_get e)
      (.inl ⟨rfl, rfl, rfl, rfl⟩)

end Sylvanite.Ind.Shipped
