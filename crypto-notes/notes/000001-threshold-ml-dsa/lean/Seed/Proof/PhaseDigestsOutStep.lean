import Seed.Proof.PhaseDigestsOut
import Seed.Proof.PhaseDigestsSwap
/-! # One call: the answers agree and the states stay matched -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {h : In w.toCore Hs → Hs} {L : Finset (In w.toCore Hs)} {J : Finset Hs} {j : F}
  {ω : Om Sd Cn Hs w} {u : DCall w.toCore Hs} {a : St Hs w} {y : Inbox F (τ w.toCore Hs)} {σ' : Scene F (τ w.toCore Hs)}

theorem Alike.tests {τ : Types} {q : Plan F τ} {e : Env F τ} {v v'} (al : Alike q e v v') (s i) :
    (∀ a, v' s i = some a → (∀ d, a.1 = .deal d → q.part a.2.1 = d.1 e.me) ∧ ∀ d, a.1 = .spread d →
      q.slice a.2.2 = d e.me) ↔ ∀ a, v s i = some a → (∀ d, a.1 = .deal d → q.part a.2.1 = d.1 e.me) ∧
        ∀ d, a.1 = .spread d → q.slice a.2.2 = d e.me := by
  by_cases b : s = .deal
  · subst b
    rcases al.deal i with r | ⟨d, p, p', l, r, r', n⟩
    · rw [r]
    · exact iff_of_false (fun k => n.2 ((k _ r').1 d rfl)) fun k => n.1 ((k _ r).1 d rfl)
  by_cases b' : s = .spread
  · subst b'
    rcases al.spread i with r | ⟨d, p, l, l', r, r', n⟩
    · rw [r]
    · exact iff_of_false (fun k => n.2 ((k _ r').2 d rfl)) fun k => n.1 ((k _ r).2 d rfl)
  rw [al.rest s b b']

section Round
variable (t : At kem c L J ω (.act (.round j y)) a) (mt : Match c ω.2.1 σ' a.1) (hj : j ∈ w.base.committee)
include t mt hj
theorem At.alike : Alike (gR kem ω).plan ((gR kem ω).env j) (dgV ω.2.1 c ((gOf kem ω).heard a.1 j
    (upX ω.2.1 c a.2.1 j y))) ((gR kem ω).heard σ' j y) := by
  obtain ⟨a1, a2, a3⟩ := t.attach mt hj
  have := alike_under (q := (gR kem ω).plan) (e := (gR kem ω).env j) a1 a2 a3 (dgM ω.2.1 c (a.1.mem j))
  rw [view_dg t.zero t.clear.1 (t.lite.mem j).keeps (t.heard hj) t.hidden] at this
  rw [Host.heard, Host.heard, mt.mem]
  exact this
theorem At.both (H) : round (gR kem ω).plan H ((gR kem ω).env j) (dgM ω.2.1 c (a.1.mem j)) ((gR kem ω).filtered σ' y) =
      round (gR kem ω).plan H ((gR kem ω).env j) (dgM ω.2.1 c (a.1.mem j)) (dgX ω.2.1 c (inbox kem c ω a j y)) ∧
    catchUp (gR kem ω).plan (dgM ω.2.1 c (a.1.mem j)) ((gR kem ω).filtered σ' y) =
      catchUp (gR kem ω).plan (dgM ω.2.1 c (a.1.mem j)) (dgX ω.2.1 c (inbox kem c ω a j y)) :=
  let ⟨a1, a2, a3⟩ := t.attach mt hj
  round_attach hj (fun _ r => Eq.symm r) (t.second mt) a1 a2 a3
theorem At.mid : mid (gR kem ω).plan (σ'.mem j) ((gR kem ω).filtered σ' y) =
    dgM ω.2.1 c (mid (gOf kem ω).plan (a.1.mem j) (inbox kem c ω a j y)) := by
  rw [mt.mem, ← mid_dg t.zero t.clear.1 (t.lite.mem j).keeps (t.heard hj) t.hidden t.base]
  exact if_congr Iff.rfl (t.both mt hj ((gR kem ω).tablesOf (σ'.mem j) y)).2 rfl
theorem At.listed : (gR kem ω).listed (σ'.mem j) ((gR kem ω).filtered σ' y) =
    (gOf kem ω).listed (a.1.mem j) (inbox kem c ω a j y) := by
  refine if_congr (by rw [mt.mem]; rfl) ?_ (congrArg (fun n => (frameOf (gR kem ω).plan n).joins) (t.mid mt hj))
  have := (t.alike mt hj).rest .join nofun nofun
  refine Eq.trans ?_ (joinsIn_dg (e := ω.2) (c := c))
  unfold joinsIn
  rw [show (view _ _ _).1 .join = _ from this, mt.mem]
  rfl
theorem At.tables : (gR kem ω).tablesOf (σ'.mem j) ((gR kem ω).filtered σ' y) =
    (gR kem ω).tablesOf (dgM ω.2.1 c (a.1.mem j)) (dgX ω.2.1 c (inbox kem c ω a j y)) := by
  rw [Host.tablesOf, t.listed mt hj, ← listed_dg t.zero t.clear.1 (t.lite.mem j).keeps (t.heard hj) t.hidden t.base,
    mt.mem]
  rfl
theorem At.seeds : seedsIn (gR kem ω).plan (σ'.mem j) ((gR kem ω).heard σ' j y) =
    seedsIn (gOf kem ω).plan (a.1.mem j) ((gOf kem ω).heard a.1 j (upX ω.2.1 c a.2.1 j y)) := by
  refine Eq.trans ?_ (seeds_dg (e := ω.2) (c := c))
  unfold seedsIn
  rw [(t.alike mt hj).rest .reveal nofun nofun, mt.mem]
theorem At.bodies (s : Step) : (fun i => ((gR kem ω).heard σ' j y s i).map (·.1)) =
    fun i => (((gOf kem ω).heard a.1 j (upX ω.2.1 c a.2.1 j y) s i).map (·.1)).map (dgB ω.2.1 c) := funext fun i => by
  rw [(t.alike mt hj).body, dgV, Option.map_map, Option.map_map]
  rfl
omit hj in
theorem At.posts : Host.signed ((gR kem ω).filtered σ' y) = dgX ω.2.1 c (Host.signed (inbox kem c ω a j y)) := by
  refine Prod.ext (funext₂ fun s i => ?_) (t.second mt)
  simp only [Host.signed, dgX]
  rcases t.first mt s i with r | ⟨b, -, -, r3, -, r5, r6⟩
  · simp only [r.1, r.2, Option.map_none]
  · simp only [r5, r6, Option.map_some, dg_upCtx t.zero, upGot_fst, dg_upB t.zero r3]
theorem At.extends {n} : (gR kem ω).Extends σ' n ((gR kem ω).filtered σ' y) ↔
    (gOf kem ω).Extends a.1 n (inbox kem c ω a j y) := by
  have e1 : (under ((gR kem ω).filtered σ' y) (.name n)).1 .decide =
      (under (dgX ω.2.1 c (inbox kem c ω a j y)) (dgCtx ω.2.1 c (.name n))).1 .decide := by
    simp only [under, (t.attach mt hj).1 .decide nofun nofun]; rfl
  have e2 : (under ((gR kem ω).filtered σ' y) (.name n)).2 =
      (under (dgX ω.2.1 c (inbox kem c ω a j y)) (dgCtx ω.2.1 c (.name n))).2 := by
    simp only [under, t.second mt]; rfl
  have two := fun i => twice_dg (t.heard hj) (s := .decide) (i := i) (u := .name n) (u' := .name n) rfl rfl
  unfold Host.Extends Host.Honest
  dsimp only
  simp only [e1, e2, two, mt.mem, mt.corrupt]
  refine forall₃_congr fun l _ _ => and_congr (forall_congr' fun i => ?_) Iff.rfl
  rw [under_dg (t.heard hj) (u := .name n) rfl]
  simp only [dgM, dgV]
  rcases e : (a.1.mem l).seen .decide i with _ | b
  · simp
  simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', Prod.map_snd]
  refine or_congr_left ?_
  rcases e' : (under (inbox kem c ω a j y) (.name n)).1 .decide i with _ | b'
  · simp
  simp only [Option.map_some, Option.some.injEq]
  exact ((t.heard hj).first _ _ _ (under_some.1 e')).2.2.1.inj ((t.lite.mem l).seen _ _ _ e).2.1
theorem At.final {n} : (∀ u ∈ σ'.final n, u = Host.signed ((gR kem ω).filtered σ' y)) ↔
    ∀ u ∈ a.1.final n, u = Host.signed (inbox kem c ω a j y) := by
  rw [mt.final, t.posts mt]
  rcases e : a.1.final n with _ | u
  · simp
  simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨fun r => Prod.ext (funext₂ fun s i => ?_) (funext₂ fun s i => ?_), fun r => by rw [r]⟩
  · have := congrFun (congrFun (congrArg Prod.fst r) s) i
    simp only [dgX, Host.signed] at this ⊢
    cases e1 : u.1 s i <;> cases e2 : (inbox kem c ω a j y).1 s i <;>
      simp only [e1, e2, Option.map_some, Option.map_none, reduceCtorEq] at this ⊢
    obtain ⟨k1, k2⟩ := (t.lite.final n u e).1 s i _ e1
    obtain ⟨-, k3, k4, -⟩ := (t.heard hj).first s i _ e2
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact congrArg some (Prod.ext ((k1.1.inj k3).1 this.1) (Prod.ext ((k2.1.inj k4).1 this.2.1) this.2.2))
  · have := congrFun (congrFun (congrArg Prod.snd r) s) i
    simp only [dgX, Host.signed] at this ⊢
    cases e1 : u.2 s i <;> cases e2 : (inbox kem c ω a j y).2 s i <;>
      simp only [e1, e2, Option.map_some, Option.map_none, reduceCtorEq] at this ⊢
    exact congrArg some ((pair_inj (((t.lite.final n u e).2 s i _ e1).imp (·.1) (·.1))
      ((t.heard hj).second s i _ e2)).1 (Option.some.inj this))
theorem At.timely : (gR kem ω).Timely σ' j y ↔ (gOf kem ω).Timely a.1 j (upX ω.2.1 c a.2.1 j y) := by
  have rd : Read ω.2.1 c L j ((gOf kem ω).heard a.1 j (upX ω.2.1 c a.2.1 j y)) := read_view (t.heard hj) t.hidden
  have mem : ∀ s i b, (gOf kem ω).heard a.1 j (upX ω.2.1 c a.2.1 j y) s i = some b → i ∈ w.base.committee :=
    fun s i b e => (inbox_ok t.zero t.tame (under_some.1 e)).1
  have bd := t.bodies mt hj
  have al := t.alike mt hj
  have fi := fun n => t.final mt hj (n := n)
  have ex := fun n => t.extends mt hj (n := n)
  unfold Host.Timely
  dsimp only
  generalize (gOf kem ω).heard a.1 j (upX ω.2.1 c a.2.1 j y) = v at *
  rw [mt.mem, mt.corrupt]
  refine forall₃_congr fun s _ _ => and_congr ?_ (and_congr (forall₂_congr fun i _ => ?_)
    (and_congr (forall_congr' fun i => ?_) (imp_congr_right fun _ => and_congr (fi _) (ex _))))
  · rw [mt.board, bd]
    refine ⟨fun k b e => funext fun i => ?_, fun k b e => ?_⟩
    · have := congrFun (k _ (Option.mem_map_of_mem _ e)) i
      cases e1 : b i <;> cases e2 : v s i <;> simp only [e1, e2, Option.map_some, Option.map_none] at this ⊢ <;>
        try cases this
      exact congrArg some (((t.lite.board _ _ _ e i _ e1).1.inj (rd.first _ _ _ e2).2.1).1 (Option.some.inj this))
    · obtain ⟨b', e', rfl⟩ := Option.map_eq_some_iff.1 e
      rw [k b' e']
  · simpa only [Option.isSome_map] using iff_of_eq (congrArg (·.isSome = true) (congrFun (bd s) i))
  · refine (al.tests s i).trans ?_
    rw [dgV]
    rcases e : v s i with _ | ⟨b, p, l⟩
    · simp only [Option.map_none, reduceCtorEq, false_imp_iff, implies_true]
    have st := (rd.first _ _ _ e).1
    simp only [Option.map_some, Option.some.injEq, forall_eq']
    cases b <;> simp only [dgB, reduceCtorEq, false_imp_iff, implies_true, Body.deal.injEq, Body.spread.injEq,
      forall_eq', and_true, true_and] <;> cases st
    · exact part_test t.clear.1 hj rd (mem _ _ _ e) e
    · exact slice_test t.clear.1 hj rd (mem _ _ _ e) e
theorem At.jammed : (gR kem ω).Jammed σ' j y ↔ (gOf kem ω).Jammed a.1 j (upX ω.2.1 c a.2.1 j y) := by
  unfold Host.Jammed
  dsimp only
  rw [t.seeds mt hj]
  refine (and_congr_left' (by rw [mt.mem]; rfl)).trans (and_congr_right fun hl => ?_)
  have e1 : catchUp (gR kem ω).plan (σ'.mem j) ((gR kem ω).filtered σ' y) =
      dgM ω.2.1 c (catchUp (gOf kem ω).plan (a.1.mem j) (inbox kem c ω a j y)) :=
    (if_pos (by rw [mt.mem]; exact hl)).symm.trans ((t.mid mt hj).trans (congrArg _ (if_pos hl)))
  have e2 : (nameOf (gOf kem ω).plan (a.1.mem j), (gOf kem ω).listed (a.1.mem j) (inbox kem c ω a j y)) =
      runOf (gOf kem ω).plan (catchUp (gOf kem ω).plan (a.1.mem j) (inbox kem c ω a j y)) :=
    Prod.ext (catchUp_name (q := (gOf kem ω).plan) _).symm ((if_neg (by rw [hl]; nofun)).trans (by rw [if_pos hl]; rfl))
  rw [e1, Host.tablesOf, t.listed mt hj, mt.mem]
  refine exists₂_congr fun i i' => exists_congr fun s => and_congr_right fun _ => exists_congr fun s' =>
    and_congr_right fun _ => iff_of_eq ?_
  exact congrArg (fun r : w.τ.Run =>
    let p := keyPair (gOf kem ω).plan ((gOf kem ω).tablesOf (a.1.mem j) (inbox kem c ω a j y))
      (nameOf (gOf kem ω).plan (a.1.mem j)) i' s'
    Frame.joins (frameOf (gOf kem ω).plan (catchUp (gOf kem ω).plan (a.1.mem j) (inbox kem c ω a j y))) i =
      some (keyPair (gOf kem ω).plan ((gOf kem ω).tablesOf (a.1.mem j) (inbox kem c ω a j y))
        (nameOf (gOf kem ω).plan (a.1.mem j)) i s).1 ∧
    Frame.joins (frameOf (gOf kem ω).plan (catchUp (gOf kem ω).plan (a.1.mem j) (inbox kem c ω a j y))) i' = some p.1 ∧
      i ≠ i' ∧ (gOf kem ω).plan.kem.decaps p.2 ((gOf kem ω).plan.kem.encaps p.1 (r, i, s, i')).1 ≠
        ((gOf kem ω).plan.kem.encaps p.1 (r, i, s, i')).2) e2
omit hj in
theorem At.out : (gR kem ω).out σ' j y = dgOut ω.2.1 c (outOf kem c ω a j y) := by
  have hp : ∀ m' u, outOf kem c ω a j y = some (m', some u) → ∀ i ∈ w.base.committee, .part (u.2.2.1 i) ∈ L :=
    fun m' u e i hi => t.subL (mem_union_right _ (by
      rw [e]; exact mem_shown.2 (.inl ⟨i, hi, .inl rfl⟩)))
  unfold outOf Host.out at *
  dsimp only at *
  rw [mt.corrupt, mt.wiped]
  refine ite_out (by rw [mt.mem]; rfl) (fun r => ?_) fun _ => rfl
  have hj := (mem_sdiff.1 r.1).1
  rw [if_pos r] at hp
  rw [t.tables mt hj, mt.mem, (t.both mt hj _).1]
  exact round_dg t.zero t.clear.1 (t.lite.mem j).keeps (t.heard hj) t.hidden t.base t.agrees hj rfl hp
end Round

variable (t : At kem c L J ω u a) (mt : Match c ω.2.1 σ' a.1)
include t mt
theorem At.step (hm : ∀ i, Holds ω.2.1 c (gOf kem ω).plan L J ((hstep kem c ω a u).1.mem i)) :
    Match c ω.2.1 (serveD kem ω.1.1 ω.1.2.1 ω.2 u σ').2 (hstep kem c ω a u).1 := by
  rcases u with (i | i | ⟨j, y⟩ | r) | _ | _ | _ | _ <;> try exact mt
  · show Match c ω.2.1 ((gR kem ω).step σ' (.corrupt i)) ((gOf kem ω).step a.1 (.corrupt i))
    simp only [Host.step, mt.wiped, mt.exposed, mt.corrupt]
    rw [show (gR kem ω).first = (gOf kem ω).first from rfl, show (gR kem ω).limit = (gOf kem ω).limit from rfl,
      show (gR kem ω).plan.committee = (gOf kem ω).plan.committee from rfl]
    split_ifs
    · exact ⟨rfl, rfl, rfl, mt.mem, mt.log, mt.board, mt.late, mt.jammed, mt.fixed, mt.secret, mt.final⟩
    · exact ⟨rfl, rfl, rfl, mt.mem, mt.log, mt.board, mt.late, mt.jammed, mt.fixed, mt.secret, mt.final⟩
    · exact mt
  · exact ⟨mt.corrupt, congrArg (insert i) mt.wiped, mt.exposed, mt.mem, mt.log, mt.board, mt.late, mt.jammed, mt.fixed,
      mt.secret, mt.final⟩
  · show Match c ω.2.1 ((gR kem ω).step σ' (.round j y)) ((gOf kem ω).step a.1 (.round j (upX ω.2.1 c a.2.1 j y)))
    have ho := t.out mt
    have hm := hm j
    change Holds _ _ _ _ _ (((gOf kem ω).step a.1 (.round j (upX ω.2.1 c a.2.1 j y))).mem j) at hm
    unfold outOf at ho
    simp only [Host.step] at hm ⊢
    rw [ho]
    rcases e : (gOf kem ω).out a.1 j (upX ω.2.1 c a.2.1 j y) with _ | ⟨m, o⟩
    · exact mt
    rw [e] at hm
    simp only [Function.update_self] at hm
    have hj := (out_round e).1
    refine ⟨mt.corrupt, mt.wiped, mt.exposed, fun i => ?_, ?_, fun n s => ?_, ?_, ?_, mt.fixed, ?_, fun n => ?_⟩ <;>
      simp only [dgOut, Option.map_some]
    · by_cases b : i = j
      · rw [b, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne b, Function.update_of_ne b, mt.mem]
    · rw [mt.log, List.map_append]
      cases o <;> rfl
    · rw [t.bodies mt hj, mt.board, mt.mem]
      by_cases b : n = nameOf (gOf kem ω).plan (a.1.mem j) ∧ (a.1.mem j).last = some s
      · rw [if_pos (by exact b), if_pos (by exact b)]
        cases a.1.board n s <;> rfl
      · rw [if_neg (by exact b), if_neg (by exact b)]
    · simp only [mt.late, t.timely mt hj, t.jammed mt hj]
    · simp only [mt.jammed, t.jammed mt hj]
    · rw [mt.secret, mt.exposed]
      by_cases b : m.went ∧ a.1.secret = none
      · rw [if_pos b, if_pos (by exact b), t.family mt hm (hm.go b.1).1]
        rfl
      · rw [if_neg b, if_neg (by exact b)]
    · rw [t.posts mt, mt.final, mt.mem]
      by_cases b : n = nameOf (gOf kem ω).plan (a.1.mem j) ∧ (a.1.mem j).last = some .reveal
      · rw [if_pos (by exact b), if_pos (by exact b)]
        cases a.1.final n <;> rfl
      · rw [if_neg (by exact b), if_neg (by exact b)]
  · show Match c ω.2.1 ((gR kem ω).step σ' (.fix r)) ((gOf kem ω).step a.1 (.fix r))
    simp only [Host.step, t.signed mt, mt.corrupt, mt.mem, mt.fixed]
    by_cases c1 : w.base.T ≤ #{i ∈ w.base.committee | Host.Signed a.1 i r}
    · rw [if_pos (by exact c1), if_pos (by exact c1)]
      exact ⟨rfl, mt.wiped, mt.exposed, mt.mem, mt.log, mt.board, mt.late, mt.jammed, rfl, mt.secret, mt.final⟩
    · rw [if_neg (by exact c1), if_neg (by exact c1)]
      exact mt
theorem At.disorder (b : (gR kem ω).Disorder σ') : (gOf kem ω).Disorder a.1 := by
  rcases b with ⟨i, b1, l, b⟩ | b | b | b | b
  · rw [mt.mem] at b1
    refine .inl ⟨i, b1, l, ?_⟩
    rw [mt.mem, mt.mem] at b
    refine b.imp (.imp_right fun n e => n ?_)
      (.imp_right fun ⟨X, s, r⟩ => ⟨X, s, (t.log mt (b := .reveal s) trivial).1 r⟩)
    rw [context_dg t.zero (t.lite.mem l).keeps, context_dg t.zero (t.lite.mem i).keeps, e]
  · simp only [Host.Framed, mt.mem, mt.exposed] at b
    exact .inr (.inl b)
  · simp only [Host.Misblamed, mt.mem, mt.corrupt, mt.late] at b
    exact .inr (.inr (.inl b))
  · simp only [Host.RanOut, mt.mem, mt.corrupt, mt.late] at b
    exact .inr (.inr (.inr (.inl b)))
  · simp only [Host.Apart, Host.Honest, mt.mem, mt.corrupt, mt.late] at b
    exact .inr (.inr (.inr (.inr b)))
theorem At.false (b : (gR kem ω).FalseSquares σ' ∨ (gR kem ω).FalseRoot σ') :
    (gOf kem ω).FalseSquares a.1 ∨ (gOf kem ω).FalseRoot a.1 := by
  rcases b with ⟨i, b1, b2, b3⟩ | b
  · simp only [mt.mem, mt.exposed, mt.secret] at b1 b2 b3
    rw [t.through mt (t.lite.mem i) ((t.lite.mem i).go b1).1] at b3
    exact .inl ⟨i, b1, b2, b3⟩
  · simp only [Host.FalseRoot, mt.fixed, mt.secret] at b
    exact .inr b
end Seed.Phase.Real
