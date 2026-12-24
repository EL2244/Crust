import Gyre.Keyed.Quantum.Proof.FollowAlgebra
import Gyre.Keyed.Quantum.Proof.FollowMove
/-! # Follows: the move deal -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

theorem set_cases {A : Type} {l : List A} {a x} {n m : ℕ} (h : (l.set n a)[m]? = some x) : m = n ∧ x = a ∨ m ≠ n ∧ l[m]? = some x := by
  by_cases e : n = m
  · subst e; rw [List.getElem?_set_self'] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨Ne.symm e, by rwa [List.getElem?_set_ne e] at h⟩
theorem set_self {A : Type} {l : List A} {a x} {n : ℕ} (h : l[n]? = some x) : (l.set n a)[n]? = some a :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
theorem both_set {A B : Type} {P : A → B → Prop} {l l'} (h : List.Forall₂ P l l') (n : ℕ) {a b} (e : P a b) : List.Forall₂ P (l.set n a) (l'.set n b) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons h t ih => cases n; exacts [.cons e t, .cons h (ih _)]
theorem trim_trim {A : Type} [Zero A] (r : ℕ) (v : Rows p A) : trim r (trim r v) = trim r v := by
  funext t; simp only [trim]; split <;> rfl
theorem gaps_gaps (r M j) (u : Party p → Rows p Fq) : gaps r M j (gaps r M j u) = gaps r M j u := by
  funext l; simp only [gaps]; split; exacts [rfl, trim_trim ..]
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem rd_own (ν) (m : Mem p π) {sid} {j : Party p} (hj : j ∉ p.C) (l) : rd T z ν True m (.stream ((T.keys (sid, j)).1 l) sid j l) =
    inlay (m.streams (sid, j)).1 ((m.streams (sid, j)).2 l) (T (.inr (.inr (.inl (.stream ((T.keys (sid, j)).1 l) sid j l))))) := by
  unfold rd look
  simp only [true_or, and_true, hj, not_false_eq_true, if_true, drawn, side, priv, call, Prog.bind_eq, Prog.bind, evalT]
  erw [if_pos rfl]; rfl
theorem parcelV_cut (ν ν' i i') (m m' : Mem p π) (s b) {x x' : Proc p π} (h₁ : x'.party = x.party) (h₂ : x'.job = x.job) (sid M o k w) :
    parcelV (cut T s) z ν i m b x' sid M o k w = parcelV T z ν' i' m' b x sid M o k w := by
  funext l; unfold parcelV
  rw [h₁, h₂, rd_cut T z ν ν' i i' m m' s (.kappa ..) trivial]
  simp only [rd_cut T z ν ν' i i' m m' s (.mask ..) trivial]
theorem parcelV_congr (ν ν') (m m' : Mem p π) (b x sid M o k w) : parcelV T z ν True m b x sid M o k w = parcelV T z ν' True m' b x sid M o k w :=
  (parcelV_cut (s := lateStart) ν ν True True m m b rfl rfl ..).symm.trans (parcelV_cut ν ν' True True m m' _ b rfl rfl ..)
/-- The header and the process after a dealing with the polynomials `c` and the items `w`. -/
def dealtHead (T : Table p π) (z : Seeds p.N π) (m : Mem p π) (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π)
    (c : Rows p (Poly p)) (w : Party p → Rows p Fq) : Head p × (Party p → Option (Parcel π)) :=
  let P := parcelV T z 0 True m m.book x sid M o (T.keys (sid, x.party)) w
  let d := (roll (listed M)).map fun l => T.hash (.parcel (P l))
  (⟨d, values (listed M) x.party (header (rows x.job M) c (gammaV T sid x.party d)).sigma⟩, P)
theorem onT_seq (c : Tabs p π α) (f : α → Tabs p π β) : onT T (c >>= f) = onT T c >>= fun a => onT T (f a) := via_bind ..
/-- The end of a dealing in game 3, from the draw `w₀` of items, with the list `L`. -/
def dealtOut (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (n : ℕ) (x : Proc p π) (M : Hellos p π)
    (o : Party p → Sigs p π) (m : Mem p π) (w₀ : Party p → Rows p Fq) (L : Log p π) : Shut (Sent p π × Mem p π × Log p π) :=
  let sid := T.hash (.list x.task M {y | (o y.1 y.2).isSome}); let r := rows x.job M
  let w := gaps r (listed M) x.party w₀; let h := dealtHead T z m x sid M o (ω.1.of n) w
  π.sig.sign (z.id x.party).2 (enc (.header, T.hash (.head sid x.party h.1))) >>= fun σ =>
    pure ({ head := some h, sigs := fun _ => σ }, { m with
      book := { m.book with signed := (x.party, enc (.header, T.hash (.head sid x.party h.1))) :: m.book.signed }
      streams := Function.update m.streams (sid, x.party) (r, fun l t => (trim r (ω.1.of n) t).at l - w l t)
      state := { m.state with procs := m.state.procs.set n { x with
        batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := (T.keys (sid, x.party)).1, coins := (T.keys (sid, x.party)).2
        own := some h, mine := fun t => (trim r (ω.1.of n) t).at x.party } } }, L)
theorem draw_choose {A B C : Type} (q : PMF A) {P : C → Prop} {F : A → Shut B} (G : A → C → Shut B) (h : ∀ a, ∃ L, P L ∧ F a = G a L) :
    ∃ L : A → C, (∀ a, P (L a)) ∧ Prog.draw q F = sample q >>= fun a => G a (L a) := by
  choose L h₁ h₂ using h; exact ⟨L, h₁, congrArg (Prog.draw q) (funext h₂)⟩
theorem dealAt_three (hp : p.Ok) (hr : p.rows ≤ 2 ^ 24) (c n) {x : Proc p π} (hx : x.party ∉ p.C) (M a o) (m : Mem p π) (l) :
    if listV T z enc m.book c x M a o then ∃ l₁, After T l l₁ (insert (.list x.task M {y | (o y.1 y.2).isSome}) (vettedA c x.task M o)) ∧
      ∃ L : (Party p → Rows p Fq) → Log p π, (∀ w, l₁ <:+ L w) ∧ onT T (dealAt 3 z ω enc c n x M a o m l) =
        sample (unif (Party p → Rows p Fq)) >>= fun w₀ => dealtOut T z ω enc n x M o m w₀ (L w₀)
    else onT T (dealAt 3 z ω enc c n x M a o m l) = pure ({}, m, l) := by
  obtain ⟨l₁, e₁, a₁⟩ := gives_checkList (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m) (b := m.book) enc c hx M a o l
  unfold dealAt
  rw [eq_self (3 : Stage), onT_seq, onT_inside, e₁]
  split
  swap; · rfl
  rename_i ok
  rw [if_pos ok] at a₁
  have hM : p.f + 1 ≤ #{i | (listed M i).isSome} := by
    have := ok.2.1; have := hp.2.1; simp only [listed, Option.isSome_map]; omega
  refine ⟨l₁, a₁, draw_choose _ _ fun w₀ => ?_⟩
  unfold dealtOut
  generalize T.hash (.list x.task M {y | (o y.1 y.2).isSome}) = sid
  generalize hw : gaps (rows x.job M) (listed M) x.party w₀ = w
  let r := rows x.job M
  let m' : Mem p π := { m with streams := Function.update m.streams (sid, x.party) (r, fun l t => (trim r (ω.1.of n) t).at l - w l t) }
  have s₁ : (fun l => spread r (rd T z (nth ω.2) True m' (.stream ((T.keys (sid, x.party)).1 l) sid x.party l))) =
      fun l t => (trim r (ω.1.of n) t).at l - w l t := by
    funext l
    rw [rd_own _ _ hx]
    simp only [m', Function.update_self]
    erw [Alg.spread_inlay (min_le_left ..) hr]
    funext t; subst hw
    by_cases c : r ≤ t.val ∧ t.val < p.rows
    · simp only [trim, gaps, r] at c ⊢; split_ifs <;> simp [Poly.at, trim, *]
    · exact if_neg c
  have q₁ : (fun t => through (listed M) x.party fun l => (trim r (ω.1.of n) t).at l - w l t) = trim r (ω.1.of n) :=
    funext fun t => Alg.through_eq hp hM _ fun l hl => by simp [← hw, gaps, hl]
  obtain ⟨l₂, a₂, e₂⟩ := (Gives.each (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m') (b := m.book) fun l =>
    (Gives.ask (.stream ((T.keys (sid, x.party)).1 l) sid x.party l)).map (spread (p := p) r)).walk l₁
  obtain ⟨l₃, a₃, e₃⟩ := (gives_parcels (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m') (b := m.book) hx sid M o
    (T.keys (sid, x.party)) w).walk l₂
  obtain ⟨l₄, a₄, e₄⟩ := (gives_gamma (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m') (b := m.book) sid x.party
    (dealtHead T z m x sid M o (ω.1.of n) w).1.digests).walk l₃
  let e : Node p π := .head sid x.party (dealtHead T z m x sid M o (ω.1.of n) w).1
  refine ⟨(e, T.hash e) :: l₄, (a₂.1.trans (a₃.1.trans a₄.1)).trans (List.suffix_cons _ _), (onT_seq _ _).trans ?_⟩
  erw [pure_bind, onT_seq]
  simp only [hw]
  erw [onT_inside, e₂, s₁]
  simp only [congrFun q₁, sub_sub_cancel]
  erw [e₃, parcelV_congr _ 0 m' m, e₄, walk_signOn enc hx]
  have hh (γ) : header r (fun t => trim r (ω.1.of n) t) γ = header r (ω.1.of n) γ := by
    unfold header; rw [show (fun t => trim r (ω.1.of n) t) = trim r (ω.1.of n) from rfl, trim_trim]
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, walk_pure, map_pure, pure_bind]
  erw [hh]; rfl
/-- A list that a process hashes before it deals names no batch in which its party has dealt. -/
theorem Sound.unused {ν inl} {m : Mem p π} {l l' : Log p π} (S : Sound T z ν inl enc m l) (hν : Apart p ν) (hc : ¬ Clash l') (sub : l ⊆ l') {n : ℕ} {x}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = none) {M o sid} (hl : (.list x.task M o, sid) ∈ l') (hM : M x.party = some (x.nonce, x.spare.1))
    {w} (hw : Dealer m.state sid x.party w) : False := by
  obtain ⟨k, hk, F⟩ := S.fine hw.1
  obtain ⟨b, h₁, rfl⟩ := Option.map_eq_some_iff.1 hw.2.2
  obtain ⟨-, e, -⟩ := Node.list.inj (same hc (sub (F.listed b h₁).1) hl)
  have F' := S.procs n x hx
  have := (F.listed b h₁).2.1
  rw [e, hw.2.1, hM] at this
  cases hν n k F'.honest.2.1 F.honest.2.1 (by rw [← F'.honest.2.2, ← F.honest.2.2]; exact (Prod.mk.inj (Option.some.inj this)).1)
  cases hx.symm.trans hk
  rw [hb] at h₁; cases h₁
theorem late_deal {s : Late.State (kinds p π)} {n : ℕ} {y M obj} (d) (hy : s.procs[n]? = some y)
    (cond : y.batch = none ∧ M y.party = some y.hello ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y' ∈ s.procs, y'.party = i ∧ y'.job = y.job ∧ y'.hello = m) ∧
      ∀ b ∈ obj, (M b.1).isSome ∧ (M b.2).isSome ∧ (b.1 ∈ p.C ∨ b.2 ∈ p.C)) {sid} (sd : dig T mat (.list y.job M obj (s.named y)) = sid) :
    ∃ l r, ∀ (f : _ → Outer p π β), sim T ω mat Γ H E (ideal (.deal n M obj d) >>= f) s =
      let k : Late.Head (kinds p π) := ⟨d, ((kinds p π).coeff (listed M) y.party).symm (header (Late.rows y.job M) (ω.1.of n) (gammaV T sid y.party d)).sigma⟩
      let y' : Late.Proc (kinds p π) := { y with batch := some (sid, M), own := some k }
      sim T ω mat Γ H E (f (p.C.toList.flatMap fun i => List.ofFn fun t => (trim (Late.rows y.job M) (ω.1.of n) t).at i, some (y'.toFace, r)))
        { s with procs := s.procs.set n y', log := l } := by
  subst sd
  refine ⟨?_, ?_, fun f => ?_⟩
  rotate_left 2
  rw [sim_bind, sim_ideal]
  simp only [Late.drive, Late.Move.proc, hy]
  erw [if_pos cond, act_bind, act_hash, pure_bind]
  simp only [face, Late.Move.proc, set_self hy, Option.map_some]
  rfl
theorem step_deal : Step.Deal := by
  intro p π T z ω enc mat Γ G H E hp hT hr he hω n M a o u v hc S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ?_
  have rec₀ : v.1.state.record = u.1.state.record := by rw [R.state]
  have len := R.shadows.length_eq
  have idle (h : u.1.state.record = none ∨ u.1.state.procs[n]? = none) : Cp (fun y y' => ¬ Clash y.2.2 → y.1 = y'.1.1 ∧ Rel T z ω y.2 (y'.1.2, y'.2))
      (onT T (moveAt 3 z ω enc mat Γ H E (.deal n M a o) u.1 u.2)) (sim T ω mat Γ H E (mimic z enc mat Γ H E (.deal n M a o) v.1) v.2) := by
    have e (s : State p π) (h : s.record = none ∨ s.procs[n]? = none) : drive enc mat Γ H E z.public (.deal n M a o) s = pure ({}, s) := by
      unfold drive; rcases h with h | h <;> simp only [Move.proc, h] <;> split <;> first | rfl | simp_all
    have h' : v.1.state.record = none ∨ v.1.state.procs[n]? = none := h.imp rec₀.trans fun h => by
      rwa [List.getElem?_eq_none_iff, ← len, ← List.getElem?_eq_none_iff]
    have e₁ : moveAt 3 z ω enc mat Γ H E (.deal n M a o) u.1 u.2 = pure ({}, u.1, u.2) := by
      unfold moveAt; split
      · simp_all [Move.proc]
      · rw [if_neg (by decide), sieve_other Γ H E _ trivial, pure_bind]; dsimp only; rw [e _ h]; rfl
    have e₂ : mimic z enc mat Γ H E (.deal n M a o) v.1 = pure ({}, v.1) := by
      have s := sieve_other Γ H E v.1 (mv := .deal n M a o) trivial
      have e := e _ h'
      unfold mimic
      rcases h' with h' | h'
      · simp only [h', s, pure_bind, e]; rfl
      · cases v.1.state.record <;> simp only [Move.proc, h', s, pure_bind, e] <;> rfl
    rw [e₁, e₂]; exact Cp.pure fun _ => ⟨rfl, R⟩
  rcases hrec : u.1.state.record with _ | c
  · exact idle (.inl hrec)
  rcases hx : u.1.state.procs[n]? with _ | x
  · exact idle (.inr hx)
  obtain ⟨s₀, m₀, p₀, hx'⟩ := R.shadow hx
  have F := S.procs n x hx
  have e₁ := dealAt_three (T := T) (z := z) (ω := ω) (enc := enc) hp hr c n F.honest.1 M a o u.1 u.2
  have e₀ : moveAt 3 z ω enc mat Γ H E (.deal n M a o) u.1 u.2 = dealAt 3 z ω enc c n x M a o u.1 u.2 := by
    unfold moveAt; simp only [Move.proc, hrec, hx]
  rw [e₀]
  unfold mimic; simp only [Move.proc, rec₀, hrec, hx']
  rw [sim_gives T z ω mat Γ H E (gives_checkList enc c (x := { x with s1 := s₀, mine := m₀, points := p₀ }) F.honest.1 M a o)]
  have lv : listV (cut T v.2) z enc v.1.book c { x with s1 := s₀, mine := m₀, points := p₀ } M a o = listV T z enc u.1.book c x M a o := by
    rw [R.book]; rfl
  simp only [lv]
  split at e₁
  swap
  · rename_i no; rw [e₁, if_neg no]; exact Cp.pure fun _ => ⟨rfl, R⟩
  rename_i ok
  obtain ⟨l₁, a₁, L, sub, e₁⟩ := e₁
  rw [e₁, if_pos ok]
  by_cases cl : Clash l₁
  · refine Cp.of_leaves _ (Q := fun y => Clash y.2.2) (leaves_bind_all _ fun w => leaves_bind_all _ fun _ => cl.mono (sub w).subset) fun _ _ a b => (b a).elim
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have ctx : u.1.context = c.name := by simp [Mem.context, hrec]
  have hM : p.f + 1 ≤ #{i | (listed M i).isSome} := by
    have := ok.2.1; have := hp.2.1; simp only [listed, Option.isSome_map]; omega
  have hν := apart_of hω
  have yb : y.batch = none := by rw [tw.batch, ok.1.1]; rfl
  have cond : y.batch = none ∧ M y.party = some y.hello ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y' ∈ v.2.procs, y'.party = i ∧ y'.job = y.job ∧ y'.hello = m) ∧
      ∀ b ∈ ({y | (o y.1 y.2).isSome} : Finset (Party p × Party p)), (M b.1).isSome ∧ (M b.2).isSome ∧ (b.1 ∈ p.C ∨ b.2 ∈ p.C) := by
    refine ⟨yb, by rw [tw.party, tw.hello]; exact ok.1.2.1, ok.2.1, ok.2.2.1, fun i hi b hb => ?_, fun b hb => ?_⟩
    · have := ok.1.2.2.1 i
      rw [Option.mem_def.1 hb] at this
      obtain ⟨w, hw, e₂, e₃, e₄⟩ := S.hello he a₁ cl hi (.inr (.inl ⟨i, b, hb, rfl⟩)) this
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
      obtain ⟨y', hy', tw'⟩ := R.procs k w hk
      exact ⟨y', List.mem_of_getElem? hy', tw'.party.trans e₂, by rw [tw'.job, tw.job, (S.job_eq hc hw (List.mem_of_getElem? hx) e₃).1],
        tw'.hello.trans e₄⟩
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hb).2
      have := ok.1.2.2.2 b.1 b.2
      rw [hs] at this
      refine ⟨this.2.2.1, this.2.2.2, or_iff_not_imp_left.2 fun h => ?_⟩
      exact S.objection he a₁ cl hrec (List.ne_nil_of_mem (List.mem_of_getElem? hx)) h (.inr (.inr ⟨b.1, b.2, by rw [hs]; rfl, rfl⟩)) this.1
  have sd : dig T mat (.list y.job M {y | (o y.1 y.2).isSome} (v.2.named y)) = T.hash (.list x.task M {y | (o y.1 y.2).isSome}) := by
    obtain ⟨c', hc', ft⟩ := F.task
    cases hrec.symm.trans hc'
    have k := tw.key
    unfold Late.State.named
    rw [k, tw.job, ctx]
    cases hj : x.job <;> simp only [hj] at ft
    · rw [show x.task = _ from S.log _ ft.1]; rfl
    · rw [show x.task = _ from S.log _ ft.1, show x.key.2.2 = _ from S.log _ ft.2.1]; rfl
  have free {w} (hw : Dealer u.1.state (T.hash (.list x.task M {y | (o y.1 y.2).isSome})) x.party w) : False :=
    S.unused hν cl a₁.1.subset hx ok.1.1 (a₁.2.1 _ (.inl rfl)) ok.1.2.1 hw
  have rj : Late.rows y.job M = rows x.job M := by rw [tw.job, rows_job]
  unfold dealtOut
  simp only [cut_hash]
  generalize T.hash (.list x.task M {y | (o y.1 y.2).isSome}) = sid at free sd
  rw [sim_bind, sim_lift]
  erw [pure_bind, sim_sample]
  refine Cp.same _ fun w₀ => ?_
  generalize hw : gaps (rows x.job M) (listed M) x.party w₀ = w
  rw [sim_gives T z ω mat Γ H E (gives_parcels (x := { x with s1 := s₀, mine := m₀, points := p₀ }) F.honest.1 sid M o _ w)]
  erw [parcelV_cut (x := x) 0 0 True True v.1 u.1 v.2 v.1.book rfl rfl]
  obtain ⟨ll, fr, e₂⟩ := late_deal (β := Sent p π × Mem p π) (ω := ω) (Γ := Γ) (H := H) (E := E)
    (dealtHead T z u.1 x sid M o (ω.1.of n) w).1.digests hy cond sd
  rw [R.book]
  erw [e₂]
  simp only [Option.bind_some, Option.elim_some, rj, tw.party]
  rw [sim_signOn F.honest.1, R.book]
  erw [Alg.coeff_symm (π := π) hp hM, Alg.coefficients_values hp hM]
  refine Cp.same _ fun σ => Cp.pure fun _ => ⟨rfl, ?_⟩
  have grow : u.2 ⊆ L w₀ := (a₁.1.trans (sub w₀)).subset
  have other {k : ℕ} {x₂} (h : u.1.state.procs[k]? = some x₂) {b} (hb : b ∈ x₂.batch) : (b.sid, x₂.party) ≠ (sid, x.party) := fun e =>
    free ⟨List.mem_of_getElem? h, (Prod.mk.inj e).2, by rw [Option.mem_def.1 hb]; exact congrArg some (Prod.mk.inj e).1⟩
  have id₀ := F.idle ok.1.1
  clear idle e₁ e₀ e₂ lv cond
  refine { R with
    state := ?_, shadows := both_set R.shadows n rfl, book := rfl, shown := ?_, streams := ?_
    length := by simp [R.length], procs := ?_, pads := ?_, backed := ?_
    names := fun k hk => (R.names k hk).imp fun _ => .imp fun _ a => ⟨grow a.1, grow a.2⟩, filled := ?_ }
  · dsimp only; rw [R.state, hrec]
  · intro b l hl
    by_cases e : b = (sid, x.party)
    · subst e
      have hl : l ∈ p.C := hl.resolve_right fun h => let ⟨_, h⟩ := S.opened _ h; free h
      simp only [Function.update_self, true_and, Pi.sub_apply, if_pos hl]
      funext t
      have h := List.idxOf_lt_length_of_mem (mem_toList.2 hl)
      have := Alg.getD_flatMap p.C.toList (fun i t => (trim (rows x.job M) (ω.1.of n) t).at i) [] h t
      rw [List.append_nil, List.getElem_idxOf] at this
      rw [Pi.sub_apply, this]
    · simp only [Function.update_of_ne e]; exact R.shown b l hl
  · intro k x₂ h b hb
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · cases hb; exact (Function.update_self ..).trans (by simp only [Function.update_self])
    · simp only [Function.update_of_ne (other h hb)]; exact R.streams k x₂ h b hb
  · intro k x₂ h
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨ne, h⟩
    · refine ⟨_, set_self hy, rfl, tw.job, tw.hello, ?_, rfl, rfl, tw.seen, tw.halted, tw.points, ?_, tw.views⟩
      · refine Eq.trans ?_ tw.key; unfold Late.State.key Late.State.stored; rw [tw.party]
      · have := tw.said; rw [id₀.2.2.1] at this ⊢; rw [List.forall₂_nil_left_iff.1 this]; exact .nil
    · obtain ⟨y₂, a, b⟩ := R.procs k x₂ h
      exact ⟨y₂, by rwa [List.getElem?_set_ne ne.symm], b.disk rfl grow⟩
  · intro k x₂ y₂ h h' b hb hs
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨ne, h⟩
    · rw [show _ = x.seen from rfl, id₀.2.1] at hs; cases hs
    · rw [List.getElem?_set_ne ne.symm] at h'
      exact fun j hj => (R.pads k x₂ y₂ h h' b hb hs j hj).trans (padKey_congr ..)
  · intro x₂ h
    rcases List.mem_or_eq_of_mem_set h with h | rfl
    · exact R.backed x₂ h
    · exact R.backed x (List.mem_of_getElem? hx)
  · intro k x₂ x₃ h h' b hb g hg
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨ne, h⟩
    · rw [set_self hx'] at h'
      cases h'; cases hb; cases hg
      simp only [Function.update_self, dealtHead, Alg.coefficients_values hp hM, if_neg F.honest.1, ← hw, gaps_gaps, true_and]
      exact fun _ l hl => by rw [Pi.sub_apply, if_neg hl]
    · rw [List.getElem?_set_ne ne.symm] at h'
      simp only [Function.update_of_ne (other h hb)]; exact R.filled k x₂ x₃ h h' b hb g hg
end Gyre.Keyed.Typed.Lifted
