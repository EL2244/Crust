import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Moves.Proof.MirrorVaultAsk
/-! # Across resharing: the notes of inputs before the requests of signing -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (go_bind go_map go_pure go_call go_forM)
open Graupel.Reshare.Moves.Wide (Memory Content)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {Cov : L.Place → Prop} {led : List (Mark L kem.CT)}
  {l : List (Hashed E L)} {A : Set (Digest × Attempt)} {v₀ v : Vault L kem} {m : Memory E L} {b : Base L} {i : Seat L} {j : Party} {y : PrfInput}
  {ek : Seat L → kem.EK} {mark : Bool}

/-- The name of the key of i with j. -/
def naming (v : Vault L kem) (i : Seat L) (j : Party) : Label L kem.CT :=
  let o := (v.origin i).map (·.1); if j = i.2 then .coin i o else .pair i.1 o (min i.2 j) (max i.2 j)
theorem naming_ne (n : j ≠ i.2) : naming v i j = .pair i.1 ((v.origin i).map (·.1)) (min i.2 j) (max i.2 j) := if_neg n
theorem pair_inj {i j j' : Party} (e : (min i j, max i j) = (min i j', max i j')) : j = j' := by
  simp only [Prod.mk.injEq, min_def, max_def] at e
  split_ifs at e <;> first | exact e.2 | exact e.1 | exact e.2.trans e.1 | exact e.1.trans e.2
theorem keyed_hidden (h : v₀.Hidden (naming v₀ i j)) :
    G.D.keyed v₀ i j y = G.D.secret v₀ (naming v₀ i j) ((v₀.ring i).held j) (.base y) := by
  show Option.elim (Option.filter _ (some (naming v₀ i j))) _ _ = _
  rw [Option.filter_some, if_pos (decide_eq_true h)]; rfl
theorem keyed_known (h : ¬ v₀.Hidden (naming v₀ i j)) : G.D.keyed v₀ i j y = G.D.known v₀ ((v₀.ring i).held j) (.base y) := by
  show Option.elim (Option.filter _ (some (naming v₀ i j))) _ _ = _
  rw [Option.filter_some, if_neg (by simpa using h)]; rfl
theorem done_known (h : ¬ v₀.Hidden (naming v₀ i j)) : Done v₀ v i j y := fun g e => by
  obtain ⟨e, q⟩ := Option.filter_eq_some_iff.1 e
  cases e; exact (h (of_decide_eq_true q)).elim
theorem done_note : Done v₀ (v.note (.used (naming v₀ i j) ((v₀.ring i).held j) (.base y) true)) i j y := fun g e => by
  cases (Option.filter_eq_some_iff.1 e).1; exact .of List.mem_cons_self
theorem go_touch (t : v₀.Twin v) (e : ∀ k x, v.shown k x = v₀.shown k x) : go (G.chore i ek mark) (touch j y) (v, m, b) =
    let k := (v₀.ring i).held j
    if v₀.Hidden (naming v₀ i j) then ((), v.note (.used (naming v₀ i j) k (.base y) true), m, b)
    else if (v₀.shown k (.base y)).isSome then ((), v, m, b) else ((), v, (G.ask m b (.give i.1 y (G.D.pub k (.base y)))).2) := by
  show G.chore i ek mark (.touch j y) (v, m, b) = _
  simp only [World.chore, doing, t.label, t.hidden, t.ring, e]
  rw [show v₀.label i (.held j) = some (naming v₀ i j) from rfl, Option.filter_some]
  by_cases h : v₀.Hidden (naming v₀ i j)
  · rw [if_pos h, if_pos (decide_eq_true h)]; rfl
  · rw [if_neg h, if_neg (by simpa using h)]
    cases v₀.shown ((v₀.ring i).held j) (.base y) <;> rfl
section
variable (S : Seated G Cov led l v₀ i) (M : G.Mid Cov led l A v₀ v m b) (U : Used led v₀ i j y)
include S M U
/-- A read under a hidden key is noted. -/
theorem mid_note (h : v₀.Hidden (naming v₀ i j)) (form : if j = i.2 then ∃ z u c, y = .coins i.2 z u c else G.Placed l b i.1 (min i.2 j) (max i.2 j) y) :
    G.Mid Cov led l A v₀ (v.note (.used (naming v₀ i j) ((v₀.ring i).held j) (.base y) true)) m b := by
  have sub : v.log ⊆ (v.note (.used (naming v₀ i j) ((v₀.ring i).held j) (.base y) true)).log := List.subset_cons_self ..
  refine ⟨M.toLow.mono (List.Subset.refl _) Set.Subset.rfl (Vault.claimed_mono sub), ⟨fun s o k x n u => ?_, fun c o a d k x u => ?_,
    fun g k rid lo hi p u => M.tie.point g k rid lo hi p ((List.mem_cons.1 u).resolve_left nofun), M.tie.pads, M.tie.values, M.tie.full,
    M.tie.stock⟩, M.twin.trans (v.twin_note nofun), fun k x => (Vault.shown_note (fun _ _ _ e => ?_) k x).trans (M.shown k x),
    fun g k x u => (M.covers g k x u).mono sub, fun g k x u => (List.mem_cons.1 u).elim (fun e => ?_) (M.backed g k x)⟩
  · refine (List.mem_cons.1 u).elim (fun e => .inr ?_) (M.tie.coin s o k x n)
    obtain ⟨e, -, rfl, -⟩ := Event.used.inj e
    unfold naming at e; dsimp only at e
    split_ifs at e form <;> cases e
    exact ⟨S.covered, fun _ q => by cases q; exact form⟩
  · refine (List.mem_cons.1 u).elim (fun e => .inr ?_) (M.tie.pair c o a d k x)
    obtain ⟨e, -, q, -⟩ := Event.used.inj e
    unfold naming at e; dsimp only at e
    split_ifs at e form
    cases e; cases q; exact ⟨S.covered, form⟩
  · cases e; exact M.twin.hidden ▸ h
  · cases e; simpa only [decide_eq_true h] using U (naming v₀ i j) rfl
omit M in
/-- Each read of y under a hidden key has the name and the key of this read. -/
theorem claim_own {g k u} (e : .event (.used g k (.base y) u) ∈ led) : g = naming v₀ i j ∧ k = (v₀.ring i).held j := by
  obtain rfl := S.clean.one_name (U _ rfl) e id rfl
  exact ⟨rfl, S.clean.one_key (U _ rfl) e⟩
variable (n : j ≠ i.2) (h : ¬ v₀.Hidden (naming v₀ i j))
include n h
omit U in
theorem partner_marked : j ∈ (m.book i.1).marked := by
  refine M.tie.full (i.1, j) (M.twin.fallen ▸ by_contra fun q => h ?_) S.covered
  rw [naming_ne n]
  rcases le_total i.2 j with e | e
  · simp only [Vault.Hidden, Label.ends, min_eq_left e, max_eq_right e]; exact ⟨S.honest, q⟩
  · simp only [Vault.Hidden, Label.ends, min_eq_right e, max_eq_left e]; exact ⟨q, S.honest⟩
/-- A value that is shown lies in the table below. -/
theorem shown_value (tag : ∀ x : PrfIn kem.CT, tagOf x = tagOf (.base y) → x = .base y) (e : (v₀.shown ((v₀.ring i).held j) (.base y)).isSome) :
    v.claimed y ∧ G.D.below b i.1 y = G.D.keyed v₀ i j y := by
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨⟨x, p, u⟩, -⟩ := Vault.shown_some ((M.shown ..).trans e)
  obtain rfl := tag x p
  obtain ⟨rfl, -⟩ := claim_own S U (M.backed _ _ _ u)
  refine ⟨⟨_, _, u⟩, ?_⟩
  rw [keyed_known h, Data.known, e, Option.elim_some, (secret_base (.inr ⟨_, _, naming_ne n⟩) S.inner).1]
  rw [naming_ne n] at u
  exact ((M.tie.pair _ _ _ _ _ _ u).resolve_left (M.twin.outside ▸ S.inner.not_outer)).2.below
omit n in
theorem not_claimed (e : ¬ (v₀.shown ((v₀.ring i).held j) (.base y)).isSome) : ¬ v.claimed y := fun ⟨g, k, u⟩ => by
  obtain ⟨rfl, rfl⟩ := claim_own S U (M.backed _ _ _ u)
  exact h (M.twin.hidden ▸ Vault.shown_none.1 ((M.shown ..).trans (Option.not_isSome_iff_eq_none.1 e)) _ (.of u))
end
theorem coined (_ : Keeps) (_ : Reads) (_ : Stays) : Coined := fun _ _ _ G _ _ _ _ v₀ v m b i ek mark z u x S M U => by
  have h : v₀.Hidden (naming v₀ i i.2) := by rw [naming, if_pos rfl]; exact ⟨S.honest, S.honest⟩
  refine ⟨_, (go_touch M.twin M.shown).trans (if_pos h), mid_note S M U h (by rw [if_pos rfl]; exact ⟨_, _, _, rfl⟩),
    List.subset_cons_self .., fun u' x' g e => (done_note (y := .coins i.2 z u x) g e).tag rfl⟩
variable (keeps : Keeps) (reads : Reads) (S : Seated G Cov led l v₀ i)
include keeps reads S
theorem touch_pad {k x} (M : G.Mid Cov led l A v₀ v m b) (calm : m.falling = none) (free : ¬ m.Uses G.P i.1 (k, x) i.2) (n : j ≠ i.2)
    (U : Used led v₀ i j (.pad (min i.2 j) (max i.2 j) k x)) : let y := PrfInput.pad (min i.2 j) (max i.2 j) k x
    ∃ v' p, go (G.chore i ek mark) (touch j y) (v, m, b) = ((), v', m, { b with pads := p }) ∧ G.Mid Cov led l A v₀ v' m { b with pads := p } ∧
      v.log ⊆ v'.log ∧ G.D.below { b with pads := p } i.1 y = G.D.keyed v₀ i j y ∧ Done v₀ v' i j y ∧
      ∀ e ≠ (i.1, (k, x), min i.2 j, max i.2 j), p e = b.pads e := by
  intro y
  rw [go_touch M.twin M.shown]; dsimp only
  split_ifs with h e
  · have p : G.Placed l b i.1 (min i.2 j) (max i.2 j) y := ⟨rfl, rfl, Option.not_isSome_iff_eq_none.1 fun q => by
      obtain ⟨g, key, a, c⟩ := M.tie.pads _ _ _ _ _ q
      exact c ((claim_own S U a).1 ▸ M.twin.hidden ▸ h)⟩
    exact ⟨_, _, rfl, mid_note S M U h (by rw [if_neg n]; exact p), List.subset_cons_self ..,
      p.below.trans ((keyed_hidden h).trans (secret_base (.inr ⟨_, _, naming_ne n⟩) S.inner).1).symm, done_note, fun _ _ => rfl⟩
  · exact ⟨_, _, rfl, M, List.Subset.refl _, (shown_value S M U n h (fun _ => tag_pad) e).2, done_known h, fun _ _ => rfl⟩
  have mk := partner_marked S M n h
  have other : ¬ m.Uses G.P i.1 (k, x) j := fun ⟨B, a, u, a1, a2, _, a3⟩ => a3 ((M.good.seals.bare (i.1, j) mk (calm ▸ nofun)).2 B a u a1 a2)
  have pre (w) : G.Pre l A v.claimed m b (.give i.1 y w) := by
    refine ⟨calm, ?_⟩
    rcases le_total i.2 j with e | e
    · rw [min_eq_left e, max_eq_right e]; exact ⟨.inr mk, free, other⟩
    · rw [min_eq_right e, max_eq_left e]; exact ⟨.inl mk, other, free⟩
  let w := G.D.pub ((v₀.ring i).held j) (.base y)
  have r : (G.ask m b (.give i.1 y w)).2 = (m, { b with pads := update b.pads (i.1, (k, x), min i.2 j, max i.2 j) (some (After.whole k w)) }) :=
    Prod.ext ((reads E L kem G l A _ m b i.1 y S.apart M.toLow).2 w (pre w)) rfl
  have low := keeps E L kem G l A _ m b _ S.apart M.toLow (pre w)
  rw [r] at low ⊢
  refine ⟨_, _, rfl, ⟨low, ⟨M.tie.coin, fun c o a d key z u => (M.tie.pair c o a d key z u).imp_right (.imp_right fun p => ?_), M.tie.point,
    fun c a d k' x' q => ?_, M.tie.values, M.tie.full, M.tie.stock⟩, M.twin, M.shown, M.covers, M.backed⟩, List.Subset.refl _, ?_, done_known h,
    fun _ q => update_of_ne q ..⟩
  · cases z
    · obtain ⟨rfl, rfl, p⟩ := p
      refine ⟨rfl, rfl, (update_of_ne (fun q => not_claimed S M U h e ?_) ..).trans p⟩
      cases q; exact ⟨_, _, u⟩
    all_goals exact p
  · by_cases z : (c, (k', x'), a, d) = (i.1, (k, x), min i.2 j, max i.2 j)
    · cases z; exact ⟨_, _, by simpa only [decide_eq_false h] using U (naming v₀ i j) rfl, M.twin.hidden ▸ h⟩
    · exact M.tie.pads c a d k' x' (by simpa only [update_of_ne z] using q)
  · rw [keyed_known h, Data.known, Option.not_isSome_iff_eq_none.1 e]
    simp only [y, Data.below, Data.edge, update_self]
    exact After.part_whole ..
omit reads in
theorem touch_gate {W : Content E L} {a t} (M : G.Mid Cov led l A v₀ v m b) (calm : m.falling = none) (c : W.t.c = i.1)
    (tk : took m i.2 W.toFixed a = some W) (unsent : ¬ (m.tries i.2 W.toFixed a).sent) (hj : j ∈ W.t.signers.erase i.2) (ht : t ∈ [i.2, j])
    (none : b.values ((min i.2 j, max i.2 j), W.view G.P, t) = none) (U : Used led v₀ i j (.gate (min i.2 j) (max i.2 j) (W.view G.P) t)) :
    let e : Gate.Edge := ((min i.2 j, max i.2 j), W.view G.P, t); let y := PrfInput.gate (min i.2 j) (max i.2 j) (W.view G.P) t
    ∃ v' γ u, let b' : Base L := { b with gate := γ, values := u }
      go (G.chore i ek mark) (touch j y) (v, m, b) = ((), v', m, b') ∧ G.Mid Cov led l A v₀ v' m b' ∧ v.log ⊆ v'.log ∧
      G.D.value b' e = G.D.keyed v₀ i j y ∧ World.Taken v'.claimed b' e ∧ Done v₀ v' i j y ∧ ∀ e' ≠ e, u e' = b.values e' := by
  intro e y
  have n := (mem_erase.1 hj).1
  rw [go_touch M.twin M.shown]; dsimp only
  split_ifs with h q
  · have p : G.Placed l b i.1 (min i.2 j) (max i.2 j) y := ⟨rfl, rfl, none, W, by
      obtain ⟨w, e', rfl⟩ := Option.map_eq_some_iff.1 tk; exact (M.asked _ _ _ w e').1, rfl, c⟩
    exact ⟨_, _, _, rfl, mid_note S M U h (by rw [if_neg n]; exact p), List.subset_cons_self ..,
      p.below.trans ((keyed_hidden h).trans (secret_base (.inr ⟨_, _, naming_ne n⟩) S.inner).1).symm, .inl ⟨_, _, List.mem_cons_self⟩,
      done_note, fun _ _ => rfl⟩
  · have := shown_value S M U n h (fun _ => tag_gate) q
    exact ⟨_, _, _, rfl, M, List.Subset.refl _, this.2, .inl this.1, done_known h, fun _ _ => rfl⟩
  have pre (w) : G.Pre l A v.claimed m b (.give i.1 y w) := ⟨calm, fun z => z.elim (not_claimed S M U h q) (by rw [none]; nofun),
    W, i.2, j, a, rfl, rfl, ht, n.symm, mem_inter.2 ⟨(mem_erase.1 hj).2, c ▸ partner_marked S M n h⟩, tk, unsent⟩
  let w := G.D.pub ((v₀.ring i).held j) (.base y)
  obtain ⟨γ, r⟩ : ∃ γ, (G.ask m b (.give i.1 y w)).2 = (m, { b with gate := γ, values := update b.values e (some w) }) := ⟨_, rfl⟩
  have low := keeps E L kem G l A _ m b _ S.apart M.toLow (pre w)
  rw [r] at low ⊢
  refine ⟨_, _, _, rfl, ⟨low, ⟨M.tie.coin, fun c o a d key z u => (M.tie.pair c o a d key z u).imp_right (.imp_right fun p => ?_), M.tie.point,
    M.tie.pads, fun a d k' x' z => ?_, M.tie.full, M.tie.stock⟩, M.twin, M.shown, M.covers, M.backed⟩, List.Subset.refl _, ?_,
    .inr (by simp only [update_self]; rfl), done_known h, fun _ z => update_of_ne z ..⟩
  · cases z
    · exact p
    · obtain ⟨rfl, rfl, p, p'⟩ := p
      refine ⟨rfl, rfl, (update_of_ne (fun z => not_claimed S M U h q ?_) ..).trans p, p'⟩
      unfold e at z; cases z; exact ⟨_, _, u⟩
    · exact p
  · by_cases g : ((a, d), k', x') = e
    · unfold e at g; cases g; exact ⟨_, _, by simpa only [decide_eq_false h] using U (naming v₀ i j) rfl, M.twin.hidden ▸ h⟩
    · exact M.tie.values a d k' x' (by simpa only [update_of_ne g] using z)
  · rw [keyed_known h, Data.known, Option.not_isSome_iff_eq_none.1 q]
    simp only [Data.value, update_self]; rfl
omit S
theorem padded (_ : Stays) : Padded := fun _ _ _ G Cov led l A v₀ v m b i ek mark P k x S M calm free U => by
  have := go_forM (G.chore i ek mark) (f := fun j => touch j (.pad (min i.2 j) (max i.2 j) k x)) (fun rest t => (∀ j ∈ rest, j ∈ P.erase i.2) ∧
      ∃ p, t.2 = (m, { b with pads := p }) ∧ G.Mid Cov led l A v₀ t.1 m { b with pads := p } ∧ v.log ⊆ t.1.log ∧
        (∀ j ∈ P.erase i.2, j ∉ rest → G.D.below { b with pads := p } i.1 (.pad (min i.2 j) (max i.2 j) k x) =
          G.D.keyed v₀ i j (.pad (min i.2 j) (max i.2 j) k x) ∧ Done v₀ t.1 i j (.pad (min i.2 j) (max i.2 j) k x)) ∧
        ∀ e, e.2.1 ≠ (k, x) → p e = b.pads e)
    (fun j rest ⟨v₁, _⟩ ⟨h0, p, e, h1, h2, h3, h4⟩ => by
      cases e
      have hj := h0 j List.mem_cons_self
      obtain ⟨v₂, p', r, a1, a2, a3, a4, a5⟩ := touch_pad (ek := ek) (mark := mark) keeps reads S h1 calm free (mem_erase.1 hj).1 (U j hj)
      rw [r]
      refine ⟨fun j u => h0 j (List.mem_cons_of_mem _ u), p', rfl, a1, List.Subset.trans h2 a2, fun j' u n => ?_,
        fun e n => (a5 e fun q => n (by rw [q])).trans (h4 e n)⟩
      by_cases c : j' = j
      · exact c ▸ ⟨a3, a4⟩
      obtain ⟨c1, c2⟩ := h3 j' u fun q => (List.mem_cons.1 q).elim c n
      refine ⟨Eq.trans ?_ c1, fun g e => (c2 g e).mono a2⟩
      simp only [Data.below, Data.edge]
      rw [a5 _ fun q => c (pair_inj (Prod.mk.inj (Prod.mk.inj q).2).2)])
    (P.erase i.2).sort (s := (v, m, b)) ⟨fun _ => (mem_sort _).1, _, rfl, M, List.Subset.refl _, fun j u n => (n ((mem_sort _).2 u)).elim,
      fun _ _ => rfl⟩
  obtain ⟨-, p, e, a1, a2, a3, a4⟩ := this
  exact ⟨_, p, Prod.ext rfl (Prod.ext rfl e), a1, a2, fun j u => (a3 j u nofun).1, fun j u => (a3 j u nofun).2, a4⟩
omit reads in
theorem gated (_ : Reads) (_ : Stays) : Gated := fun _ L _ G Cov led l A v₀ v m b i ek mark W a S M calm c tk unsent U => by
  let d := W.view G.P
  have := go_forM (G.chore i ek mark) (f := fun j => [i.2, j].forM fun t => touch j (.gate (min i.2 j) (max i.2 j) d t))
    (fun rest s => rest.Nodup ∧ (∀ j ∈ rest, j ∈ W.t.signers.erase i.2) ∧ ∃ γ u, let b' : Base L := { b with gate := γ, values := u }
      s.2 = (m, b') ∧ G.Mid Cov led l A v₀ s.1 m b' ∧ v.log ⊆ s.1.log ∧ ∀ j ∈ W.t.signers.erase i.2, ∀ t ∈ [i.2, j],
        if j ∈ rest then u ((min i.2 j, max i.2 j), d, t) = none else
          G.D.value b' ((min i.2 j, max i.2 j), d, t) = G.D.keyed v₀ i j (.gate (min i.2 j) (max i.2 j) d t) ∧
          World.Taken s.1.claimed b' ((min i.2 j, max i.2 j), d, t) ∧ Done v₀ s.1 i j (.gate (min i.2 j) (max i.2 j) d t))
    (fun j rest ⟨v₁, _⟩ ⟨nd, h0, γ, u, e, h1, h2, h3⟩ => by
      cases e
      have hj := h0 j List.mem_cons_self
      have n := (mem_erase.1 hj).1
      have none (t) (q : t ∈ [i.2, j]) : u ((min i.2 j, max i.2 j), d, t) = none := by simpa using h3 j hj t q
      obtain ⟨v₂, γ₂, u₂, r, a1, a2, a3, a4, a5, a6⟩ := touch_gate (ek := ek) (mark := mark) keeps S h1 calm c tk unsent hj
        List.mem_cons_self (none _ List.mem_cons_self) (U j hj _ List.mem_cons_self).2
      have two : j ∈ [i.2, j] := by simp
      obtain ⟨v₃, γ₃, u₃, r', b1, b2, b3, b4, b5, b6⟩ := touch_gate (ek := ek) (mark := mark) keeps S a1 calm c tk unsent hj two
        ((a6 _ fun q => n (Prod.mk.inj (Prod.mk.inj q).2).2).trans (none _ two)) (U j hj _ two).2
      have run : go (G.chore i ek mark) ([i.2, j].forM fun t => touch j (.gate (min i.2 j) (max i.2 j) d t))
          (v₁, m, { b with gate := γ, values := u }) = ((), v₃, m, { b with gate := γ₃, values := u₃ }) := by
        refine (go_bind ..).trans ?_
        rw [r]; refine (go_bind ..).trans ?_
        rw [r']; rfl
      rw [run]
      refine ⟨(List.nodup_cons.1 nd).2, fun j u => h0 j (List.mem_cons_of_mem _ u), γ₃, u₃, rfl, b1, List.Subset.trans (List.Subset.trans h2 a2) b2, fun j' p t q => ?_⟩
      by_cases z : j' = j
      · subst z
        rw [if_neg (List.nodup_cons.1 nd).1]
        rcases List.mem_pair.1 q with rfl | rfl
        · have := b6 ((min i.2 j', max i.2 j'), d, i.2) fun q => n (Prod.mk.inj (Prod.mk.inj q).2).2.symm
          exact ⟨(congrArg (Option.getD · _) this).trans a3, a4.imp (Vault.claimed_mono b2 _) (congrArg Option.isSome this).trans, fun g e => (a5 g e).mono b2⟩
        · exact ⟨b3, b4, b5⟩
      have same : u₃ ((min i.2 j', max i.2 j'), d, t) = u ((min i.2 j', max i.2 j'), d, t) :=
        (b6 _ fun q => z (pair_inj (Prod.mk.inj q).1)).trans (a6 _ fun q => z (pair_inj (Prod.mk.inj q).1))
      have old := h3 j' p t q
      simp only [List.mem_cons, z, false_or] at old
      split_ifs at old ⊢
      · exact same.trans old
      · exact ⟨(congrArg (Option.getD · _) same).trans old.1, old.2.1.imp (Vault.claimed_mono (List.Subset.trans a2 b2) _) (congrArg Option.isSome same).trans,
          fun g e => (old.2.2 g e).mono (List.Subset.trans a2 b2)⟩)
    (W.t.signers.erase i.2).sort (s := (v, m, b)) ⟨sort_nodup .., fun _ => (mem_sort _).1, _, _, rfl, M, List.Subset.refl _,
      fun j u t q => by rw [if_pos ((mem_sort _).2 u)]; exact (U j u t q).1⟩
  obtain ⟨-, -, γ, u, e, a1, a2, a3⟩ := this
  simp only [List.not_mem_nil, if_false] at a3
  refine ⟨_, γ, u, Prod.ext rfl (Prod.ext rfl e), a1, a2, fun j p t q => (a3 j p t q).1,
    fun j p => ⟨⟨(a3 j p _ List.mem_cons_self).2.1, ?_⟩, fun t q => (a3 j p t q).2.2⟩⟩
  rw [Gate.edgeOf, min_comm, max_comm]; exact (a3 j p j (by simp)).2.1
end Graupel.Reshare.Moves.Mirror
