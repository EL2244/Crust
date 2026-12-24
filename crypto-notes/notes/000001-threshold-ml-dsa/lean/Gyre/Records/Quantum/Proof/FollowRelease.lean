import Gyre.Records.Quantum.Proof.FollowReleaseRun
/-! # The move release of Follows, apart from the last step of a resharing -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}

theorem sim_release_idle [Inhabited π.kem.EK] {m : Mem p π} {n} (t) (h : ∀ x b V, m.state.procs[n]? = some x → x.batch = some b → x.halted = false → x.seen = some V →
    (∃ v note k, (place Γ H E x).1 = .show v note k) ∨ (∃ v k, (place Γ H E x).1 = .tell v k) → False) :
    sim T z ω mat Γ H E (mimic z enc mat Γ H E (.release n) m) t = pure (({}, m), t) := by
  cases hp : m.state.procs[n]? with
  | none =>
    have g : Gives (cut T t) z 0 True m m.book (do drive enc mat Γ H E z.public (← sieve Γ H E m (.release n)) m.state) ({}, m.state) ∅ := by
      rw [sieve_other Γ H E m trivial, pure_bind]
      exact gives_release_idle enc mat Γ H E _ fun x _ _ e => by cases hp.symm.trans e
    simp only [mimic, Move.proc, hp]; exact (sim_gives T z ω mat Γ H E g _).trans rfl
  | some x =>
    simp only [mimic, Move.proc, hp]
    split
    · rename_i V b c locked hh hs hb e
      have e₁ : (place Γ H E x).1 = c := congrArg Prod.fst e
      cases c <;> first | exact (h x b V hp hb hh hs (.inl ⟨_, _, _, e₁⟩)).elim | exact (h x b V hp hb hh hs (.inr ⟨_, _, e₁⟩)).elim | skip
      all_goals simp only [Bool.false_eq_true, false_and, if_false]; rfl
    · rfl
theorem tell_shape {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) {v k} (e : c = .tell v k) :
    ∃ v' k', c' = .tell v' k' := by
  subst e
  cases c' <;> simp only [Plan.map, reduceCtorEq] at h
  exact ⟨_, _, rfl⟩
theorem job'_inj {d d' : Duty p π} (h : job' d = job' d') : d.job = d'.job := by
  unfold job' at h
  cases e : d.job <;> cases e' : d'.job <;> simp only [e, e', reduceCtorEq] at h <;> first | rfl | simp_all
theorem job'_reshare {d : Duty p π} {c a} (h : job' d = .reshare c a) : d.job = .reshare a c.2.2 ∧ c = (d.who, some d.next, c.2.2) := by
  unfold job' at h
  cases e : d.job <;> simp only [e, reduceCtorEq] at h
  cases h; exact ⟨rfl, rfl⟩
theorem twins_saying {l l' : Log p π} {s : Late.State (kinds p π)} {x : Proc p π} {y : Late.Proc (kinds p π)} (tw : Twins l s x y)
    (sub : l ⊆ l') {b : Batch p π} {W : Late.Seen (kinds p π)} (hb : x.batch = some b) (hv : W.rest <+: y.seen.elim [] (·.rest)) {w k d}
    (h₁ : (.statement k b.sid W.V (T.hash (.body w)), d) ∈ l') (h₂ : (.body w, T.hash (.body w)) ∈ l')
    (hg : ∀ {n} a, x.duty.job = .reshare a n → (s.gift x.party b.sid W.V).isSome) (ps ll) :
    Twins l' { s with procs := ps, log := ll } (saying x d) (lsaying T y W w) := by
  refine { tw.mono sub with
    share := tw.share, line := tw.line, said := .cons ⟨b, hb, k, w, h₁, h₂⟩ (tw.mono sub).said, views := fun a ha => ?_
    gave := fun a ha b' hb' V e h => ?_ }
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact hv
    · exact tw.views a ha
  · rcases List.mem_cons.1 h with h | h
    · cases h; cases hb.symm.trans hb'; exact hg a ha
    · exact tw.gave a ha b' hb' V e h
theorem tagsV_cut (s) (m m' : Mem p π) (hd : m'.dealt = m.dealt) (ν ν') (x : Proc p π) (a b c sid d) :
    tagsV (cut T s) z ν True m' { x with s1 := a, mine := b, points := c } sid d = tagsV T z ν' True m x sid d := by
  funext l; unfold tagsV; congr 1; funext k; exact tagV_cut s m m' hd ν ν' ..
/-- A new first opening in game 3 and in the late game. -/
theorem Rel.mark (R : Rel T z ω u v) {n : ℕ} {x y b V W} (hx : u.1.state.procs[n]? = some x) (hy : v.2.procs[n]? = some y) (hb : x.batch = some b)
    (one : ∀ x' ∈ u.1.state.procs, ∀ b' ∈ x'.batch, b'.sid = b.sid → job' x'.duty = job' x.duty) (hW : W.V = V.V) (k : ℕ) :
    Rel T z ω ({ u.1 with state := { u.1.state with first := firsts Γ H E u.1.state x b V k } }, u.2)
      (v.1, { v.2 with first := lfirsts Γ H E v.2 y b.sid W k }) := by
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  cases hy.symm.trans hy'
  have hxm := List.mem_of_getElem? hx
  refine { R with state := R.state, procs := fun n x hx => ?_, first := ?_ }
  · obtain ⟨y, hy, tw⟩ := R.procs n x hx; exact ⟨y, hy, tw.disk rfl rfl (List.Subset.refl _)⟩
  · have e : (∃ a ∈ v.2.first, a.job = y.job ∧ a.sid = b.sid ∧ a.V = W.V) ↔
        ∃ a ∈ u.1.state.first, a.job = x.duty.job ∧ a.sid = b.sid ∧ a.V = V.V := by
      rw [tw.job, hW]
      constructor
      · rintro ⟨a', ha', e₁, e₂, e₃⟩
        obtain ⟨a, ha, r⟩ := forall₂_right R.first ha'
        obtain ⟨x', -, -, j₁, j₂⟩ := r.job
        exact ⟨a, ha, j₁.trans (job'_inj (j₂.symm.trans e₁)), r.sid.symm.trans e₂, r.V.symm.trans e₃⟩
      · rintro ⟨a, ha, -, e₂, e₃⟩
        obtain ⟨a', ha', r⟩ := forall₂_left R.first ha
        obtain ⟨x', hx', j₀, -, j₂⟩ := r.job
        obtain ⟨b', hb', e'⟩ := Option.map_eq_some_iff.1 j₀
        exact ⟨a', ha', j₂.trans (one x' hx' b' hb' (e'.trans e₂)), r.sid.trans e₂, r.V.trans e₃⟩
    show List.Forall₂ _ (firsts Γ H E u.1.state x b V k) (lfirsts Γ H E v.2 y b.sid W k)
    unfold lfirsts firsts
    rw [place_twin Γ H E tw fun _ => by rw [hb]; rfl]
    by_cases c : (place Γ H E x).2 ∧ ¬ ∃ a ∈ u.1.state.first, a.job = x.duty.job ∧ a.sid = b.sid ∧ a.V = V.V
    · rw [if_pos c, if_pos ⟨c.1, mt e.1 c.2⟩]
      refine .cons ⟨rfl, hW, rfl, ⟨x, hxm, by rw [hb]; rfl, rfl, tw.job⟩, fun c a old hj hl => ?_⟩ R.first
      obtain ⟨j, ec⟩ := job'_reshare (tw.job.symm.trans hj)
      obtain ⟨k', -, e₁, -, e₂, e₃⟩ := tw.line a (by rw [show y.job = _ from hj]; rfl)
      cases e₁.symm.trans hl
      exact ⟨e₂, fun f g => ⟨by simp only [j], e₃.1 f, by rw [ec] at g; exact g⟩⟩
    · rw [if_neg c, if_neg fun a => c ⟨a.1, mt e.2 a.2⟩]; exact R.first
theorem noted_same (m : Mem p π) {n : ℕ} (h : ∀ {cs} x v k a, m.state.procs[n]? = some x → (place Γ H E x).1 = .tell v k →
    x.duty.job ≠ .reshare a cs) :
    noted z Γ H E m (.release n) = m := by
  simp only [noted]
  split; swap; · rfl
  split; swap; · rfl
  exact (h _ _ _ _ ‹_› ‹_› ‹_›).elim
/-- A process that can act, with its shadow and its twin. -/
structure Acts (u : Mem p π × Log p π) (v : Mem p π × Late.State (kinds p π)) (n : ℕ) (x : Proc p π) (b : Batch p π) (V : Seen p)
    (a : Vec 5 Fq) (bb : Rows p Fq) (cc : Party p → Rows p Fq) (y : Late.Proc (kinds p π)) (W : Late.Seen (kinds p π)) : Prop where
  proc : u.1.state.procs[n]? = some x
  batch : x.batch = some b
  live : x.halted = false
  seen : x.seen = some V
  shadow : v.1.state.procs[n]? = some { x with s1 := a, mine := bb, points := cc }
  twin : v.2.procs[n]? = some y
  twins : Twins u.2 v.2 x y
  view : y.seen = some W
  same : (⟨W.D, W.rest, W.V⟩ : Seen p) = V
  place : Late.place Γ H E v.2 y = place Γ H E x
  joined : y.batch = some (b.sid, b.M)
theorem Rel.acts (R : Rel T z ω u v) {n : ℕ} {x b V} (hx : u.1.state.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false)
    (hs : x.seen = some V) : ∃ a bb cc y W, Acts Γ H E u v n x b V a bb cc y W := by
  obtain ⟨a, bb, cc, hx'⟩ := R.shadow hx
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have hsee := tw.seen
  rw [hs] at hsee
  obtain ⟨W, hys, eV⟩ := Option.map_eq_some_iff.1 hsee
  refine ⟨a, bb, cc, y, W, hx, hb, hh, hs, hx', hy, tw, hys, ?_, place_twin Γ H E tw fun _ => by rw [hb]; rfl, by rw [tw.batch, hb]; rfl⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj eV; obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
  rw [e₁, e₂, e₃]
variable {enc mat Γ H E} [Inhabited π.kem.EK]
/-- The goal of a move, before the test for a stop. -/
abbrev Goes (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite)
    (H : Bytes → Out) (E : Rho → Mat) (mv : Move p π) (u : Mem p π × Log p π) (v : Mem p π × Late.State (kinds p π)) : Prop :=
  Cp (fun y y' => ¬ Clash y.2.2 → y.1 = y'.1.1 ∧ Rel T z ω y.2 (y'.1.2, y'.2))
    (onT T (moveAt 3 z ω enc mat Γ H E mv u.1 u.2)) (sim T z ω mat Γ H E (mimic z enc mat Γ H E mv v.1) v.2)
theorem release_plain (G : Γ.Good) (hc : ¬ Clash u.2) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (R : Rel T z ω u v) {n : ℕ}
    {x b V} (hx : u.1.state.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false) (hs : x.seen = some V)
    (hj : ∀ a cs, x.duty.job ≠ .reshare a cs) (hk : (∃ v note k, (place Γ H E x).1 = .show v note k) ∨ ∃ v k, (place Γ H E x).1 = .tell v k) :
    Goes T z ω enc mat Γ H E (.release n) u v := by
  unfold Goes
  rw [moveAt_noted _ trivial, noted_same Γ H E u.1 fun x' _ _ a e _ => by cases hx.symm.trans e; exact hj a _]
  obtain ⟨a, bb, cc, y, W, -, -, -, -, hx', hy, tw, hys, eW, hpl, hyb⟩ := R.acts Γ H E hx hb hh hs
  have sh := (place_shadow G H E x a bb cc).2.symm
  have hxm := List.mem_of_getElem? hx
  have hW : W.V = V.V := congrArg Seen.V eW
  have hn : n < v.2.procs.length := (List.getElem?_eq_some_iff.1 hy).1
  rcases hk with ⟨w, note, k, hk⟩ | ⟨w, k, hk⟩
  · obtain ⟨l₁, e₁, s₁, a₁, -⟩ := gives_release_show (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (bk := u.1.book) enc mat Γ H E
      z.public hx hb hh hs hk u.2
    obtain ⟨ll, e₂⟩ := sim_release (z := z) enc mat Γ H E ω hx' hb hh hs hj true (let ⟨_, _, e', _⟩ := show_shape sh hk; ⟨_, _, _, e'⟩)
      (lq_release_show (T := T) mat Γ H E ω hy hyb (tw.halted.trans hh) hys (hpl ▸ hk)) (List.getElem?_set_self hn)
    rw [e₁, e₂, shareNode_shadow H E G, if_pos rfl, tagsV_cut _ u.1 v.1 R.dealt 0 (nth ω.2)]
    refine Cp.pure fun _ => ⟨rfl, ?_⟩
    have K := R.mark Γ H E hx hy hb (Moving.same_job S hc hxm hb) hW note.length
    obtain ⟨y', hy', tw'⟩ := K.procs n x hx
    cases hy.symm.trans hy'
    have := K.advance (x₁ := saying x (T.hash (shareNode Γ H E T x b V w))) hx hx' hy s₁.subset rfl rfl rfl rfl id
      (twins_saying tw' s₁.subset hb (by rw [hys]; exact List.prefix_refl _) (by rw [hW]; exact a₁ _ (.inr rfl)) (a₁ _ (.inl rfl)) (fun a e => (hj a _ e).elim) _ ll)
      (fun b' hb' V' hV' => K.pads n x y hx hy b' hb' V' hV') fun V' hV' msg hm => R.backed x hxm V' hV' msg hm
    have e : (lsaying T y W w).seen.map (fun W => (⟨W.D, W.rest, W.V⟩ : Seen p)) = x.seen := by
      show y.seen.map _ = _; rw [hys, hs, Option.map_some, eW]
    rw [e]; exact this
  · obtain ⟨l₁, e₁, s₁, a₁, -⟩ := gives_release_tell (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (bk := u.1.book) enc mat Γ H E
      z.public hx hb hh hs hk hj u.2
    obtain ⟨ll, e₂⟩ := sim_release (z := z) enc mat Γ H E ω hx' hb hh hs hj false (tell_shape sh hk)
      (lq_release_tell (T := T) mat Γ H E ω hy hyb (tw.halted.trans hh) hys (hpl ▸ hk)
        fun c a e => hj a _ (job'_reshare (tw.job.symm.trans e)).1) (List.getElem?_set_self hn)
    rw [e₁, e₂, shareNode_shadow H E G, if_neg Bool.false_ne_true]
    refine Cp.pure fun _ => ⟨rfl, ?_⟩
    have K := R.mark Γ H E hx hy hb (Moving.same_job S hc hxm hb) hW 0
    obtain ⟨y', hy', tw'⟩ := K.procs n x hx
    cases hy.symm.trans hy'
    have := K.advance (x₁ := went T (saying x (T.hash (shareNode Γ H E T x b V w))) V .told) hx hx' hy s₁.subset rfl rfl rfl rfl
      (fun _ => ⟨_, rfl, by simp⟩)
      (twins_went (twins_saying tw' s₁.subset hb (by rw [hys]; exact List.prefix_refl _) (by rw [hW]; exact a₁ _ (.inr rfl)) (a₁ _ (.inl rfl)) (fun a e => (hj a _ e).elim) v.2.procs ll)
        (List.Subset.refl _) hs hys .told _ ll)
      (fun b' hb' V' hV' => by cases hV'; exact K.pads n x y hx hy b' hb' V hs) fun V' hV' msg hm => by
        cases hV'; exact R.backed x hxm V hs msg (by simpa using hm)
    subst eW; exact this
end Gyre.Records.Typed.Lifted
