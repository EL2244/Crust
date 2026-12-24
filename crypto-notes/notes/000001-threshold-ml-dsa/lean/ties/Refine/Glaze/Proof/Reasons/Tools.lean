import Refine.Glaze.Proof.Reasons.Base
import Refine.Glaze.Proof.Carried.Rounds
/-! # Values of programs, and shadows -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables} {α β : Type} {S : Finset (Party Y.ρ)}

theorem Yields.bind {p : Above₅ Y α} {f : α → Above₅ Y β} {a v} (h : Yields g p a) (k : Yields g (f a) v) : Yields g (p >>= f) v := by
  induction p with
  | ret x => cases h; exact k
  | draw => exact h.elim
  | ask x c ih =>
    rcases x with z | m
    · exact ih _ h
    · exact h.elim
theorem Yields.map {p : Above₅ Y α} {f : α → β} {a v} (h : Yields g p a) (e : f a = v) : Yields g (f <$> p) v := h.bind e
theorem Yields.look (z : Y.Point) : Yields g (look z) (g z) := rfl
theorem Yields.each : ∀ {n} {f : Fin n → Above₅ Y α} (v : Fin n → α), (∀ j, Yields g (f j) (v j)) → Yields g (Common.each n f) v
  | 0, _, _, _ => funext fun j => j.elim0
  | _ + 1, _, v, h => (h 0).bind ((Yields.each (fun j => v j.succ) fun j => h j.succ).bind (Fin.cons_self_tail v))
theorem Yields.members {d : α} {f : Party Y.ρ → Above₅ Y α} (v : Party Y.ρ → α) (h : ∀ j ∈ S, Yields g (f j) (v j)) :
    Yields g (forMembers (Γ := Y.G) S d f) fun j => if j ∈ S then v j else d :=
  Yields.each _ fun j => by split <;> [exact h j ‹_›; exact rfl]
theorem cut_str {n} (x : Fin n → Fin 256) : cut n (str x) = x := funext fun e => by simp [cut, str]
theorem cut_app {n} (x : Fin n → Fin 256) (r : Bytes) : cut n (str x ++ r) = x := funext fun e => by
  rw [cut, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp)]; simp [str]
theorem str_cut {n} {b : Bytes} (h : n ≤ b.length) : str (cut n b) = b.take n :=
  List.ext_getElem (by simp [h]) fun e h1 _ => by
    have : e < b.length := by simp at h1; omega
    simp [str, cut, this]
theorem at_idx {j : Party Y.ρ} (hj : j ∈ S) : At (G := Y.G) S ((across (G := Y.G) S (·.val)).idxOf j.val) j := by
  have : j.val ∈ across (G := Y.G) S (·.val) := mem_across.2 ⟨j, hj, rfl⟩
  refine at_of_val (by rw [← across_length (G := Y.G) (S := S) (·.val)]; exact List.idxOf_lt_length_iff.2 this) ?_
  rw [getElem!_pos (across (G := Y.G) S (·.val)) _ (List.idxOf_lt_length_iff.2 this), List.getElem_idxOf]
theorem placeIn_across [Inhabited α] {a : Pool} (e : a.set = across (G := Y.G) S (·.val)) {j} (hj : j ∈ S) (f : Party Y.ρ → α) :
    placeIn a (across (G := Y.G) S f) j = f j := by rw [placeIn, e, (at_idx hj).get]
theorem Shadows.opens {a p : Pool} (h : Shadows a p) (x y) : a.opens x y = p.opens x y := by
  unfold Pool.opens; rw [h.named.2.1, h.named.2.2.1]
theorem Shadows.put {a p : Pool} (h : Shadows a p) (b : ℕ) {x y} (e : SameBlock x y) : Shadows (a.put b x) (p.put b y) :=
  { h with
    state := ⟨by simp [Pool.put, h.state.1], fun n => by
      by_cases c : n = b ∧ b < p.state.length
      · obtain ⟨rfl, c⟩ := c
        show SameBlock (a.state.set n x)[n]! (p.state.set n y)[n]!
        rw [getElem!_pos _ _ (by simp [h.state.1, c]), getElem!_pos _ _ (by simp [c])]; simpa using e
      · have (l : List Block) (z) (hl : l.length = p.state.length) : (l.set b z)[n]! = l[n]! := by
          by_cases d : n = b
          · rw [List.set_eq_of_length_le (by omega)]
          · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
        show SameBlock (a.state.set b x)[n]! (p.state.set b y)[n]!
        rw [this _ _ h.state.1, this _ _ rfl]; exact h.state.2 n⟩ }
theorem Shadows.wipe {a p : Pool} (h : Shadows a p) (Γ b) : Shadows a (p.wipe Γ b) := { h with }
/-- The first miss, as the text names it. -/
theorem missed_yields {a p : Pool} (h : Shadows a p) (made : Party Y.ρ → Above₅ Y Dig) (v : Party Y.ρ → Dig) (hv : ∀ j ∈ S, Yields g (made j) (v j))
    (commits) : Yields g (missed S a made commits) (reasonOf (p.opens (across (G := Y.G) S fun j => str (v j)) commits)) :=
  (Yields.members v hv).map (by rw [h.opens, across_congr (g := fun j => str (v j)) fun j hj => by simp only [if_pos hj]])
/-- The pool of a signer is live. -/
theorem Sim.live {pub dealt s t c i p} (h : Sim g pub dealt s t c) (hi : HasSigner i S) (hp : p ∈ (s.signers i S).pool) :
    ∃ id x r m, r.size = x.blocks * Y.ρ.K ∧ r.set = S ∧ x.blocks * Y.ρ.K < 2 ^ 16 ∧ Live g i S t (c.state i) id x r m p := by
  have P := (h.signers i S hi).2
  unfold Pooled at P
  split at P
  · rw [P] at hp; cases hp
  · obtain ⟨x, r, m, -, -, -, -, -, a, rfl, -, b, -, d, z⟩ := P
    rw [hp] at z
    exact ⟨_, x, r, m, b, a, d, z⟩
/-- A step that keeps the pool at a refusal. -/
theorem kept_step {σ σ' : Signer} {p y} (hp : p ∈ σ.pool) {x : Pool → Run (Bytes × Pool)} (e : (σ.onPool fun p => Run.keep p (x p)) = some (y, σ')) :
    (∃ e, y = .error e ∧ (x p).run = some (.error e) ∧ σ'.pool = some p) ∨ ∃ out p', y = .ok out ∧ (x p).run = some (.ok (out, p')) ∧ σ'.pool = some p' := by
  rw [Signer.onPool, hp] at e
  simp only [Run.keep] at e
  rcases hx : (x p).run with _ | e' | ⟨o, q⟩ <;> rw [hx] at e <;> cases e
  exacts [.inl ⟨_, rfl, rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, rfl⟩]
theorem opened_at {X φ} (R : ReadsAll X g φ 0) {d i t s id h r m p} (z : Live g i S t s id h r m p) (f) (u : Party Y.ρ → Glaze.Game.Ext × B32)
    {x cm} (hl : p.link = .settling x cm) :
    p.opened (programsFor X d i S f) (across (G := Y.G) S fun j => putF3 (ext (u j).1) ++ str (u j).2).flatten = (p.opens (across (G := Y.G) S fun j =>
      str (g (.inl (.inr (.inl (.inr (.shareCommit id j (u j).1 (u j).2))))))) cm).map fun _ => (x, ext (∑ l ∈ S, (u l).1)) := by
  have p1 := Honest.all_many (w := 50) (n := p.set.length) (x := across (G := Y.G) S fun j => putF3 (ext (u j).1) ++ str (u j).2)
    (by rw [across_length, z.card]) fun b hb => by obtain ⟨j, -, rfl⟩ := mem_across.1 hb; simp [putF3, putF, List.length_flatMap, le_length]
  have p3 : (List.range p.set.length).map (fun k => checkCommit (programsFor X d i S f).H p.id p.set[k]!
      ((members (G := Y.G) S).map fun j => (ext (u j).1, str (u j).2))[k]!.1 ((members (G := Y.G) S).map fun j => (ext (u j).1, str (u j).2))[k]!.2) =
      across (G := Y.G) S fun j => str (g (.inl (.inr (.inl (.inr (.shareCommit id j (u j).1 (u j).2)))))) := by
    rw [z.card]
    refine range_across (G := Y.G) (S := S) fun k j a => ?_
    rw [z.named.2.1, ← across_eq (G := Y.G) (S := S), a.get, a.get, checkCommit, prog_digest _ _ _ _ _ (by decide), z.named.1]
    exact (R.gives (.inl (.inr (.inl (.inr (.shareCommit id j _ _)))))).symm
  have kb {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
  rw [Pool.opened, hl]
  simp only [p1, kb]
  rw [across_eq, openings_parse u]
  simp only [p3, kb]
  rw [← across_eq (G := Y.G) (S := S), across_map, across_sum, ext_eq, map_sum]
  cases p.opens _ cm <;> rfl
theorem all_err {q : Parse α} {m e} (h : q.all m = .error e) : e = .malformed := by
  unfold Parse.all at h
  split at h <;> cases h
  rfl
theorem opened_bad {O i t s id h r m p} (z : Live g i S t s id h r m p) {x cm} (hl : p.link = .settling x cm) {msg}
    (no : ∀ u : Party Y.ρ → Glaze.Game.Ext × B32, ¬ msg = (across (G := Y.G) S fun j => putF3 (ext (u j).1) ++ str (u j).2).flatten) :
    p.opened O msg = .error .malformed := by
  rw [Pool.opened, hl]
  rcases h1 : (Parse.many 50 p.set.length).all msg with e | all
  · rw [all_err h1]; rfl
  rcases h2 : all.mapM (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)) with e | v
  · have : ∀ {l : List Bytes} {e}, l.mapM (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)) = .error e → e = .malformed := by
      intro l
      induction l with
      | nil => exact nofun
      | cons b l ih =>
        intro e w
        rw [List.mapM_cons] at w
        rcases hb : (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)) b with e' | _ <;> rw [hb] at w
        · cases w; exact all_err hb
        · rcases hl : l.mapM (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)) with e' | _ <;> rw [hl] at w <;> cases w
          exact ih hl
    have kb {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
    simp only [kb]
    rw [h2, this h2]; rfl
  obtain ⟨n, -, rfl⟩ := Parse.lists_of h1
  obtain ⟨l, wl, ef⟩ := openings_eq h2
  obtain ⟨f, hf⟩ := exists_at (G := Y.G) (S := S) (fun l (w : Glaze.Game.Ext × B32) => (ext w.1, str w.2) = v[l]!) fun k hk => by
    obtain ⟨a, ha⟩ := exists_ext v[k]!.1
    obtain ⟨b, hb⟩ := exists_str (wl v[k]! (by rw [getElem!_pos v k (by rw [l, n, z.card]; exact hk)]; exact List.getElem_mem _))
    exact ⟨(a, b), Prod.ext ha hb⟩
  obtain rfl : v = across (G := Y.G) S fun j => (ext (f j).1, str (f j).2) := eq_across ((l.trans n).trans z.card) fun l j a => (hf l j a).symm
  exact (no f (by rw [ef, List.flatMap_def, across_map])).elim

end Refine.Glaze.Play
