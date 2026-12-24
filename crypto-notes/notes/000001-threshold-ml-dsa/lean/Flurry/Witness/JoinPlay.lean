import Flurry.Witness.JoinClaims
import Flurry.Proof.Base
import Flurry.Proof.GuessBound
import Common.Tools.Prog
import Common.Tools.Calls
/-! # The plays against Join -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {α β Z : Type} {V : Z → Type}

theorem At.and {g : (z : Z) → V z} {P P' : α → Prop} {p : Prog Z V α} (h : At g P p) (h' : At g P' p) : At g (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact ih _ h h'
theorem at_true {g : (z : Z) → V z} (p : Prog Z V α) : At g (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ih _
theorem at_each {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : At g P p) (n : ℕ) :
    At g (fun v => ∀ i, P (v i)) (each n fun _ => p) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (at_bind _ _).2 (h.mono fun a ha => (at_bind _ _).2 (ih.mono fun v hv => Fin.cases ha hv))
variable {g : (z : Bytes ⊕ GIn G) → Low G z}
/-- The function that answers `H`. -/
abbrev onH (g : (z : Bytes ⊕ GIn G) → Low G z) : Bytes → Out := fun y => g (.inl y)
theorem at_left {P : α → Prop} {p : Common.P α} (h : At (onH g) P p) : At g P (p.via fun y => call (Sum.inl y)) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ih _ h

abbrev State (G : Setting) := Mem G × Secrets G
variable {sk : Party G → I.SK} {dk : Party G → K.DK} {a : Rho × Mat} {d : Desk G I K} {s : State G} {l : Bytes}
variable (g sk dk a) in
/-- Post holds of the act's value or refusal, the desk and the state below. -/
def Goes (p : Act (Desk G I K) (Below G I K) α) (d : Desk G I K) (s : State G) (Post : Option α → Desk G I K → State G → Prop) : Prop :=
  At g (fun r => Post r.1.1 r.1.2 r.2) ((p.run d).serve (keyedBelow sk dk a) s)
section
variable {P : Option β → Desk G I K → State G → Prop}
theorem goes_bind (p : Act (Desk G I K) (Below G I K) α) (f : α → Act (Desk G I K) (Below G I K) β) :
    Goes g sk dk a (p >>= f) d s P ↔ Goes g sk dk a p d s fun o e t => o.elim (P none e t) fun x => Goes g sk dk a (f x) e t P := by
  rw [Goes, act_run_bind, serve_bind', at_bind]
  exact ⟨fun h => h.mono fun | ⟨⟨none, _⟩, _⟩, h => h | ⟨⟨some _, _⟩, _⟩, h => h,
    fun h => At.mono h fun | ⟨⟨none, _⟩, _⟩, h => h | ⟨⟨some _, _⟩, _⟩, h => h⟩
theorem goes_pure (x : β) : Goes g sk dk a (pure x) d s P ↔ P (some x) d s := Iff.rfl
theorem goes_need (o : Option β) : Goes g sk dk a (need o) d s P ↔ P o d s := Iff.rfl
end
theorem goes_get {P} : Goes g sk dk a get d s P ↔ P (some d) d s := Iff.rfl
theorem goes_modify {P} (f) : Goes g sk dk a (modify f) d s P ↔ P (some ⟨⟩) (f d) s := Iff.rfl
theorem goes_test {P} (p : Prop) : Goes g sk dk a (test p) d s P ↔ P (if p then some () else none) d s := Iff.rfl
theorem goes_three {f : Fin 3 → Act (Desk G I K) (Below G I K) α} {P} : Goes g sk dk a (each 3 f) d s P ↔
    Goes g sk dk a (f 0) d s fun o e t => o.elim (P none e t) fun x => Goes g sk dk a (f 1) e t fun o e t => o.elim (P none e t) fun y =>
      Goes g sk dk a (f 2) e t fun o e t => o.elim (P none e t) fun z => P (some ![x, y, z]) e t := by
  simp only [each_succ_run, each_zero, goes_bind, goes_pure, Option.elim_some]; rfl
theorem goes_ext {x : Ext G K} {P} (h : At (onH g) (fun v => At g (fun u => P (some u) d s)
    (x.hashed (fun s h i j => call (Sum.inr (keyAt s h i j))) v)) (keyed sk dk x)) : Goes g sk dk a (ext x) d s P :=
  (at_bind' _ _).2 ((at_map _ _).2 ((at_bind _ _).2 (at_left h)))
/-- The key of a pair on the list l. -/
abbrev keyBy (g : (z : Bytes ⊕ GIn G) → Low G z) (l : Bytes) (s : PairKey) (i j : Party G) : PairKey := g (.inr (keyAt s l i j))
theorem goes_decaps {i j c P} (h : At (onH g) (fun v => P (some (keyBy g l v i j)) d s) (K.decaps (dk j) c)) :
    Goes g sk dk a (ext (.decaps l i j c)) d s P := goes_ext (x := .decaps l i j c) h
theorem goes_signs {i m P} (h : At (onH g) (fun v => P (some v) { d with signed := (i, m) :: d.signed } s) (I.sign (sk i) m)) :
    Goes g sk dk a (signs i m) d s P := (goes_bind ..).2 (goes_ext (x := .sign i m) h)
theorem goes_name {i row P} (h : P (some ()) d ({ s.1 with named := update s.1.named i row }, s.2)) :
    Goes g sk dk a (below (.name i row)) d s P := h
theorem goes_passes {i m u P} (h : At (onH g) (fun v => if v then P (some ()) { d with passed := (i, m, u) :: d.passed } s
    else P none d s) (I.verify (d.vk i) m u)) : Goes g sk dk a (passes i m u) d s P := by
  have k {Q : Prop → Prop} {p : Common.P Prop} (h : At (onH g) Q p) : At g (fun r => Q r.1 ∧ r.2 = s)
      ((p.via fun y => (Strong.askH y).via fun x => call (Sum.inl x)).serve (keyedBelow sk dk a) s) := by
    induction p with
    | ret a => exact ⟨h, rfl⟩
    | draw q k ih => exact fun b => ih b (h b)
    | ask z k ih => exact ih _ h
  rw [passes, goes_bind, goes_get, Option.elim_some, goes_bind, Goes, up_run, serve_map, at_map]
  refine (k h).mono ?_
  rintro ⟨v, _⟩ ⟨hv, rfl⟩
  by_cases e : v
  · rw [if_pos e] at hv; exact (goes_bind ..).2 ((goes_test _).2 (by rw [if_pos e]; exact hv))
  · rw [if_neg e] at hv; exact (goes_bind ..).2 ((goes_test _).2 (by rw [if_neg e]; exact hv))

variable {sigs apart : Prop} {S : Strings G K} {ek : Party G → K.EK} {own : Party G → PairKey}
variable (g sk dk a sigs apart S ek own) in
/-- Post holds of the play's result, the desk and the state below. -/
def JoinRuns' (p : Prog (Move G I K) Move.Reply α) (d : Desk G I K) (s : State G) (Post : α → Desk G I K → State G → Prop) : Prop :=
  At g (fun r => Post r.1.1 r.1.2 r.2) ((p.serve (fun x => (hostBy sigs apart S ek own x).run) d).serve (keyedBelow sk dk a) s)
theorem joinRuns_bind' {P} (p : Prog (Move G I K) Move.Reply α) (f : α → Prog (Move G I K) Move.Reply β) :
    JoinRuns' g sk dk a sigs apart S ek own (p >>= f) d s P ↔
      JoinRuns' g sk dk a sigs apart S ek own p d s fun x e t => JoinRuns' g sk dk a sigs apart S ek own (f x) e t P := by
  rw [JoinRuns', serve_bind', serve_bind', at_bind]; rfl
theorem runs_call {x P} (h : Goes g sk dk a (hostBy sigs apart S ek own x) d s P) :
    JoinRuns' g sk dk a sigs apart S ek own (call x) d s P := by rw [JoinRuns', serve_call]; exact h
theorem runs_map {x P} (f : Move.Reply x → α) (h : Goes g sk dk a (hostBy sigs apart S ek own x) d s fun o => P (f o)) :
    JoinRuns' g sk dk a sigs apart S ek own (f <$> call x) d s P := by
  rw [map_eq_pure_bind]; exact (joinRuns_bind' ..).2 (runs_call h)
theorem runs_byCalls {P} {p : Common.P α} (h : At (onH g) (fun x => P x d s) p) : JoinRuns' g sk dk a sigs apart S ek own (byCalls p) d s P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    refine (joinRuns_bind' ((fun o : Option Out => o.getD 0) <$> call (Move.core (.h z))) _).2 (runs_map _ ?_)
    show Goes g sk dk a (get >>= fun _ => test True >>= fun _ => below (.h z)) d s _
    rw [goes_bind, goes_get, Option.elim_some, goes_bind, goes_test, if_pos trivial]; exact ih _ h
theorem goes_key {x i j P} (h : P (some (keyBy g l x i j)) d s) :
    Goes g sk dk a (hostBy sigs apart S ek own (.core (.g (keyAt x l i j)))) d s P := by
  show Goes g sk dk a (get >>= fun _ => test True >>= fun _ => below (.g (keyAt x l i j))) d s _
  rw [goes_bind, goes_get, Option.elim_some, goes_bind, goes_test, if_pos trivial]; exact h
/-- The keys that the game draws sign, verify and decapsulate with no failure. -/
def Fine (H : Bytes → Out) (id : Party G → I.PK × I.SK) (kem : Party G → K.EK × K.DK) : Prop :=
  (∀ i m, At H (fun s => ∃ u, s = some u ∧ At H _root_.id (I.verify (id i).1 m u)) (I.sign (id i).2 m)) ∧
  ∀ i, At H (fun c => At H (· = c.2) (K.decaps (kem i).2 c.1)) (K.encaps (kem i).1)
theorem at_played (n : NeverFail I K) {p : Play G I K α} {E} (h : ∀ id kem own a, Fine (onH g) id kem →
    JoinRuns' g (fun i => (id i).2) (fun i => (kem i).2) a sigs apart S (fun i => (kem i).1) own (p (fun i => (kem i).1) fun i => (id i).1)
      ⟨none, fun i => (id i).1, fun _ _ => none, ∅, [], []⟩ (.empty, ⟨Mem.named, 0, 0, 0⟩) fun x d s => E x d s.1.named) :
    At g id (played sigs apart S p E) :=
  (at_bind _ _).2 ((at_left (at_each (n _).1 _)).mono fun id hi => (at_bind _ _).2
    ((at_left (at_each (n _).2 _)).mono fun kem hk own a =>
      (at_bind (_ : Prog _ _ ((α × Desk G I K) × State G)) _).2 (h id kem own a ⟨hi, hk⟩)))
theorem faithful : hostBy (I := I) True True S ek own = host S False ek own := by
  funext x
  cases x with
  | join j c =>
    have e : test True = (pure () : Act (Desk G I K) (Below G I K) Unit) := by rw [test, if_pos trivial]; rfl
    simp only [hostBy, host, joinBy, true_and, true_implies, false_and, if_false, false_implies, e, pure_bind]
  | _ => rfl

/-! ## The list -/
section
variable {id : Party G → I.PK × I.SK} {kem : Party G → K.EK × K.DK}
/-- One link of the list: the value of Encaps, and a signature on its string. -/
theorem goes_link (F : Fine (onH g) id kem) {i j : Party G} {e : K.EK} {P} (h : ∀ (c : K.CT × PairKey) u,
    (e = (kem j).1 → At (onH g) (· = c.2) (K.decaps (kem j).2 c.1)) → At (onH g) _root_.id (I.verify (id i).1 (S.pair l (i, j, c.1)) u) →
    P (some (some ((c.1, keyBy g l c.2 i j), some u))) { d with signed := (i, S.pair l (i, j, c.1)) :: d.signed } s) :
    Goes g (fun i => (id i).2) (fun i => (kem i).2) a (do
      let c ← ext (.encaps l i j e); pure (some (c, ← signs i (S.pair l (i, j, c.1))))) d s P := by
  have k : At (onH g) (fun c => e = (kem j).1 → At (onH g) (· = c.2) (K.decaps (kem j).2 c.1)) (K.encaps e) := by
    by_cases q : e = (kem j).1
    · subst q; exact (F.2 j).mono fun _ h _ => h
    · exact (at_true _).mono fun _ _ r => absurd r q
  refine (goes_bind ..).2 (goes_ext (x := .encaps l i j e) (k.mono fun c hc => (goes_bind ..).2 (goes_signs ((F.1 i _).mono ?_))))
  rintro _ ⟨u, rfl, hu⟩; exact h c u hc hu
theorem yes (F : Fine (onH g) id kem) {i j : Party G} {e : K.EK} {P} (k : i ∉ G.C ∧ i < j) (h : ∀ (c : K.CT × PairKey) u,
    (e = (kem j).1 → At (onH g) (· = c.2) (K.decaps (kem j).2 c.1)) → At (onH g) _root_.id (I.verify (id i).1 (S.pair l (i, j, c.1)) u) →
    P (some (some ((c.1, keyBy g l c.2 i j), some u))) { d with signed := (i, S.pair l (i, j, c.1)) :: d.signed } s) :
    Goes g (fun i => (id i).2) (fun i => (kem i).2) a (if i ∉ G.C ∧ i < j then do
      let c ← ext (.encaps l i j e); pure (some (c, ← signs i (S.pair l (i, j, c.1)))) else pure none) d s P := by
  rw [if_pos k]; exact goes_link F h
theorem next {x : α} {n : Prop} {f : α → Prop} (h : f x) : (some x).elim n f := h
theorem skip {c : Prop} {_ : Decidable c} (k : ¬ c) {p : Act (Desk G I K) (Below G I K) Unit} {P} (h : P (some ()) d s) :
    Goes g sk dk a (if c then p else pure ()) d s P := by rw [if_neg k]; exact h
theorem no {c : Prop} [Decidable c] (k : ¬ c) {p : Act (Desk G I K) (Below G I K) (Option α)} {P} (h : P (some none) d s) :
    Goes g sk dk a (if c then p else pure none) d s P := by rw [if_neg k]; exact h
end

/-! ## Swapping a ciphertext -/
section
variable {g : (z : Bytes ⊕ GIn (trio {2})) → Low (trio {2}) z} {S : Strings (trio {2}) K} {id : Fin 3 → I.PK × I.SK}
  {kem : Fin 3 → K.EK × K.DK} {own : Fin 3 → PairKey}
theorem swap_runs (F : Fine (G := trio {2}) (onH g) id kem) {P : Option PairKey → Desk (trio {2}) I K → State (trio {2}) → Prop}
    (h : ∀ (c x : K.CT × PairKey) u (d : Desk (trio {2}) I K), d.h = some l → d.joined = ∅ → d.passed = [] → d.sent 0 1 = some (c.1, keyBy g l c.2 0 1) →
      (∀ y ∈ d.signed, ∃ i j t, y = (i, S.pair l (i, j, t)) ∧ (i = 0 → j = 1 → t = c.1)) →
      At (onH g) (· = c.2) (K.decaps (kem 1).2 c.1) → At (onH g) (· = x.2) (K.decaps (kem 1).2 x.1) →
      Goes g (fun i => (id i).2) (fun i => (kem i).2) a (joinBy sigs apart S own 1 fun _ => (x.1, u)) d (.empty, ⟨Mem.named, 0, 0, 0⟩)
        fun _ => P (some (keyBy g l x.2 0 1))) :
    JoinRuns' g (fun i => (id i).2) (fun i => (kem i).2) a sigs apart S (fun i => (kem i).1) own
      (swapping l (fun i => (kem i).1) fun i => (id i).1) ⟨none, fun i => (id i).1, fun _ _ => none, ∅, [], []⟩
      (.empty, ⟨Mem.named, 0, 0, 0⟩) P := by
  refine (joinRuns_bind' ..).2 (runs_call ?_)
  simp only [hostBy, host]
  rw [goes_bind, goes_get, Option.elim_some, goes_bind, goes_test, if_pos ⟨rfl, nofun⟩, Option.elim_some, goes_bind, goes_three,
    goes_three]
  refine no (by decide) (next (yes F (by decide) fun c u dc _ => next (yes F (by decide) fun c' u' _ _ => next (next (goes_three.2 ?_)))))
  refine no (by decide) (next (no (by decide) (next (yes F (by decide) fun c'' u'' _ _ => next (next (goes_three.2 ?_))))))
  refine no (by decide) (next (no (by decide) (next (no (by decide) (next (next (next ((goes_bind ..).2 ?_))))))))
  refine (joinRuns_bind' ..).2 (runs_byCalls ((F.2 1).mono fun x dx => (joinRuns_bind' ..).2 (runs_call
    (At.mono (h c x u _ rfl rfl rfl rfl (fun y hy => ?_) (dc rfl) dx) fun _ k => runs_call (goes_key k)))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  exacts [⟨_, _, _, rfl, fun e => nomatch e⟩, ⟨_, _, _, rfl, fun _ e => nomatch e⟩, ⟨_, _, _, rfl, fun _ _ => rfl⟩]
theorem swap_lax (n : NeverFail I K) : after False True S (swapping (I := I) l)
    (fun k d row => 1 ∈ d.joined ∧ Unforged d ∧ k = some (row 1 0)) = 1 := by
  refine pr_one fun g => at_played n fun id kem own a F => swap_runs F fun c x u d hh hj hp _ _ _ dx => ?_
  rw [joinBy, goes_bind, goes_get, Option.elim_some, goes_bind, hh, goes_need, Option.elim_some, goes_bind, goes_test,
    if_pos ⟨by decide, by simp [hj], fun _ i hi j hj _ => (by decide : ∀ i j : Fin 3, i < 1 → j < 1 → i = j) i j hi hj⟩,
    Option.elim_some, goes_bind, goes_three]
  refine skip (by simp) (next (skip (by simp) (next (skip (by simp) (next (next ((goes_bind ..).2 (goes_three.2 ?_))))))))
  rw [if_neg (by decide), if_neg (by decide)]
  refine goes_decaps (dx.mono fun v hv => next ?_)
  rw [if_pos rfl]; refine (goes_pure _).2 (next ?_)
  rw [if_neg (by decide), if_pos (by decide)]
  refine (goes_pure _).2 (next (next ((goes_bind ..).2 (goes_name (next ((goes_modify _).2 ⟨mem_insert_self .., fun y hy => ?_, ?_⟩))))))
  · rw [show _ = d.passed from rfl, hp] at hy; cases hy
  · dsimp only; rw [update_self]; exact congrArg (fun v => some (keyBy g l v 0 1)) hv.symm
theorem swap_real (n : NeverFail I K) (ap : S.Apart) : after True True S (swapping (I := I) l)
    (fun _ d row => 1 ∈ d.joined → Unforged d → (d.sent 0 1).map (·.2) = some (row 1 0)) = 1 := by
  refine pr_one fun g => at_played n fun id kem own a F => swap_runs F fun c x u d hh hj hp hs sg dc _ => ?_
  rw [joinBy, goes_bind, goes_get, Option.elim_some, goes_bind, hh, goes_need, Option.elim_some, goes_bind, goes_test,
    if_pos ⟨by decide, by simp [hj], fun _ i hi j hj _ => (by decide : ∀ i j : Fin 3, i < 1 → j < 1 → i = j) i j hi hj⟩,
    Option.elim_some, goes_bind, goes_three, if_pos ⟨trivial, by decide⟩]
  refine goes_passes ((at_true _).mono fun v _ => ?_)
  by_cases hv : v
  swap
  · exact (if_neg hv).mpr fun h => absurd h (by simp [hj])
  refine (if_pos hv).mpr (next (skip (by decide) (next (skip (by decide) (next (next ((goes_bind ..).2 (goes_three.2 ?_))))))))
  rw [if_neg (by decide), if_neg (by decide)]
  have k : At (onH g) (fun v => x.1 = c.1 → v = c.2) (K.decaps (kem 1).2 x.1) := by
    by_cases e : x.1 = c.1
    · rw [e]; exact dc.mono fun _ h _ => h
    · exact (at_true _).mono fun _ _ r => absurd r e
  refine goes_decaps (k.mono fun v hv => next ?_)
  rw [if_pos rfl]; refine (goes_pure _).2 (next ?_)
  rw [if_neg (by decide), if_pos (by decide)]
  refine (goes_pure _).2 (next (next ((goes_bind ..).2 (goes_name (next ((goes_modify _).2 fun _ un => ?_))))))
  obtain ⟨i, j, t, e, ht⟩ := sg _ (un _ List.mem_cons_self (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))))
  obtain ⟨rfl, rfl, rfl⟩ : 0 = i ∧ 1 = j ∧ x.1 = t := by simpa using (ap l).2.1 (Prod.ext_iff.1 e).2
  dsimp only; rw [update_self, hs]; exact congrArg (fun v => some (keyBy g l v 0 1)) (hv (ht rfl rfl)).symm
end

/-! ## Copying a ciphertext -/
section
variable {g : (z : Bytes ⊕ GIn (trio {0})) → Low (trio {0}) z} {S : Strings (trio {0}) K} {id : Fin 3 → I.PK × I.SK}
  {kem : Fin 3 → K.EK × K.DK} {own : Fin 3 → PairKey}
theorem copy_runs (n : NeverFail I K) (F : Fine (G := trio {0}) (onH g) id kem) {P : Unit → Desk (trio {0}) I K → State (trio {0}) → Prop}
    (h : ∀ (c : K.CT × PairKey) u t (d : Desk (trio {0}) I K), d.h = some l → d.joined = ∅ → d.passed = [] →
      (1, S.pair l (1, 2, c.1)) ∈ d.signed → At (onH g) (· = c.2) (K.decaps (kem 2).2 c.1) →
      At (onH g) _root_.id (I.verify (d.vk 0) (S.pair l (0, 2, c.1)) t) → At (onH g) _root_.id (I.verify (d.vk 1) (S.pair l (1, 2, c.1)) u) →
      Goes g (fun i => (id i).2) (fun i => (kem i).2) a (joinBy sigs apart S own 2 fun i => (c.1, if i = 0 then t else u)) d
        (.empty, ⟨Mem.named, 0, 0, 0⟩) fun _ => P ()) :
    JoinRuns' g (fun i => (id i).2) (fun i => (kem i).2) a sigs apart S (fun i => (kem i).1) own
      (copying S l (fun i => (kem i).1) fun i => (id i).1) ⟨none, fun i => (id i).1, fun _ _ => none, ∅, [], []⟩
      (.empty, ⟨Mem.named, 0, 0, 0⟩) P := by
  refine (joinRuns_bind' ..).2 (runs_byCalls ((n _).1.mono fun k hk => (joinRuns_bind' ..).2 (runs_call ?_)))
  simp only [hostBy, host]
  rw [goes_bind, goes_get, Option.elim_some, goes_bind, goes_test, if_pos ⟨rfl, nofun⟩, Option.elim_some, goes_bind, goes_three,
    goes_three]
  refine no (by decide) (next (no (by decide) (next (no (by decide) (next (next (goes_three.2 ?_)))))))
  refine no (by decide) (next (no (by decide) (next (yes F (by decide) fun c u dc vu => next (next (goes_three.2 ?_))))))
  refine no (by decide) (next (no (by decide) (next (no (by decide) (next (next (next ((goes_bind ..).2 ?_))))))))
  refine (joinRuns_bind' ..).2 (runs_byCalls ((hk _).mono ?_))
  rintro _ ⟨t, rfl, vt⟩
  exact runs_map _ (h c u t _ rfl rfl rfl List.mem_cons_self (dc rfl) vt vu)
theorem copy_lax (n : NeverFail I K) (g) : At g _root_.id (played True False S (copying (I := I) S l) fun _ d row =>
    2 ∈ d.joined ∧ Unforged d ∧ ∃ s, row 2 0 = g (.inr (keyAt s l 0 2)) ∧ row 2 1 = g (.inr (keyAt s l 1 2))) := by
  refine at_played n fun id kem own a F => copy_runs n F fun c u t d hh hj hp sg dc vt vu => ?_
  rw [joinBy, goes_bind, goes_get, Option.elim_some, goes_bind, hh, goes_need, Option.elim_some, goes_bind, goes_test,
    if_pos ⟨by decide, by simp [hj], nofun⟩, Option.elim_some, goes_bind, goes_three, if_pos ⟨trivial, by decide⟩]
  refine goes_passes (vt.mono fun v hv => (if_pos hv).mpr (next ?_))
  rw [if_pos ⟨trivial, by decide⟩]
  refine goes_passes (vu.mono fun v hv => (if_pos hv).mpr (next (skip (by decide) (next (next ((goes_bind ..).2 (goes_three.2 ?_)))))))
  rw [if_neg (by decide), if_neg (by decide)]
  refine goes_decaps (dc.mono fun v hv => next ?_)
  rw [if_neg (by decide), if_neg (by decide)]
  refine goes_decaps (dc.mono fun v' hv' => next ?_)
  rw [if_pos rfl]
  refine (goes_pure _).2 (next (next ((goes_bind ..).2 (goes_name (next ((goes_modify _).2 ⟨mem_insert_self .., fun y hy hc => ?_, ?_⟩))))))
  · rcases hy with _ | ⟨_, _ | ⟨_, hy⟩⟩
    · exact sg
    · exact absurd (mem_singleton_self _) hc
    · rw [show _ = d.passed from rfl, hp] at hy; cases hy
  · dsimp only; rw [update_self]; exact ⟨c.2, congrArg (keyBy g l · 0 2) hv, congrArg (keyBy g l · 1 2) hv'⟩
theorem copy_real (n : NeverFail I K) : after True True S (copying (I := I) S l) (fun _ d _ => 2 ∉ d.joined) = 1 := by
  refine pr_one fun g => at_played n fun id kem own a F => copy_runs n F fun c u t d hh hj _ _ _ _ _ => ?_
  rw [joinBy, goes_bind, goes_get, Option.elim_some, goes_bind, hh, goes_need, Option.elim_some, goes_bind, goes_test,
    if_neg fun h => absurd (h.2.2 trivial (show (0 : Fin 3) < 2 by decide) (show (1 : Fin 3) < 2 by decide) rfl) (by decide)]
  simp [hj]
end
theorem joinTests : JoinTests :=
  ⟨fun _ => ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ => rfl⟩, fun _ _ _ _ _ _ => faithful,
    fun _ _ n _ => ⟨fun _ => ⟨swap_lax n, swap_real n⟩, fun _ => ⟨copy_lax n, copy_real n⟩⟩⟩

/-! ## Replaying a ciphertext -/
theorem law_const {p : Common.P α} {f : α → Common.P Prop} {c : ENNReal} (h : ∀ x T, law (f x) T True = c) (T) :
    law (p >>= f) T True = c := by
  have k {γ : Type} (q : PMF γ) (F : γ → PMF Prop) (e : ∀ b, F b True = c) : q.bind F True = c := by
    simp only [PMF.bind_apply, e, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  induction p generalizing T with
  | ret x => exact h x T
  | draw q _ ih => exact k _ _ fun b => ih b T
  | ask y _ ih =>
    show law (.ask y _) T True = c
    rw [law]; split
    exacts [ih _ T, k _ _ fun o => ih o _]
theorem serve_left {Z' γ : Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (p : Common.P α)
    (f : α → Prog (Bytes ⊕ Z') (Two (fun _ => Out) V') γ) (T) :
    ((p.via fun y => call (Sum.inl y)) >>= f).serve (keeps ν) T = p >>= fun x => (f x).serve (keeps ν) T := by
  induction p with
  | ret => rfl
  | draw q _ ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y _ ih => exact congrArg (Prog.ask y) (funext ih)
theorem replays : Replays := fun G I K n h h' i i' j => by
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e
    refine pr_one fun g => (at_bind _ _).2 ((at_true _).mono fun _ _ => (at_bind _ _).2 ((at_left (n _).2).mono fun k hk => ?_))
    refine (at_bind _ _).2 ((at_bind _ _).2 ((at_left hk).mono fun c hc => ?_))
    refine (at_bind (lasting (I := I) _ _ (.decaps h i j c.1)) _).2 ((at_bind _ _).2 ((at_left hc).mono ?_))
    rintro _ rfl; rfl
  · rw [replayed, Pr, aside]
    simp only [lasting, keyed, Ext.hashed, LawfulMonad.bind_assoc, serve_left, _root_.map_bind]
    rw [law_const (c := (2 ^ 256 : ENNReal)⁻¹) fun _ => law_const fun k => law_const fun c T => ?_]
    · simp
    show law (.draw (unif PairKey) fun v => _) T True = _
    refine law_const (p := sample (unif PairKey)) (fun v T => ?_) T
    show law (Prod.fst <$> Prog.serve _ (((K.decaps k.2 c.1).via fun y => call (Sum.inl y)) >>= fun x =>
      call (R := Low G) (Sum.inr (keyAt x h' i' j)) >>= fun u => pure (u = v)) _) T True = _
    rw [serve_left, _root_.map_bind]
    refine law_const (fun s T => ?_) T
    have ne : keyAt (G := G) s h' i' j ≠ keyAt c.2 h i j := fun u => e (by cases u; exact ⟨rfl, rfl⟩)
    show law (Prod.fst <$> (keeps GIn.law (.inr (keyAt s h' i' j)) _ >>= _)) T True = _
    simp only [keeps, update_of_ne ne]
    show ((unif PairKey).bind fun u => PMF.pure (u = v)) True = _
    rw [← mean_ind_true, mean_bind]
    simp only [mean_pure, mean_ind_eq, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
    norm_num
theorem calls_after {Q : Type} {R : Q → Type} [∀ x, Inhabited (R x)] {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ}
    (h : (p >>= f).Calls c n) : ∃ x m, m ≤ n ∧ (f x).Calls c m := by
  induction p generalizing n with
  | ret a => exact ⟨a, n, le_rfl, h⟩
  | draw q k ih => exact ih q.support_nonempty.some (h _)
  | ask x k ih => obtain ⟨y, m, l, e⟩ := ih default (h.2 default); exact ⟨y, m, l.trans (Nat.sub_le ..), e⟩
open Matrix in
theorem onInput_sum (d : DecidableEq probeRegs.Basis) : letI := d; (∑ b : Fin 2, (onInput b)ᴴ * onInput b) = 1 := by
  letI := d
  ext z w
  simp only [onInput, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.sum_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  by_cases h : z = w
  · subst h; rcases h0 : z.1 0 <;> simp [h0]
  · simp [h]
theorem probe_mass : Quantum.mass (S := probeRegs) (fun z => if z.2 = (fun _ => 0, ()) then ((Real.sqrt 2)⁻¹ : ℂ) else 0) = 1 := by
  unfold Quantum.mass
  rw [Fintype.sum_prod_type]
  simp only [apply_ite, norm_zero]
  rw [Finset.sum_comm]
  simp
theorem probes : Probes := fun G I K o => by
  have reads {c : Move G I K → Bool} (hc : ∀ y, c (.core (.h y)) = false) : (Quantum.every (S := (probing (K := K) o).S) fun x : Bool =>
      (.ask (.core (.h [if x then 1 else 0])) fun r => .ret (((r.getD 0) 0).val : ZMod 2) : Prog (Move G I K) Move.Reply _)).Calls c 0 := by
    refine Prog.Calls.map ((Prog.Calls.each (a := 0) fun _ => ?_).mono (by simp))
    exact And.intro (by rw [hc]; rfl) fun _ => trivial
  have all {c : Move G I K → Bool} (hc : ∀ y, c (.core (.h y)) = false) {n} (hn : ∀ b : ℕ, (c (.core (.commit b))).toNat ≤ n) (i) :
      ((probing (K := K) o).shadow i).Calls c n :=
    (reads hc).bind_le (fun _ => fun b => (⟨hn b.val, fun _ => trivial⟩ : Prog.Calls c (.ask (.core (.commit b.val)) fun _ => .ret o) n))
      (by simp)
  refine ⟨⟨((fun _ => false, fun _ => 0, ()) : probeRegs.Basis), ((fun _ => true, fun _ => 0, ()) : probeRegs.Basis),
      fun h => Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0), by simp [probing], by simp [probing]⟩,
    ⟨probe_mass, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, onInput_sum _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun i => ⟨all (fun _ => rfl) (fun _ => le_rfl) i, all (fun _ => rfl) (fun _ => le_rfl) i, all (fun _ => rfl) (fun _ => le_rfl) i⟩,
    fun i => ⟨fun h => Nat.not_succ_le_zero 0 h.2.1, fun h => by
      obtain ⟨_, m, l, e⟩ := calls_after h; exact Nat.not_succ_le_zero 0 ((e 0).1.trans l)⟩⟩
end Flurry.Wit
