import Refine.RangeKeys.Proof.Signed.Plan
/-! # One request of the run, and one round -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
open Refine.Nilas.Code (value value_ok)
open Witness (loud Reach start asks text Calm Spread reach_pure reach_sample update_all markOf loud_first at64)
open Honest (Run fill)
variable {P : Honest.Published} {grp : shape.Group} {s : State quad} {l : Fin 4}

theorem run_bound {X : Ext} {id sh me seed lasting rnd p c p'} {r : Bytes}
    (h : @run X grp id sh me seed lasting rnd p c = some (p', some (.ok r))) : r.length ≤ Usize.max := by
  have a : ∀ {α : Type} {f : α → Proc} {x}, onward f x = some (p', some (.ok r)) → r.length ≤ Usize.max := fun {_ _ x} e => by
    obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 e
    cases y <;> cases e
    rw [bytes_length]; scalar_tac
  have b : ∀ {x}, Code.signing x = some (p', some (.ok r)) → r.length ≤ Usize.max := fun {x} e => by
    obtain ⟨⟨y, z⟩, -, e⟩ := Option.map_eq_some_iff.1 e
    cases y <;> cases e
    rw [bytes_length]; scalar_tac
  unfold run at h
  split at h <;> first | exact a h | exact b h | cases h | (obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e)
theorem host_step (S : Setup P) (hg : GroupIs grp (g P)) {c : Ask} (hl : l ≠ 3) (hc : c.Fits)
    (good : ProcGood (g P) (s.hall.enter Proc.read .idle .gone κ l c)) :
    let p := s.hall.enter Proc.read .idle .gone κ l c; let O := oraclesFor (T P) P.a k s κ l fresh p.read c
    let y := step O (g P) p.read (c.call fresh l (k l).1)
    ∃ p', p'.read = y.1 ∧ ProcGood (g P) p' ∧ (∀ r, y.2 = some (.ok r) → r.length ≤ Usize.max) ∧
      ∀ u, Reach (closes (T P) P.a k s κ l c fresh p p' y.2) u → Reach (host (T P) P.a k grp (.ask κ l c) s) u := by
  intro p O y
  have hY := S.ok
  have big := usize_big
  obtain ⟨v, hv, ev⟩ := spec_imp_exists (vec_spec (k l).1 (by rw [k, keyOf, List.length_replicate]; omega))
  obtain ⟨v', hv', ev'⟩ := spec_imp_exists (vec_spec (.ofFn fresh.1) (by rw [List.length_ofFn]; omega))
  obtain ⟨p', e1, e2, e3⟩ := run_step ⟨hY.wide, hY.runs _ ((plain_for s κ l fresh _ c).lengths hY), hg⟩ good c hc fresh l
    (by have := l.isLt; omega) (k l).1 ⟨quad.set, (value (vec (k l).1)).getD (alloc.vec.Vec.new U8),
      (value (vec (.ofFn fresh.1))).getD (alloc.vec.Vec.new U8)⟩
    (by rw [value_ok hv, value_ok hv']; simp only [identityOf, Option.getD_some, ev, ev'])
  refine ⟨p', e2, e3, fun r e => run_bound (e ▸ e1), fun u hu => ?_⟩
  simp only [host, if_neg (not_or.2 ⟨fun m => hl (Finset.mem_singleton.1 m), not_not.2 hc⟩)]
  refine .bind (reach_sample (a := fresh) (PMF.mem_support_uniformOfFintype _)) ?_
  erw [e1]
  exact hu

/-- The reply that goes out, with the signature of the identity key if it asks for one. -/
def out (c : Ask) (r : Bytes) : Bytes := match toSign c r with | some (head, _) => head ++ zeros 4627 | none => r
theorem reach_signed {σ : Type} (c : Ask) (r : Bytes) (v : Fin 4 → Vals) (u u₀ : σ) : ∃ r',
    Reach (signed (Y := quad) (fun m => sample (quad.sign (k l).2 m)) c (some (.ok r), v) u u₀) (r', u) ∧
      r'.1 = some (.ok (out c r)) := by
  unfold signed out
  simp only [Option.bind_some, Except.toOption]
  split
  · rename_i e
    simp only [e]
    exact ⟨_, .bind (reach_sample ((PMF.mem_support_pure_iff ..).2 rfl)) (reach_pure _), rfl⟩
  · rename_i e
    simp only [e]
    exact ⟨_, reach_pure _, rfl⟩
theorem spread (P : Honest.Published) : Spread (strings P) := fun e he e' he' h => by
  have dg : ∀ c x, (dig loud c x).take 2 = [markOf (label c), if label c = label "range-keys/header" then x[64]! else 0] :=
    fun c x => by rw [dig, loud_first _ _ 62]; rfl
  refine List.inj_on_of_nodup_map (f := fun e : String × Bytes => (dig loud e.1 e.2).take 2) ?_ he he' (congrArg (List.take 2) h)
  simp only [strings, List.map_cons, List.map_nil, List.cons_append, List.nil_append, dg, if_true, at64]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  decide
/-- The notes after a step of l. -/
def noteAfter (P : Honest.Published) (s : State quad) (l : Fin 4) (x : Local) (c : Ask) (y : Local) (r : Bytes) : Notes :=
  (s.notes κ l).after (Q P x.sid) (g P) (zeros 64) (zeros 32) (streamsOf (T P) P.a κ l fresh) x c y (some (.ok r))
theorem seed0 : List.ofFn fresh.1 = zeros 64 := List.ofFn_const 64 0
theorem rnd0 : List.ofFn fresh.2.1 = zeros 32 := List.ofFn_const 32 0
theorem lasting0 : bytes (arr 32#usize 0).val = zeros 32 := Witness.lasting0
theorem seed_eq (l j : ℕ) : (R P).seed l j = zeros 64 := (bytes_arr 64#usize 0).trans (List.ofFn_const 64 0)
theorem rnd_eq (l j : ℕ) : (R P).rnd l j = zeros 32 := lasting0
theorem lasting_eq (l : ℕ) : (R P).lasting l = zeros 32 := lasting0
theorem mem_S (hl : l ≠ 3) : l.val + 1 ∈ (R P).S := by
  show _ ∈ [1, 2, 3]
  revert l; decide
theorem honest {j : Fin 4} (h : j ∉ quad.C) : j ≠ 3 := fun e => h (Finset.mem_singleton.2 e)
theorem id_eq (l : Fin 4) : (R P).id (l.val + 1) = ⟨quad.no, (k l).1, zeros 64⟩ := by
  have big := usize_big
  show Identity.mk _ (bytes (Refine.Nilas.Witness.vecOf _).val) (bytes (Refine.Nilas.Witness.vecOf _).val) = _
  rw [Refine.Nilas.Witness.vecOf_bytes (by rw [List.length_replicate]; omega),
    Refine.Nilas.Witness.vecOf_bytes (by rw [Witness.zeros_len]; omega)]; rfl

/-- A request to the process that enters, if the process is admitted and the links hold. -/
theorem enters (S : Setup P) (hg : GroupIs grp (g P)) (b : Base P s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r}
    (good : ProcGood (g P) (s.hall.enter Proc.read .idle .gone κ l c)) (hx : (s.hall.enter Proc.read .idle .gone κ l c).read = x)
    (e : step (Q P x.sid) (g P) x (c.call fresh l (k l).1) = (y, some (.ok r))) (ad : s.hall.Admits κ c y)
    (gen : Genuine (Q P x.sid) (g P) (s.notes κ) l x c) (al : Alone P.a k s κ l fresh c)
    (fine : (noteAfter P s l x c y r).hashed ⊆ strings P) :
    ∃ p' r' s', Reach (host (T P) P.a k grp (.ask κ l c) s) (r', s') ∧ p'.read = y ∧ ProcGood (g P) p' ∧
      s'.hall = s.hall.leave Proc.read .gone κ l p' c ∧ s'.notes κ = update (s.notes κ) l (noteAfter P s l x c y r) ∧
      s'.sound ∧ (¬ s'.broke ∧ s'.tried = []) ∧ r'.1 = some (.ok (out c r)) ∧ r.length ≤ Usize.max := by
  obtain ⟨p', e1, e2, bd, go⟩ := host_step S hg hl hc good
  simp only [S.oracles s b.calm, hx, e] at e1 bd go
  unfold closes at go
  simp only [S.oracles s b.calm, hx, e1, seed0, lasting0, if_neg (not_not.2 ad)] at go
  obtain ⟨r', a1, a2⟩ := reach_signed (l := l) c r _ _ _
  have fine' := update_all (l := l) (P := fun t : Notes => t.hashed ⊆ strings P) b.fine fine
  exact ⟨p', r', _, go _ a1, e1, e2, rfl, by simp only [update_self, noteAfter], ⟨b.sound, gen,
    fun j j' e he e' he' => spread P e (fine' j he) e' (fine' j' he'), al, fun _ _ => b.tried ▸ List.not_mem_nil⟩,
    ⟨b.whole, b.tried⟩, a2, bd _ rfl⟩
/-- Only the process and the notes of l change. -/
def Aside (l : Fin 4) (s s' : State quad) : Prop :=
  ∀ j ≠ l, (s'.hall.proc κ j).read = (s.hall.proc κ j).read ∧ s'.notes κ j = s.notes κ j
/-- The request c to l gets the reply r and leaves a state with B. -/
def Goes (P : Honest.Published) (grp : shape.Group) (s : State quad) (l : Fin 4) (c : Ask) (r : Bytes) (B : State quad → Prop) : Prop :=
  ∃ r' s', Reach (host (T P) P.a k grp (.ask κ l c) s) (r', s') ∧ r'.1 = some (.ok r) ∧ r.length ≤ Usize.max ∧ B s'
/-- A request other than Hello and Join. -/
theorem advance (S : Setup P) (hg : GroupIs grp (g P)) (b : Base P s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r r₀}
    (h1 : c ≠ .hello) (h2 : ∀ j τ z, c ≠ .join j τ z) (hx : (s.hall.proc κ l).read = x)
    (e : step (Q P x.sid) (g P) x (c.call fresh l (k l).1) = (y, some (.ok r₀))) (gen : Genuine (Q P x.sid) (g P) (s.notes κ) l x c)
    (fine : (noteAfter P s l x c y r₀).hashed ⊆ strings P) (calm : Calm (noteAfter P s l x c y r₀))
    (ho : r₀.length ≤ Usize.max → out c r₀ = r ∧ r.length ≤ Usize.max) {N : Notes → Prop} (hN : N (noteAfter P s l x c y r₀)) :
    Goes P grp s l c r fun s' => Base P s' ∧ (s'.hall.proc κ l).read = y ∧ N (s'.notes κ l) ∧ Aside l s s' := by
  have en : s.hall.enter Proc.read .idle .gone κ l c = s.hall.proc κ l := by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _ _)
  have lv : ∀ p, s.hall.leave Proc.read .gone κ l p c = s.hall.put κ l p := fun p => by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _ _)
  obtain ⟨p', r', s', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := enters S hg b hl hc (en ▸ b.good l) (en ▸ hx) e
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _ _)) gen
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _ _)) fine
  rw [lv] at a4
  have pr : s'.hall.proc κ = update (s.hall.proc κ) l p' := by simp only [a4, Hall.put, update_self]
  refine ⟨r', s', a1, (ho a9).1 ▸ a8, (ho a9).2, ⟨a6, a7.1, fun j => ?_,
    a5 ▸ update_all (P := fun t : Notes => t.hashed ⊆ strings P) b.fine fine, a5 ▸ update_all (P := Calm) b.calm calm,
    a4 ▸ b.named, a7.2⟩, by rw [pr, update_self, a2], by rw [a5, update_self]; exact hN,
    fun j hj => ⟨by rw [pr, update_of_ne hj], by rw [a5, update_of_ne hj]⟩⟩
  rw [pr]; exact update_all (P := ProcGood (g P)) b.good a3 j

/-- Each honest party takes its step in turn. -/
theorem round (hg : GroupIs grp (g P)) {I : ℕ → State quad → Prop} {c : Fin 4 → Ask} {r : ℕ → Bytes}
    (go : ∀ l : Fin 4, l ≠ 3 → ∀ s, I l.val s → Goes P grp s l (c l) (r (l.val + 1)) (I (l.val + 1))) :
    Leads P grp (I 0) c r (I 3) := fun s₀ h₀ => by
  obtain ⟨r₀, s₁, a₀, b₀, c₀, h₁⟩ := go 0 (by decide) s₀ h₀
  obtain ⟨r₁, s₂, a₁, b₁, c₁, h₂⟩ := go 1 (by decide) s₁ h₁
  obtain ⟨r₂, s₃, a₂, b₂, c₂, h₃⟩ := go 2 (by decide) s₂ h₂
  have a₃ : Reach (host (T P) P.a k grp (.ask κ (3 : Fin 4) (c 3)) s₃) ((none, nothing), s₃) := by
    simp only [host, if_pos (Or.inl (Finset.mem_singleton_self _))]; exact reach_pure _
  have tx : ∀ x : Bytes, x.length ≤ Usize.max → bytes (text x).val = x := fun x h => by
    obtain ⟨v, hv, ev⟩ := spec_imp_exists (vec_spec x h)
    rw [text, value_ok hv]; exact ev
  refine ⟨among grp (List.range' 1 4) fun l => text (([r₀.1, r₁.1, r₂.1, none][l - 1]!.bind (·.toOption)).getD []), s₃,
    a₀.bind (a₁.bind (a₂.bind (a₃.bind (reach_pure _)))), ?_, h₃⟩
  rw [Honest.owned_among hg]
  show [_, _, _, _] = [_, _, _, _]
  simp only [b₀, b₁, b₂, List.range', List.mem_cons, List.not_mem_nil, Nat.reduceAdd, Nat.reduceEqDiff, or_true, if_true,
    or_false, if_false, Nat.add_one_sub_one, List.getElem!_cons_zero, List.getElem!_cons_succ, Option.bind_some, Except.toOption,
    Option.getD_some, Option.bind_none, Option.getD_none, tx _ c₀, tx _ c₁, tx _ c₂, tx [] (Nat.zero_le _)]
  rfl
theorem Leads.mono {A A' B B' : State quad → Prop} {c r} (h : Leads P grp A c r B) (a : ∀ s, A' s → A s) (b : ∀ s, B s → B' s) :
    Leads P grp A' c r B' := fun s hs => let ⟨v, s', x, y, z⟩ := h s (a s hs); ⟨v, s', x, y, b s' z⟩
/-- A round that moves each honest party from x to y, while G holds of the notes of all. -/
theorem round_at (hg : GroupIs grp (g P)) {x y : ℕ → Local} {N N' G : ℕ → Notes → Prop} {c : Fin 4 → Ask} {r : ℕ → Bytes}
    (hA : ∀ l t, N l t → G l t) (hB : ∀ l t, N' l t → G l t)
    (go : ∀ s (l : Fin 4), l ≠ 3 → Base P s → (∀ j : Fin 4, j ≠ 3 → G (j.val + 1) (s.notes κ j)) →
      (s.hall.proc κ l).read = x (l.val + 1) → N (l.val + 1) (s.notes κ l) → Goes P grp s l (c l) (r (l.val + 1)) fun s' =>
        Base P s' ∧ (s'.hall.proc κ l).read = y (l.val + 1) ∧ N' (l.val + 1) (s'.notes κ l) ∧ Aside l s s') :
    Leads P grp (At P x N) c r (At P y N') := by
  refine (round hg (I := fun n s => Base P s ∧ ∀ j : Fin 4, j ≠ 3 → if j.val < n then
    (s.hall.proc κ j).read = y (j.val + 1) ∧ N' (j.val + 1) (s.notes κ j) else
    (s.hall.proc κ j).read = x (j.val + 1) ∧ N (j.val + 1) (s.notes κ j)) fun l hl s h => ?_).mono
    (fun s h => ⟨h.1, fun j hj => by simpa using h.2 j hj⟩) fun s h => ⟨h.1, fun j hj => by
      have : j.val < 3 := by revert j; decide
      simpa [this] using h.2 j hj⟩
  have own := h.2 l hl
  rw [if_neg (lt_irrefl _)] at own
  obtain ⟨r', s', a1, a2, a3, b1, b2, b3, b4⟩ := go s l hl h.1 (fun j hj => by
    have := h.2 j hj; split at this; exacts [hB _ _ this.2, hA _ _ this.2]) own.1 own.2
  refine ⟨r', s', a1, a2, a3, b1, fun j hj => ?_⟩
  by_cases c : j = l
  · subst c; rw [if_pos (Nat.lt_succ_self _)]; exact ⟨b2, b3⟩
  · have : j.val ≠ l.val := fun e => c (Fin.ext e)
    rw [(b4 j c).1, (b4 j c).2]
    simpa only [show j.val < l.val + 1 ↔ j.val < l.val by omega] using h.2 j hj

end Refine.RangeKeys.Signed
