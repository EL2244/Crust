import Refine.MoulinMajorityFull.Proof.CoordinatorIs
open Common MoulinMajority
open moulin_majority_full.coordinator.channel
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {X : Tables} {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}

theorem Clean.left {l l' : List Point} (h : Clean X (l ++ l')) : Clean X l := fun z m => h z (List.mem_append_left _ m)
theorem Clean.right {l l' : List Point} (h : Clean X (l ++ l')) : Clean X l' := fun z m => h z (List.mem_append_right _ m)
theorem points_asked (p : Prog Query Query.Ans α) : ∀ l, Bare l → l.stopped = false → ∀ z ∈ pointsAsked X p l, z ∈ asked X p l := by
  induction p with
  | ret a => exact fun _ _ _ _ h => h
  | draw p k ih => exact fun l => ih _ l
  | ask q k ih =>
    rintro ⟨past, host, made, out, left, stopped⟩ ⟨rfl, hp⟩ rfl
    have host (is make) (hi : ∀ r, is (.got r) = false) : Line.onHost ⟨past, none, made, out, left, false⟩ is make =
        (none, ⟨past, none, made, out, left, true⟩) := by
      rcases past with _ | ⟨a, rest⟩
      · rfl
      · obtain ⟨r, rfl⟩ := hp a (by simp); simp [Line.onHost, hi]
    cases q with
    | fn f => exact fun z h => (List.mem_cons.1 h).elim (fun e => by simp [asked, e]) fun h => List.mem_append_left _ (ih _ _ ⟨rfl, hp⟩ rfl z h)
    | ora y => exact fun z h => (List.mem_cons.1 h).elim (fun e => by simp [asked, e]) fun h => List.mem_append_left _ (ih _ _ ⟨rfl, hp⟩ rfl z h)
    | leave m => exact ih _ _ ⟨rfl, hp⟩ rfl
    | spent => exact fun _ h => h
    | trade m =>
      rcases past with _ | ⟨a, rest⟩
      · exact fun _ h => h
      · obtain ⟨r, rfl⟩ := hp a (by simp)
        exact ih r ⟨rest, none, made, out, none, false⟩ ⟨rfl, fun a h => hp a (by simp [h])⟩ rfl
    | fresh pu => simp only [pointsAsked, Line.fresh]; rw [host _ _ fun _ => rfl]; nofun
    | lacks a => simp only [pointsAsked, Line.lacks]; rw [host _ _ fun _ => rfl]; nofun
    | create a x => simp only [pointsAsked, Line.create]; rw [host _ _ fun _ => rfl]; nofun
    | filled e => simp only [pointsAsked, Line.filled]; rw [host _ _ fun _ => rfl]; nofun
    | dec c => simp only [pointsAsked, Line.dec]; rw [host _ _ fun _ => rfl]; nofun
theorem Clean.points {p : Prog Query Query.Ans α} {tape} (h : Clean X (asked X p (taped tape))) : ∀ z ∈ pointsAsked X p (taped tape), Risky z → ¬ Bad X z :=
  fun z m _ => h z (points_asked p _ ⟨rfl, by simp [Line.start]⟩ rfl z m)
theorem Runs.of_bind {p : Orc α} {f : α → Orc β} {l b} (h : Runs X (p.bind f) l b) :
    ∃ l₁ a l₂, Runs X p l₁ a ∧ Runs X (f a) l₂ b ∧ l = l₂ ++ l₁ := by
  obtain ⟨l₁, a, h₁⟩ := runs_total (X := X) p
  obtain ⟨l₂, b', h₂⟩ := runs_total (X := X) (f a)
  obtain ⟨e, rfl⟩ := h.unique (h₁.bind h₂)
  exact ⟨l₁, a, l₂, h₁, h₂, e⟩
theorem runs_of_bind {p : Mo α} {f : α → Mo β} {l b} (h : Runs X (p >>= f).run l (some b)) :
    ∃ l₁ a l₂, Runs X p.run l₁ (some a) ∧ Runs X (f a).run l₂ (some b) ∧ l = l₂ ++ l₁ := by
  obtain ⟨l₁, a, l₂, h₁, h₂, e⟩ := Runs.of_bind (p := p.run) h
  cases a with
  | none => cases (h₂.unique (.ret none)).2
  | some a => exact ⟨l₁, a, l₂, h₁, h₂, e⟩
theorem ref_pure {c : Result α} {b} (h : c ⦃ a => R a b ⦄) : Ref X c (pure b) R := fun _ _ r _ => by
  cases (r.unique (runs_pure b)).2; exact h
theorem ref_failure {c : Result α} : Ref X c (failure : Mo β) R := fun _ _ r _ => by cases (r.unique runs_failure).2
theorem ref_bind {c : Result α} {p : Mo β} {f : α → Result γ} {g : β → Mo δ} (h : Ref X c p R) (u : ∀ a b, R a b → Ref X (f a) (g b) R') :
    Ref X (c >>= f) (p >>= g) R' := fun _ _ r cl => by
  obtain ⟨l₁, b, l₂, h₁, h₂, rfl⟩ := runs_of_bind r
  exact spec_bind (h _ _ h₁ cl.right) fun a ha => u a b ha _ _ h₂ cl.left
theorem ref_code {c : Result α} {P : α → Prop} {f : α → Result γ} {q : Mo δ} (h : c ⦃ P ⦄) (u : ∀ a, P a → Ref X (f a) q R') :
    Ref X (c >>= f) q R' := fun _ _ r cl => spec_bind h fun a ha => u a ha _ _ r cl
theorem ref_model {c : Result γ} {p : Mo β} {g : β → Mo δ} (u : ∀ l b, Runs X p.run l (some b) → Clean X l → Ref X c (g b) R') :
    Ref X c (p >>= g) R' := fun _ _ r cl => by
  obtain ⟨l₁, b, l₂, h₁, h₂, rfl⟩ := runs_of_bind r
  exact u _ _ h₁ cl.right _ _ h₂ cl.left
theorem ref_compute {c : Result γ} {p : Prg β} {b} {g : β → Mo δ} (h : Computes X p b) (u : Ref X c (g b) R') :
    Ref X c (compute p >>= g) R' := ref_model fun _ _ r _ => by cases (r.unique (runs_compute h)).2; exact u
theorem ref_onTape {c : Result γ} {p : Prg β} {tape} {g : _ → Mo δ}
    (u : Clean X (asked X p.run (taped tape)) → Ref X c (g (exec X p.run (taped tape))) R') : Ref X c (onTape p tape >>= g) R' :=
  ref_model fun _ _ r cl => by obtain ⟨rfl, e⟩ := r.unique (runs_onTape p tape); cases e; exact u cl
theorem ref_map {c : Result α} {p : Mo β} {g : β → δ} {R₁ : α → δ → Prop} (h : Ref X c p fun a b => R₁ a (g b)) : Ref X c (g <$> p) R₁ := by
  rw [map_eq_pure_bind]
  intro l b r cl
  obtain ⟨l₁, a, l₂, h₁, h₂, rfl⟩ := runs_of_bind r
  cases (h₂.unique (runs_pure _)).2
  exact h _ _ h₁ cl.right
theorem plain : (∀ {T : Type} (x : Option T), core.option.Option.take x = (x, none)) ∧
    (∀ {T E : Type} (x : T) (e : E), core.option.Option.ok_or (some x) e = ok (.Ok x)) ∧
    (∀ {T E : Type} (e : E), core.option.Option.ok_or (none : Option T) e = ok (.Err e)) ∧
    (∀ {T E : Type} (x : T), core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x)) ∧
    (∀ {T E : Type} (e : E), core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e))) ∧
    (∀ {T E : Type} (e : E), core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E)
      (.Err e) = ok (.Err e)) ∧
    (∀ {T E : Type} (x : T), core.result.Result.is_ok (.Ok x : core.result.Result T E) = ok true) ∧
    (∀ {T E : Type} (e : E), core.result.Result.is_ok (.Err e : core.result.Result T E) = ok false) ∧
    (∀ {T : Type} (A : Type) (x : alloc.sync.Arc T), alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref A x = ok x.val) ∧
    (∀ {T A : Type} i (x : alloc.sync.Arc T), alloc.sync.Arc.Insts.CoreCloneClone.clone (A := A) i x = ok x) ∧
    (∀ {T : Type} (x y : T), core.mem.replace x y = (x, y)) ∧ (∀ f : coordinator.channel.Flag, f.raise = ok ⟨true⟩) ∧
    (∀ f : coordinator.channel.Flag, f.raised = ok f.up) ∧ ∀ f : coordinator.channel.Flag, f.share = ok f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | rfl | simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem BoardIs.unique {n y} {b b' : Board G} (h : BoardIs t n y b) (h' : BoardIs t n y b') : b = b' := by
  obtain ⟨f, m, w, l, g, s, v, p⟩ := b; obtain ⟨f', m', w', l', g', s', v', p'⟩ := b'
  obtain rfl : m = m' := h.n.trans h'.n.symm
  obtain rfl : l = l' := h.last.symm.trans h'.last
  obtain rfl : g = g' := h.logged.symm.trans h'.logged
  obtain rfl : p = p' := h.kept.symm.trans h'.kept
  have e : codeFields f = codeFields f' := by
    have a := h.fields; have a' := h'.fields
    dsimp only [Board.summed] at a a'
    generalize y.fields.val = u, codeFields f = q, codeFields f' = q', decide (g = true ∧ m = 2) = kp at a a' ⊢
    clear h h'
    induction a generalizing q' with
    | nil => cases a'; rfl
    | cons x _ ih => cases a' with | cons x' a' => rw [x.unique x', ih _ a']
  have mem (q : List (MoulinMajority.Field G)) (n) : Field.packed n ∈ q ↔ Field.packed n ∈ codeFields q := by simp [codeFields]
  obtain rfl : f = f' := by
    have a := h.clear; have a' := h'.clear
    dsimp only at a a'
    split_ifs at a a'
    exacts [a.trans a'.symm, a.trans (e.trans a'.symm)]
  have word : w = w' := by
    by_cases e : ∃ x ∈ f, Added x
    · obtain ⟨x, m, a⟩ := e
      obtain ⟨k, hk⟩ := List.getElem?_of_mem (show x ∈ codeFields f by cases x <;> first | exact a.elim | simpa [codeFields] using m)
      exact (h.word k x hk a).symm.trans (h'.word k x hk a)
    · push Not at e; exact (h.none e).trans (h'.none e).symm
  have rest : s = s' ∧ v = v' := by
    by_cases e : ∃ n ≠ 2, Field.packed n ∈ f
    · obtain ⟨n, two, m⟩ := e
      obtain ⟨k, hk⟩ := List.getElem?_of_mem ((mem f n).1 m)
      obtain ⟨lt, hk'⟩ := List.getElem?_eq_some_iff.1 hk
      have a := (List.forall₂_iff_get.1 h.packs).2 k (h.packs.length_eq ▸ lt) lt
      have a' := (List.forall₂_iff_get.1 h'.packs).2 k (h.packs.length_eq ▸ lt) lt
      simp only [List.get_eq_getElem, hk', Tabled, if_neg two] at a a'
      obtain ⟨-, -, -, r, a1, a2⟩ := a; obtain ⟨-, -, -, r', b1, b2⟩ := a'
      exact ⟨(h.sums.1 k n hk two).symm.trans (h'.sums.1 k n hk two), by rw [a2, b2, ← a1.flat, b1.flat]⟩
    · push Not at e; exact ⟨(h.sums.2 e).1.trans (h'.sums.2 e).1.symm, (h.sums.2 e).2.trans (h'.sums.2 e).2.symm⟩
  rw [word, rest.1, rest.2]
theorem boardOf_eq {n y} {b : Board G} : boardOf t n y = some b ↔ BoardIs t n y b := by
  unfold boardOf
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (h.choose_spec.unique e)⟩
  · exact ⟨nofun, fun e => (h ⟨_, e⟩).elim⟩

theorem At.idx (e : QuorumFits c t) {p} (hp : At t p j) : t.partyList.idxOf j = p.val ∧ j ∈ t.partyList ∧ p.val < t.partyList.length := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  exact ⟨List.Nodup.idxOf_getElem (Finset.sort_nodup _ _) _ _, List.getElem_mem _, lt⟩
theorem QuorumFits.few (e : QuorumFits c t) : t.partyList.length ≤ 128 := by
  obtain ⟨-, ok, ⟨o, b⟩, -⟩ := e
  rw [Task.partyList, Finset.length_sort]
  have := Finset.card_le_card_of_injOn (s := t.parties) (t := Finset.Icc 1 128) G.point (fun j _ => by simpa using ok.1 j)
    ((ok.2 t.committee).1.injOn.mono o.1)
  simpa using this
theorem kind_batch (e : QuorumFits c t) (z : t.slots = 0) : c.kind = .Batch := by
  obtain ⟨a, -, ⟨-, b⟩, -⟩ := e; rw [a.kind]; rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> first | rfl | exact absurd z (Nat.succ_ne_zero _) | cases b
theorem map_update {β} (f : Party G → β) {p} (hp : At t p j) (v : β) : (t.partyList.map f).set p.val v = t.partyList.map (Function.update f j v) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have nd : t.partyList.Nodup := Finset.sort_nodup _ _
  simp only [List.getElem_set, List.getElem_map, Function.update_apply, nd.getElem_inj_iff, eq_comm (a := k)]
end Refine.MoulinMajorityFull.Coordinator
