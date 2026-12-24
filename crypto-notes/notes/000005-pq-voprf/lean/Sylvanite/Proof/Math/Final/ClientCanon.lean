import Sylvanite.Proof.Math.Final.ClientDefs
/-! Clients against clients with one key per reference, and the removal of short loads. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  {ok : (∀ q, R q) → Prop} (S : Scheme Q R Leak)

theorem lookup_append_of {β} {l l' : List (Bytes × β)} {a b} (h : l.lookup a = some b) :
    (l ++ l').lookup a = some b := by rw [List.lookup_append, h]; rfl

theorem lookup_of_mem {β} {l : List (Bytes × β)} {a} (h : a ∈ l.map Prod.fst) :
    ∃ b, l.lookup a = some b ∧ (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨x, y⟩ := x
    by_cases e : a = x
    · subst e; exact ⟨y, by simp, by simp⟩
    · obtain ⟨b, h1, h2⟩ := ih (by simpa [e] using h)
      exact ⟨b, by simpa [List.lookup_cons, beq_false_of_ne e] using h1, by simp [h2]⟩

theorem mem_of_lookup {β} {l : List (Bytes × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨x, y⟩ := x
    by_cases e : a = x
    · subst e; simp at h; simp [h]
    · simp [List.lookup_cons, beq_false_of_ne e] at h; simp [ih h]

theorem lookup_none {β} {l : List (Bytes × β)} {a} (h : a ∉ l.map Prod.fst) : l.lookup a = none := by
  cases e : l.lookup a with
  | none => rfl
  | some b => exact absurd (List.mem_map.2 ⟨_, mem_of_lookup e, rfl⟩) h

theorem lookup_map {β γ} (f : β → γ) (l : List (Bytes × β)) (a) :
    (l.map fun x => (x.1, f x.2)).lookup a = (l.lookup a).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨x, y⟩ := x; simp only [List.map_cons, List.lookup_cons, ih]; split <;> rfl

theorem lookup_rel {β γ} {r : β → γ → Prop} {l : List (Bytes × β)} {l' : List (Bytes × γ)}
    (h : List.Forall₂ (fun x y => x.1 = y.1 ∧ r x.2 y.2) l l') (a) :
    Option.Rel r (l.lookup a) (l'.lookup a) := by
  induction h with
  | nil => exact .none
  | @cons x y _ _ e _ ih =>
    obtain ⟨x, b⟩ := x; obtain ⟨y, c⟩ := y; obtain ⟨rfl, e⟩ := e
    simp only [List.lookup_cons]; split
    exacts [.some e, ih]

theorem every_false {H : ∀ q, R q} {l : List (Comp Q R Bool)} {c} (hc : c ∈ l)
    (h : ∀ b, May H c b → b = false) : ∀ b, May H (every l) b → b = false := by
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    intro b hb
    simp only [May, every_cons, eval_bind, eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hb
    obtain ⟨x, hx, y, hy, rfl⟩ := hb
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [h x hx]
    · simp [ih hc y hy]

/-- A reference does not name one key. -/
def Unbound (H : ∀ q, R q) (s : S.Clients) : Prop :=
  (∃ v ∈ s.pinned, v.1 ≠ v.2) ∨ (∃ v ∈ s.valid, s.valid.lookup v.1 ≠ some v.2) ∨
    ∃ v ∈ s.short, ∃ pk, s.valid.lookup v.1 = some pk ∧ ¬ Gives H (S.shorten pk) (some v.2)

variable {S}

theorem clients_grow {H lim} (q) (s : S.Clients) (o) (ho : May H (S.clients lim q s) o) :
    s.pinned <+: o.2.pinned ∧ s.valid <+: o.2.valid ∧ s.short <+: o.2.short ∧
      s.accepted <+: o.2.accepted := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [clients, May] at ho
  · simp at ho; obtain ⟨a, b, -, rfl⟩ := ho; simp
  · split_ifs at ho <;> simp at ho
    · obtain ⟨a, b, -, rfl⟩ := ho; simp
    · subst ho; simp
  · split at ho <;> simp at ho
    · obtain ⟨a, b, -, rfl⟩ := ho; simp
    · subst ho; simp
  · split at ho
    · split_ifs at ho <;> simp at ho
      · subst ho; simp
      · obtain ⟨a, b, c, -, rfl⟩ := ho; simp
    · simp at ho; subst ho; simp

theorem Unbound.stays {H lim} (q) (s : S.Clients) (h : S.Unbound H s) (o)
    (ho : May H (S.clients lim q s) o) : S.Unbound H o.2 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, -⟩ := clients_grow q s o ho
  rcases h with ⟨v, m, e⟩ | ⟨v, m, e⟩ | ⟨v, m, pk, e, e'⟩
  · exact .inl ⟨v, ha ▸ List.mem_append_left _ m, e⟩
  · obtain ⟨w, hw, -⟩ := lookup_of_mem (List.mem_map.2 ⟨v, m, rfl⟩)
    exact .inr (.inl ⟨v, hb ▸ List.mem_append_left _ m, by rwa [← hb, lookup_append_of hw, ← hw]⟩)
  · exact .inr (.inr ⟨v, hc ▸ List.mem_append_left _ m, pk, hb ▸ lookup_append_of e, e'⟩)

theorem Unbound.judge {H} (hl : S.LoadLaws H) (good) {s : S.Clients} (h : S.Unbound H s) :
    ∀ b, May H (S.keyJudge good s) b → b = false := by
  rcases h with ⟨v, m, e⟩ | ⟨v, m, e⟩ | ⟨v, m, pk, e, e'⟩
  · refine every_false (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨v, m, rfl⟩)))
      fun b hb => ?_
    simp [May] at hb; simp [hb, e]
  · refine every_false (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨v, m, rfl⟩)))
      fun b hb => ?_
    simp only [May, eval_map, PMF.mem_support_map_iff] at hb
    obtain ⟨a, -, rfl⟩ := hb; simp [e]
  · refine every_false (List.mem_append_right _ (List.mem_map.2 ⟨v, m, rfl⟩)) fun b hb => ?_
    obtain ⟨o, ho⟩ := hl.shorten pk
    simp only [May, e, Option.elim, eval_map, ho, PMF.pure_map, PMF.mem_support_pure_iff] at hb
    subst hb; simpa using fun x : o = some v.2 => e' (x ▸ ho)

/-- Every key in the table was validated and stands under its own reference. -/
def Valid (S : Scheme Q R Leak) (H : ∀ q, R q) (tbl : List (Bytes × Bytes × S.CK)) : Prop :=
  ∀ x ∈ tbl, S.cref x.2.2 = x.1 ∧ ∃ r l, Gives H (S.validate x.2.1 r) (l, some x.2.2)

def Tied (S : Scheme Q R Leak) (H : ∀ q, R q) (s : S.Clients) (c : Canon S.CK S.St) : Prop :=
  s.valid = c.tbl.map (fun x => (x.1, x.2.1)) ∧ s.sessions = c.sessions ∧ s.rejected = c.rejected ∧
    S.Valid H c.tbl ∧ List.Forall₂ (fun k r => k.map S.cref = r ∧
      ∀ a, k = some a → (c.tbl.lookup (S.cref a)).map (·.2) = some a) s.keys c.refs

theorem Tied.key {H} {s : S.Clients} {c} (h : S.Tied H s c) (k : ℕ) :
    c.key k = (s.keys[k]?).join := by
  have := h.2.2.2.2
  unfold Canon.key
  by_cases hk : k < s.keys.length
  · have hk' := this.length_eq ▸ hk
    obtain ⟨e, e'⟩ := this.get hk hk'
    simp only [List.get_eq_getElem] at e e'
    rw [List.getD_eq_getElem _ _ hk', List.getElem?_eq_getElem hk, ← e]
    cases h : s.keys[k] with
    | none => rfl
    | some a => exact e' a h
  · rw [List.getD_eq_default _ _ (by rw [← this.length_eq]; omega), List.getElem?_eq_none (by omega)]
    rfl

theorem tied_step {H lim} (hl : S.LoadLaws H) (q) (s : S.Clients) (c) (h : S.Tied H s c) :
    Lift (fun o o' => S.Unbound H o.2 ∨ (o.1 = o'.1 ∧ S.Tied H o.2 o'.2)) 0
      ((S.clients lim q s).eval H) ((S.canon lim q c).eval H) := by
  have hk := h.key
  obtain ⟨hv, hs, hr, hV, hK⟩ := h
  have mem : ∀ a, a ∈ s.valid.map Prod.fst ↔ a ∈ c.tbl.map Prod.fst := fun a => by
    rw [hv, List.map_map]; rfl
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [clients, canon]
  · obtain ⟨⟨l, k⟩, g⟩ := hl.validate pk r
    simp only [eval_bind, eval_map, g, PMF.pure_bind, PMF.pure_map, pure_def, eval_pure]
    refine Lift.pure ?_
    cases k with
    | none => exact .inr ⟨rfl, by simpa using hv, hs, hr, by simpa using hV,
        List.rel_append (by simpa using hK) (by simp)⟩
    | some k =>
      by_cases b : (s.valid ++ [(S.cref k, pk)]).lookup (S.cref k) = some pk
      swap
      · exact .inl (.inr (.inl ⟨(S.cref k, pk), by simp, b⟩))
      refine .inr ⟨rfl, by simp [hv], hs, hr, ?_, List.rel_append (hK.imp ?_) ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hV x hx
        · obtain rfl : x = _ := by simpa using hx
          exact ⟨rfl, r, l, g⟩
      · rintro a b ⟨e, e'⟩
        refine ⟨e, fun k' ek => ?_⟩
        obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 (e' k' ek)
        simp [lookup_append_of hy, ey]
      · refine .cons ⟨rfl, ?_⟩ .nil
        rintro a ⟨rfl⟩
        by_cases m : S.cref k ∈ c.tbl.map Prod.fst
        · obtain ⟨y, hy, my⟩ := lookup_of_mem m
          obtain ⟨e, r', l', g'⟩ := hV _ my
          have : s.valid.lookup (S.cref k) = some y.1 := by
            rw [hv, lookup_map (fun y : Bytes × S.CK => y.1), hy]; rfl
          obtain e' : y.1 = pk := Option.some.inj ((lookup_append_of this).symm.trans b)
          simp only [e'] at g' e
          simp [lookup_append_of hy, hl.same _ _ _ _ _ _ _ g' g e]
        · simp [List.lookup_append, lookup_none m]
  · simp only [mem]
    split_ifs with m
    swap
    · exact Lift.pure (.inr ⟨rfl, hv, hs, hr, hV, List.rel_append hK (by simp)⟩)
    obtain ⟨⟨l, k⟩, g⟩ := hl.stored sh r
    simp only [eval_bind, eval_map, g, PMF.pure_bind, PMF.pure_map, pure_def, eval_pure]
    refine Lift.pure ?_
    cases k with
    | none => exact .inr ⟨rfl, hv, hs, hr, hV, List.rel_append hK (by simp)⟩
    | some k =>
      by_cases e : r = S.cref k
      swap
      · exact .inl (.inl ⟨(r, S.cref k), by simp, e⟩)
      subst e
      obtain ⟨y, hy, my⟩ := lookup_of_mem m
      obtain ⟨e, r', l', g'⟩ := hV _ my
      by_cases b : Gives H (S.shorten y.1) (some sh)
      swap
      · refine .inl (.inr (.inr ⟨(S.cref k, sh), by simp, y.1, ?_, b⟩))
        show s.valid.lookup _ = _
        rw [hv, lookup_map (fun y : Bytes × S.CK => y.1), hy]; rfl
      have := hl.short _ _ _ _ _ _ _ g' b (by rw [show S.cref y.2 = S.cref k from e]; exact g)
      refine .inr ⟨by simp [Option.filter], hv, hs, hr, hV,
        List.rel_append hK (.cons ⟨by simp [Option.filter], ?_⟩ .nil)⟩
      rintro a ⟨rfl⟩
      rw [hy, this]; rfl
  · rw [hk]
    rcases s.keys[k]? with _ | _ | ck
    · exact Lift.pure (.inr ⟨rfl, hv, by simp [hs], hr, hV, hK⟩)
    · exact Lift.pure (.inr ⟨rfl, hv, by simp [hs], hr, hV, hK⟩)
    · simp only [eval_bind, eval_map, pure_def, eval_pure, Option.join_some]
      exact Lift.of_map _ _ _ fun o _ => .inr ⟨rfl, hv, by simp [hs], hr, hV, hK⟩
  · rw [← hs, ← hr]
    rcases s.sessions[j]? with _ | _ | ⟨a, st⟩
    · exact Lift.pure (.inr ⟨rfl, hv, hs, hr, hV, hK⟩)
    · exact Lift.pure (.inr ⟨rfl, hv, hs, hr, hV, hK⟩)
    · dsimp only
      split_ifs
      · exact Lift.pure (.inr ⟨rfl, hv, hs, hr, hV, hK⟩)
      · simp only [eval_bind, eval_map, pure_def, eval_pure]
        exact Lift.of_map _ _ _ fun o _ => .inr ⟨rfl, hv, rfl, rfl, hV, hK⟩

/-- Clients hold one key per reference unless binding fails. -/
theorem close_canon (hM : M.Pointwise ok) (hl : ∀ H, ok H → S.LoadLaws H) (good) (lim : ℕ∞)
    (A : Env M Leak α) :
    Close (S.keyBad good lim A) (S.withClients lim A) (S.withCanon lim A) :=
  close_bad hM S.Tied S.Unbound (fun _ _ => Unbound.stays)
    (fun H o q s c h _ => tied_step (hl H o) q s c h) A
    (fun _ _ => ⟨rfl, rfl, rfl, by simp [Valid], .nil⟩) fun H o _ h => h.judge (hl H o) good

/-! ### Short loads -/

/-- `unshort` in front of the clients. -/
def unshorted (S : Scheme Q R Leak) (lim : ℕ∞) : ∀ q : Cli (List Bytes),
    (Refs × List (Bytes × ℕ) × ℕ) × S.Clients →
    Comp Q R (q.Ans Leak × (Refs × List (Bytes × ℕ) × ℕ) × S.Clients)
  | .load (.full pk ref), (s, c) => (fun o => (o.1,
      (s.1 ++ [o.1.2], s.2.1 ++ o.1.2.toList.map (·, s.2.2), s.2.2 + 1), o.2)) <$>
      S.clients lim (.load (.full pk ref)) c
  | .load (.short sh ref), (s, c) =>
    if ref ∉ s.2.1.map Prod.fst then pure (([], none), (s.1 ++ [none], s.2), c) else
    (fun o => (([o.1], (o.2.map S.cref).filter (· = ref)),
      (s.1 ++ [(o.2.map S.cref).filter (· = ref)], s.2), c)) <$> S.stored sh ref
  | .start k t xs, (s, c) => (fun o => (o.1, s, o.2)) <$>
      S.clients lim (.start (((s.1.getD k none).bind (s.2.1.lookup ·)).getD s.2.2) t xs) c
  | .finish j r, (s, c) => (fun o => (o.1, s, o.2)) <$> S.clients lim (.finish j r) c

def Aliased (S : Scheme Q R Leak) (s : (Refs × List (Bytes × ℕ) × ℕ) × S.Clients)
    (c : Canon S.CK S.St) : Prop :=
  s.1.1 = c.refs ∧ s.1.2.2 = s.2.keys.length ∧ s.2.sessions = c.sessions ∧
    s.2.rejected = c.rejected ∧ List.Forall₂
      (fun x y => x.1 = y.1 ∧ s.2.keys[x.2]? = some (some y.2.2)) s.1.2.1 c.tbl

theorem aliased_step {H lim} (q) (s) (c) (h : S.Aliased s c) :
    Lift (fun o o' => o.1 = o'.1 ∧ S.Aliased o.2 o'.2) 0
      ((S.unshorted lim q s).eval H) ((S.canon lim q c).eval H) := by
  obtain ⟨⟨refs, tbl, n⟩, s⟩ := s
  obtain ⟨hf, hn, hs, hr, hT⟩ := h
  dsimp only at hf hn hs hr hT
  subst hf hn
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [unshorted, clients, canon]
  · simp only [map_bind, eval_bind, eval_map, pure_def, eval_pure, PMF.pure_map]
    refine Lift.of_map _ _ _ fun o _ => ⟨rfl, rfl, by simp, hs, hr, List.rel_append (hT.imp ?_) ?_⟩
    · rintro a b ⟨e, e'⟩
      exact ⟨e, by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e').1, e']⟩
    · obtain ⟨l, _ | k⟩ := o <;> simp
  · have : tbl.map Prod.fst = c.tbl.map Prod.fst :=
      List.forall₂_eq_eq_eq ▸ List.rel_map (R := _) (fun _ _ x => x.1) hT
    rw [this]
    split_ifs
    · simp only [eval_map]
      exact Lift.of_map _ _ _ fun o _ => ⟨rfl, rfl, rfl, hs, hr, hT⟩
    · exact Lift.pure ⟨rfl, rfl, rfl, hs, hr, hT⟩
  · have : s.keys[((c.refs.getD k none).bind (tbl.lookup ·)).getD s.keys.length]? =
        (c.key k).map some := by
      unfold Canon.key
      cases c.refs.getD k none with
      | none => simp
      | some ρ =>
        have := lookup_rel (r := fun i (y : Bytes × S.CK) => s.keys[i]? = some (some y.2)) hT ρ
        simp only [Option.bind_some]
        generalize tbl.lookup ρ = a, c.tbl.lookup ρ = b at this
        cases this with
        | none => simp
        | some e => simpa using e
    rw [this]
    cases c.key k with
    | none => exact Lift.pure ⟨rfl, rfl, rfl, by simp [hs], hr, hT⟩
    | some ck =>
      simp only [Option.map_some, map_bind, eval_bind, eval_map, pure_def, eval_pure, PMF.pure_map]
      exact Lift.of_map _ _ _ fun o _ => ⟨rfl, rfl, rfl, by simp [hs], hr, hT⟩
  · rw [← hs, ← hr]
    rcases s.sessions[j]? with _ | _ | ⟨a, st⟩
    · exact Lift.pure ⟨rfl, rfl, rfl, hs, hr, hT⟩
    · exact Lift.pure ⟨rfl, rfl, rfl, hs, hr, hT⟩
    · dsimp only
      split_ifs
      · exact Lift.pure ⟨rfl, rfl, rfl, hs, hr, hT⟩
      · simp only [map_bind, eval_bind, eval_map, pure_def, eval_pure, PMF.pure_map]
        exact Lift.of_map _ _ _ fun o _ => ⟨rfl, rfl, rfl, rfl, rfl, hT⟩

/-- The clients with one key per reference give the same game as the clients behind `unshort`. -/
theorem withCanon_eq (hM : M.Pointwise ok) (lim : ℕ∞) (A : Env M Leak α) :
    S.withCanon lim A = S.withClients lim (Prod.fst <$> wrap S.unshort A ([], [], 0)) := by
  rw [withClients, serve_map, serve_wrap_of _ _ (S.unshorted lim), Functor.map_map, Functor.map_map]
  · exact (map_eq hM (fun _ => S.Aliased) (fun _ _ => aliased_step) A
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, .nil⟩) fun _ _ _ _ _ _ => rfl).symm
  · rintro ((⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩) ⟨s, c⟩ <;> simp only [unshort, unshorted]
    · simp
    · split_ifs
      · simp
      · rfl
    · simp
    · simp

end Sylvanite.Final.Scheme
