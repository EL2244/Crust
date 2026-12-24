import SeedEngine.Setup.Proof.StoredLow
/-! Both worlds on fixed tables give the same answers. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Stored
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open Common.Channels (Joint)
open GyreHelped.Links (eachOf)
open SeedEngine.Keyed (answering)
open scoped ENNReal

variable {P G : Setting} (T : Stack P G) {B α : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)

theorem lawWith_one {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ) :
    lawWith h (.ask x .ret) s = h x s := lawWith_call h x s

variable (P G) in
/-- Links that name a stored run, and links for ideal pair keys. -/
abbrev Pair := Option (P.Id × G.H) × G.Link P.Dg
variable (G) in
/-- The heads of set-ups. -/
abbrev Heads := G.Id → Option G.Head
variable (P G) in
/-- An answer for each origin, pair and label. -/
abbrev Keys := (y : G.Keyed P.Dg) → y.Ans

/-- The code between the levels in `upper`. -/
def floorU := floor T (B := B) (RB := RB) (R := Two (Two RB Look.Ans) Call.Ans) (fun c => .ask (.inl c) .ret)
  (fun c => .ask (.inr c) .ret) fun m _ l => pure (some (m, l))
/-- The code between the levels in `lower`. -/
def floorL := floor T (B := B) (RB := RB) (R := Split.Ans RB) (fun c => .ask (.inl (.inl c)) .ret) (fun c => .ask (.inr c) .ret)
  fun _ h l => .ask (.inl (.inr h.name)) fun v =>
    .ret (h.name, fun z => (v.map fun v => T.answer z (v.2 h.party (T.same l) (T.label z))).getD (Classical.arbitrary _))
/-- Below the floor in `upper`. -/
def one (u : Draws P) := under (low opens S u) (onReads T)
/-- The set-ups on a fixed table. -/
def onTab (w : Keys P G) (c : G.Call (G.Link P.Dg)) (s : G.State (G.Link P.Dg)) : PMF (c.Ans × G.State (G.Link P.Dg)) :=
  fixed w ((honest c s).via hashed)
/-- Below the floor in `lower`. -/
def two (u : Draws P) (w : Keys P G) := under (fun x t => lawWith (onTab w) (answering u x) t) (onStep opens S)

/-- The answers of reads. -/
def byReads (u : Draws P) (F : P.Func) : Fn G (Option (P.Id × G.H)) := fun y => y.1.elim (Classical.arbitrary _) fun x =>
  ((seen u F (.read x.1 (T.same x.2) (T.label y.2.label))).map fun v => T.answer y.2.label v).getD (Classical.arbitrary _)
/-- The answers of links. -/
def byLinks (w : Keys P G) : Fn G (G.Link P.Dg) := fun y => if Quiet y.2.2.1 then w ((y.1.1, y.2.2.1), y.2.label) else y.1.2 y.2.label

theorem one_low (u : Draws P) (c s st) : one T opens S u (.inl c) (s, st) = (low opens S u c st).map fun r => (r.1, s, r.2) := by
  simp only [one, under, onReads, lawWith, PMF.map_bind, PMF.pure_map]; rfl
theorem one_up (u : Draws P) (c s st) :
    one T opens S u (.inr c) (s, st) = (fixed (byReads T u st.2) (honest c s)).map fun r => (r.1, r.2, st) := by
  simp only [one, under, onReads]
  rw [lawWith_via_still (g := byReads T u st.2), PMF.map_comp]
  · rfl
  · rintro ⟨_ | x, z⟩
    · rfl
    · exact Still.ask (low_look opens S u _ st) _
theorem two_low (u : Draws P) (w : Keys P G) (c s st) :
    two opens S u w (.inl (.inl c)) (st, s) = (low opens S u c st).map fun r => (r.1, r.2, s) := by
  simp only [two, under, onStep, lawWith_map]
  rw [lawWith_via_still (g := u) fun z => Still.ask (h := fun x t => lawWith (onTab w) (answering u x) t) rfl id]
  simp only [low, PMF.map_comp]; rfl
theorem two_named (u : Draws P) (w : Keys P G) (n s st) : two opens S u w (.inl (.inr n)) (st, s) = .pure (st.2.named n, st, s) :=
  PMF.pure_map _ _
theorem two_up (u : Draws P) (w : Keys P G) (c s st) :
    two opens S u w (.inr c) (st, s) = (fixed (byLinks w) (honest c s)).map fun r => (r.1, st, r.2) := by
  simp only [two, under, onStep, lawWith, answering, lawWith_call, PMF.map_bind, PMF.pure_map, onTab]
  rw [fixed_via w (g' := byLinks w) fun y => by unfold hashed reach byLinks; split_ifs <;> rfl]
  rfl

/-- The place of a call of a set-up among the draws of the lower level. -/
def place (y : G.Keyed P.Dg) : P.Draw := .inr (y.1.1, y.1.2.map T.same, T.label y.2)
theorem place_inj : Injective (place T) := by
  rintro ⟨⟨n, a⟩, z⟩ ⟨⟨n', a'⟩, z'⟩ h
  simp only [place, Sum.inr.injEq, Prod.mk.injEq] at h
  rw [h.1, Sym2.map.injective T.same.injective h.2.1, T.label.injective h.2.2]
/-- The table of the lower level, with the answers for set-ups put in. -/
def joined (u : Draws P) (w : Keys P G) : Draws P := join (place T) (fun y => (T.answer y.2).symm) u w

theorem seen_joined (u : Draws P) (w : Keys P G) (F : P.Func) {c : P.Look} (h : ∀ m l y, c = .read m l y → y ∉ Set.range T.label) :
    seen (joined T u w) F c = seen u F c := by
  rcases c with m | ⟨m, l, y⟩
  · have q (n) : joined T u w (.inl n) = u (.inl n) := join_off _ _ _ _ fun ⟨_, e⟩ => nomatch e
    simp only [seen, q]
  · have q (n a) : joined T u w (.inr (n, a, y)) = u (.inr (n, a, y)) := join_off _ _ _ _ fun ⟨x, e⟩ =>
      h m l y rfl ⟨x.2, by simp only [place, Sum.inr.injEq, Prod.mk.injEq] at e; exact e.2.2⟩
    simp only [seen, q]

/-- Both links of `j` to `l` come from one stored run. -/
def From (F : P.Func) (j l : G.H) (x : Pair P G) : Prop := ∃ m h k t, F.kept m = some (h, k, t) ∧ h.party = T.same j ∧
  T.same l ∈ P.holders h.terms ∧ l ≠ j ∧ x = (some (m, l), h.name, fun z => T.answer z (t h.party (T.same l) (T.label z)))

theorem agree (u : Draws P) (w : Keys P G) {F j l} {y : Pair P G × G.Plain} (hj : j ∉ G.corrupt) (k : From T F j l y.1)
    (e : y.2.2.1 = s(j, l)) : byReads T (joined T u w) F (y.1.1, y.2) = byLinks w (y.1.2, y.2) := by
  obtain ⟨x, n, a, z⟩ := y
  obtain ⟨m, h, k, t, a1, a2, a3, a4, rfl⟩ := k
  obtain rfl : a = s(j, l) := e
  have mem : T.same l ∈ (P.holders h.terms).erase h.party := mem_erase.2 ⟨fun c => a4 (T.same.injective (c.trans a2)), a3⟩
  simp only [byReads, byLinks, Option.elim, seen, a1, Option.bind_some, if_pos mem, Option.map_some, Option.getD_some]
  by_cases c : l ∈ G.corrupt
  · rw [if_pos ((T.corrupt l).2 c), if_neg fun q : Quiet s(j, l) => q l (by simp) c]
  · rw [if_neg fun q => c ((T.corrupt l).1 q), if_pos (show Quiet s(j, l) by
      intro i hi; rcases Sym2.mem_iff.1 hi with rfl | rfl <;> assumption), a2]
    exact (congrArg _ (join_on (place T) (fun y => (T.answer y.2).symm) (place_inj T) u w
      ((h.name, s(j, l)), Plain.label (n, s(j, l), z)))).trans (Equiv.apply_symm_apply _ _)

/-- The heads are those of the runs. -/
def Owns (t : Heads G) (s : G.State (Pair P G)) : Prop := ∀ m h, t m = some h → owner' (s m) = some (h.party, h.terms)
theorem Owns.move {t : Heads G} {g : Fn G (Pair P G)} {s c a s' W} (o : Owns t s) (h : Move g s c a s' W) : Owns t s' :=
  fun m x e => (h.owner m fun k => by have := o m x e; rw [k] at this; cases this).trans (o m x e)

/-- The states of both worlds. -/
def Inv (x : Heads G × G.State (Option (P.Id × G.H)) × S.σ × P.Func) (y : Heads G × (S.σ × P.Func) × G.State (G.Link P.Dg)) : Prop :=
  x.1 = y.1 ∧ x.2.2 = y.2.1 ∧ ∃ s : G.State (Pair P G), x.2.1 = stateMap Prod.fst s ∧ y.2.2 = stateMap Prod.snd s ∧
    Fine s ∧ Good (From T x.2.2.2) s ∧ Owns x.1 s

variable (ok : G.Ok) (u : Draws P) (w : Keys P G) {s : G.State (Pair P G)} {st : S.σ × P.Func} {t : Heads G}
include ok in
theorem up {A : Type} (f : Fine s) (k : Good (From T st.2) s) (c : G.Call (Pair P G)) (b : Brings (From T st.2) s c)
    (ψ : (callMap Prod.fst c).Ans → A × Heads G) (ψ' : (callMap Prod.snd c).Ans → A × Heads G)
    (e : ∀ a, ψ' (ansMap _ c a) = ψ (ansMap _ c a)) (o : ∀ g a s' W, Move g s c a s' W → Owns (ψ (ansMap _ c a)).2 s') :
    Joint (Inv T S)
      ((lawWith (one T opens S (joined T u w)) (ψ <$> .ask (.inr (callMap Prod.fst c)) .ret) (stateMap Prod.fst s, st)).map
        fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (two opens S u w) (ψ' <$> .ask (.inr (callMap Prod.snd c)) .ret) (st, stateMap Prod.snd s)).map
        fun r => (r.1.1, r.1.2, r.2)) := by
  rw [lawWith_map, lawWith_map, lawWith_one, lawWith_one, one_up, two_up, fixed_honest_map, fixed_honest_map,
    ← fixed_agree (g := fun y : Pair P G × G.Plain => byReads T (joined T u w) st.2 (y.1.1, y.2))
      (g' := fun y : Pair P G × G.Plain => byLinks w (y.1.2, y.2)) fun a s' W h y hy =>
        let ⟨_, _, a, b, c⟩ := Move.asks ok h f k b y hy; agree T u w a b c]
  simp only [PMF.map_comp, Function.comp_def, e]
  refine Joint.map _ fun r hr => ?_
  obtain ⟨W, h⟩ := fixed_move hr
  exact ⟨rfl, rfl, r.2, rfl, rfl, h.fine f, Move.good h k b, o _ _ _ _ h⟩

theorem down (f : Fine s) (k : Good (From T st.2) s) (o : Owns t s) (c : B ⊕ P.Look)
    (e : low opens S (joined T u w) c st = low opens S u c st) :
    Joint (Inv T S)
      ((lawWith (one T opens S (joined T u w)) ((·, t) <$> .ask (.inl c) .ret) (stateMap Prod.fst s, st)).map
        fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (two opens S u w) ((·, t) <$> .ask (.inl (.inl c)) .ret) (st, stateMap Prod.snd s)).map
        fun r => (r.1.1, r.1.2, r.2)) := by
  rw [lawWith_map, lawWith_map, lawWith_one, lawWith_one, one_low, two_low, e]
  simp only [PMF.map_comp, Function.comp_def]
  refine Joint.map _ fun r hr => ⟨rfl, rfl, s, rfl, rfl, f, fun m x h l hl => ?_, o⟩
  obtain ⟨n, a, b, c, d, q⟩ := k m x h l hl
  exact ⟨n, a, b, c, low_later opens S u _ st r hr n _ d, q⟩

include ok in
theorem step (c) (x y) (i : Inv T S x y) :
    Joint (Inv T S) (under (one T opens S (joined T u w)) (floorU T) c x) (under (two opens S u w) (floorL T) c y) := by
  obtain ⟨t, s₁, st⟩ := x
  obtain ⟨_, _, s₂⟩ := y
  obtain ⟨rfl, rfl, s, rfl, rfl, f, k, o⟩ := i
  dsimp only at k o
  have no {c : G.Call (Pair P G)} (h : ∀ m x, c ≠ .inl (.deal m x)) : Brings (From T st.2) s c := fun m x _ _ e => absurd e (h m x)
  have look (c : P.Look) (h : ∀ m l y, c = .read m l y → y ∉ Set.range T.label) :
      low opens S (joined T u w) (.inr c) st = low opens S u (.inr c) st := by rw [low_look, low_look, seen_joined T u w _ h]
  rcases c with (c | m | ⟨m, l, y⟩) | (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, runs⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
  · exact down T opens S u w f k o (.inl c) (low_message ..)
  · exact down T opens S u w f k o (.inr (.result m)) (look _ fun _ _ _ e => nomatch e)
  · simp only [under, floorU, floorL, floor]
    split_ifs with h
    · simp only [lawWith_pure, PMF.pure_map]
      exact Joint.pure ⟨rfl, rfl, s, rfl, rfl, f, k, o⟩
    · exact down T opens S u w f k o (.inr (.read m l y)) (look _ fun _ _ _ e => by cases e; exact h)
  · exact up T opens S ok u w f k (.inl (.start m i τ)) (no nofun) (·, t) (·, t) (fun _ => rfl) fun _ _ _ _ h => o.move h
  · refine up T opens S ok u w f k (.inl (.name m salts)) (no nofun) (fun h : Option G.Head => (h, update t m (h.or (t m))))
      (fun h : Option G.Head => (h, update t m (h.or (t m)))) (fun _ => rfl) fun g a s' W h n x e => ?_
    by_cases d : n = m
    · subst d
      cases h with
      | idle => exact o n x (by simpa [ansMap, refusal] using e)
      | name => simp only [ansMap, update_self, Option.some_or, Option.some.injEq] at e ⊢; subst e; rfl
    · exact o.move h n x (by simpa [update_of_ne d] using e)
  · simp only [under, floorU, floorL, floor]
    rcases e : t m with _ | h
    · simp only [lawWith_pure, PMF.pure_map]
      exact Joint.pure ⟨rfl, rfl, s, rfl, rfl, f, k, o⟩
    dsimp only
    let kept (l : G.H) : Option P.Result := if l ∈ (G.holders h.terms).erase h.party then seen u st.2 (.result (runs l)) else none
    rw [(Still.eachOf (v := kept) fun l => ?_).seq, (Still.eachOf (v := kept) fun l => ?_).seq]
    rotate_left
    · simp only [kept]
      split_ifs
      exacts [Still.ask (by rw [two_low, low_look, PMF.pure_map]; rfl) id, Still.pure _]
    · simp only [kept]
      split_ifs
      exacts [Still.ask (by rw [one_low, look (.result (runs l)) fun _ _ _ e => (by cases e), low_look, PMF.pure_map]; rfl) id, Still.pure _]
    split_ifs with q
    swap
    · simp only [lawWith_pure, PMF.pure_map]
      exact Joint.pure ⟨rfl, rfl, s, rfl, rfl, f, k, o⟩
    let links (l : G.H) : Pair P G := (kept l).elim (Classical.arbitrary _, Classical.arbitrary _) fun a => (some (runs l, l), a.name,
      fun z => ((st.2.named a.name).map fun v => T.answer z (v.2 a.party (T.same l) (T.label z))).getD (Classical.arbitrary _))
    rw [(Still.eachOf (v := fun l => (links l).1) fun l => ?_).seq, (Still.eachOf (v := fun l => (links l).2) fun l => ?_).seq]
    rotate_left
    · simp only [links]
      cases kept l
      exacts [Still.pure _, Still.ask (two_named ..) _]
    · simp only [links]
      cases kept l <;> exact Still.pure _
    refine up T opens S ok u w f k (.inl (.deal m links)) ?_ (·, t) (·, t) (fun _ => rfl) fun _ _ _ _ h => o.move h
    rintro _ _ i x ⟨⟩ d l hl
    have := o m h e
    rw [d] at this
    obtain ⟨rfl, p⟩ : i = h.party ∧ x.1 = h.terms := by simpa [owner'] using this
    rw [p] at hl
    obtain ⟨a, a1, a2, a3⟩ := q l hl
    have a0 : kept l = some a := a1
    simp only [kept, if_pos hl, seen, Option.mem_def, Option.map_eq_some_iff] at a1
    obtain ⟨⟨h', k', t'⟩, b1, rfl⟩ := a1
    refine ⟨runs l, h', k', t', b1, a2, a3, (mem_erase.1 hl).1, ?_⟩
    simp only [links, a0, Option.elim, (kept_iff.1 b1).2.2.1, Option.map_some, Option.getD_some]
  · exact up T opens S ok u w f k (.inl (.echo m got)) (no nofun) (·, t) (·, t) (fun _ => rfl) fun _ _ _ _ h => o.move h
  · exact up T opens S ok u w f k (.inl (.finish m macs)) (no nofun) (·, t) (·, t) (fun _ => rfl) fun _ _ _ _ h => o.move h
  · exact up T opens S ok u w f k (.inr c) (no nofun) (·, t) (·, t) (fun _ => rfl) fun _ _ _ _ h => o.move h

end SeedEngine.Setup.Proof.Stored
