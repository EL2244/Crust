import LedgerRules.NoteRenaming
/-! Matched rows stay matched when notes are renamed. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
theorem find_dups [BEq α] [LawfulBEq α] (p : α → Bool) : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.find? p = l.find? p
  | _, [], _ => rfl
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.find?_cons, List.find?_cons]; cases e : p a
    · simp only; rw [find_dups p n _ (Nat.le_trans (List.length_filter_le ..) (by simpa using h)), List.find?_filter]
      congr 1; funext b; by_cases k : b = a <;> simp [k, e]
    · rfl
theorem find_congr {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl | a :: l, h => by rw [List.find?_cons, List.find?_cons, h a (.head _), find_congr fun b m => h b (.tail _ m)]
def OR (R : α → β → Prop) (a : Option α) (b : Option β) : Prop := (∀ x, a = some x → ∃ y, b = some y ∧ R x y) ∧ ∀ y, b = some y → ∃ x, a = some x ∧ R x y
theorem or_map {R : α → β → Prop} {o : Option γ} {f g} (h : ∀ n, o = some n → R (f n) (g n)) : OR R (o.map f) (o.map g) := by
  cases o <;> simp [OR] at h ⊢; exact h
variable {ν ν' : Nt → Nt} {Z Z' : List Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {xi : Nat → Nat} {U U' : List (LEv × Nat × (Nat → Nat))}
def rU (ν : Nt → Nt) (U : List (LEv × Nat × (Nat → Nat))) : List (LEv × Nat × (Nat → Nat)) := U.map fun u => (rn ν u.1, u.2)
def nU (U : List (LEv × Nat × (Nat → Nat))) : List Nt := ((tTally U).flatMap flat).flatMap notesOf
structure Ren1 (on : AllowedLeakage.On) (C : List LedgerRules.Role) (B : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (T T' : List LEv) : Prop where
  b : DS B (body on C T) (body on C T')
  k : (∀ e ∈ kno on C T, ∃ e' ∈ kno on C T', DS B e e') ∧ ∀ e' ∈ kno on C T', ∃ e ∈ kno on C T, DS B e e'
theorem ren1 (g : CoreLeakView.Dial) (S : Std on) (K : RenOK ν (nU U) Z) (O : ∀ u ∈ U, seen C u.1 = true → ok0 xi u.1 = true ∧ ∀ c, .seed c ∈ flat u.1 → c ∈ Z) :
    Ren1 on C (BW ν (nU U) Z) (tTally U) (tTally (rU ν U)) := by
  have B := bn_bij K; have O1 := fun u m v => (O u m v).1
  have O2 : ∀ u ∈ rU ν U, seen C u.1 = true → ok0 xi u.1 = true := fun u m v => by
    obtain ⟨u, y, rfl⟩ := List.mem_map.1 m; rw [ok0_rn]; exact O1 u y (seen_rn _ ▸ v)
  have t : tTally (rU ν U) = (tTally U).map (rn ν) := by simp [tTally, rU, rn]
  have fl : (tTally (rU ν U)).flatMap flat = ((tTally U).flatMap flat).map (rn ν) := by rw [t, List.flatMap_map, List.map_flatMap]; simp only [flat_rn]
  have b : DS (BW ν (nU U) Z) (body on C (tTally U)) (body on C (tTally (rU ν U))) := by
    unfold body; rw [(es_0K (g := g) (cl := id) O1).1, (es_0K (g := g) (cl := id) O2).1, rU, List.map_map]
    refine ds_map fun u m => ?_
    cases s : seen C u.1 <;> simp only [Function.comp, evS, seen, seen_rn, s, if_true, Bool.false_eq_true, if_false]
    · exact .nil
    · refine .cons (ds_ev K S (O1 u m s) fun y f => ⟨fun n k => ?_, fun c e => (O u m s).2 c (e ▸ f)⟩) (.cons (.n _) (.cons (.n _) .nil))
      exact List.mem_flatMap.2 ⟨y, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, List.mem_append_left _ f⟩, k⟩
  have w1 : ∀ {d d' a}, DS (BW ν (nU U) Z) d d' → (∃ z, (z, a) ∈ d.words) → ∃ b, BN ν (nU U) Z a b ∧ ∃ z, (z, b) ∈ d'.words := fun h ⟨_, m⟩ =>
    let ⟨y, u, v⟩ := MoveVerdicts.mem h.all _ m; ⟨y.2, v.2, y.1, u⟩
  have w2 : ∀ {d d' b}, DS (BW ν (nU U) Z) d d' → (∃ z, (z, b) ∈ d'.words) → ∃ a, BN ν (nU U) Z a b ∧ ∃ z, (z, a) ∈ d.words := fun h ⟨_, m⟩ =>
    let ⟨y, u, v⟩ := MoveVerdicts.mem (MoveVerdicts.flip h.all) _ m; ⟨y.2, v.2, y.1, u⟩
  have w : ∀ {d d' a b}, DS (BW ν (nU U) Z) d d' → BN ν (nU U) Z a b → ((∃ z, (z, a) ∈ d.words) ↔ ∃ z, (z, b) ∈ d'.words) := fun h p =>
    ⟨fun m => let ⟨_, q, u⟩ := w1 h m; (B _ _ _ _ q p).1 rfl ▸ u, fun m => let ⟨_, q, u⟩ := w2 h m; (B _ _ _ _ q p).2 rfl ▸ u⟩
  have mv : ∀ {T a}, a ∈ vis on C T ↔ ∃ z, (z, a) ∈ (body on C T).words := by simp [vis]
  have v : ∀ {x y}, BN ν (nU U) Z x y → (y ∈ vis on C (tTally (rU ν U)) ↔ x ∈ vis on C (tTally U)) := fun p => by rw [mv, mv]; exact (w b p).symm
  have c : ∀ {x y}, BN ν (nU U) Z x y → (vis on C (tTally (rU ν U))).contains y = (vis on C (tTally U)).contains x := fun p => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact v p
  have pa : paks C (tTally (rU ν U)) = paks C (tTally U) := congrArg List.eraseDups (show List.flatMap pakF _ = List.flatMap pakF _ by
    rw [t, List.filter_map, List.flatMap_map, show seen C ∘ rn ν = seen C from funext seen_rn, List.flatMap_assoc, List.flatMap_assoc]
    refine congrArg List.flatten (List.map_congr_left fun z m => ?_); rw [flat_rn, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun y f => ?_)
    cases y <;> first | rfl | exact keys_rn K fun n k => List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨z, (List.mem_filter.1 m).1, f⟩, by simp [notesOf, plans, forms, k]⟩)
  have pk : pak on C (tTally (rU ν U)) = pak on C (tTally U) := by funext a; simp only [pak, pa, c (.oth (a := .party _) trivial)]
  have op : ∀ n ∈ nU U, opened on C (tTally (rU ν U)) (ν n) = opened on C (tTally U) n := fun n m => by
    simp only [opened, pk, c (.clW m), c (.rcm m), c (.oth (a := .key _ _) trivial), (K n m).1.1]
  have fn : ∀ {p q : Nt → Bool}, (∀ n ∈ nU U, q (ν n) = p n) → (notes (tTally (rU ν U))).find? q = ((notes (tTally U)).find? p).map ν := fun h => by
    unfold notes; rw [find_dups _ _ _ (Nat.le_refl _), find_dups _ _ _ (Nat.le_refl _), fl, List.flatMap_map]
    simp only [(notes_rn _).1, ← List.map_flatMap]; rw [List.find?_map]; exact congrArg _ (find_congr h)
  have mn : ∀ {p n}, (notes (tTally U)).find? p = some n → n ∈ nU U := fun h => List.mem_eraseDups.1 (List.mem_of_find?_eq_some h)
  have mf : ∀ q ∈ fees (tTally U), q.2 ∈ nU U := fun q m => by
    obtain ⟨p, u, rfl⟩ := List.mem_map.1 m; obtain ⟨x, u, k⟩ := List.mem_flatMap.1 u
    exact List.mem_flatMap.2 ⟨x, u, List.mem_append_right _ (List.mem_flatMap.2 ⟨p, k, .head _⟩)⟩
  have fe : fees (tTally (rU ν U)) = (fees (tTally U)).map fun q => (q.1, ν q.2) := by
    unfold fees; rw [fl, List.flatMap_map]; simp only [List.map_flatMap, (notes_rn _).2]
  have ok : ∀ {x y}, BN ν (nU U) Z x y → nb x → OR (DS (BW ν (nU U) Z)) (okK on C (tTally U) x) (okK on C (tTally (rU ν U)) y) := fun {x y} p n => by
    have z : OR (DS (BW ν (nU U) Z)) none none := ⟨nofun, nofun⟩
    unfold okK; cases p with
    | cm m | pad m =>
      simp only [known.ok]; rw [fn fun a u => by rw [op a u, decide_eq_decide.2 ((K a u).2.2 _ m).1.symm], Option.map_map]
      exact or_map fun a e => .cons (.n _) (.cons (ds_open K (mn e)) .nil)
    | @nf b k j e m =>
      simp only [known.ok, nfc_std S]
      rw [fn fun a u => by rw [pk, c (.clW u), (K a u).1.1, decide_eq_decide.2 (show 2 * (ν a).cls = 2 * (ν b).cls ↔ 2 * a.cls = 2 * b.cls by have := ((K a u).2.2 _ m).2.1; omega)], Option.map_map]
      refine or_map fun a e => ?_; simp only [Function.comp, (K a (mn e)).1.1]
      exact .cons (.n _) (.cons (.n _) (.cons (.n _) (.cons (ds_oth (by rcases a.key with _ | ⟨p, j⟩ <;> simp [keyD, Doc.words, oth])) (.cons (.w ⟨rfl, .clW (mn e)⟩) .nil))))
    | oth o =>
      cases x <;> (try exact z) <;> (try exact absurd o id) <;> (try exact absurd n id)
      simp only [known.ok]; rw [fe, List.find?_map, find_congr (p := _ ∘ _) fun q u => by simp only [Function.comp, op _ (mf q u)]; rfl, Option.map_map]
      exact or_map fun a e => .cons (.n _) (.cons (ds_open K (mf _ (List.mem_of_find?_eq_some e))) .nil)
    | _ => exact z
  have nbv : ∀ {x}, x ∈ vis on C (tTally U) → nb x := fun m => (vis_0K (g := g) (cl := id) S O1).2 (.inl m)
  have l : (∀ e ∈ l1 on C (tTally U), ∃ e' ∈ l1 on C (tTally (rU ν U)), DS (BW ν (nU U) Z) e e') ∧ ∀ e' ∈ l1 on C (tTally (rU ν U)), ∃ e ∈ l1 on C (tTally U), DS (BW ν (nU U) Z) e e' := by
    refine ⟨fun e m => ?_, fun e m => ?_⟩ <;> obtain ⟨x, u, d, p, rfl⟩ := mem_l1.1 m
    · obtain ⟨y, q, s⟩ := w1 b (mv.1 u); obtain ⟨d', r, k⟩ := (ok q (nbv u)).1 d p
      exact ⟨_, mem_l1.2 ⟨y, mv.2 s, d', r, rfl⟩, .cons (.n _) (.cons (.w ⟨rfl, q⟩) (.cons k .nil))⟩
    · obtain ⟨y, q, s⟩ := w2 b (mv.1 u); obtain ⟨d', r, k⟩ := (ok q (nbv (mv.2 s))).2 d p
      exact ⟨_, mem_l1.2 ⟨y, mv.2 s, d', r, rfl⟩, .cons (.n _) (.cons (.w ⟨rfl, q⟩) (.cons k .nil))⟩
  have k : ∀ l a, oth (kn l a) := fun l a => by unfold kn; split <;> trivial
  have e7 : ∀ l a, DS (BW ν (nU U) Z) (e37 l a) (e37 l a) := fun l a => ds_oth (by have := k l a; simp [e37, Doc.tup, Doc.list, Doc.words, this]; trivial)
  refine ⟨b, fun e m => ?_, fun e m => ?_⟩ <;> rcases mem_kno.1 m with u | ⟨i, a, le, rfl, p, q⟩
  · obtain ⟨e', s, r⟩ := l.1 e u; exact ⟨e', mem_kno.2 (.inl s), r⟩
  · exact ⟨_, mem_kno.2 (.inr ⟨i, a, le, rfl, (v (.oth (a := .party _) trivial)).2 p, q.imp (v (.oth (k i a))).2
      fun ⟨d, u, s⟩ => let ⟨d', u', r⟩ := l.1 d u; ⟨d', u', (w r (.oth (k i a))).1 s⟩⟩), e7 i a⟩
  · obtain ⟨e', s, r⟩ := l.2 e u; exact ⟨e', mem_kno.2 (.inl s), r⟩
  · exact ⟨_, mem_kno.2 (.inr ⟨i, a, le, rfl, (v (.oth (a := .party _) trivial)).1 p, q.imp (v (.oth (k i a))).1
      fun ⟨d, u, s⟩ => let ⟨d', u', r⟩ := l.2 d u; ⟨d', u', (w r (.oth (k i a))).2 s⟩⟩), e7 i a⟩
def pd : AllowedLeakage.Nm → Prop | .party _ | .plnW .. => True | _ => False
/-- on accounts and plan words π' says what π says -/
def Lnk (π π' : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) : Prop := ∀ a b, π' a b → (¬pd a ∧ ¬pd b) ∨ ∃ u v, π u v ∧ (pd a ∨ pd u → u = a) ∧ (pd b ∨ pd v → v = b)
theorem DL.ren {N N' T T' V V' R π} (d : DL on C T T' R π) (B : Bij (BN ν N Z)) (B' : Bij (BN ν' N' Z')) (a : Ren1 on C (BW ν N Z) T V) (b : Ren1 on C (BW ν' N' Z') T' V') :
    ∃ R' π', DL on C V V' R' π' ∧ ∀ a b, π' a b → ∃ u v, π u v ∧ (pd a ∨ pd u → u = a) ∧ (pd b ∨ pd v → v = b) := by
  have pn : ∀ {ν N Z u a}, BN ν N Z u a → pd a ∨ pd u → u = a := fun h => by cases h <;> simp [pd]
  let Q : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop := fun x y => ∃ u v, BW ν N Z u x ∧ R u v ∧ BW ν' N' Z' v y
  have q : ∀ {e e' f f'}, DS (BW ν N Z) e f → DM R e e' → DS (BW ν' N' Z') e' f' → DM Q f f' := fun p r s =>
    ((p.dm.symm.comp r).comp s.dm).mono fun _ _ _ _ ⟨v, ⟨u, a, b⟩, c⟩ => ⟨u, v, a, b, c⟩
  have kw : ∀ {T e w}, e ∈ kno on C T → w ∈ e.words → w ∈ (all on C T).words := fun m h => List.mem_append_right _ (mem_words_list.2 ⟨_, m, h⟩)
  have cm : ∀ {ν N Z u z i}, BW ν N Z u (z, .cm i) → ∃ j, u = (z, .cm j) := fun {_ _ _ u _ _} h => by
    obtain ⟨z, a⟩ := u; obtain ⟨rfl, h⟩ := h; simp only at h; generalize e : AllowedLeakage.Nm.cm _ = y at h; cases h <;> cases e <;> exact ⟨_, rfl⟩
  refine ⟨fun x y => Q x y ∧ x ∈ (all on C V).words ∧ y ∈ (all on C V').words,
    fun x y => (∃ u v, BN ν N Z u x ∧ π u v ∧ BN ν' N' Z' v y) ∧ (∃ z, (z, x) ∈ (all on C V).words) ∧ ∃ z, (z, y) ∈ (all on C V').words,
    ⟨?_, (q a.b (d.b.mono fun _ _ _ _ h => h.1) b.b).mono fun x u y v r => ⟨⟨r, List.mem_append_left _ u, List.mem_append_left _ v⟩, ?_, ?_⟩,
    ⟨fun x m => ?_, fun y m => ?_⟩, ?_, fun _ _ p => p.2, ?_⟩, fun _ _ ⟨⟨u, v, p, r, s⟩, _⟩ => ⟨u, v, r, pn p, pn s⟩⟩
  · rintro _ _ _ _ ⟨⟨_, _, p1, p2, p3⟩, _⟩ ⟨⟨_, _, q1, q2, q3⟩, _⟩; exact (B _ _ _ _ p1 q1).symm.trans ((d.B _ _ _ _ p2 q2).trans (B' _ _ _ _ p3 q3))
  · simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨_, u, rfl⟩
  · simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨_, v, rfl⟩
  · obtain ⟨e, u, p⟩ := a.k.2 x m; obtain ⟨e', v, r⟩ := d.k.1 e u; obtain ⟨y, w, s⟩ := b.k.1 e' v
    exact ⟨y, w, (q p r s).mono fun _ i _ j h => ⟨h, kw m i, kw w j⟩⟩
  · obtain ⟨e', u, s⟩ := b.k.2 y m; obtain ⟨e, v, r⟩ := d.k.2 e' u; obtain ⟨x, w, p⟩ := a.k.1 e v
    exact ⟨x, w, ((q p r.symm s).mono fun _ i _ j h => ⟨h, kw w i, kw m j⟩).symm⟩
  · rintro x y ⟨⟨u, v, p, r, s⟩, i, j⟩ n n'; exact ⟨⟨_, _, p.2, d.pi _ _ r (p.1 ▸ n) (s.1 ▸ n'), s.2⟩, ⟨_, i⟩, _, j⟩
  · rintro i j k ⟨⟨_, _, p, r, s⟩, _⟩; obtain ⟨i0, rfl⟩ := cm p; obtain ⟨j0, rfl⟩ := cm s
    refine ⟨fun ⟨⟨_, _, p', r', s'⟩, _⟩ => ?_, fun ⟨⟨_, _, p', r', s'⟩, _⟩ => ?_⟩ <;> obtain ⟨i1, rfl⟩ := cm p' <;> obtain ⟨j1, rfl⟩ := cm s'
    · cases (B _ _ _ _ p.2 p'.2).2 rfl; cases (d.c3 _ _ _ r).1 r'; cases (B' _ _ _ _ s.2 s'.2).1 rfl; rfl
    · cases (B' _ _ _ _ s.2 s'.2).2 rfl; cases (d.c3 _ _ _ r).2 r'; cases (B _ _ _ _ p.2 p'.2).1 rfl; rfl
end LedgerRules.Priv.TallyMatch
