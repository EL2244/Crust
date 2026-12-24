import Block.Active.Proof.Wire.MidWire
/-! # The moves -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open MoulinBlock.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits} {u : St K Γ} {D : Desk G}
attribute [local irreducible] Tosses.opening plant matrix Common.each PMF.uniformOfFintype PMF.map PMF.bind PMF.pure ZMod

abbrev Done (L : Limits) (u : St K Γ) (n : ℕ) (p p' : β × Desk G) (u' : St K Γ) : Prop :=
  p = p' ∧ Inv L (u'.core p.2) ∧ u'.cr.length ≤ u.cr.length + n
theorem looks_get (w : World G) (c : ℕ) : (looks w)[c]? = w.runs[c]?.map fun a => (a.party, a.dg, a.wait.bind (·.1)) := List.getElem?_map
theorem Inv.own {x : Core Γ} (I : Inv L x) (y) : Inv L { x with own := update x.own x.runs.length y } :=
  ⟨fun c a r => (I.runs c a r).mono rfl rfl le_rfl (fun _ => id) (fun _ m _ => m)
      (update_of_ne (List.getElem?_eq_some_iff.1 r).1.ne ..) (fun _ v h => ⟨v, h, rfl⟩) rfl, I.fresh,
    fun τ m => let T := I.tags τ m; ⟨T.nil, T.run, T.filled, T.sealed, T.opened, T.coin, T.four⟩, I.uniq, I.table, I.sealed, I.opened,
    I.pending, I.shown, I.fours, I.seeded, I.rows⟩
theorem Draws.mono {F : Face G} {P Q : β → Prop} {p : Mid F β} (h : Draws P p) (hq : ∀ a, P a → Q a) : Draws Q p := by
  induction h with
  | ret h => exact .ret (hq _ h)
  | coin n k _ ih => exact .coin n _ ih
  | draw b l k _ ih => exact .draw b l _ ih
theorem mid_op {F : Face G} (P : After F α) (x : Op F) (z : (Parties G × P.σ) × Gadgets Γ) : mid ρ s P (.inl x) z =
    (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$> (ofCoins (parties ρ s x z.1.1)).serve P.around z.1.2 := rfl
theorem hyb_start {F : Face G} (P : After F α) (j t W) (z : HybSt P Γ) : hyb ρ s L P (.inl (.start j t W)) z =
    sample (cited s L t z.2.2) >>= fun y => (fun r => (r.1.1, (r.1.2, r.2), z.2.1, y.2)) <$>
      (ofCoins (logged z.1.1 False (answer ρ { s with W := y.1 } (real ρ s) (.start j t)))).serve P.around z.1.2 := rfl
theorem Cp.shape {Z α β γ δ ε η : Type} {V : Z → Type} {Rel : α → β → Prop} {p : Prog Z V γ} {p' : Prog Z V δ} {g : γ → ε} {g' : δ → η}
    {F : ε → Prog Z V α} {F' : η → Prog Z V β} (h : Cp Rel (p >>= fun r => F (g r)) (p' >>= fun r => F' (g' r))) :
    Cp Rel ((g <$> p) >>= F) ((g' <$> p') >>= F') := by rwa [bind_map_left, bind_map_left]
theorem Cp.first {Z α β γ δ : Type} {V : Z → Type} {Rel : α → β → Prop} {p : Prog Z V α} {a : γ} {f : γ → Prog Z V δ}
    {F' : δ → Prog Z V β} (h : Cp Rel p (f a >>= F')) : Cp Rel p ((Common.sample (.pure a) >>= f) >>= F') := by
  rw [LawfulMonad.bind_assoc]
  exact Cp.right _ fun y hy => by cases (PMF.mem_support_pure_iff ..).1 hy; exact h
theorem draws_start (hS : Shapes) (hN : Nevers) (hρ : ρ.Ok) (s' : Crs G) (l : List (Run G)) (j t) :
    Draws (F := K.face) (fun r => r.1 = none ∧ r.2.runs = l ∧ r.2.tags = [] ∨ ∃ a b : Run G, a.dg = (t, []) ∧ a.party = j ∧ t.Ok ∧
      j ∈ (t.old ∪ t.new) \ G.C ∧ r.2.runs = l ++ [b] ∧ Moved a b 0 0 r.1 r.2.tags.head?)
      (answer ρ s' (real ρ s) (.start j t) ⟨l, [], [], []⟩) := by
  rw [answer]
  refine iteInduction (motive := Draws _) (fun h => ?_) fun _ => .ret (Or.inl ⟨rfl, rfl, rfl⟩)
  refine (draws_any _ _).bind ?_
  rintro (x | _) -
  swap
  · exact .ret (Or.inl ⟨rfl, rfl, rfl⟩)
  have := draws_settle (F := K.face) (ρ := ρ) (s := s) (l ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩]) l.length
    ⟨j, (t, []), x, 0, none, 0, none, none⟩ rfl (n := 0) (k := 0) (p := if (honest t.old).head? = some j then (scene ρ s' t).party j x
      else if j ∈ t.old then (scene ρ s' t).party j x else newcomer j (t.to.getD 0))
    (by split_ifs; exacts [(hS G ρ s' t j hρ h.1).1 x, (hS G ρ s' t j hρ h.1).1 x, (hS G ρ s' t j hρ h.1).2 _])
    (fun e => by
      split_ifs with _ o
      exacts [hN G ρ s' t j x hρ h.1 e, hN G ρ s' t j x hρ h.1 e,
        absurd (mem_sdiff.1 h.2.1).1 (by simp [o, Task.new, show t.to = none from e])])
  exact this.mono fun r ⟨b, h1, h2⟩ => Or.inr ⟨_, b, rfl, rfl, h.1, h.2.1, by simpa using h1, h2⟩
attribute [local irreducible] answer World.settle logged Parties.run
theorem tri_start_op {P : Seen G × World G → Prop} {j t W} (cite : cited s L t u.rows = .pure (W, u.rows))
    (hp : Draws (F := K.face) P (answer ρ { s with W := W } (real ρ s) (.start j t) ⟨u.w.runs, [], [], []⟩))
    {f f' : Option (Said G) → Code K.face Γ β} {Q}
    (h : ∀ r, P r → TriS ρ s L (u.after u.w.runs.length j False r) (f (saidL r)) (f' (saidR r)) Q) :
    Tri ρ s L u (op (.start j t W) >>= f) (op (.start j t W) >>= f') Q := by
  unfold Tri
  rw [serve_seq, serve_seq, serve_op, serve_op, mid_op, hyb_start, show (u.right ρ).2.2 = u.rows from rfl, cite]
  exact Cp.first (Cp.shape (cp_run hp _ j False h))
theorem tri_step_op {P : Seen G × World G → Prop} {p : World G → Mid K.face (Seen G × World G)} {c r held v y y' i lead}
    (eL : parties ρ s (.step c r held v y) (u.left ρ).1.1 = (u.left ρ).1.1.run c i p)
    (eR : plain (F := K.face) ρ s (.step c r held v y') u.w = logged u.w lead p) (hp : Draws P (p ⟨u.w.runs, [], [], []⟩))
    {f f' : Option (Said G) → Code K.face Γ β} {Q} (h : ∀ r, P r → TriS ρ s L (u.after c i lead r) (f (saidL r)) (f' (saidR r)) Q) :
    Tri ρ s L u (op (.step c r held v y) >>= f) (op (.step c r held v y') >>= f') Q := by
  unfold Tri
  rw [serve_seq, serve_seq, serve_op, serve_op, mid_op, eL]
  refine Cp.shape ?_
  erw [eR]
  exact cp_run hp c i lead h
theorem tri_start (hG : G.Ok) (hS : Shapes) (hN : Nevers) (hρ : ρ.Ok) (I : Inv L (u.core D)) (j t) :
    Tri ρ s L u (wire L s.W (.start j t) D) (wire L s.W (.start j t) D) (Done L u 0) := by
  refine Tri.bind (p := op .look) (p' := op .look) tri_look ?_
  rintro _ _ u' ⟨rfl, rfl, e⟩
  subst u'
  have stay : Tri ρ s L u (pure (false, D)) (pure (false, D)) (Done L u 0) := .pure ⟨rfl, I, le_rfl⟩
  rcases hW : D.matrices L s.W t with _ | W
  · exact stay
  dsimp only
  split_ifs with cap
  swap
  · exact stay
  have cite : cited s L t u.rows = .pure (W, u.rows) := by
    have go {home no} (h : (D.seeded (home, no % (L.tries + 1))).map (fun u j => if j ∈ G.on home then nth u (G.point j - 1) else s.W j) = some W) :
        (plant (no % (L.tries + 1)) ((G.on home).sort (· ≤ ·)) 0 u.rows).map (fun y =>
          (fun j => if j ∈ G.on home then nth y.1 (G.point j - 1) else s.W j, y.2)) = .pure (W, u.rows) := by
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [plant_set (T := u.rows) (f := fun j => nth m (G.point j - 1)) fun j hj => I.seeded _ _ m hm j ((mem_sort _).1 hj), PMF.pure_map]
      congr 2; funext j; split_ifs with h
      exacts [nth_written hG _ h, rfl]
    obtain ⟨_ | _ | _⟩ := t
    · simp only [Desk.matrices] at hW; split_ifs at hW with c; cases hW; exact if_pos c
    exacts [go hW, go hW]
  refine tri_start_op cite (draws_start hS hN hρ _ _ j t) fun r hr => .all (fun _ => rfl) fun y => ?_
  have inv (D' : Desk G) (e : u.core D' = u.core D) : Inv L ((u.after u.w.runs.length j False r y).core D') := by
    rcases hr with ⟨-, h1, h2⟩ | ⟨a, b, dg, pa, ok, mem, h1, M⟩
    · have := (e ▸ I).own 0
      simp only [St.core, St.after, h1, h2] at this ⊢; exact this
    · have := (e ▸ I).start (by rw [dg]) (by rw [dg]; exact ok) (by rw [dg, pa]; exact mem) (fun l m => by
        show cnt u.w.runs u.w.runs.length < _
        rw [← earlier_looks, List.take_of_length_le (by simp [looks])]
        exact cap ⟨by simpa [Run.Leads, dg, pa] using l, by simpa [dg] using m⟩) (M.recoin False y) (r.2.tags.head?.elim 0 (·.dealing j))
      simpa only [St.core, St.after, h1] using this
  obtain ⟨_ | m, r2⟩ := r
  exacts [.pure ⟨rfl, inv _ rfl, le_rfl⟩, .pure ⟨rfl, inv _ rfl, le_rfl⟩]
theorem entry_pair (y : Piece × Γ.W) (l : List ℕ) (e : Echo) (h1 : l.getD (2 * Echo.number e) 0 = y.1.val)
    (h2 : l.getD (2 * Echo.number e + 1) 0 = (Γ.enc.symm y.2).val) : Γ.entry l e = y := by
  rw [Suite.entry, h1, h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Equiv.apply_symm_apply]
theorem tri_begin (I : Inv L (u.core D)) (c ns) :
    Tri ρ s L u (wire L s.W (.begin c ns) D) (wire L s.W (.begin c ns) D) (Done L u 0) := by
  refine Tri.bind (p := op .look) (p' := op .look) tri_look ?_
  rintro _ _ u' ⟨rfl, rfl, e⟩
  subst u'
  have stay : Tri ρ s L u (pure (none, D)) (pure ((none : Option (Message Γ)), D)) (Done L u 0) := .pure ⟨rfl, I, le_rfl⟩
  rw [looks_get]
  rcases r₀ : u.w.runs[c]? with _ | a
  · exact stay
  dsimp only [Option.map]
  split_ifs with h
  swap
  · exact stay
  let es := [Echo.one, .two, .three, .four]
  rw [bind_map_left]
  refine Tri.bind (Tri.mapM (fun l acc u' => ∃ z, u' = { u with toss := z } ∧ z.opened = u.toss.opened ∧ z.done = u.toss.done ∧
    (∀ p v, u.toss.vowed p = some v → z.vowed p = some v) ∧
    (∀ p c o, z.vowed p = some (c, o) → u.toss.vowed p = some (c, o) ∨ (o = none ↔ p.2 ∈ Γ.plan.late p.1)) ∧
    ∃ past, past ++ l = es ∧ List.Forall₂ (fun e y => y.length = 2 ∧ (a.party ∈ e.pieces a.dg.1 →
      ∃ v, z.vowed (((a.dg.1, ns), e), a.party) = some v ∧ y = [v.1.1.val, (Γ.enc.symm v.1.2).val])) past acc) ?_ es [] u
    ⟨_, rfl, rfl, rfl, fun _ _ => id, fun _ _ _ => .inl, [], rfl, .nil⟩) ?_
  · rintro e l acc _ ⟨z, rfl, h1, h2, h3, h4, past, h5, h6⟩
    split_ifs with q
    · refine .map ((tri_toss _ (by rintro _ _ _ _ ⟨⟩)).mono ?_)
      rintro y _ _ ⟨rfl, z', rfl, m⟩
      obtain ⟨g1, g2, g3, ⟨o, g4⟩, g5⟩ := Tosses.mem_commit m
      refine ⟨rfl, z', rfl, g1.trans h1, g2.trans h2, fun p v h => g3 p v (h3 p v h), fun p c o h => (g5 p c o h).elim (h4 p c o) .inr,
        past ++ [e], by simpa using h5, List.rel_append (h6.imp fun e y h => ⟨h.1, fun q => let ⟨v, a, b⟩ := h.2 q; ⟨v, g3 _ v a, b⟩⟩)
        (.cons ⟨rfl, fun _ => ⟨_, g4, rfl⟩⟩ .nil)⟩
    · exact .pure ⟨rfl, z, rfl, h1, h2, h3, h4, past ++ [e], by simpa using h5, List.rel_append h6 (.cons ⟨rfl, fun h => absurd h q⟩ .nil)⟩
  · rintro x _ _ ⟨rfl, z, rfl, h1, h2, h3, h4, past, h5, h6⟩
    rw [List.nil_append] at h6
    refine .pure ⟨rfl, ?_, le_rfl⟩
    have := I.begin r₀ h.1 (ns := ns) (l := x.flatten) (V := z.vowed) ⟨h.2.1, by simpa [looks, St.core] using h.2.2⟩ h3 h4 fun e f q => by
      rw [List.append_nil] at h5; subst h5; unfold es at h6
      obtain _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | _⟩⟩⟩⟩ := h6
      obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 a1; obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 a2
      obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 a3; obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 a4
      cases e
      exacts [let ⟨v, a, b⟩ := b1 q; ⟨v, a, entry_pair _ _ _ (List.cons.inj b).1 (List.cons.inj (List.cons.inj b).2).1⟩,
        let ⟨v, a, b⟩ := b2 q; ⟨v, a, entry_pair _ _ _ (List.cons.inj b).1 (List.cons.inj (List.cons.inj b).2).1⟩,
        let ⟨v, a, b⟩ := b3 q; ⟨v, a, entry_pair _ _ _ (List.cons.inj b).1 (List.cons.inj (List.cons.inj b).2).1⟩,
        let ⟨v, a, b⟩ := b4 q; ⟨v, a, entry_pair _ _ _ (List.cons.inj b).1 (List.cons.inj (List.cons.inj b).2).1⟩, absurd rfl f]
    simpa only [St.core, h1, h2] using this
theorem tri_passes (hK : Blind K) (I : Inv L (u.core D)) (c v tags) :
    Tri ρ s L u (wire L s.W (.pass c v tags) D) (wire L s.W (.pass c v tags) D) (Done L u 0) := by
  refine Tri.bind (p := op .look) (p' := op .look) tri_look ?_
  rintro _ _ u' ⟨rfl, rfl, e⟩
  subst u'
  have stay : Tri ρ s L u (pure (none, D)) (pure ((none : Option K.face.T), D)) (Done L u 0) := .pure ⟨rfl, I, le_rfl⟩
  rw [looks_get]
  rcases r₀ : u.w.runs[c]? with _ | a
  · exact stay
  dsimp only [Option.map]
  split_ifs
  swap
  · exact stay
  refine Tri.bind (tri_tested a.party .final a.dg (fun _ => []) tags) ?_
  rintro ok _ u' ⟨rfl, e, h⟩
  subst u'
  split_ifs with o
  swap
  · exact stay
  refine .map ((tri_pass hK c v fun a' r l k => ?_).mono ?_)
  · cases r₀.symm.trans r
    have R := I.runs c a r₀
    have := (tests I R.filled (fun _ => (R.kept k).2) (h o)).1
    rwa [World.Tests, if_pos (mem_sdiff.1 (head_mem l)).1] at this
  · rintro _ _ _ ⟨rfl, k, p, rfl⟩
    exact ⟨rfl, I, le_rfl⟩
theorem fill_bare (t : Task G) (r : Common G) : Γ.fill t (bare (Γ.fill t (bare r))) = Γ.fill t (bare r) := rfl
theorem tri_reply (hG : G.Ok) (hP : Plants) (I : Inv L (u.core D)) (hR : u.cr.length < G.R) (c r held sum tags) :
    Tri ρ s L u (wire L s.W (.reply c r held sum tags) D) (wire L s.W (.reply c r held sum tags) D) (Done L u 1) := by
  refine Tri.bind (p := op .look) (p' := op .look) tri_look ?_
  rintro _ _ u' ⟨rfl, rfl, e⟩
  subst u'
  have stay : Tri ρ s L u (pure (none, D)) (pure ((none : Option (Message Γ)), D)) (Done L u 1) := .pure ⟨rfl, I, Nat.le_succ _⟩
  rw [looks_get]
  rcases r₀ : u.w.runs[c]? with _ | a
  · exact stay
  dsimp only [Option.map]
  rcases n₀ : D.nonces c with _ | ns
  · exact stay
  dsimp only
  generalize hr : (if a.party ∈ a.dg.1.old then Γ.fill a.dg.1 (bare { r with nonces := if a.dg.2 = [] then ns else r.nonces })
    else { r with nonces := if a.dg.2 = [] then ns else r.nonces }) = r'
  have R := I.runs c a r₀
  have hn : a.dg.2 = [] → r'.nonces = ns := fun h => by rw [← hr]; split_ifs <;> rfl
  have hf : a.party ∈ a.dg.1.old → Γ.fill a.dg.1 (bare r') = r' := fun h => by rw [← hr, if_pos h]; rfl
  refine iteInduction (motive := fun p => Tri ρ s L u p p _) (fun h => ?_) fun _ => stay
  rcases hw : a.wait with _ | ⟨e, f⟩
  · refine Tri.bind (p := pure _) (p' := pure _) (Q := fun x y u' => x = some (.none, 0) ∧ y = x ∧ u' = u) (.pure ⟨rfl, rfl, rfl⟩) ?_
    rintro _ _ u' ⟨rfl, rfl, e⟩
    subst u'
    refine Tri.bind (Q := fun x y u' => x = none ∧ y = none ∧ u' = u) ?_ ?_
    · unfold Tri; rw [serve_op, serve_op]
      show Cp _ (_ <$> (ofCoins (parties ρ s (.step c r' held _ _) ⟨u.w.runs, u.w.passed, u.own⟩)).serve _ _)
        (_ <$> (ofCoins (plain ρ s (.step c r' held _ _) u.w)).serve _ _)
      simp only [parties, plain, r₀, hw]
      exact Cp.pure ⟨u, rfl, rfl, rfl, rfl, rfl⟩
    · rintro _ _ u' ⟨rfl, rfl, e⟩
      subst u'
      exact .pure ⟨rfl, by simpa using I, Nat.le_succ _⟩
  refine Tri.bind (tri_hear hG I r₀ hw r' sum tags) ?_
  rintro _ _ _ ⟨z, rfl, kz, ⟨rfl, rfl⟩ | ⟨v, y, y', rfl, rfl, H⟩⟩
  · exact .pure ⟨rfl, by simpa only [St.core, kz.1, kz.2.1, kz.2.2] using I, Nat.le_succ _⟩
  dsimp only [Option.bind]
  generalize hD : (if e = some .two ∧ (honest a.dg.1.old).head? = some a.party then a.dg.1.to.elim D fun ρ =>
    { D with seeded := update D.seeded (ρ, earlier ((looks u.w).take c) + 1) (some v.2) } else D) = D'
  let u₁ : St K Γ := { u with toss := z }
  have I₁ : Inv L (u₁.core D) := by simpa only [u₁, St.core, kz.1, kz.2.1, kz.2.2] using I
  have fits (x) : Fits u₁ D D' c ∧ Fits u₁ D { D' with listed := update D'.listed c x } c := by
    suffices h : Fits u₁ D D' c from ⟨h, h.1, fun c' e => (update_of_ne e ..).trans (h.2.1 c' e), h.2.2⟩
    rw [← hD]; split_ifs with q
    swap
    · exact ⟨rfl, fun _ _ => rfl, I.seeded⟩
    rcases e' : a.dg.1.to with _ | h
    · exact ⟨rfl, fun _ _ => rfl, I.seeded⟩
    refine ⟨rfl, fun _ _ => rfl, fun h' k m e j hj => ?_⟩
    by_cases p : (h', k) = (h, earlier ((looks u.w).take c) + 1)
    · cases p
      simp only [Option.elim, update_self, Option.some.injEq] at e
      have := H.seed q.1 q.2 j (by rw [Task.new, e']; exact hj)
      rwa [← earlier_looks, e] at this
    · exact I.seeded h' k m ((update_of_ne p ..).symm.trans e) j hj
  obtain ⟨k, nx, rk, one, -⟩ := R.shape e f hw
  let gv := if e = some .one then if a.party ∈ a.dg.1.new then y + (if a.party ∈ a.dg.1.old then u.own c else 0) else 0 else a.given
  let a' : Run G := { a with dg := (a.dg.1, r' :: a.dg.2), given := gv, wait := some (e, f) }
  let got : Got G := ⟨r'.body, held, gv, if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then v.1.1 else (0, 0, 1, 0),
    if e = some .four then v.1.2 else 0, none⟩
  let p (w : World G) : Mid K.face (Seen G × World G) := w.settle (real ρ s) c a' (f got)
  have eL : parties ρ s (.step c r' held v.1 y) (u₁.left ρ).1.1 = (u₁.left ρ).1.1.run c a.party p := by
    simp only [parties, St.left, u₁, r₀, hw]; rfl
  have eR : plain (F := K.face) ρ s (.step c r' held v.1 y') u.w = logged u.w a.Leads p := by
    simp only [plain, r₀, hw]
    rw [if_pos ⟨fun h => by rw [hn h]; exact R.nonce ns n₀, H.tests⟩]
    have g : gv = if e = some .one then if a.party ∈ a.dg.1.new then y' + ∑ i ∈ a.dg.1.old \ G.C,
        (u.w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else 0 else a.given := by
      simp only [gv]; split_ifs with h1 h2 h3
      exacts [by simpa [h3] using H.given h1 h2, by simpa [h3] using H.given h1 h2, rfl, rfl]
    have cn : got.coin = if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then u.w.coin (e.getD .final) a.dg else (0, 0, 1, 0) := by
      simp only [got]; split_ifs with q
      exacts [(H.coin q).symm, rfl]
    rw [show p = _ from congrArg₂ (fun gv cn (w : World G) => w.settle (real (F := K.face) ρ s) c { a with dg := (a.dg.1, r' :: a.dg.2), given := gv, wait := some (e, f) }
      (f ⟨r'.body, held, gv, cn, if e = some .four then v.1.2 else 0, none⟩)) g cn]
    by_cases q : e = some .four
    · rw [if_pos q, if_pos q, World.four, H.four q]; rfl
    · rw [if_neg q, if_neg q]; rfl
  have nm : nameOf a'.dg = (a.dg.1, ns) := by
    by_cases h : a.dg.2 = []
    · simp [a', nameOf, h, hn h]
    · obtain ⟨ns', e, nm⟩ := R.named h
      cases n₀.symm.trans e
      exact (name_of_rid (rid_cons r' h)).trans nm
  have P : Pre (u₁.core D) c k a' := by
    refine ⟨⟨a, r₀, rfl, rfl, rid_cons r'⟩, nofun, ⟨ns, n₀, nm⟩, fun o => ?_, rk, fun l => ?_, fun e' fin q => ?_⟩
    · exact List.map_cons.trans (congrArg₂ _ (hf o) (R.filled o))
    · have ne : a.dg.2 ≠ [] := fun h => by simp [a', h] at l
      rw [show a'.dg.rid = _ from rid_cons r' ne]
      by_cases o : a.dg.2.length = 1
      · rw [rid_one o]; exact H.past (one.2 o)
      · exact R.past (by simp [a'] at l; omega)
    · by_cases o : a.dg.2 = []
      · obtain ⟨w, h1, h2⟩ := (I₁.runs c a r₀).vows₀ o ns n₀ e' fin q
        exact ⟨w, nm ▸ h1, by rw [← h2]; simp only [a', o, St.core, ← h.1]; rfl⟩
      · obtain ⟨w, h1, h2⟩ := (I₁.runs c a r₀).vows₁ o e' fin q
        rw [name_of_rid (show a'.dg.rid = _ from rid_cons r' o), list_rid (show a'.dg.rid = _ from rid_cons r' o)]
        exact ⟨w, h1, h2⟩
  have hk : a'.kept = none := Option.not_isSome_iff_eq_none.1 fun h => by cases hw.symm.trans (R.kept h).1
  refine tri_step_op (u := u₁) eL eR (draws_settle _ c a' hk (nx.1 got) fun h => (nx.2 h).2 got) ?_
  rintro ⟨m, w⟩ ⟨b, h1, M⟩
  have quiet {D'} (h2 : w.tags.head? = none) (y) (h : Fits u₁ D D' c) := quiet_inv (r := (m, w)) hG I₁ P h1 h2 (h2 ▸ M) y h
  rcases m with _ | m
  · exact .all (fun _ => rfl) fun y => .pure ⟨rfl, quiet (M.quiet rfl) y (fits []).1, Nat.le_succ _⟩
  rcases h2 : w.tags.head? with _ | τ
  · simp only [saidL, saidR, h2]
    exact .all (fun _ => rfl) fun y => .pure ⟨rfl, quiet h2 y (fits _).2, Nat.le_succ _⟩
  simp only [saidL, saidR, h2]
  refine TriS.bind (tri_emit (r := (some m, w)) hG hP I₁ P h1 h2 (h2 ▸ M) hR rfl) ?_
  rintro x _ u' ⟨rfl, h3, h4⟩
  exact .pure ⟨rfl, h4 _ (fits _).2, h3⟩
theorem tri_move (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hS : Shapes) (hN : Nevers) (hP : Plants) (I : Inv L (u.core D))
    (x : Move K.face Γ) (n : ℕ) (hn : ∀ c r h s t, x = .reply c r h s t → n = 1) (hR : u.cr.length + n ≤ G.R) :
    Tri ρ s L u (wire L s.W x D) (wire L s.W x D) (Done L u n) := by
  have up {β : Type} {p p' : Code K.face Γ (β × Desk G)} (h : Tri ρ s L u p p' (Done L u 0)) : Tri ρ s L u p p' (Done L u n) :=
    h.mono fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.trans (by omega)⟩
  cases x with
  | base x => exact up (.map ((tri_base x).mono (by rintro _ _ _ ⟨rfl, k, rfl⟩; exact ⟨rfl, I, le_rfl⟩)))
  | start j t => exact up (tri_start hG hS hN hρ I j t)
  | begin c ns => exact up (tri_begin I c ns)
  | reply c r held sum tags => cases hn _ _ _ _ _ rfl; exact tri_reply hG hP I hR c r held sum tags
  | pass c v tags => exact up (tri_passes hK I c v tags)
  | G x =>
    refine up (.map ((tri_toss (.G x) (by rintro _ _ _ _ ⟨⟩)).mono ?_))
    rintro _ _ _ ⟨rfl, z, rfl, m⟩
    have kz : Tosses.Keeps u.toss z := Tosses.keeps_hash m
    exact ⟨rfl, by simpa only [St.core, kz.1, kz.2.1, kz.2.2] using I, le_rfl⟩
  | key n i j k => exact up (.map ((tri_key n i j k).mono (by rintro _ _ _ ⟨k, rfl⟩; exact ⟨rfl, I, le_rfl⟩)))
theorem tri_all (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hS : Shapes) (hN : Nevers) (hP : Plants) {o : Move K.face Γ → Bool}
    (ho : ∀ c r h s t, o (.reply c r h s t) = true) (p : Prog (Move K.face Γ) Move.Reply β) :
    ∀ n (D : Desk G) (u : St K Γ), p.Calls o n → Inv L (u.core D) → u.cr.length + n ≤ G.R →
      Tri ρ s L u (p.serve (wire L s.W) D) (p.serve (wire L s.W) D) fun a b _ => a = b := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => .pure rfl
  | draw μ k ih => exact fun n D u h I hR => Cp.same μ fun b _ => ih b n D u (h b) I hR
  | ask x k ih =>
    intro n D u h I hR
    refine Tri.bind (tri_move hG hρ hK hS hN hP I x (o x).toNat (by rintro _ _ _ _ _ rfl; rw [ho]; rfl) (by have := h.1; omega)) ?_
    rintro a _ u' ⟨rfl, I', le⟩
    exact ih a.1 _ a.2 u' (h.2 a.1) I' (by have := h.1; omega)
theorem middle (hS : Shapes) (hN : Nevers) (hP : Plants) : Middle := fun G α K ρ Γ L A n q hG hρ hK hA => by
  unfold midGame constants
  erw [LawfulMonad.bind_assoc]
  refine Cp.pr (V := K.V) ((Cp.refl _).bind ?_) _
  rintro s₀ _ rfl
  refine Cp.same _ fun c _ => ?_
  let s : Crs G := { s₀ with W := fun j => nth c (G.point j - 1) }
  refine Cp.bind (Cp.map (f := fun r : K.I × K.σ => (r.1, r.2, ([] : Tossed G))) (f' := fun r : K.I × K.σ => (r.1, r.2, ([] : Tossed G)))
    (Rel₂ := fun a b => a = b ∧ a.2.2 = []) ((Cp.refl K.init).mono ?_)) ?_
  · rintro r _ rfl; exact ⟨rfl, rfl⟩
  rintro ⟨i, k, _⟩ _ ⟨rfl, rfl⟩
  let u : St K Γ := ⟨0, fun _ => none, ⟨[], [], [], []⟩, fun _ => none, .init _, fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none,
    fun _ _ _ => default, k, [], []⟩
  have := (tri_all (s := s) (L := L) hG hρ hK hS hN hP (fun _ _ _ _ _ => rfl) (A (i, s)) n ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩ u (hA.messages _)
    ⟨nofun, fun _ _ => rfl, nofun, nofun, fun _ _ _ _ _ h => absurd rfl h, nofun, nofun, nofun, nofun, nofun, nofun,
      fun a z h => absurd (if_neg fun e => z e.1) h⟩ (by simpa [u] using hA.tosses)).mono (Q' := fun a b _ => a.1 = b.1) fun _ _ _ h => h ▸ rfl
  refine Cp.bind (Tri.map (Q := fun a b _ => a = b) this) ?_
  rintro ⟨a, _⟩ ⟨_, _⟩ ⟨u', rfl, rfl, rfl⟩
  exact Cp.refl _
end MoulinBlock.EngineWire
