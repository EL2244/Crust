import RangeKeys.Proof.HashedLazy
import RangeKeys.Proof.HashedLazyBase
/-! # The forger that reads on demand acts as the forger that draws the tables first -/
noncomputable section
namespace RangeKeys.Hashed.Lazy
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type} (c : Cut G) (F : Pads c) (E : Fin G.f ↪ Party G) {w : ℕ}
  (a : Rho × Mat) (sk : Fin B.n → G.Γ.SK)

abbrev Mid (B : Book G) (X : Full.Dealing G) := Prog (Down X ⊕ Own B) (Two Full.Move.Reply (Own.Ans c))
/-- The two functions are the tables `F`. -/
abbrev fixing : (y : Down X ⊕ Spot c B) → Mid c B X (Two Full.Move.Reply (Spot.Ans c) y) := plug (Sum.elim F.1 F.2)
/-- The state of the forger for lists, with its coins. -/
abbrev Low (B : Book G) (X : Full.Dealing G) :=
  (Lists.State (shown c F B) × Notes (bare G)) × Tab (Full.Point.Ans (G := bare G) (X := bareDealing X))
def lower : (y : Lists.Move (shown c F B) (bareDealing X)) → Low c F B X → Prog (Down X) Full.Move.Reply (y.Reply × Low c F B X) :=
  Law.nest (Lists.plays (G := bare G) E a fun _ => ()) (keeps Full.Point.law)
def beneath : (y : Lists.Move (shown c F B) (bareDealing X) ⊕ Own B) → Low c F B X →
    Mid c B X (Two Lists.Move.Reply (Own.Ans c) y × Low c F B X) := Quantum.beside (lower c F E a)
def seen (u : Held B X) (ps : Set (Fin G.U × ℕ)) : Low c F B X :=
  ((⟨fun κ => (u.opened κ).map fun x => B.mark κ x.1.bad, u.steps, ps⟩, u.notes), u.coins)
structure Sure (u : Held B X) : Prop where
  sure : ∀ L : Inner B, Inv (G := L.on) a (u.steps L).1
  sound : ∀ κ x, u.opened κ = some x → x.1.Sound
theorem acts_keeps (x : Move B X) {u : Held B X} (h : Sure a u) : Leaves (fun r => Sure a r.2) (acts c E a sk x u) := by
  cases x with
  | hash | commit | draw | name => exact RangeKeys.leaves_map _ fun _ => h
  | «open» x =>
    refine leaves_any _ fun _ => leaves_any _ fun d => ?_
    show Sure a { u with toFront := u.begin (B.index d) x }
    unfold Front.begin; split
    · rename_i z
      refine ⟨h.sure, fun κ y e => ?_⟩
      by_cases q : κ = B.index d
      · subst q; obtain rfl : x = y := by simpa using e
        exact z.2.1
      · exact h.sound κ y (by simpa [q] using e)
    · exact ⟨h.sure, h.sound⟩
  | turn κ S t =>
    simp only [acts]; split
    · refine RangeKeys.leaves_bind (leaves_via (leaves_serve (playTurn_inv (G := bare G) (B.inner κ S) E a κ u.notes
        (h.sure _) t) (keeps Full.Point.law) u.coins) (pass c)) fun r hr => ⟨fun L => ?_, h.sound⟩
      by_cases q : L = B.inner κ S
      · subst q; simpa using hr
      · simpa [update_of_ne q] using h.sure L
    · exact h
  | vouch κ i pk =>
    simp only [acts]; split
    · split
      · exact RangeKeys.leaves_bind (P := fun y => y.2.opened = u.opened) (leaves_any _ fun _ => RangeKeys.leaves_map _ fun _ => rfl)
          fun y e => ⟨h.sure, fun κ x o => h.sound κ x (e ▸ o)⟩
      · exact h
    · exact h
  | other j x pk terms =>
    simp only [acts]; split
    · exact RangeKeys.leaves_bind (P := fun y => y.2.opened = u.opened) (leaves_any _ fun _ => RangeKeys.leaves_map _ fun _ => rfl)
        fun y e => ⟨h.sure, fun κ x o => h.sound κ x (e ▸ o)⟩
    · exact h
  | sign j m => simp only [acts]; split; exacts [RangeKeys.leaves_map _ fun _ => h, h]

/-! ## One move -/
def midH (p : P α) : Mid c B X α := p.via fun x => call (Sum.inl (Full.Move.base (.hash x)))
theorem passH_fixing (p : P α) : (passH c p : Reader c B X α).via (fixing c F) = midH c p := by rw [passH, Common.via_via]; rfl
theorem lowH_beneath (p : P α) (t) : (lowH c F p : Lower c F B X α).serve (beneath c F E a) t = (·, t) <$> midH c p := by
  rw [lowH, serve_via, midH, ← serve_still]; rfl
theorem answers_fixing (x : Name B) : (answers c x : Reader c B X Dig).via (fixing c F) = digestAt c F x <$> call (Sum.inr x) := by
  cases x <;> rfl
theorem up_eq {Q Z : Type} {R : Q → Type} {V : Z → Type} (p : Prog Q R α) :
    (Quantum.up p : Prog (Q ⊕ Z) (Two R V) α) = p.via fun x => call (Sum.inl x) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := Two R V) (.inl x)) (funext ih)
theorem signs_both (u : Held B X) (ps j x pk terms o) :
    (signs (fun y => answer c F (.list y)) (fun j m => lowH c F (G.Γ.sign (sk j) m)) u.toFront j x pk terms o).serve
      (beneath (X := X) c F E a) (seen c F u ps) = (fun r => ((r.1, r.2.toFront), seen c F r.2 ps)) <$>
      (((fun y => (y.1, { u with toFront := y.2 })) <$> signs (fun y => answers c (.list y)) (fun j m => passH c (G.Γ.sign (sk j) m))
        u.toFront j x pk terms o : Reader c B X _).via (fixing c F)) := by
  refine congrArg (Prog.ask _) (funext fun r => ?_)
  show Prog.serve _ (_ <$> lowH c F (G.Γ.sign (sk j) (B.str (digestAt c F (.list x) r) pk terms))) _ =
    _ <$> Prog.via _ (_ <$> _ <$> (passH c (G.Γ.sign (sk j) (B.str (digestAt c F (.list x) r) pk terms)) : Reader c B X _))
  rw [serve_map, lowH_beneath]
  simp only [Common.via_map, passH_fixing, Functor.map_map]; rfl
theorem beneath_sign (i m) (t : Low c F B X) : beneath c F E a (.inl (.sign i m : Lists.Move (shown c F B) _)) t =
    pure (if t.1.1.MaySign i m then some () else none, t) := by
  simp only [beneath, Quantum.beside, lower, Law.nest, Lists.plays]; split <;> rfl
variable {E}
theorem move_eq (h : B.Fit E w) (x : Move B X) {u : Held B X} (g : Sure a u) (ps) : ∃ ps',
    (plays c F sk x u.toFront).serve (beneath c F E a) (seen c F u ps) =
      (fun r => ((r.1, r.2.toFront), seen c F r.2 ps')) <$> (acts c E a sk x u).via (fixing c F) := by
  cases x with
  | hash => exact ⟨ps, rfl⟩
  | commit | draw => exact ⟨ps, by with_unfolding_all rfl⟩
  | name x => exact ⟨ps, by cases x <;> rfl⟩
  | «open» x =>
    refine ⟨ps, congrArg (Prog.ask _) (funext fun r => congrArg (Prog.ask _) (funext fun r' => ?_))⟩
    have e := places_answer (B := B) c F x.1 x.2 r r'
    generalize hκ : B.index (digestAt (B := B) c F (.session (digestAt c F (.list (.inl x.1)) r, x.2)) r') = κ at e
    show Prog.serve _ (if x.1.Sound then (·, u.begin (B.index _) x) <$> send c F (.open (B.index _) (B.mark (B.index _) x.1.bad))
      else pure ((), u.toFront)) _ = pure (((), u.begin (B.index (digestAt (B := B) c F (.session (digestAt c F (.list (.inl x.1)) r, x.2)) r')) x),
        seen c F { u with toFront := u.begin (B.index (digestAt (B := B) c F (.session (digestAt c F (.list (.inl x.1)) r, x.2)) r')) x } ps)
    rw [hκ]; split
    · rename_i z
      show (pure (((), u.begin κ x), (((seen c F u ps).1.1.begin κ (B.mark κ x.1.bad), u.notes), u.coins)) : Mid c B X _) = _
      congr 4
      have n : #{k | (seen c F u ps).1.1.opened k ≠ none} = #{k | u.opened k ≠ none} := congrArg _ (filter_congr fun k _ => by simp [seen])
      unfold Lists.State.begin Front.begin
      by_cases q : u.opened κ = none ∧ x.1.Sound ∧ #{k | u.opened k ≠ none} < B.most
      · rw [if_pos q, if_pos ⟨by simp [seen, q.1], by rw [← e], mark_sound κ z.1, n ▸ q.2.2⟩]
        simp only [seen]; congr 1; funext k
        by_cases d : k = κ
        · subst d; simp
        · simp [d]
      · rw [if_neg q, if_neg fun y => q ⟨by simpa [seen] using y.1, z, n ▸ y.2.2.2⟩]; rfl
    · rename_i z
      rw [Front.begin, if_neg fun y => z y.2.1]; rfl
  | turn κ S t =>
    have e : (seen c F u ps).1.1.opened κ = some (B.mark κ S) ↔ (u.opened κ).map (·.1.bad) = some S := by
      cases o : u.opened κ with
      | none => simp [seen, o]
      | some x => simpa [seen, o] using ⟨fun y => (mark_inj y).2, fun y => y ▸ rfl⟩
    by_cases o : (u.opened κ).map (·.1.bad) = some S
    · refine ⟨ps ∪ {x | x.1 = κ ∧ t.Passes (u.steps (B.inner κ S)).1 κ x.2}, ((serve_map ..).trans (congrArg _ (serve_call ..))).trans ?_⟩
      have pt : playTurn (G := bare G) (Y := shown c F B) (B.mark κ S) E a κ ((seen c F u ps).1.1.steps (B.mark κ S)) (seen c F u ps).1.2 t =
          playTurn (G := bare G) (B.inner κ S) E a κ (u.steps (B.inner κ S)) u.notes t := playTurn_named (G := bare G) _ _ _ _ _ _ _ _ _
      simp only [acts, beneath, Quantum.beside, lower, Law.nest, Lists.plays]
      rw [if_pos o, if_pos (e.2 o)]
      erw [pt, serve_map (keeps _)]
      simp only [up_eq, Common.via_map, Functor.map_map, Common.via_via]
      refine congr (congrArg _ (funext fun y => ?_)) rfl
      simp only [seen, Lists.State.after]; congr
    · refine ⟨ps, ((serve_map ..).trans (congrArg _ (serve_call ..))).trans ?_⟩
      simp only [acts, beneath, Quantum.beside, lower, Law.nest, Lists.plays]
      rw [if_neg o, if_neg fun y => o (e.1 y)]; rfl
  | vouch κ i pk =>
    refine ⟨ps, ?_⟩
    rcases e : (u.opened κ).bind fun x => (x.1.1 i).map (x, ·) with _ | ⟨x, j⟩ <;> simp only [plays, acts, e]
    · rfl
    · obtain ⟨y, y1, y2⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, hj, z⟩ := Option.map_eq_some_iff.1 y2
      obtain rfl : y = x := congrArg Prod.fst z
      have m := may_iff c F a h (s := ⟨⟨u.opened, []⟩, u.steps, ps, False⟩) ⟨g.sure, g.sound, nofun⟩ y1 i _ hj pk
      simp only [send, serve_seq, serve_call, beneath_sign, pure_bind]
      by_cases v : (seen c F u ps).1.1.MaySign i (pk.encode ++ B.code (B.mark κ y.1.bad))
      · rw [if_pos v, if_pos (m.1 v)]; exact signs_both ..
      · rw [if_neg v, if_neg fun z => v (m.2 z)]; rfl
  | other j x pk terms =>
    refine ⟨ps, ?_⟩
    simp only [plays, acts]; split
    exacts [signs_both .., rfl]
  | sign j m =>
    refine ⟨ps, ?_⟩
    simp only [plays, acts]; split
    · rw [serve_map, lowH_beneath]
      simp only [Common.via_map, passH_fixing, Functor.map_map]
    · rfl
theorem serve_eq (h : B.Fit E w) (p : Prog (Move B X) Move.Reply α) {u : Held B X} (g : Sure a u) (ps) :
    (·.1.1) <$> (p.serve (plays c F sk) u.toFront).serve (beneath c F E a) (seen c F u ps) =
      Prod.fst <$> (p.serve (acts c E a sk) u).via (fixing c F) := by
  induction p using Prog.induction_do generalizing u ps with
  | hp x => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, Common.via_bind, via_sample, ih _ g]
  | hc x k ih =>
    obtain ⟨ps', e⟩ := move_eq c F a sk h x g ps
    simp only [serve_seq, serve_call, e, bind_map_left, _root_.map_bind, Common.via_bind]
    exact bind_leaves (leaves_via (acts_keeps c E a sk x g) _) fun r z => ih _ z ps'

/-! ## The whole run -/
theorem aside_map {Q Z β : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : α → β) (p : Prog (Q ⊕ Z) (Two R V) α) :
    aside ν (f <$> p) = f <$> aside ν p := by simp only [aside, serve_map, Functor.map_map]
def output (f : Forgery B) : RangeKeys.Forgery (bare (bare G)) := ⟨f.pk, [], f.who, fun _ => (), f.msg, f.sigs⟩
variable (E) in
def body (𝒜 : Adversary B X) : Reader c B X (RangeKeys.Forgery (bare (bare G))) := do
  let k ← each B.n fun _ => passH c G.Γ.keygen
  (fun y => output y.1) <$> (𝒜 (a, fun j => (k j).1)).serve (acts c E a fun j => (k j).2) .empty
theorem fixed_eq (h : B.Fit E w) (𝒜 : Adversary B X) (i) :
    toFixed c F E 𝒜 i = aside (Own.law c) ((body c E i.1 𝒜).via (fixing c F)) := by
  let out (f : Lists.Forgery (shown c F B)) : RangeKeys.Forgery (bare (bare G)) := ⟨f.pk, [], f.who, fun _ => (), f.msg, f.sigs⟩
  have e1 : toFixed c F E 𝒜 i = (fun y => out y.1) <$>
      (aside (Own.law c) (playing c F i.1 𝒜)).serve (lower c F E i.1) (seen c F .empty ∅) := by
    show aside Full.Point.law ((each G.N fun _ => Lists.lowH (G := bare G) (X := bareDealing X) (bare G).Γ.keygen) >>= _) = _
    rw [show (each G.N fun _ => Lists.lowH (G := bare G) (X := bareDealing X) (bare G).Γ.keygen) = pure fun _ => ((), ())
      from each_pure _, pure_bind, bind_pure_comp, aside_map, aside, serve_serve_pair]
    simp only [Functor.map_map]; rfl
  rw [e1, Quantum.aside_serve, ← aside_map]
  refine congrArg _ ?_
  have k1 : (each B.n fun _ => lowH (B := B) (X := X) c F G.Γ.keygen) = lowH c F (each B.n fun _ => G.Γ.keygen) := (via_each ..).symm
  have k2 : (each B.n fun _ => passH (B := B) (X := X) c G.Γ.keygen) = passH c (each B.n fun _ => G.Γ.keygen) := (via_each ..).symm
  show _ <$> Prog.serve (beneath c F E i.1) _ _ = _
  simp only [playing, body, k1, k2, serve_seq, lowH_beneath, bind_map_left, _root_.map_bind, Common.via_bind, passH_fixing,
    Common.via_map, serve_pure, map_pure, bind_pure_comp]
  refine congrArg _ (funext fun k => ?_)
  have := congrArg (output <$> ·) (serve_eq c F i.1 (fun j => (k j).2) h (𝒜 (i.1, fun j => (k j).1)) (u := .empty)
    ⟨fun _ => inv_empty, nofun⟩ ∅)
  simp only [Functor.map_map] at this
  exact (congrArg _ (serve_map ..)).trans ((Functor.map_map ..).trans this)
theorem late_same (h : B.Fit E w) (𝒜 : Adversary B X) (i) :
    (toLate c E 𝒜 i).Same (sample (unif (Pads c)) >>= fun F => toFixed c F E 𝒜 i) := by
  have e : Spot.law c (B := B) = Quantum.both (Own.law c) fun _ => unif (Bits G) := funext fun z => by cases z <;> rfl
  have b : toLate c E 𝒜 i = aside (Spot.law c) (body c E i.1 𝒜) := by simp only [toLate, body, bind_pure_comp]; rfl
  rw [b, e]
  refine (whole (V := fun _ => Bits G) (Own.law c) _).trans (Prog.Same.trans (.of_eq ?_)
    (Prog.Same.sample_unif_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _))
  refine congrArg (Prog.draw _) (funext fun g => Eq.symm ((fixed_eq c (Equiv.sumArrowEquivProdArrow _ _ _ g) h 𝒜 i).trans ?_))
  exact congrArg (fun g => aside (Own.law c) ((body c E i.1 𝒜).via (plug g))) (funext fun z => by cases z <;> rfl)
end RangeKeys.Hashed.Lazy
