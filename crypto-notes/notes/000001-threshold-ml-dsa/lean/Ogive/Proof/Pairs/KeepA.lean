import Ogive.Proof.Pairs.KeepCallBase
import Ogive.Proof.Pairs.BaseReal
/-! # Flags and Call at a party of A -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ₀ ℓ : Trace slots Γ}
  {σ : State slots Γ} {t₀ t : Shadow (.pairs slots) Γ} {σ₀ : Pairs.State slots Γ}
section
variable (I : Inv a s rest g v ℓ₀ σ t₀) {i pid P x} (e : (σ.keepers i).pools pid = some P) (n : ¬ InB i) (z : P.more.string = some x)
  {d₁ : Hash} {r : Ask (.pairs slots) Γ} {l : List Attempt} (eS : P.S = r.S) (ep : pid = r.pid)
include I e n z eS ep
omit ep in
theorem bodiesA_steady {d coin w} (places : List Place) (m used out c) (h : Track a s rest g v ℓ₀ σ t₀ ℓ t) (cd : c.d = d)
    (C : Coined a s rest g ℓ d d₁ r l coin) (home : Has ℓ (.home d pid P.S)) (picks : ∀ y ∈ places, pickAt a s rest g d₁ r l coin y.1 = some y.2) :
    Steady a s g v (bodiesA a.2 rest pid P.S P.p x w places m used out c t) ℓ fun y ℓ' =>
      Track a s rest g v ℓ₀ σ t₀ ℓ' y.2 ∧ ℓ ⊆ ℓ' ∧ y.1.2.coin = c.coin ∧ y.1.2.d = c.d := by
  obtain ⟨p, cp, -⟩ := I.pools.pool i pid P e
  have b : groupOf P.p ≠ hidden Γ := fun m => n (cp ▸ (seated_inB p.1).2 m)
  have q {pid'} : Askable (onF (slots := slots) (.pool (P.S.group (groupOf P.p)) pid')) := askable_pool p.1 b
  induction places generalizing m used out c ℓ t with
  | nil => exact ⟨h, List.Subset.refl _, rfl, rfl⟩
  | cons y places ih =>
    subst cd
    rw [bodiesA]
    refine tri_codeBind.2 (h.run (noDraw_tested _ _ _ _ _ _) (wide_askable.tested q ..) fun t₁ ℓ₁ h₁ i₁ _ => ?_)
    have w : Witness a s rest g v ℓ₁ σ t₀ (.mark (.bit c.d y.1 (eval g (tested P.S a.2 (fun _ => rest) (groupOf P.p) y.2.1 y.2.2.c)).1)) :=
      ⟨d₁, r, l, coin, y.2, C.mono i₁, picks y (.head _), by rw [flagA, ne_iff_succ.1 b, eS]⟩
    revert w
    generalize eval g (tested P.S a.2 (fun _ => rest) (groupOf P.p) y.2.1 y.2.2.c) = f
    obtain ⟨flag, z'⟩ := f
    intro w
    dsimp only at w ⊢
    refine tri_codeBind.2 (h₁.op (.bit ..) w (h₁.bit I w) fun h₂ => tri_codeBind.2 (h₂.run (noDraw_H _) (wide_askable.H trivial) fun t₃ ℓ₃ h₃ i₃ _ => ?_))
    have i₃' : ℓ ⊆ ℓ₃ := fun _ m => i₃ (.tail _ (i₁ m))
    refine tri_codeBind.2 (h₃.via I e n z (i₃' home) (.inr (.inr (i₃ (.head _)))) fun key ℓ₄ h₄ i₄ => ?_)
    refine tri_codeBind.2 (h₄.run (noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_H _) (.bind (wide_askable.keys q ..) fun _ => wide_askable.H trivial)
      fun t₅ ℓ₅ h₅ i₅ _ => tri_codeBind.2 (h₅.run (noDraw_H _) (wide_askable.H trivial) fun t₆ ℓ₆ h₆ i₆ _ => ?_))
    refine tri_codeBind.2 (h₆.run (noDraw_ite (noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_H _) (noDraw_bind trivial fun _ => noDraw_H _))
      (.ite (fun _ => .bind (wide_askable.keys q ..) fun _ => wide_askable.H trivial) fun _ => .bind (.pure _) fun _ => wide_askable.H trivial) fun t₇ ℓ₇ h₇ i₇ _ => ?_)
    have i₇' : ℓ ⊆ ℓ₇ := fun _ m => i₇ (i₆ (i₅ (i₄ (i₃' m))))
    refine Tri.mono (ih _ _ _ _ h₇ ?_ (C.mono i₇') (i₇' home) fun y m => picks y (.tail _ m)) fun y ℓ' k => ?_
    exacts [rfl, ⟨k.1, fun _ m => k.2.1 (i₇' m), k.2.2⟩]
theorem enterA_steady {c₀ coin} (h : Track a s rest g v ℓ₀ σ t₀ ℓ t) (L : Listing a s rest g ℓ d₁ r l) (seat : Has ℓ (.seat pid P.S))
    (old : ∀ c, c₀ = some c → Coined a s rest g ℓ c.d d₁ r l c.coin ∧ Has ℓ (.home c.d r.pid r.S) ∧ c.coin (hidden Γ + 1) = pieceA g d₁ r) :
    Steady a s g v ((enterA pid P.S P.p x d₁ c₀ coin).run t) ℓ fun y ℓ' => Track a s rest g v ℓ₀ σ t₀ ℓ' y.2 ∧ ∀ first c, y.1 = some (first, c) →
      (Coined a s rest g ℓ' c.d d₁ r l c.coin ∧ Has ℓ' (.home c.d r.pid r.S) ∧ c.coin (hidden Γ + 1) = pieceA g d₁ r) ∧ ∀ c', c₀ = some c' → c = c' := by
  obtain ⟨p, cp, -⟩ := I.pools.pool i pid P e
  have b : groupOf P.p ≠ hidden Γ := fun m => n (cp ▸ (seated_inB p.1).2 m)
  have q : Askable (onF (slots := slots) (.pool (P.S.group (groupOf P.p)) pid)) := askable_pool p.1 b
  rcases c₀ with _ | c₀ <;> rcases coin with _ | coin
  · exact ⟨h, nofun⟩
  · rw [enterA]
    refine tri_liftBind.2 (h.run (noDraw_coinOf _ _ _ _) (wide_askable.coinOf q _) fun t₁ ℓ₁ h₁ i₁ _ => tri_test.2 ⟨fun _ => ⟨h₁, nofun⟩, fun k => ?_⟩)
    have k : coin (hidden Γ + 1) = pieceA g d₁ r := by rw [pieceA, ← ep, ← eS, ← ne_iff_succ.1 b]; exact k
    refine tri_lift.2 (tri_codeBind.2 (h₁.run (noDraw_H _) (wide_askable.H trivial) fun t₂ ℓ₂ h₂ i₂ j => ?_))
    have C : Coined a s rest g ℓ₂ (eval g (H (.opened d₁ coin))) d₁ r l coin := ⟨L.mono fun _ m => i₂ (i₁ m), j _ (.head _), rfl⟩
    have w : Witness a s rest g v ℓ₂ σ t₀ (.mark (.home (eval g (H (.opened d₁ coin))) pid P.S)) := ⟨d₁, r, l, ep.symm, eS.symm, .inr ⟨coin, C⟩⟩
    refine tri_codeBind.2 (h₂.op (.home ..) w (h₂.home I (i₂ (i₁ seat)) w) fun h₃ => ?_)
    have w' := fun ℓ' (i : ℓ₂ ⊆ ℓ') => (⟨d₁, r, l, coin, C.mono i, (decide_eq_true k).symm⟩ :
      Witness a s rest g v ℓ' σ t₀ (.mark (.side (eval g (H (.opened d₁ coin))) true)))
    refine tri_codeBind.2 (h₃.op (.side ..) (w' _ (List.subset_cons_self _ _)) (h₃.side I (w' _ (List.subset_cons_self _ _))) fun h₄ => ?_)
    refine tri_codeBind.2 (h₄.run (noDraw_stream _ _ _ _) (wide_askable.stream q _) fun t₅ ℓ₅ h₅ i₅ _ => ?_)
    refine tri_codeBind.2 (h₅.via I e n z (i₅ (.tail _ (.head _))) (.inr (.inr (i₅ (.head _)))) fun key ℓ₆ h₆ i₆ => ?_)
    refine tri_codeBind.2 (h₆.run (noDraw_begin _ _ _ _) (wide_askable.begin q _) fun t₇ ℓ₇ h₇ i₇ _ => ⟨h₇, fun first c y => ?_⟩)
    cases y
    exact ⟨⟨C.mono fun _ m => i₇ (i₆ (i₅ (.tail _ (.tail _ m)))), ep ▸ eS ▸ i₇ (i₆ (i₅ (.tail _ (.head _)))), k⟩, nofun⟩
  · exact ⟨h, fun _ c y => by cases y; exact ⟨old _ rfl, fun _ y => by cases y; rfl⟩⟩
  · exact ⟨h, nofun⟩
end
variable (sol : Solves g v) (G : Good a s g v σ₀ (σ, t) ℓ) (cl : Clean ℓ g v) (key : σ.key = some rest) {i : Γ.Party} (n : ¬ InB i)
include G key n
theorem group_A {pid P} (e : (σ.keepers i).pools pid = some P) : groupOf P.p ≠ hidden Γ :=
  let ⟨p, cp, _⟩ := (G.inv rest key).pools.pool i pid P e; fun m => n (cp ▸ (seated_inB p.1).2 m)
theorem pieces_A {pid P} (e : (σ.keepers i).pools pid = some P) : piecesOf Γ s rest (groupOf P.p) = rest := update_of_ne (group_A G key n e) ..
include cl
theorem flagsA_good (d₁ start m coin) : Steady a s g v (flagsA a.2 (sumOf a s rest) rest i (σ.keepers i) d₁ start m coin t) ℓ fun r ℓ' =>
    Good a s g v { σ₀ with keepers := update σ₀.keepers i (r.1.2.map (After.read v)) } ({ σ with keepers := update σ.keepers i r.1.2 }, r.2) ℓ' := by
  have I := G.inv rest key
  have h₀ : Track a s rest g v ℓ σ t ℓ t := .start cl G.table
  have shut {ℓ' t'} (h : Track a s rest g v ℓ σ t ℓ' t') := (h.shut (α := Unit) (i := i) (d := d₁) G cl key rfl).2
  refine tri_orElse.2 (tri_need.2 ⟨fun _ => shut h₀, fun l e => tri_need.2 ⟨fun _ => shut h₀, fun P e' => tri_test.2 ⟨fun _ => shut h₀, fun z => ?_⟩⟩⟩)
  obtain ⟨r, j, L, h₁, mu, -, -, -, str⟩ := I.lists.held i d₁ l e
  obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (str P e')
  obtain ⟨p, -⟩ := I.pools.pool i _ P e'
  have eS : P.S = r.S := p.unique cl (h₁ ▸ L.pool)
  have q : Askable (onF (slots := slots) (.pool (P.S.group (groupOf P.p)) l.pid)) := askable_pool p.1 (group_A G key n e')
  simp only [ex, Option.getD_some]
  refine tri_liftBind.2 (h₀.seated I e' fun ℓ₁ k₁ i₁ seat => tri_optionBind.2 ((enterA_steady I e' n ex eS h₁ k₁ (L.mono i₁) seat fun c ec => ?_).mono ?_))
  · obtain ⟨c₁, c₂, c₃, -⟩ := I.chains.chain i d₁ l c r e ec j
    exact ⟨c₁.mono i₁, i₁ c₂, c₃ n⟩
  rintro ⟨_ | ⟨first, c⟩, t₂⟩ ℓ₂ ⟨k₂, o⟩
  · exact shut k₂
  obtain ⟨⟨C, home, κ⟩, old⟩ := o first c rfl
  refine tri_lift.2 (tri_codeBind.2 (k₂.run (noDraw_picks _ _ _ _ _ _ _) (wide_askable.picks (fun _ _ _ => trivial) ..) fun t₃ ℓ₃ k₃ i₃ _ => ?_))
  refine tri_codeBind.2 (k₃.run (noDraw_filled _ _ _ _ _ _ _) (wide_askable.filled q ..) fun t₄ ℓ₄ k₄ i₄ _ => ?_)
  have i₄' : ℓ₂ ⊆ ℓ₄ := fun _ m => i₄ (i₃ m)
  refine tri_codeBind.2 ((bodiesA_steady I e' n ex eS _ _ _ _ _ k₄ rfl (C.mono i₄') (h₁ ▸ eS ▸ i₄' home) fun y w => ?_).mono ?_)
  · rw [eval_picks, List.mem_filterMap] at w
    obtain ⟨k, -, w⟩ := w
    obtain ⟨u, w', rfl⟩ := Option.map_eq_some_iff.1 w
    rw [pickAt, eval_pick, ← mu]; rw [eval_pick] at w'; exact w'
  rintro ⟨⟨out, c'⟩, t₅⟩ ℓ₅ ⟨k₅, i₅, e₁, e₂⟩
  have blank := I.chains.blank i d₁ l e (.inr n)
  refine k₅.good G cl key ⟨by simp only [Option.elim_some, setList], by simp only [Option.elim_some, setList]⟩
    (.one (m := .onList d₁ l { l.more with chain := some { c' with done := start + m } }) e ⟨⟨rfl, rfl, rfl⟩, fun _ => blank, fun c₁ r' y j' => ?_, fun c₁ y => ?_⟩) rfl
  · cases y
    obtain ⟨-, -, -, -, ⟨l', L', -⟩, -⟩ := I.lists.entry _ j'
    obtain ⟨rfl, -⟩ := L'.unique cl L
    dsimp only at e₁ e₂ ⊢
    rw [e₁, e₂]
    exact ⟨C.mono fun _ m => i₅ (i₄' m), i₅ (i₄' home), fun _ => κ, fun b => (n b).elim⟩
  · cases old c₁ y
    refine ⟨_, rfl, e₂, ?_, fun u y => by rw [blank.1] at y; cases y⟩
    have := z.1; rw [y] at this
    exact this ▸ Nat.le_add_right _ _
omit cl in
theorem still_flagsA (d₁ start m coin) : Still (flagsA a.2 (sumOf a s rest) rest i (σ.keepers i) d₁ start m coin) := by
  have w := fun S : Seats slots Γ => reach_noCommit S
  have e : ∀ z, answers a.2 s g v (.pub z) = g z := fun _ => rfl
  refine And.left (b := _) (Grows.orElse (ans := answers a.2 s g v) (G := g) (W := NoCommit) <| .need fun l _ => .need fun P e' => .step (.pure _) fun _ =>
    .step (.lift (Reach.seated ..)) fun _ => .step ((w _).enterA e _ _ (group_A G key n e') ..) fun _ => .lift <|
    .bind (.run e (noDraw_picks _ _ _ _ _ _ _) (wide_noCommit.picks (fun _ _ _ => trivial) ..)) fun _ =>
    .bind (.run e (noDraw_filled _ _ _ _ _ _ _) (wide_noCommit.filled trivial ..)) fun _ => .bind ((w _).bodiesA e _ _ _ _ _ (group_A G key n e') ..) fun _ => .pure _)
include sol
theorem flagsA_ends (d₁ start m coin) : Steady a s g v (flagsA a.2 (sumOf a s rest) rest i (σ.keepers i) d₁ start m coin t) ℓ
    (Ends a s g v σ₀ σ i (eval g (flags a.2 (vector a.2 (piecesOf Γ s rest)) (piecesOf Γ s rest) (σ₀.keepers i) d₁ start m coin))) := by
  have k₀ : σ₀.keepers i = (σ.keepers i).map (After.read v) := by rw [G.read]; rfl
  have u : vector a.2 (piecesOf Γ s rest) = sumOf a s rest := by
    rw [vector, sumOf, ← image_add, piecesOf]
    generalize hidden Γ = c
    fin_cases c <;> simp [Fin.sum_univ_two, add_comm]
  refine ((flagsA_good G cl key n d₁ start m coin).add (Tri.exact (still_flagsA G key n d₁ start m coin t))).mono fun r ℓ' h => ⟨?_, h.1⟩
  rw [u, k₀, h.2.1]
  exact (sol.agrees a.2 s).flagsA rest t _ _ i _ d₁ start m coin (fun _ _ _ e => pieces_A G key n e) fun l e => (G.inv rest key).chains.blank i d₁ l e (.inr n)
omit sol in
theorem callA_ends (d₁ m value) : Steady a s g v (run (callA a.2 rest (σ.keepers i) d₁ m value) t) ℓ
    (Ends a s g v σ₀ σ i (eval g (Pairs.call a.2 (piecesOf Γ s rest) (σ₀.keepers i) d₁ m value))) := by
  have I := G.inv rest key
  have k₀ : σ₀.keepers i = (σ.keepers i).map (After.read v) := by rw [G.read]; rfl
  have leaves : Leaves (fun y => y.2 = (σ.keepers i).setList d₁ none ∨ ∃ l, (σ.keepers i).lists d₁ = some l ∧
      y.2 = ((σ.keepers i).setList d₁ none).release (l.places.drop (m + 1))) (callA a.2 rest (σ.keepers i) d₁ m value) :=
    Post.orElse (L := .prog) (.inl rfl) <| Post.need fun l e => Post.need fun _ _ => Post.skip fun _ => Post.skip fun _ => Post.skip fun _ =>
      (Post.prog.option).pure (.inr ⟨l, e, rfl⟩)
  have still : NoDraw (callA a.2 rest (σ.keepers i) d₁ m value) :=
    noDraw_orElse <| noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ =>
      noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_up (noDraw_tested _ _ _ _ _ _)) fun _ => trivial
  refine (Track.start (a := a) (s := s) (rest := rest) (σ := σ) cl G.table).run still
    (askable_callA n (fun pid P e => let ⟨p, c, _⟩ := I.pools.pool i pid P e; ⟨p.1, c⟩) ..) fun t' ℓ' h _ _ => ⟨?_, ?_⟩
  · rw [k₀, callA_real a.2 _ v rest _ d₁ m value (fun _ _ _ e => pieces_A G key n e) fun l e =>
      let ⟨b₁, b₂, b₃⟩ := I.chains.blank i d₁ l e (.inr n); After.read_plain v b₁ b₂ b₃, eval_map]
  · have key' {α} {W : α → Prop} {p : Pairs.Code slots Γ α} (h : Leaves W p) : W (eval g p) := by
      induction p with
      | ret _ => exact h
      | draw _ _ ih => exact ih _ (h _)
      | ask _ _ ih => exact ih _ (h _)
    rcases key' leaves with y | ⟨l, e, y⟩ <;> dsimp only <;> rw [y]
    · exact (h.shut (α := Unit) (i := i) (d := d₁) G cl key rfl).2
    · exact h.good G cl key ⟨by simp only [setList, release], by simp only [setList, release]⟩
        (.one (m := .close d₁ l (m + 1)) e ⟨Nat.le_add_left _ _, fun b => (n b).elim⟩) rfl
omit sol G cl key n
theorem keepsA : KeepsA := by
  rintro slots Γ a s g v sol (z | m) σ₀ ⟨σ, t⟩ ℓ b G cl
  · exact b.elim
  cases m with
  | flags i d₁ start n coin => exact stays_keyed G (fun rest => if_neg b) fun rest key => flagsA_ends sol G cl key b d₁ start n coin
  | call i d₁ n value => exact stays_keyed G (fun rest => if_neg b) fun rest key => callA_ends G cl key b d₁ n value
  | _ => exact b.elim
end Ogive.Pairs.Sym
