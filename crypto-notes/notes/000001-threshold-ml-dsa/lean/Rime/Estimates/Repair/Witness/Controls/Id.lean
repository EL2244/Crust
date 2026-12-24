import Rime.Estimates.Repair.Witness.Controls.KeyLoad
noncomputable section
namespace Rime.Estimates.Repair.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live
open Rime.Live (Goes Toy toySeed p0 e4 mem_parts b_one)
open Rime.Estimates.Live (Good rowW sess0 sess_support)
section
variable {Z α β : Type} {V : Z → Type}
def Yields (Q : α → Prop) : Prog Z V α → Prop
  | .ret a => Q a | .draw _ k => ∀ b, Yields Q (k b) | .ask _ k => ∀ v, Yields Q (k v)
theorem Yields.mem {Q : α → Prop} {p : Prog Z V α} (h : Yields Q p) (g : (z : Z) → V z) {a} (ha : a ∈ (fixed g p).support) : Q a := by
  induction p with
  | ret b => exact (PMF.mem_support_pure_iff _ _).1 ha ▸ h
  | draw q k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) hb
  | ask z k ih => exact ih _ (h _) ha
theorem Yields.bind {Q : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Yields Q (f a)) : Yields Q (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem Yields.map {Q : β → Prop} (p : Prog Z V α) {f : α → β} (h : ∀ a, Q (f a)) : Yields Q (f <$> p) := Yields.bind p h
end
variable {G : Setting} {T : Signer G} {x : Key} {sid : Dig} {D : PieceSet G}
theorem not_led {j i : Party G} (h0 : j.val = 0) (hD : j ∉ D.1) (ne : i ≠ j) : D ∉ dealtBy i := fun m => by
  have e : dealer D = some i := of_decide_eq_true (List.mem_filter.1 m).2
  obtain ⟨-, k, hk, e, lt⟩ := List.find?_eq_some_iff_getElem.1 e
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun z => ne (Fin.ext (by subst z; rw [← e, h0]; simp))
  have := lt 0 hk0
  rw [show (List.finRange G.n)[0]'(by omega) = j from Fin.ext (by rw [h0]; simp)] at this
  simp [hD] at this

attribute [local irreducible] Skips
theorem skips_tries (key s) (C : PieceSet G) (l) : Skips (T := T) (.h (.pieceKey x sid D)) (pieceTries key s C l) := by
  induction l with
  | nil => exact .failure
  | cons r l ih => rw [pieceTries]; exact (Skips.H (by simp)).bind fun _ => (Skips.need _).bind fun _ => .ite (.pure _) ih
theorem skips_piece (k s) {C : PieceSet G} (h : C ≠ D) : Skips (T := T) (.h (.pieceKey x sid D)) (piece k s C) :=
  (Skips.H (by simp [h])).bind fun _ => skips_tries ..
theorem skips_seedId (k s) {C : PieceSet G} (h : C ≠ D) : Skips (T := T) (.h (.pieceKey x sid D)) (seedId k s C) :=
  (Skips.H (by simp [h])).map _
theorem skips_begin (p : Description G) (s i) : Skips (T := T) (.h (.pieceKey x sid D)) (start p s i) := by
  unfold start dealSeeds
  repeat' first
    | exact Skips.H (by simp) | exact Skips.pure _ | exact Skips.sample _ | apply Skips.bind | apply Skips.mapM | intro _
def Reply.Early : Reply G → Prop | .four _ => False | _ => True
theorem skips_early (p : Description G) (s) {i : Party G} (hD : D ∉ dealtBy i) (a : Run G) {r : Reply G} (hr : Reply.Early r) :
    Skips (T := T) (.h (.pieceKey x sid D)) (a.step p s i r) := by
  have ne : ∀ C ∈ dealtBy i, C ≠ D := fun C m e => hD (e ▸ m)
  cases r <;> (try exact hr.elim) <;> cases a <;> unfold Run.step <;> (try unfold view) <;> (try unfold identitySign) <;>
    (try unfold dealSeeds) <;>
  repeat' first
    | exact Skips.H (by simp) | exact Skips.expand (by simp) | exact Skips.pure _ | exact Skips.failure | exact Skips.test _
    | exact Skips.need _ | exact skips_seedId _ _ (ne _ ‹_›) | exact skips_piece _ _ (ne _ ‹_›)
    | apply Skips.bind | apply Skips.all | apply Skips.mapMem | apply Skips.ite | apply Skips.map | intro _
theorem skips_spill (i : Party G) (a : Run G) (r) : Skips (T := T) (.h (.pieceKey x sid D)) (a.spill i r) := by
  cases a <;> cases r <;> unfold Run.spill <;> (try unfold view) <;>
  repeat' first
    | exact Skips.H (by simp) | exact Skips.pure _ | apply Skips.bind | apply Skips.mapM | intro _
def Sooner : Call T → Prop | .name _ | .start _ => True | .step _ r => Reply.Early r | _ => False
def Seated (s : State T) : Prop := ∀ e ∈ s.runs, Honest e.1
variable [M : Caps]
theorem avoids_sooner (hD : ∀ i, Honest i → D ∉ dealtBy i) {c : Call T} (h : Sooner c) {s : State T} (hs : Seated s) :
    Avoids (.h (.pieceKey x sid D)) (answer c s) := by
  cases c with
  | name p => trivial
  | start i =>
    rw [answer.eq_def]; dsimp only; split
    · split
      · have := skips_begin (T := T) (x := x) (sid := sid) (D := D) ‹_› (s.seed i) i
        rw [Skips] at this; exact this.map _
      · trivial
    · trivial
  | step m r =>
    rw [answer.eq_def]; dsimp only; split
    · rename_i p i a _ hm
      have := skips_early (T := T) (x := x) (sid := sid) p (s.seed i) (hD i (hs _ (List.mem_of_getElem? hm))) a h
      rw [Skips] at this
      refine this.bind fun o => Avoids.map _ ?_
      cases o
      · have := skips_spill (T := T) (x := x) (sid := sid) (D := D) i a r
        rwa [Skips] at this
      · trivial
    · trivial
  | _ => exact h.elim
theorem seated_sooner {c : Call T} (h : Sooner c) {s : State T} (hs : Seated s) : Yields (fun o => Seated o.2) (answer c s) := by
  cases c with
  | name p =>
    rw [answer.eq_def]; dsimp only
    show Seated _
    split <;> exact hs
  | start i =>
    rw [answer.eq_def]; dsimp only; split
    · split
      · rename_i hi
        refine Yields.map _ fun o e he => ?_
        rcases List.mem_append.1 he with he | he
        · exact hs e he
        · rw [List.mem_singleton.1 he]; exact hi.1
      · exact hs
    · exact hs
  | step m r =>
    rw [answer.eq_def]; dsimp only; split
    · rename_i p i a _ hm
      refine Yields.bind _ fun o => Yields.map _ fun b e he => ?_
      rcases List.mem_or_eq_of_mem_set he with he | he
      · exact hs e he
      · rw [he]; exact hs (i, some a) (List.mem_of_getElem? hm)
    · exact hs
  | _ => exact h.elim
theorem goes_reid (hD : ∀ i, Honest i → D ∉ dealtBy i) {g : Table T} (v : Key × Dig) {s l s'} (h : Goes g answer s l s')
    (hs : Seated s) (b : ∀ c ∈ l, Sooner c.1) : Goes (update g (.h (.pieceKey x sid D)) v) answer s l s' := by
  induction h with
  | nil s => exact .nil s
  | cons e _ ih =>
    have k := b _ List.mem_cons_self
    refine .cons ?_ (ih ((seated_sooner k hs).mem g e) fun c hc => b c (List.mem_cons_of_mem _ hc))
    rw [(avoids_sooner hD k hs).fixed]; exact e
variable {y : Toy} {T : Signer y.G}
omit M in
theorem sooner_play4 : ∀ c ∈ play4 T, Sooner c.1 := by
  intro c hc
  simp only [play4, play3, play2, play1, starts, steps, List.mem_append, List.mem_cons, List.mem_map] at hc
  rcases hc with (((rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> trivial
omit M in
theorem val_load_id (hy : y.Fit) (g : Table T) {i : Party y.G} {D : PieceSet y.G} (hD : D ∈ held i)
    (hd : (g (.h (.pieceKey 0 0 D))).2 ≠ 0) (k) : Live.val g (load (pub0 y) i (.replicate k 0)) = none := by
  simp only [load, val_bind, val_all]
  rw [if_neg fun a => ?_]; · rfl
  have := a D hD
  simp only [getD_zeros, ite_self, val_seedId, Option.bind_some, val_test_some, pub0_id hy] at this
  exact hd (Option.some.inj this).symm
theorem id_toy (hy : y.Fit) (hn : y.t + 1 ≤ y.n) {sess : (x : T.P) → T.A x} (hs : ∀ x, sess x ∈ (T.law x).support)
    {i j : Party y.G} (hi : Honest i) (hr : Ready T sess i) (hj : ¬ Honest j) (h0 : j.val = 0) :
    ∃ g : Table T, (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ x sid C d, d ≠ (g (.h (.pieceKey x sid C))).2 ∧ ∃ l s m e,
      Reach g l s ∧ Reach (update g (.h (.pieceKey x sid C)) ((g (.h (.pieceKey x sid C))).1, d)) l s ∧
      (∃ V P b s', (some (.certification V P b), s') ∈ (fixed g (answer (.step m (.four e)) s)).support) ∧
      ∀ o ∈ (fixed (update g (.h (.pieceKey x sid C)) ((g (.h (.pieceKey x sid C))).1, d)) (answer (.step m (.four e)) s)).support,
        Refused (.step m (.four e)) o.1 := by
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  have hc : y.G.t - 1 ≤ #(((univ : Finset (Party y.G)).erase j).erase i) := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ij, mem_univ i⟩), card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    change y.t - 1 ≤ y.n - 1 - 1; omega
  obtain ⟨S, sub, e⟩ := exists_subset_card_eq hc
  let D : PieceSet y.G := ⟨S, e⟩
  have hDj : j ∉ D.1 := fun m => by have := sub m; simp at this
  have hDi : D ∈ held i := by
    simp only [held, List.mem_filter, mem_parts, true_and, decide_eq_true_eq]
    exact fun m => by have := sub m; simp at this
  have led : ∀ a, Honest a → D ∉ dealtBy a := fun a ha => not_led h0 hDj fun e => hj (e ▸ ha)
  let g : Table T := toyTable T sess fun _ => 0
  have go := goes4 (T := T) (sess := sess) (fips := fun _ => 0) hy
  have k := stage_get (fun i => some (in4 y i)) hi
  have one : (1 : Dig) ≠ 0 := b_one (by decide)
  refine ⟨g, toyTable_support T sess _ hs, 0, 0, D, 1, fun e => one (e.trans (take_zero 64)), play4 T, _, _, e4 y,
    reach_of go, ?_, ⟨_, _, _, passes_step _ rfl k (val_four hy i hr)⟩, refused_step _ rfl k ?_⟩
  · exact (Reach.opened (x := .pieceKey 0 0 D) (y := (_, st0 T)) (fun _ => by simp) _ (table_eq _ ▸ first_mem .weak)).goes
      (goes_reid led _ go (fun _ m => (List.not_mem_nil m).elim) sooner_play4)
  · refine (val_four_gen hy (fun _ _ _ => 0) _ (fun x hx => update_of_ne (fun e => hx _ _ _ (Ora.h.inj e)) _ _) i).trans ?_
    rw [val_load_id hy _ hDi (by rw [update_self]; exact one)]; rfl
attribute [local irreducible] keyCheck gaussianSample in
theorem idEnds {ρ : Row} (hρ : Good ρ) {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {coin : ℕ → B 8} (hh : h ∉ C) (hn : ρ.t + 1 ≤ ρ.n)
    {j : Fin ρ.n} (hj : j ∈ C) (h0 : j.val = 0) : IdEnds (W := rowW ρ C h coin) :=
  id_toy (y := rowToy ρ C h (rowF ρ coin)) (T := Masked.signer ρ (rowW ρ C h coin)) (hρ.fit C h coin) hn (sess_support sess0)
    (i := h) (j := j) hh (passes hρ sess0 rfl h) (not_not.2 hj) h0
end Rime.Estimates.Repair.Control
