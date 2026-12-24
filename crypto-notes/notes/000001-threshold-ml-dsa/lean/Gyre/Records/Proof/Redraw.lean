import Gyre.Records.Proof.RedrawBits
import Gyre.Records.Proof.RedrawGift
/-! # Game 2 and the game whose dealers draw polynomials -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open Gyre.Keyed.Shape (Coupled.then)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Text p π → Bytes} {z : Seeds p.N π}
  {keys : ℕ → Party p → Key} {ω : Coins p} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {m m' : Mem p π} {T T' : Tables p π}

/-- The inputs whose private value the two games read in different ways. -/
def Differs : In p π → Prop | .stream .. => True | .give _ _ _ _ i _ => i ∉ p.C | _ => False
def Hid (a : In p π ⊕ In p π) : Prop := ∃ x, a = .inr x ∧ Differs x
/-- The tables agree, but that the first holds the streams `st` of the dealers `D`, and the streams of gifts less `gf`.
Only the processes in `P` have such a stream. -/
structure Match (keys : ℕ → Party p → Key) (D : Batch p π → Party p → Option ℕ) (st : ℕ → Party p → Rows p Fq)
    (gf : ℕ → Party p → Vec 5 Fq) (P : ℕ → Prop) (T T' : Tables p π) : Prop where
  same : ∀ a, ¬ Hid a → T a = T' a
  stream : ∀ k sid i l, drawn keys sid i l = some k →
    (D sid i = none → T (.inr (.stream k sid i l)) = none ∧ T' (.inr (.stream k sid i l)) = none) ∧
    ∀ n ∈ D sid i, ∃ w, T' (.inr (.stream k sid i l)) = some w ∧ T (.inr (.stream k sid i l)) = some (inlay sid.rows (st n l) w)
  give : ∀ K ct sid V i j, i ∉ p.C → (T (.inr (.give K ct sid V i j)) = none ∧ T' (.inr (.give K ct sid V i j)) = none) ∨
    P ((sid.2 i).getD 0) ∧ ∃ w, T' (.inr (.give K ct sid V i j)) = some w ∧
      T (.inr (.give K ct sid V i j)) = some (less (gf ((sid.2 i).getD 0) j) w)
def dealers (s : State p π) (sid : Batch p π) (i : Party p) : Option ℕ := (s.dealer sid i).map (·.1)
variable {D : Batch p π → Party p → Option ℕ} {st : ℕ → Party p → Rows p Fq} {gf gf' : ℕ → Party p → Vec 5 Fq} {P P' : ℕ → Prop}
theorem Match.mono (h : Match keys D st gf P T T') (hP : ∀ n, P n → P' n ∧ gf' n = gf n) : Match keys D st gf' P' T T' :=
  ⟨h.same, h.stream, fun K ct sid V i j hi => (h.give K ct sid V i j hi).imp id fun ⟨a, b⟩ => ⟨(hP _ a).1, by rw [(hP _ a).2]; exact b⟩⟩
theorem match_runs {c : Tabs p π α} (hc : Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) c) (h : Match keys D st gf P T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match keys D st gf P r.2 r'.2) 1 0 (runs c T) (runs c T') := by
  refine (Path.couples (Rel := Match keys D st gf P) (fun a U U' ha h => ?_) hc h).mono (fun _ _ h => ⟨h.1, h.2.2⟩) le_rfl le_rfl
  cases e : U a with
  | some v => rw [ro_some _ e, ro_some _ ((h.1 a ha).symm.trans e)]; exact Coupled.pure ⟨rfl, trivial, h⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((h.1 a ha).symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    refine ⟨rfl, trivial, fun b hb => ?_, fun k sid i l hk => ?_, fun K ct sid V i j hi => ?_⟩
    · by_cases e : b = a
      · subst e; simp
      · exact (upd_ne e ..).trans ((h.1 b hb).trans (upd_ne e ..).symm)
    · have ne : (.inr (.stream k sid i l) : In p π ⊕ In p π) ≠ a := fun e => ha ⟨_, e.symm, trivial⟩
      simp only [upd_ne ne]; exact h.2 _ _ _ _ hk
    · have ne : (.inr (.give K ct sid V i j) : In p π ⊕ In p π) ≠ a := fun e => ha ⟨_, e.symm, hi⟩
      simp only [upd_ne ne]; exact h.3 _ _ _ _ _ _ hi
theorem look_same {g : Stage} (hg : g ≠ 0) (hs : m.state = m'.state) (ho : m.opened = m'.opened) (honest : Prop) {x : In p π}
    (hx : ¬ Differs x) : look g z keys honest m x = look 3 z keys honest m' x := by
  cases x <;> simp only [look, Mem.Shown, hs, ho, hg, show ((3 : Stage) = 0) = False by decide]
  · exact (hx trivial).elim
  · simp only [show _ ∈ p.C from not_not.1 hx, not_true, and_false, if_false]
theorem look_open (honest : Prop) {x : In p π} (hx : ¬ Differs x) :
    Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (look 3 z keys honest m x) := by
  have no {β : Type} (c : In p π ⊕ In p π) (hc : ¬ Hid c) (f : _ → Tabs p π β)
      (hf : ∀ r, Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (f r)) :
      Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (Prog.ask c f) := ⟨hc, fun r _ => hf r⟩
  have one (c : In p π ⊕ In p π) (hc : ¬ Hid c) : Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (call c : Tabs p π _) :=
    no c hc _ fun _ => trivial
  have l {y : In p π} : ¬ Hid (.inl y) := fun ⟨_, e, _⟩ => by cases e
  have r {y : In p π} (h : ¬ Differs y) : ¬ Hid (.inr y) := fun ⟨_, e, a⟩ => by cases e; exact h a
  cases x with
  | stream => exact (hx trivial).elim
  | give =>
    unfold look; dsimp only; split
    · exact (one _ (r hx)).map fun _ _ => trivial
    · exact one _ l
  | tag k sid i j y =>
    unfold look; dsimp only
    cases drawn keys sid i j with
    | none => exact one _ l
    | some a =>
      dsimp only; split
      · exact no _ (r id) _ fun _ => by show Path _ _ _ (ite _ _ _); split; exacts [one _ (r id), one _ l]
      · exact one _ l
  | pad =>
    unfold look; dsimp only
    split
    · exact one _ l
    split
    · split
      · exact no _ (r id) _ fun _ => no _ (r id) _ fun _ => by show Path _ _ _ (ite _ _ _); split; exacts [one _ (r id), one _ l]
      · exact one _ l
    · exact one _ l
  | deal => exact one _ l
  | coin => exact one _ l
  | _ => unfold look; dsimp only; split; exacts [one _ (r id), one _ l]
/-- A uniform stream less a share is uniform. -/
theorem couple_less (v : Vec 5 Fq) : Coupled (fun y w => y = less v w) 1 0 (unif Long) (unif Long) := by
  have e : less v = Equiv.subRight (G := Long) fun c => nth v c.val := by funext w c; simp only [less, Equiv.subRight_apply, Pi.sub_apply]
  have := Coupled.of_eq (p := (unif Long).map id) (p' := (unif Long).map (less v))
    (by rw [PMF.map_id, e, unif_map_equiv])
  exact (Coupled.of_map this).mono (fun _ _ e => e) le_rfl le_rfl
theorem look_match (hs : m.state = m'.state) (ho : m.opened = m'.opened) (honest : Prop) (x : In p π)
    (hx : ∀ k sid i l, x = .stream k sid i l → honest → i ∈ p.C ∨ (m.state.dealer sid i).isSome)
    (hy : ∀ K ct sid V i j, x = .give K ct sid V i j → honest → i ∈ p.C ∨ P ((sid.2 i).getD 0))
    (h : Match keys (dealers m'.state) m'.streams m'.gifts P T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match keys (dealers m'.state) m'.streams m'.gifts P r.2 r'.2) 1 0
      (runs (look 2 z keys honest m x) T) (runs (look 3 z keys honest m' x) T') := by
  by_cases e : Differs x
  swap; · rw [look_same (by decide) hs ho honest e]; exact match_runs (look_open honest e) h
  have l {y : In p π} : Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (pub y) := ⟨fun ⟨_, e, _⟩ => (by cases e), fun _ _ => trivial⟩
  cases x <;> try exact e.elim
  all_goals simp only [look, Mem.Shown, hs, ho, show ((3 : Stage) = 0) = False by decide, show ((2 : Stage) = 0) = False by decide,
    show ((2 : Stage) = 3) = False by decide, if_true, if_false, false_or, false_and, true_and]
  · next k sid i j =>
    split
    swap; · exact match_runs l h
    rename_i hm
    obtain ⟨w, hw⟩ : ∃ w, m'.state.dealer sid i = some w := by
      rcases hm.2 with hh | ⟨w, hw, -⟩
      · rcases hx _ _ _ _ rfl hh with hc | hc
        · simp [drawn, hc] at hm
        · exact Option.isSome_iff_exists.1 (hs ▸ hc)
      · exact ⟨w, hw⟩
    obtain ⟨v, h1, h2⟩ := (h.2 _ _ _ _ hm.1).2 w.1 (by simp [dealers, hw])
    rw [runs, runs, lawWith_map, lawWith_map, priv, lawWith_call, lawWith_call, ro_some _ h1, ro_some _ h2, (dealer_iff.1 hw).1]
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
  · next K ct sid V i j =>
    split
    swap; · exact match_runs l h
    rename_i hm
    have hi : i ∉ p.C := e
    rw [if_pos hi, runs, runs, lawWith_map, lawWith_map, priv, lawWith_call, lawWith_call]
    rcases h.3 K ct sid V i j hi with ⟨h1, h2⟩ | ⟨-, w, h1, h2⟩
    swap
    · rw [ro_some _ h1, ro_some _ h2]
      simp only [PMF.pure_map]
      exact Coupled.pure ⟨rfl, h⟩
    rw [ro_none _ h1, ro_none _ h2]
    refine Coupled.map (Coupled.map ((couple_less (m'.gifts ((sid.2 i).getD 0) j)).mono ?_ le_rfl le_rfl))
    rintro _ w rfl
    refine ⟨rfl, fun b hb => ?_, fun k sid' i' l hk => ?_, fun K' ct' sid' V' i' j' hi' => ?_⟩
    · have ne : b ≠ .inr (.give K ct sid V i j) := fun e => hb ⟨_, e, hi⟩
      exact (upd_ne ne ..).trans ((h.1 b hb).trans (upd_ne ne ..).symm)
    · have ne : (.inr (.stream k sid' i' l) : In p π ⊕ In p π) ≠ .inr (.give K ct sid V i j) := fun e => by cases e
      simp only [upd_ne ne]; exact h.2 _ _ _ _ hk
    · by_cases ne : (.inr (.give K' ct' sid' V' i' j') : In p π ⊕ In p π) = .inr (.give K ct sid V i j)
      · cases ne
        exact .inr ⟨(hy _ _ _ _ _ _ rfl (hm.1.resolve_right id)).resolve_left hi, w, by simp, by simp⟩
      · simp only [upd_ne ne]; exact h.3 _ _ _ _ _ _ hi'

/-- A signed header has its dealer, and a signed gift has left. -/
def Signed (enc : Text p π → Bytes) (s : State p π) (b : Book p.N π) : Prop :=
  (∀ i sid h, (i, enc (.head sid h)) ∈ b.signed → (s.dealer sid i).isSome) ∧
    ∀ i sid V w, (i, enc (.gift sid V w)) ∈ b.signed → Gave s ((sid.2 i).getD 0)
structure Twin (enc : Text p π → Bytes) (keys : ℕ → Party p → Key) (u u' : Mem p π × Tables p π) : Prop where
  state : u.1.state = u'.1.state
  book : u.1.book = u'.1.book
  opened : u.1.opened = u'.1.opened
  fine : Fine keys u.1.state
  signed : Signed enc u.1.state u.1.book
  tables : Match keys (dealers u'.1.state) u'.1.streams u'.1.gifts (Gave u'.1.state) u.2 u'.2
/-- A new note changes no gift that has left. -/
theorem Twin.noting (h : Twin enc keys (m, T) (m', T')) (mv : Move p π) :
    Twin enc keys (noting Γ H E m mv, T) (noting Γ H E m' mv, T') :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6.mono fun _ a => ⟨a, a.noted ..⟩⟩
theorem Moved.dealers {s s' : State p π} {n Y} (h : Moved keys s n Y s') : dealers s' = dealers s := by
  funext sid i
  unfold Shape.dealers
  cases e : s.dealer sid i with
  | none =>
    cases e' : s'.dealer sid i with
    | none => rfl
    | some w => obtain ⟨x, hx⟩ := h.old _ _ _ e'; rw [e] at hx; cases hx
  | some w => obtain ⟨y, hy, -⟩ := h.grows.dealer e; rw [hy]; rfl
theorem coupled_holds {Rel : α → β → Prop} {a : PMF α} {b : PMF β} {I : α → Prop} (c : Coupled Rel 1 0 a b) (h : ∀ x ∈ a.support, I x) :
    Coupled (fun x y => Rel x y ∧ I x) 1 0 a b := fun F F' h1 h2 =>
  (mean_mono a fun x hx => (if_pos (h x hx)).ge).trans (c (fun x => if I x then F x else 0) F' (fun x => by split <;> simp [h1])
    fun x y r => by split; exacts [h2 x y ⟨r, ‹_›⟩, zero_le])
theorem inside_seq (g : Stage) (c : Code p π α) (f : α → Code p π β) :
    inside g z keys m (c >>= f) = inside g z keys m c >>= fun r => inside g z keys { m with book := r.2 } (f r.1) := serve_seq ..
/-- The calls that neither sign nor read the oracle. -/
def Bare : Service p.N π ⊕ In p π → Prop | .inl (.sign ..) | .inr _ => False | _ => True
/-- The calls of a giver: its own streams, and the signature on its gift. -/
def Handing (enc : Text p π → Bytes) (sid : Batch p π) (j : Party p) : Service p.N π ⊕ In p π → Prop
  | .inl (.sign i m) => i = j ∧ ∃ V w, m = enc (.gift sid V w)
  | .inr y => ∃ K ct V l, y = .give K ct sid V j l
  | _ => True
/-- The release of a resharing. -/
theorem twin_gives (h : Twin enc keys (m, T) (m', T')) {mv : Move p π} {x M V} (hx : m.state.procs[mv.proc]? = some x)
    (hM : x.members = some M) (hg : Releases Γ H E m.state x mv V) :
    Coupled (fun r r' => r.1 = r'.1 ∧
      (∀ a ∈ r.1.2.signed, a ∈ m.book.signed ∨ ∃ b V w, a.2 = enc (.gift b V w) ∧ Gave r.1.1.2 ((b.2 a.1).getD 0)) ∧
      Match keys (dealers m'.state) m'.streams m'.gifts (Gave r.1.1.2) r.2 r'.2) 1 0
      (runs (inside 2 z keys m (drive enc Γ H E mv m.state)) T) (runs (inside 3 z keys m' (drive enc Γ H E mv m.state)) T') := by
  have hs : m.state = m'.state := h.state
  obtain ⟨R, share, s', gave, stays, e⟩ := hg.drive (enc := enc) hx hM
  have gave' : Gave s' ((M.1 x.party).getD 0) := by rw [((h.fine _ x hx).2.2.1 M hM).1]; exact gave
  rw [e, inside_seq, inside_seq, runs, runs, lawWith_seq, lawWith_seq]
  refine Coupled.then (inside_couples (S := (· ∈ m.book.signed)) (ok := Bare) (path_reach (fun _ _ => trivial) (fun _ _ => trivial) _ x R)
    (fun _ _ => False.elim) (fun _ => id) h.book (fun _ _ _ => False.elim) h.tables) ?_
  rintro ⟨⟨links, book⟩, U⟩ ⟨_, U'⟩ ⟨rfl, -, h2, h3⟩
  cases links with
  | none => exact Coupled.pure ⟨rfl, fun a ha => .inl (h2 a ha), hs ▸ h3⟩
  | some links =>
    refine (inside_couples (S := fun a => a ∈ m.book.signed ∨ ∃ b V w, a.2 = enc (.gift b V w) ∧ Gave s' ((b.2 a.1).getD 0))
      (m := { m with book }) (m' := { m' with book }) (ok := Handing enc (x.job, M.1) x.party) (post := fun r => r.2 = s')
      ((path_hand (fun _ _ _ => ⟨_, _, _, _, rfl⟩) (fun _ => ⟨rfl, _, _, rfl⟩) links share).map fun _ _ => rfl)
      (fun i a ⟨e, V, w, e'⟩ => .inr ⟨_, V, w, e', by rw [e]; exact gave'⟩) (fun a ha => .inl (h2 a ha)) rfl
      (fun y W W' ⟨K, ct, V, l, e⟩ hW => look_match (P := Gave s') hs h.opened True y (fun _ _ _ _ e' => by rw [e] at e'; cases e')
        (fun _ _ _ _ _ _ e' _ => .inr (by rw [e] at e'; cases e'; exact gave')) hW)
      (h3.mono fun k a => ⟨stays k (hs ▸ a), rfl⟩)).mono ?_ le_rfl le_rfl
    rintro r r' ⟨e1, e2, e3, e4⟩
    exact ⟨e1, e2 ▸ e3, e2 ▸ e4⟩
theorem twin_drive (inj : Injective enc) (h : Twin enc keys (m, T) (m', T')) (mv : Move p π)
    (hm : ∀ n M e a b, mv = .deal n M e a b → m.state.procs[n]? = none) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Signed enc r.1.1.2 r.1.2 ∧ Fine keys r.1.1.2 ∧
      Match keys (dealers r.1.1.2) m'.streams m'.gifts (Gave r.1.1.2) r.2 r'.2) 1 0
      (runs (inside 2 z keys m (drive enc Γ H E mv m.state)) T) (runs (inside 3 z keys m' (drive enc Γ H E mv m.state)) T') := by
  have hs : m.state = m'.state := h.state
  have ho : m.opened = m'.opened := h.opened
  obtain ⟨Y₀, hY₀⟩ := path_drive (enc := enc) (S := fun _ => True) (Γ := Γ) (H := H) (E := E) h.fine mv hm
  refine (coupled_holds (coupled_holds (Rel := fun r r' => r.1 = r'.1 ∧
      (∀ a ∈ r.1.2.signed, a ∈ m.book.signed ∨ ∃ t, a.2 = enc t ∧ (∀ b h, t ≠ .head b h) ∧
        ∀ b V w, t = .gift b V w → Gave r.1.1.2 ((b.2 a.1).getD 0)) ∧
      Match keys (dealers m'.state) m'.streams m'.gifts (fun k => Gave m.state k ∨ Gave r.1.1.2 k) r.2 r'.2) ?_
    (inside_holds (I := fun _ => True) hY₀ (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) trivial))
    (inside_holds (S := fun _ => True) (I := fun _ => True) (drive_onward mv hm) (fun _ _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) trivial)).mono ?_ le_rfl le_rfl
  swap
  · rintro r r' ⟨⟨⟨h1, h3, h4⟩, h5, -⟩, h2, -⟩
    refine ⟨h1, ⟨fun i sid k hk => ?_, fun i sid V w hk => ?_⟩, h5.fine, ?_⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((h3 _ hk).elim (h.signed.1 _ _ _) fun ⟨t, a, b, _⟩ => (b _ _ (inj a).symm).elim)
      obtain ⟨y, hy, -⟩ := h5.grows.dealer hw
      rw [hy]; rfl
    · exact (h3 _ hk).elim (fun a => h2 _ (h.signed.2 _ _ _ _ a)) fun ⟨t, a, _, b⟩ => b _ _ _ (inj a).symm
    · rw [h5.dealers, hs]; exact h4.mono fun k a => ⟨a.elim (h2 k) id, rfl⟩
  by_cases hg : ∃ x, m.state.procs[mv.proc]? = some x ∧ ∃ M ∈ x.members, ∃ V, Releases Γ H E m.state x mv V
  · obtain ⟨x, hx, M, hM, V, hg⟩ := hg
    refine (twin_gives h hx hM hg).mono ?_ le_rfl le_rfl
    rintro r r' ⟨h1, h3, h4⟩
    exact ⟨h1, fun a ha => (h3 a ha).imp id fun ⟨b, V, w, e1, e2⟩ => ⟨_, e1, nofun, fun _ _ _ e => by cases e; exact e2⟩,
      h4.mono fun k a => ⟨.inr a, rfl⟩⟩
  let S (a : Party p × Bytes) : Prop := a ∈ m.book.signed ∨ ∃ t, a.2 = enc t ∧ (∀ b h, t ≠ .head b h) ∧ ∀ b V w, t ≠ .gift b V w
  obtain ⟨Y, hY⟩ := path_drive_gifts (enc := enc) (S := S) (Γ := Γ) (H := H) (E := E) h.fine mv hm
  refine (inside_couples hY (fun _ _ ⟨⟨t, a, b⟩, t', c, d⟩ => .inr ⟨t, a, b, fun _ V _ e => ?_⟩) (fun _ h => .inl h) h.book
    (fun x U U' hx hU => look_match hs ho True x (fun k sid i l e _ => ?_) (fun K ct sid V i j e _ => ?_) hU) h.tables).mono ?_ le_rfl le_rfl
  · obtain ⟨x, hx, M, hM, -, -, g⟩ := d _ _ _ ((inj (c.symm.trans a)).trans e)
    exact hg ⟨x, hx, M, hM, V, g⟩
  · subst e; exact hx.1.imp id fun ⟨_, a⟩ => a.elim (h.signed.1 _ _ _) fun ⟨t, a, b, _⟩ => (b _ _ (inj a).symm).elim
  · subst e
    rcases hx.2 with ⟨x, hx, M, hM, -, -, g⟩ | ⟨-, c⟩
    · exact (hg ⟨x, hx, M, hM, V, g⟩).elim
    · exact c.imp id fun ⟨_, a⟩ => a.elim (fun a => hs ▸ h.signed.2 _ _ _ _ a) fun ⟨t, a, _, b⟩ => (b _ _ _ (inj a).symm).elim
  · rintro r r' ⟨h1, -, h3, h4⟩
    exact ⟨h1, fun a ha => (h3 a ha).imp id fun ⟨t, a, b, c⟩ => ⟨t, a, b, fun _ _ _ e => (c _ _ _ e).elim⟩,
      h4.mono fun k a => ⟨.inl (hs ▸ a), rfl⟩⟩
end Gyre.Records.Shape
