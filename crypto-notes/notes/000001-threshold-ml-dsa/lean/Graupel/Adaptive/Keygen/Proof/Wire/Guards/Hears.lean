import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Base
/-! # The tests on a reply: tags and openings -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact)
open MoulinUnaided (Bits shareBits)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}

/-! ## Views and rounds -/
theorem Views.unique {o : Answers} {l : List (Λ.Past ⊕ Part)} {ι : ℕ} {w w' : View} (u : Views o l ι w) (u' : Views o l ι w') : w = w' := by
  have all {l ι w} (u : Views (Λ := Λ) o l ι w) : ∀ {l' ι' w'}, Views o l' ι' w' → l' = l → ι' = ι → w = w' := by
    induction u with
    | start past =>
      intro _ _ _ u' c _
      cases u' with
      | start => rfl
      | next => cases past <;> cases c
    | next _ t ih =>
      intro _ _ _ u' c c'
      cases u' with
      | start past => cases past <;> cases c
      | next u' t' =>
        obtain ⟨c₁, c₂⟩ := List.cons.inj c
        cases c₁
        obtain rfl := ih u' c₂ (Nat.succ.inj c')
        obtain rfl := Nat.succ.inj c'
        obtain ⟨q, m, r⟩ := t.reads
        obtain ⟨q', m', r'⟩ := t'.reads
        obtain rfl := Option.some.inj (m.symm.trans m')
        exact Keygen.Whole.Order.reads_unique r r'
  exact all u u' rfl rfl
/-- The round to which a common part replies. -/
def Fits : Part → ℕ → Prop
  | .opened .., ι => ι = 23 | .sums .., ι => ι = 24 | .coin _, ι => ι = 25 ∨ ι = 27 | .lengths .., ι => ι = 26 | .digits _, ι => ι = 28
  | .lists .., ι => ι = 29 | .vows _, ι => ι = 30 | .openings _, ι => ι = 31
theorem fits_of_take {v : View} {ι : ℕ} {p : Part} (m : (v.take ι (p.reply 0 0 0 0 0)).isSome) : Fits p ι := by
  unfold View.take at m
  cases p <;> simp only [Part.reply] at m <;> split at m <;> simp_all [Fits]

/-! ## One tag -/
/-- A set of small weight may be left out of a coupling. -/
theorem except {α β : Type} {Rel : α → β → Prop} {p : PMF α} {q : PMF β} (c : Exact Rel p q) {Bad : α → Prop} {ε : ℝ≥0∞}
    (m : mean p (fun x => ind (Bad x)) ≤ ε) : Coupled (fun x y => Rel x y ∧ ¬ Bad x) 1 ε p q := fun φ φ' one le => by
  refine (mean_le_add_bad p (g' := fun x => if Bad x then 0 else φ x) (B := Bad) one fun x _ n => (if_neg n).ge).trans (add_le_add ?_ m)
  refine (c _ φ' (fun x => ?_) fun x y r => ?_).trans_eq (add_zero _) <;> split_ifs with n
  exacts [zero_le, one x, zero_le, le x y ⟨r, n⟩]
theorem card_key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem guessed (z : Λ.Paired Λ.Name Λ.Hist) (t : Key) (x : Lower Λ) : mean (pieces T N h e P a b (.inr (.inr ⟨.inl z, none⟩)) x)
    (fun r => ind (x.2.2.1 (.inl z) = none ∧ (r.1 : Lines).2.2 = t)) ≤ 1 / 2 ^ 256 := by
  rcases m : x.2.2.1 (.inl z) with _ | u
  swap
  · simp only [reduceCtorEq, false_and, ind_false, mean_const, zero_le]
  rw [pieces_read, Keygen.Links.Plant.planted]
  simp only [m, mean_map, true_and]
  show mean (unif Lines) (fun y => ind (y.2.2 = t)) ≤ _
  rw [mean_unif_prod]
  refine mean_le _ fun _ _ => ?_
  rw [mean_unif_prod]
  refine mean_le _ fun _ _ => ?_
  have := mean_unif_set (α := Key) {t} 1 (by simp)
  rw [card_key] at this
  simpa only [Set.mem_singleton_iff, Nat.cast_one] using this
theorem turned_snd (O : Finset Party) (z : Λ.Paired Λ.Name Λ.Hist) : (turned O z).2 = z.2 := by unfold turned; split_ifs <;> rfl
/-- The cell of a tag from j to i on the history d, under the name that i holds. -/
def tagCell (w : Store Λ) (i j : Party) (x : Echoed) (d : Λ.Hist) : Secret Λ :=
  .inl (turned (w.2 i) ((w.1.names i j, min i j, max i j), j, i, .tag x d))
theorem storeL_prim (C B : Finset Party) (x : Keygen.Links.Prim Λ) (s : Store Λ × Lower Λ) : storeL T N h e P a b C B (.inr x) s =
    (lawWith (pieces T N h e P a b) (laying N h C B (.inr x) s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem storeR_prim (C : Finset Party) (x : Keygen.Links.Prim Λ) (s : Vault Λ × Tables Λ) : storeR N h e P C (.inr x) s =
    (lawWith tables (guarded N h call C e P (.inr x) s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem map_call_on {Q Q' σ τ γ δ : Type} {R : Q → Type} {R' : Q' → Type} {H : Hosting R σ} {H' : Hosting R' τ} {q : Q} {q' : Q'}
    {S : γ × σ → δ × τ → Prop} {s t} {ε : ℝ≥0∞} (f : R q → γ) (g : R' q' → δ)
    (c : Coupled (fun r r' => S (f r.1, r.2) (g r'.1, r'.2)) 1 ε (H q s) (H' q' t)) :
    Coupled S 1 ε (lawWith H (f <$> (.ask q .ret : Prog Q R (R q))) s) (lawWith H' (g <$> (.ask q' .ret : Prog Q' R' (R' q'))) t) := by
  rw [lawWith_map, lawWith_map, show (Prog.ask q Prog.ret : Prog Q R (R q)) = call q from rfl,
    show (Prog.ask q' Prog.ret : Prog Q' R' (R' q')) = call q' from rfl, lawWith_call, lawWith_call]
  exact Coupled.map c
/-- One test of a tag. It passes on a fresh cell with chance 2 ^ (-256). -/
theorem test_step {C B : Finset Party} (w : Store Λ) (V : Vault Λ) (hV : V.store = w) (X : Lower Λ) (Y : Tables Λ) (o : Y.1 = X.1)
    (i j : Party) (x : Echoed) (d : Λ.Hist) (t : Key) (hz : X.2.2.1 (tagCell w i j x d) = Y.2 (.inr (tagCell w i j x d))) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = w ∧ r'.2.1 = V ∧ Quiet (· = tagCell w i j x d) X r.2.2 Y r'.2.2 ∧
        (r.1 → j ∉ w.2 i → X.2.2.1 (tagCell w i j x d) ≠ none)) 1 (1 / 2 ^ 256)
      (storeL T N h e P a b C B (.inr (.test i j x d t)) (w, X)) (storeR N h e P C (.inr (.test i j x d t)) (V, Y)) := by
  rw [storeL_prim, storeR_prim]
  have l : laying N h C B (.inr (.test i j x d t)) w = running N plain C (call (R := Asked Λ) (.inr (.test i j x d t))) w := rfl
  have r : guarded N h call C e P (.inr (.test i j x d t)) V = V.real N call C (.inr (.test i j x d t)) := rfl
  rw [l, r, Vault.real, running_prim, running_prim, hV]
  simp only [Ring.answer, Ring.stream, caller, outs, notMem_empty, ↓reduceIte]
  have el : (Prog.ask (Sum.inr (Sum.inl ((w.1.names i j, min i j, max i j), j, i, Keygen.Links.Use.tag x d)))
      Prog.ret : Keygen.Links.Base Λ Lines).via (route (w.2 i) plain) = readAt ⟨tagCell w i j x d, none⟩ := rfl
  have er : (Prog.ask (Sum.inr (Sum.inl ((w.1.names i j, min i j, max i j), j, i, Keygen.Links.Use.tag x d)))
      Prog.ret : Keygen.Links.Base Λ Lines).via (route (w.2 i) (reading call)) = call (Sum.inr (Note.read (Sum.inr (tagCell w i j x d)))) := rfl
  simp only [via_map, el, er, lawWith_map, PMF.map_comp]
  refine Coupled.map (map_call_on _ _ ?_)
  refine (except (read_same (T := T) (N := N) (h := h) (e := e) (P := P) (a := a) (b := b) _ o hz)
    (Bad := fun r => X.2.2.1 (tagCell w i j x d) = none ∧ (r.1 : Lines).2.2 = t) (guessed ..)).mono ?_ le_rfl le_rfl
  rintro ⟨u, X'⟩ ⟨u', Y'⟩ ⟨⟨rfl, q, -⟩, n⟩
  refine ⟨rfl, rfl, ?_, q, fun p _ f => n ⟨f, by simpa using p⟩⟩
  obtain ⟨⟨w1, w2⟩, G, pd, op⟩ := V
  obtain rfl := hV
  rfl
theorem prim_law {σ : Type} (H : Hosting (Asked Λ) σ) (x : Keygen.Links.Prim Λ) (s : σ) : lawWith H (Keygen.Links.prim x) s = H (.inr x) s := lawWith_call ..
/-- All tests of tags on a reply. -/
theorem tested_step {C B : Finset Party} (w : Store Λ) (V : Vault Λ) (hV : V.store = w) (X : Lower Λ) (Y : Tables Λ) (o : Y.1 = X.1)
    (s : Seat Λ) (x : Party → Echoed) (t : Party → Key)
    (hz : ∀ j, X.2.2.1 (tagCell w s.me j (x j) s.hist) = Y.2 (.inr (tagCell w s.me j (x j) s.hist))) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = w ∧ r'.2.1 = V ∧
        Quiet (fun z => ∃ j, z = tagCell w s.me j (x j) s.hist) X r.2.2 Y r'.2.2 ∧
        (r.1 → ∀ j, Peer N s.me j → j ∉ w.2 s.me → X.2.2.1 (tagCell w s.me j (x j) s.hist) ≠ none)) 1 (128 * (1 / 2 ^ 256))
      (lawWith (storeL T N h e P a b C B) (s.tested N x t) (w, X)) (lawWith (storeR N h e P C) (s.tested N x t) (V, Y)) := by
  let S := fun z => ∃ j, z = tagCell w s.me j (x j) s.hist
  let Le (u u' : (Store Λ × Lower Λ) × (Vault Λ × Tables Λ)) : Prop := u'.1.1 = u.1.1 ∧ u'.2.1 = u.2.1 ∧
    (u.2.2.1 = u.1.2.1 → Quiet S u.1.2 u'.1.2 u.2.2 u'.2.2)
  have c := each_on (H := storeL T N h e P a b C B) (H' := storeR N h e P C) (Le := Le)
    (fun u => ⟨rfl, rfl, fun q => .refl q⟩)
    (fun {u v z} l l' => ⟨l'.1.trans l.1, l'.2.1.trans l.2.1, fun q => (l.2.2 q).trans (l'.2.2 (l.2.2 q).gains.answers.1)⟩)
    (f := fun j => if Peer N s.me j then Not <$> Keygen.Links.prim (.test s.me j (x j) s.hist (t j)) else pure False)
    (f' := fun j => if Peer N s.me j then Not <$> Keygen.Links.prim (.test s.me j (x j) s.hist (t j)) else pure False)
    (Pre := fun j u => u.1.1 = w ∧ u.2.1 = V ∧ u.2.2.1 = u.1.2.1 ∧
      u.1.2.2.2.1 (tagCell w s.me j (x j) s.hist) = X.2.2.1 (tagCell w s.me j (x j) s.hist) ∧
      u.1.2.2.2.1 (tagCell w s.me j (x j) s.hist) = u.2.2.2 (.inr (tagCell w s.me j (x j) s.hist)))
    (Post := fun j y _ => ¬ y → Peer N s.me j → j ∉ w.2 s.me → X.2.2.1 (tagCell w s.me j (x j) s.hist) ≠ none)
    (ε := 1 / 2 ^ 256) (fun _ _ _ _ _ p => p) ?_ (s := ((w, X), (V, Y))) fun j => ⟨rfl, rfl, o, rfl, hz j⟩
  · refine map_on (c.mono (fun r r' ⟨e₁, l, p⟩ => ⟨by simp only [e₁], l.1, l.2.1, l.2.2 o, fun all j m n => ?_⟩) le_rfl le_rfl)
    exact p j (fun q => all j q) m n
  · rintro j ⟨⟨w', X'⟩, ⟨V', Y'⟩⟩ ⟨e₁, e₂, q, k, k'⟩
    dsimp only at e₁ e₂ q k k'
    subst e₁ e₂
    by_cases m : Peer N s.me j
    · simp only [if_pos m]
      refine map_on ?_
      rw [prim_law, prim_law]
      refine (test_step w' V' hV X' Y' q s.me j (x j) s.hist (t j) k').mono ?_ le_rfl le_rfl
      rintro ⟨u, W, X''⟩ ⟨u', V'', Y''⟩ ⟨rfl, rfl, rfl, g, p⟩
      refine ⟨rfl, ⟨rfl, rfl, fun _ => g.mono fun z e => ⟨j, e⟩⟩, fun n _ c => k ▸ p (by simpa using n) c, fun i l ⟨_, _, q', a, a'⟩ => ?_⟩
      have ne : tagCell W s.me i (x i) s.hist ≠ tagCell W s.me j (x j) s.hist := fun c => by
        have := congrArg (fun z : Λ.Paired Λ.Name Λ.Hist => z.2.1) (Sum.inl.inj c)
        simp only [turned_snd] at this
        exact (ne_of_lt l) this.symm
      obtain ⟨e₁, e₂⟩ := g.gains.off ne
      exact ⟨rfl, rfl, g.gains.answers.1, e₁.trans a, e₁.trans (a'.trans e₂.symm)⟩
    · simp only [if_neg m, lawWith_pure]
      exact (Coupled.pure ⟨rfl, ⟨rfl, rfl, fun q => .refl q⟩, fun _ m' => (m m').elim, fun _ _ p => by simpa using p⟩).mono (fun _ _ => id) le_rfl zero_le

/-! ## One call of G by a party -/
/-- The tables of G agree and are free of forbidden first parts. -/
structure Good (k : Desk Λ) (B : Option (Finset Party)) (X : Lower Λ) (Y : Tables Λ) : Prop where
  answers : Y.1 = X.1
  hashes : ∀ z, Y.2 (.inl z) = X.2.1.1 z
  prints : Prints N h k B X.2.1.1 X.2.1.2
/-- From X to X' the table of G grows by points of Z, and all else stays. -/
structure Adds (Z : Set Spot) (X X' : Lower Λ) (Y Y' : Tables Λ) : Prop where
  answers : X'.1 = X.1 ∧ Y'.1 = Y.1
  streams : X'.2.2 = X.2.2 ∧ ∀ s, Y'.2 (.inr s) = Y.2 (.inr s)
  vowed : X'.2.1.2 = X.2.1.2
  grows : ∀ z u, X.2.1.1 z = some u → X'.2.1.1 z = some u
  dom : ∀ z, X'.2.1.1 z ≠ none → X.2.1.1 z ≠ none ∨ z ∈ Z
theorem Adds.refl {Z : Set Spot} (X : Lower Λ) (Y : Tables Λ) : Adds Z X X Y Y := ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, rfl, fun _ _ => id, fun _ n => .inl n⟩
theorem Adds.trans {Z : Set Spot} {X X' X'' : Lower Λ} {Y Y' Y'' : Tables Λ} (c : Adds Z X X' Y Y') (c' : Adds Z X' X'' Y' Y'') :
    Adds Z X X'' Y Y'' := ⟨⟨c'.answers.1.trans c.answers.1, c'.answers.2.trans c.answers.2⟩,
  ⟨c'.streams.1.trans c.streams.1, fun s => (c'.streams.2 s).trans (c.streams.2 s)⟩, c'.vowed.trans c.vowed,
  fun z u m => c'.grows z u (c.grows z u m), fun z n => (c'.dom z n).elim (fun n => c.dom z n) .inr⟩
theorem g_step {C B' : Finset Party} {k : Desk Λ} {B} {n : ℕ} (w : Store Λ) (V : Vault Λ) (hV : V.store = w) (X : Lower Λ) (Y : Tables Λ)
    (c : Good (N := N) (h := h) k B X Y) (size : {z | X.2.1.1 z ≠ none}.encard ≤ n) (z : Spot) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = w ∧ r'.2.1 = { V with opened := update V.opened z.2.1 r'.1 } ∧
        Adds {z} X r.2.2 Y r'.2.2 ∧ r.2.2.2.1.1 z = some r.1 ∧ {z | r.2.2.2.1.1 z ≠ none}.encard ≤ (n + 1 : ℕ) ∧
        Good (N := N) (h := h) k B r.2.2 r'.2.2) 1 ((n + 1 : ℕ) / 2 ^ 512)
      (storeL T N h e P a b C B' (.inr (.G z)) (w, X)) (storeR N h e P C (.inr (.G z)) (V, Y)) := by
  rw [storeL_prim, storeR_prim]
  have l : laying N h C B' (.inr (.G z)) w = running N plain C (call (R := Asked Λ) (.inr (.G z))) w := rfl
  have r : guarded N h call C e P (.inr (.G z)) V = (fun r => (r.1, { r.2 with opened := update V.opened z.2.1 r.1 })) <$>
      V.real N call C (.inr (.G z)) := rfl
  rw [l, r, Vault.real, running_prim, running_prim, hV]
  have el : (Ring.answer N ∅ (Keygen.Links.Prim.G (Λ := Λ) z) w.1).via (route (w.2 (caller (Keygen.Links.Prim.G (Λ := Λ) z))) plain) =
      (·, w.1) <$> vowing (.G z) := rfl
  have er : (Ring.answer N ∅ (Keygen.Links.Prim.G (Λ := Λ) z) w.1).via (route (w.2 (caller (Keygen.Links.Prim.G (Λ := Λ) z))) (reading call)) =
      (·, w.1) <$> call (R := Two Ask.Ans (Note.Ans Λ)) (.inr (.read (.inl z))) := rfl
  rw [el, er]
  simp only [lawWith_map, PMF.map_comp]
  refine Coupled.map ?_
  erw [lawWith_call, lawWith_call]
  rw [pieces_vow, tables_read, Keygen.Links.Vows.host, MoulinUnaided.EngineWire.value, PMF.map_comp, PMF.map_comp]
  rcases m : X.2.1.1 z with _ | u
  · rw [ro_none _ ((c.hashes z).trans m), PMF.map_comp]
    intro φ φ' one le
    rw [one_mul, mean_map, mean_map]
    refine (mean_le_add_bad _ (B := fun u => ¬ Prints N h k B (@update _ _ (fun _ _ => propDecidable _) X.2.1.1 z (some u)) X.2.1.2)
      (fun _ => one _) fun u _ good => le _ _ ?_).trans (add_le_add_right (c.prints.put size m) _)
    dsimp only [Function.comp]
    refine ⟨rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, fun s => by dsimp only; exact put_ne Sum.inr_ne_inl⟩, rfl, fun z' u' q => ?_, fun z' q => ?_⟩,
      put_self .., ?_, ⟨c.answers, fun z' => ?_, not_not.1 good⟩⟩
    · have ne : z' ≠ z := fun c => by rw [c] at q; exact nomatch m.symm.trans q
      dsimp only
      rw [put_ne ne]; exact q
    · dsimp only at q
      by_cases n : z' = z
      · exact .inr n
      · exact .inl (by rwa [put_ne n] at q)
    · push_cast; exact (Keygen.Links.Prints.encard_update ..).trans (by gcongr)
    · dsimp only
      by_cases n : z' = z
      · rw [n, put_self, put_self]
      · rw [put_ne n, put_ne fun c => n (Sum.inl.inj c), c.hashes]
  · rw [ro_some _ ((c.hashes z).trans m), PMF.pure_map, Option.elim_some, PMF.pure_map]
    have same {d} : @update _ _ d X.2.1.1 z (some u) = X.2.1.1 := m ▸ @update_eq_self _ _ d ..
    refine (Coupled.pure ?_).mono (fun _ _ => id) le_rfl zero_le
    simp only [Function.comp, same]
    exact ⟨trivial, rfl, rfl, .refl X Y, m, size.trans (by exact_mod_cast n.le_succ), c⟩
theorem Adds.mono {Z Z' : Set Spot} {X X' : Lower Λ} {Y Y' : Tables Λ} (c : Adds Z X X' Y Y') (l : Z ⊆ Z') : Adds Z' X X' Y Y' :=
  ⟨c.answers, c.streams, c.vowed, c.grows, fun z n => (c.dom z n).imp_right fun m => l m⟩
theorem Adds.size {Z : Set Spot} {X X' : Lower Λ} {Y Y' : Tables Λ} (c : Adds Z X X' Y Y') :
    {z | X'.2.1.1 z ≠ none}.encard ≤ {z | X.2.1.1 z ≠ none}.encard + Z.encard :=
  (Set.encard_le_encard fun z n => (c.dom z n).elim (fun m => .inl m) .inr).trans (Set.encard_union_le ..)
/-- The value that an opening gives, from the value v of G. -/
def valueOf (s : Seat Λ) (j : Party) (v : Vow) : Option Moulin.F :=
  if v.1 = (s.vows j).1 then partialInv shareBits ((s.vows j).2 - v.2) else none
/-- The points of G that the openings of the list r read. -/
def spots (s : Seat Λ) (r : Party → Digest) : Finset Spot := Finset.univ.image fun j => (Λ.sid s.hist.1, j, r j)
theorem card_spots (s : Seat Λ) (r : Party → Digest) : (↑(spots s r) : Set Spot).encard ≤ 128 := by
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Finset.card_image_le).trans (by simp)
/-- The openings of a list, in both games. -/
theorem opened_step {C B' : Finset Party} {k : Desk Λ} {B} {n : ℕ} (w : Store Λ) (V : Vault Λ) (hV : V.store = w) (X : Lower Λ)
    (Y : Tables Λ) (c : Good (N := N) (h := h) k B X Y) (size : {z | X.2.1.1 z ≠ none}.encard ≤ n) (s : Seat Λ) (r : Party → Digest) :
    Coupled (fun u u' => u.1 = u'.1 ∧ u.2.1 = w ∧ u'.2.1 = { V with opened := u'.2.1.opened } ∧ Adds (spots s r) X u.2.2 Y u'.2.2 ∧
        Good (N := N) (h := h) k B u.2.2 u'.2.2 ∧ {z | u.2.2.2.1.1 z ≠ none}.encard ≤ (n + 128 : ℕ) ∧
        ∀ j : Party, j.val < N → u.2.2.2.1.1 (Λ.sid s.hist.1, j, r j) = some (u'.2.1.opened j) ∧ u.1 j = valueOf s j (u'.2.1.opened j))
      1 (128 * ((n + 128 : ℕ) / 2 ^ 512))
      (lawWith (storeL T N h e P a b C B') (each 128 fun j => if j.val < N then s.opened j (r j) else pure (some 0)) (w, X))
      (lawWith (storeR N h e P C) (each 128 fun j => if j.val < N then s.opened j (r j) else pure (some 0)) (V, Y)) := by
  let sid := Λ.sid s.hist.1
  let Z : Set Spot := ↑(spots s r)
  let G (u : (Store Λ × Lower Λ) × (Vault Λ × Tables Λ)) := u.1.2.2.1.1
  let Ok (u : (Store Λ × Lower Λ) × (Vault Λ × Tables Λ)) := Good (N := N) (h := h) k B u.1.2 u.2.2
  let Le (u u' : (Store Λ × Lower Λ) × (Vault Λ × Tables Λ)) : Prop := u'.1.1 = u.1.1 ∧ u'.2.1 = { u.2.1 with opened := u'.2.1.opened } ∧
    (Ok u → Ok u' ∧ Adds Z u.1.2 u'.1.2 u.2.2 u'.2.2 ∧ ∀ m, u'.2.1.opened m = u.2.1.opened m ∨ G u' (sid, m, r m) = some (u'.2.1.opened m))
  have cc := each_on (H := storeL T N h e P a b C B') (H' := storeR N h e P C) (Le := Le)
    (fun u => ⟨rfl, rfl, fun o => ⟨o, .refl _ _, fun _ => .inl rfl⟩⟩)
    (fun {u v z} l l' => ⟨l'.1.trans l.1, by rw [l'.2.1, l.2.1], fun o => ⟨(l'.2.2 (l.2.2 o).1).1, (l.2.2 o).2.1.trans (l'.2.2 (l.2.2 o).1).2.1,
      fun m => by
        rcases (l.2.2 o).2.2 m with a | a <;> rcases (l'.2.2 (l.2.2 o).1).2.2 m with a' | a'
        exacts [.inl (a'.trans a), .inr a', .inr (a' ▸ (l'.2.2 (l.2.2 o).1).2.1.grows _ _ a), .inr a']⟩⟩)
    (f := fun j => if j.val < N then s.opened j (r j) else pure (some 0))
    (f' := fun j => if j.val < N then s.opened j (r j) else pure (some 0))
    (Pre := fun j u => u.1.1 = w ∧ u.2.1.store = w ∧ Ok u ∧ {z | G u z ≠ none}.encard ≤ (n + j : ℕ))
    (Post := fun j y u => Ok u ∧ (j.val < N → G u (sid, j, r j) = some (u.2.1.opened j) ∧ y = valueOf s j (u.2.1.opened j)))
    (ε := (n + 128 : ℕ) / 2 ^ 512) ?_ ?_ (s := ((w, X), (V, Y))) fun j => ⟨rfl, hV, c, size.trans (by gcongr; exact Nat.le_add_right ..)⟩
  · refine cc.mono (fun u u' ⟨e₁, l, p⟩ => ?_) le_rfl le_rfl
    obtain ⟨o', ad, -⟩ := l.2.2 c
    refine ⟨e₁, l.1, l.2.1, ad, o', ad.size.trans ?_, fun j lt => ?_⟩
    · push_cast; exact (add_le_add size (card_spots s r))
    · let J : Fin 128 := j
      exact (p J).2 lt
  · rintro j y u u' l ⟨o, q⟩
    obtain ⟨o', ad, op⟩ := l.2.2 o
    refine ⟨o', fun lt => ?_⟩
    obtain ⟨g, rfl⟩ := q lt
    rcases op j with a | a
    · exact ⟨by rw [a]; exact ad.grows _ _ g, by rw [a]⟩
    · have e := Option.some.inj (a.symm.trans (ad.grows _ _ g))
      exact ⟨a, by rw [e]⟩
  · rintro j ⟨⟨w', X'⟩, ⟨V', Y'⟩⟩ ⟨e₁, e₂, o, sz⟩
    dsimp only at e₁ e₂ o sz
    subst e₁
    by_cases lt : j.val < N
    · simp only [if_pos lt]
      refine map_on ?_
      rw [prim_law, prim_law]
      refine ((g_step w' V' e₂ X' Y' o (n := n + j) sz (sid, j, r j)).mono ?_ le_rfl ?_)
      · rintro ⟨v, W, X''⟩ ⟨v', V'', Y''⟩ ⟨e0, eW, eV, ad, hit, sz', o''⟩
        dsimp only at e0 eW eV ad hit sz' o''
        subst e0 eW eV
        dsimp only
        refine ⟨rfl, ⟨rfl, rfl, fun _ => ⟨o'', ad.mono ?_, fun m => ?_⟩⟩, ⟨o'', fun _ => ⟨?_, ?_⟩⟩, fun i l ⟨_, _, _, _⟩ => ⟨rfl, e₂, o'', sz'.trans ?_⟩⟩
        · rintro z rfl; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
        · by_cases q : m = j
          · subst q; exact .inr (by dsimp only; rw [put_self]; exact hit)
          · exact .inl (put_ne q)
        · rw [put_self]; exact hit
        · rw [put_self]; rfl
        · push_cast; exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_left l n)
      · exact ENNReal.div_le_div_right (by exact_mod_cast (Nat.add_le_add_left (Nat.succ_le_of_lt j.2) n)) _
    · simp only [if_neg lt, lawWith_pure]
      exact (Coupled.pure ⟨rfl, ⟨rfl, rfl, fun o => ⟨o, .refl _ _, fun _ => .inl rfl⟩⟩, ⟨o, fun l => (lt l).elim⟩,
        fun i l p => by simpa using p⟩).mono (fun _ _ => id) le_rfl zero_le

/-! ## All tests on a reply -/
theorem turned_off {O : Finset Party} {z : Λ.Paired Λ.Name Λ.Hist} (a : z.1.2.1 ∉ O) (b : z.1.2.2 ∉ O) : turned O z = z := by
  unfold turned; rw [if_neg (not_or.2 ⟨a, b⟩)]
theorem minmax_mem {i j : Party} {O : Finset Party} (a : i ∉ O) (b : j ∉ O) : min i j ∉ O ∧ max i j ∉ O := by
  rcases le_total i j with l | l
  · rw [min_eq_left l, max_eq_right l]; exact ⟨a, b⟩
  · rw [min_eq_right l, max_eq_left l]; exact ⟨b, a⟩
theorem tag_apart {k : Desk Λ} {B} (w : Store Λ) (i j : Party) (x : Echoed) (d : Λ.Hist) : ¬ Apart N h k B (tagCell w i j x d) := by
  unfold tagCell Apart
  rintro (⟨_, _, c⟩ | c | ⟨_, _, _, _, _, _, c⟩)
  · have := turned_snd (w.2 i) ((w.1.names i j, min i j, max i j), j, i, .tag x d)
    revert c; generalize turned (w.2 i) _ = z at this; obtain ⟨n, z⟩ := z; cases this; exact id
  · have := turned_snd (w.2 i) ((w.1.names i j, min i j, max i j), j, i, .tag x d)
    revert c; generalize turned (w.2 i) _ = z at this; obtain ⟨n, z⟩ := z; cases this; exact id
  · have := congrArg Prod.snd c
    rw [turned_snd, Vault.cell, turned_snd] at this
    cases this
/-- The view of a party that sent on the same history in the same round. -/
theorem said_view {k : Desk Λ} {B o} (ord : Orderly N h k B o) {i j : Party} {w : View} (r : 23 ≤ (k.seats i).round)
    (c : k.said j (k.seats i).round = some ((k.seats i).hist, w)) : w = (k.seats i).view :=
  Views.unique (ord.sent j _ _ _ c).view (ord.sent i _ _ _ (ord.now i r)).view
/-- A tag that passes from an honest peer was made by it on the history of the receiver. -/
theorem echo_of {k : Desk Λ} {B g n x y} (c : Core T N h F e P a b k B g n x y) {i : Party} (hi : i ∈ honest N k.fallen) {x' : Party → Echoed}
    (r : 23 ≤ (k.seats i).round) (pass : ∀ j, Peer N i j → j ∉ k.vault.store.2 i →
      x.2.2.1 (tagCell k.vault.store i j (x' j) (k.seats i).hist) ≠ none) :
    ∀ j ∈ honest N k.fallen, j ≠ i → names k j i = names k i j ∧ Made k j (k.seats i).hist (x' j) := by
  intro j hj n
  have hi' := (Plays.mem_honest.1 hi).2; have hj' := (Plays.mem_honest.1 hj).2
  have oi : i ∉ k.vault.store.2 i := fun m => hi' (c.order.out i m)
  have oj : j ∉ k.vault.store.2 i := fun m => hj' (c.order.out i m)
  have p := pass j ⟨(Plays.mem_honest.1 hj).1, n⟩ oj
  rw [tagCell, turned_off (minmax_mem oi oj).1 (minmax_mem oi oj).2] at p
  rcases c.tags _ i j _ _ hi' hj' p with ⟨a, m⟩ | z | ⟨-, l⟩
  · exact ⟨a.symm, m⟩
  · omega
  · exact (lt_irrefl _ l).elim
theorem tested_tag {k : Desk Λ} {i : Party} (me : (k.seats i).me = i) (w : Store Λ) (j : Party) (x : Echoed) :
    Tested k i (tagCell w (k.seats i).me j x (k.seats i).hist) := by
  have := turned_snd (w.2 (k.seats i).me) ((w.1.names (k.seats i).me j, min (k.seats i).me j, max (k.seats i).me j), j, (k.seats i).me, .tag x (k.seats i).hist)
  unfold tagCell
  generalize turned _ _ = z at this
  obtain ⟨n, z⟩ := z
  cases this
  exact ⟨me, rfl⟩
/-- What the tests of tags on a reply keep, for a relation at the start. -/
theorem tags_keep {k : Desk Λ} {B} {n : ℕ} {i : Party} {x x' : Lower Λ} {y y' : Tables Λ}
    (me : (k.seats i).me = i) {x'' : Party → Echoed}
    (q : Quiet (fun z => ∃ j, z = tagCell k.vault.store (k.seats i).me j (x'' j) (k.seats i).hist) x x' y y')
    (hs : ∀ z, y.2 (.inl z) = x.2.1.1 z) (size : {z | x.2.1.1 z ≠ none}.encard ≤ n) (pr : Prints N h k B x.2.1.1 x.2.1.2) :
    Gains (Tested k i) x x' y y' ∧ (∀ z, y'.2 (.inl z) = x'.2.1.1 z) ∧ (∀ z u, x.2.1.1 z = some u → x'.2.1.1 z = some u) ∧
      {z | x'.2.1.1 z ≠ none}.encard ≤ (n + 128 : ℕ) ∧ Prints N h k B x'.2.1.1 x'.2.1.2 := by
  refine ⟨q.gains.mono fun z ⟨j, e⟩ => e ▸ tested_tag me _ j _, fun z => (q.right z).trans ((hs z).trans (congrFun q.left z).symm),
    fun z u m => by rw [q.left]; exact m, by rw [q.left]; exact size.trans (by push_cast; exact le_self_add), ?_⟩
  rw [q.left, q.gains.vowed]; exact pr
theorem hears : Hears := by
  intro Λ T N h loads E F e P a b fit keep pt k B g n x y i p tags c hi ht
  have me : (k.seats i).me = i := c.order.me i
  have fits := fits_of_take ht
  have hz (x' : Party → Echoed) (j : Party) : x.2.2.1 (tagCell k.vault.store (k.seats i).me j (x' j) (k.seats i).hist) =
      y.2 (.inr (tagCell k.vault.store (k.seats i).me j (x' j) (k.seats i).hist)) := c.cells.same _ (tag_apart (N := N) (h := h) (k := k) (B := B) _ _ _ _ _)
  have er : 128 * (1 / 2 ^ 256 : ℝ≥0∞) ≤ 128 * ((n + 128 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256 := by rw [mul_one_div]; exact le_add_self
  have pass (x' : Party → Echoed) (q : ∀ j, Peer N (k.seats i).me j → j ∉ k.vault.store.2 (k.seats i).me →
      x.2.2.1 (tagCell k.vault.store (k.seats i).me j (x' j) (k.seats i).hist) ≠ none) (r : 23 ≤ (k.seats i).round) :=
    echo_of c hi r (x' := x') (by rw [me] at q; exact q)
  generalize hq : Part.cut N p = q at fits ⊢
  cases q
  case digits J =>
    refine ((tested_step (T := T) (h := h) (e := e) (P := P) (a := a) (b := b) (C := k.fallen) (B := B.getD k.fallen) k.vault.store k.vault rfl
      x y c.answers (k.seats i) (fun _ => .weights) tags (hz _)).mono ?_ le_rfl er)
    rintro ⟨ok, w', X'⟩ ⟨ok', V', Y'⟩ ⟨e₁, e₂, e₃, q, ps⟩
    dsimp only at e₁ e₂ e₃ q ps
    subst e₁ e₂ e₃
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := tags_keep me q c.hashes c.size c.prints
    refine ⟨rfl, rfl, rfl, g₁, g₂, g₃, g₄, g₅, fun ok => ⟨fun _ j hj n => ?_, nofun, nofun⟩⟩
    have r : (k.seats i).round = 28 := fits
    obtain ⟨a₁, w, a₂⟩ := pass _ (ps ok) (by omega) j hj n
    have a₂' : k.said j (k.seats i).round = some ((k.seats i).hist, w) := by rw [r]; exact a₂
    exact ⟨by rw [← said_view c.order (by omega) a₂']; exact a₂', a₁, nofun, nofun⟩
  case vows cc =>
    refine map_on ((tested_step (T := T) (h := h) (e := e) (P := P) (a := a) (b := b) (C := k.fallen) (B := B.getD k.fallen) k.vault.store
      k.vault rfl x y c.answers (k.seats i) (fun j => .vow (cc j)) tags (hz _)).mono ?_ le_rfl er)
    rintro ⟨ok, w', X'⟩ ⟨ok', V', Y'⟩ ⟨e₁, e₂, e₃, q, ps⟩
    dsimp only at e₁ e₂ e₃ q ps
    subst e₁ e₂ e₃
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := tags_keep me q c.hashes c.size c.prints
    refine ⟨rfl, rfl, rfl, g₁, g₂, g₃, g₄, g₅, fun ok => ⟨fun _ j hj n => ?_, nofun, nofun⟩⟩
    have r : (k.seats i).round = 30 := fits
    obtain ⟨a₁, ⟨w, a₂⟩, a₃⟩ := pass _ (ps ok.2) (by omega) j hj n
    have a₂' : k.said j (k.seats i).round = some ((k.seats i).hist, w) := by rw [r]; exact a₂
    exact ⟨by rw [← said_view c.order (by omega) a₂']; exact a₂', a₁, fun _ e => by cases e; exact a₃, nofun⟩
  case openings rr =>
    have r : (k.seats i).round = 31 := fits
    refine (seq_on ((tested_step (T := T) (h := h) (e := e) (P := P) (a := a) (b := b) (C := k.fallen) (B := B.getD k.fallen)
      k.vault.store k.vault rfl x y c.answers (k.seats i) (fun j => .opening (rr j)) tags (hz _)))
      fun u u' ⟨e₁, e₂, e₃, q, ps⟩ => ?_).mono (fun _ _ => id) le_rfl (by rw [add_comm, mul_one_div])
    obtain ⟨ok, w', X'⟩ := u
    obtain ⟨ok', V', Y'⟩ := u'
    dsimp only at e₁ e₂ e₃ q ps ⊢
    subst e₁ e₂ e₃
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := tags_keep me q c.hashes c.size c.prints
    refine (seq_on (ε' := 0) (opened_step (T := T) (h := h) (e := e) (P := P) (a := a) (b := b) (C := k.fallen) (B' := B.getD k.fallen)
      (k := k) (B := B) (n := n) k.vault.store k.vault rfl X' Y' ⟨g₁.answers.1, g₂, g₅⟩ (by rw [q.left]; exact c.size) (k.seats i) rr)
      fun v v' ⟨f₁, f₂, f₃, ad, o, sz, op⟩ => ?_).mono (fun _ _ => id) le_rfl (add_zero _).le
    obtain ⟨xs, w'', X''⟩ := v
    obtain ⟨xs', V'', Y''⟩ := v'
    dsimp only at f₁ f₂ f₃ ad o sz op ⊢
    subst f₁ f₂
    rw [lawWith_pure, lawWith_pure]
    refine (Coupled.pure ⟨rfl, rfl, f₃, ?_, o.hashes, fun z u m => ad.grows z u (g₃ z u m), ?_, o.prints, fun ok => ⟨fun _ j hj n => ?_, ?_, ?_⟩⟩).mono
      (fun _ _ => id) le_rfl zero_le
    · exact ⟨⟨o.answers, fun z u m => ad.answers.1 ▸ g₁.answers.2 z u m⟩, fun z => by rw [ad.streams.1, ad.streams.2]; exact g₁.cells z,
        by rw [ad.streams.1]; exact g₁.used, by rw [ad.vowed]; exact g₁.vowed⟩
    · exact sz
    · obtain ⟨a₁, ⟨w, a₂⟩, a₃⟩ := pass _ (ps ok.2.1) (by omega) j hj n
      have a₂' : k.said j (k.seats i).round = some ((k.seats i).hist, w) := by rw [r]; exact a₂
      exact ⟨by rw [← said_view c.order (by omega) a₂']; exact a₂', a₁, nofun, fun _ e => by cases e; exact a₃⟩
    · intro _ e; cases e; have o1 := ok.1; rw [me] at o1; exact o1
    · intro _ e j l
      cases e
      obtain ⟨h₁, h₂⟩ := op j l
      refine ⟨h₁, ?_⟩
      have s := ok.2.2.1 j
      rw [h₂, valueOf] at s
      split_ifs at s with q'
      exacts [q', (Option.not_isSome_iff_eq_none.2 rfl s).elim]
  all_goals
    refine (Coupled.pure ⟨rfl, rfl, rfl, .refl c.answers, c.hashes, fun _ _ => id, c.size.trans (by push_cast; exact le_self_add),
      c.prints, fun _ => ⟨fun rr _ _ _ => ?_, nofun, nofun⟩⟩).mono (fun _ _ => id) le_rfl zero_le
    simp only [Fits] at fits
    omega
end Graupel.Adaptive.Keygen.Wire.Guard
