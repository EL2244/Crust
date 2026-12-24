import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Calls
/-! # Part (b) on real messages, the points and the commitment of h: the tests on a reply -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open MoulinUnaided (Bits shareBits)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
namespace Hearing

/-! ## Views and rounds -/
theorem views_unique {t : Answers} {l : List (Λ.Past ⊕ Part)} {ι : ℕ} {w w' : View} (u : Wire.Guard.Views t l ι w)
    (u' : Wire.Guard.Views t l ι w') : w = w' := by
  have all {l ι w} (u : Wire.Guard.Views (Λ := Λ) t l ι w) : ∀ {l' ι' w'}, Wire.Guard.Views t l' ι' w' → l' = l → ι' = ι → w = w' := by
    induction u with
    | start past =>
      intro _ _ _ u' c _
      cases u' with
      | start => rfl
      | next => cases past <;> cases c
    | next _ m ih =>
      intro _ _ _ u' c c'
      cases u' with
      | start past => cases past <;> cases c
      | next u' m' =>
        obtain ⟨c₁, c₂⟩ := List.cons.inj c
        cases c₁
        obtain rfl := ih u' c₂ (Nat.succ.inj c')
        obtain rfl := Nat.succ.inj c'
        obtain ⟨q, a, r⟩ := m.reads
        obtain ⟨q', a', r'⟩ := m'.reads
        obtain rfl := Option.some.inj (a.symm.trans a')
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
theorem with_left {α β : Type} {Rel : α → β → Prop} {I : α → Prop} {p : PMF α} {q : PMF β} {ε : ℝ≥0∞} (c : Coupled Rel 1 ε p q)
    (m : ∀ a ∈ p.support, I a) : Coupled (fun a b => I a ∧ Rel a b) 1 ε p q := fun φ φ' one le => by
  refine le_trans (mean_mono p fun a ha => ?_) (c (fun a => if I a then φ a else 0) φ' (fun a => ?_) fun a b r => ?_)
  · rw [if_pos (m a ha)]
  · split_ifs; exacts [one a, zero_le_one]
  · split_ifs with l; exacts [le a b ⟨l, r⟩, zero_le]
theorem card_key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem guessed (c : Λ.Paired Λ.Name Λ.Hist) (t : Key) (x : Ground Λ U) : mean (pieces h U e S (.inr (.inr (.read ⟨.inl c, none⟩))) x)
    (fun r => ind (x.2.2.1 (.inl c) = none ∧ (r.1 : Lines).2.2 = t)) ≤ 1 / 2 ^ 256 := by
  rcases m : x.2.2.1 (.inl c) with _ | u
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
/-- The cell of a tag from j to i on the history s, under the name that i holds. -/
def tagCell (w : Store Λ) (i j : Party) (u : Keygen.Links.Echoed) (s : Λ.Hist) : Secret Λ :=
  .inl (turned (w.2 i) ((w.1.names i j, min i j, max i j), j, i, .tag u s))
theorem prim_law {σ : Type} (H : Hosting (Told Λ) σ) (c : Keygen.Links.Prim Λ) (s : σ) : lawWith H (prim c) s = H (.inr c) s := lawWith_call ..
/-- One test of a tag. It passes on a fresh cell with chance 2 ^ (-256). -/
theorem test_step {C : Finset Party} (V : Vault Λ) (X : Ground Λ U) (Y : Tables Λ U) (q : Y.2 = X.1)
    (i j : Party) (u : Keygen.Links.Echoed) (s : Λ.Hist) (t : Key) (hz : X.2.2.1 (tagCell V.store i j u s) = Y.1 (.inr (tagCell V.store i j u s))) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = V ∧ Quiet P (· = tagCell V.store i j u s) X r.2.2 Y r'.2.2 ∧
        (r.1 → j ∉ V.store.2 i → X.2.2.1 (tagCell V.store i j u s) ≠ none)) 1 (1 / 2 ^ 256)
      (lawWith (storeL h U P o e S C) (prim (.test i j u s t)) (V.store, X)) (lawWith (storeR h U P e S C) (prim (.test i j u s t)) (V, Y)) := by
  refine call_on (c := .inr (.test i j u s t)) ?_
  have l : (laying h P o e C (.inr (.test i j u s t)) V.store : Pieces Λ T N F _) =
      (fun r : Lines => (r.2.2 = t, V.store)) <$> readAt ⟨tagCell V.store i j u s, none⟩ := by
    refine (real_eq C (.test i j u s t) V.store).trans ?_
    simp only [Ring.answer, Ring.stream, notMem_empty, ↓reduceIte, via_map, Functor.map_map]
    rfl
  have r : guarded N h (relay T N F P) C e S (.inr (.test i j u s t)) V =
      (fun r : Lines => (r.2.2 = t, V)) <$> note (.read (.inr (tagCell V.store i j u s))) := by
    show V.real N (relay T N F P) C (.inr (.test i j u s t)) = _
    rw [Vault.real, Wire.Guard.running_prim]
    simp only [Ring.answer, Ring.stream, notMem_empty, ↓reduceIte, via_map, Functor.map_map]
    rfl
  rw [l, r]
  refine map_on ?_
  erw [law_readAt, note, lawWith_call]
  refine (except (read_same (h := h) (e := e) (S := S) (P := P) _ q hz)
    (Bad := fun r => X.2.2.1 (tagCell V.store i j u s) = none ∧ (r.1 : Lines).2.2 = t) (guessed ..)).mono ?_ le_rfl le_rfl
  rintro ⟨v, X'⟩ ⟨v', Y'⟩ ⟨⟨rfl, g, -⟩, n⟩
  exact ⟨rfl, rfl, rfl, g, fun p _ f => n ⟨f, by simpa using p⟩⟩
/-- All tests of tags on a reply. -/
theorem tested_step {C : Finset Party} (V : Vault Λ) (X : Ground Λ U) (Y : Tables Λ U) (q : Y.2 = X.1)
    (s : Seat Λ) (x : Party → Keygen.Links.Echoed) (t : Party → Key)
    (hz : ∀ j, X.2.2.1 (tagCell V.store s.me j (x j) s.hist) = Y.1 (.inr (tagCell V.store s.me j (x j) s.hist))) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = V ∧
        Quiet P (fun c => ∃ j, c = tagCell V.store s.me j (x j) s.hist) X r.2.2 Y r'.2.2 ∧
        (r.1 → ∀ j, Peer N s.me j → j ∉ V.store.2 s.me → X.2.2.1 (tagCell V.store s.me j (x j) s.hist) ≠ none)) 1 (128 * (1 / 2 ^ 256))
      (lawWith (storeL h U P o e S C) (s.tested N x t) (V.store, X)) (lawWith (storeR h U P e S C) (s.tested N x t) (V, Y)) := by
  let A := fun c => ∃ j, c = tagCell V.store s.me j (x j) s.hist
  let Le (u u' : (Store Λ × Ground Λ U) × (Vault Λ × Tables Λ U)) : Prop := u'.1.1 = u.1.1 ∧ u'.2.1 = u.2.1 ∧
    (u.2.2.2 = u.1.2.1 → Quiet P A u.1.2 u'.1.2 u.2.2 u'.2.2)
  have c := each_on (H := storeL h U P o e S C) (H' := storeR h U P e S C) (Le := Le)
    (fun u => ⟨rfl, rfl, fun q => .refl q⟩)
    (fun {u v z} l l' => ⟨l'.1.trans l.1, l'.2.1.trans l.2.1, fun q => (l.2.2 q).trans (l'.2.2 (l.2.2 q).gains.below.1)⟩)
    (f := fun j => if Peer N s.me j then Not <$> prim (.test s.me j (x j) s.hist (t j)) else pure False)
    (f' := fun j => if Peer N s.me j then Not <$> prim (.test s.me j (x j) s.hist (t j)) else pure False)
    (Pre := fun j u => u.1.1 = V.store ∧ u.2.1 = V ∧ u.2.2.2 = u.1.2.1 ∧
      u.1.2.2.2.1 (tagCell V.store s.me j (x j) s.hist) = X.2.2.1 (tagCell V.store s.me j (x j) s.hist) ∧
      u.1.2.2.2.1 (tagCell V.store s.me j (x j) s.hist) = u.2.2.1 (.inr (tagCell V.store s.me j (x j) s.hist)))
    (Post := fun j y _ => ¬ y → Peer N s.me j → j ∉ V.store.2 s.me → X.2.2.1 (tagCell V.store s.me j (x j) s.hist) ≠ none)
    (ε := 1 / 2 ^ 256) (fun _ _ _ _ _ p => p) ?_ (s := ((V.store, X), (V, Y))) fun j => ⟨rfl, rfl, q, rfl, hz j⟩
  · refine map_on (c.mono (fun r r' ⟨e₁, l, p⟩ => ⟨by simp only [e₁], l.1, l.2.1, l.2.2 q, fun all j m n => ?_⟩) le_rfl le_rfl)
    exact p j (fun q => all j q) m n
  · rintro j ⟨⟨w', X'⟩, ⟨V', Y'⟩⟩ ⟨e₁, e₂, q, k, k'⟩
    dsimp only at e₁ e₂ q k k'
    subst e₁ e₂
    by_cases m : Peer N s.me j
    · simp only [if_pos m]
      refine map_on ((test_step V' X' Y' q s.me j (x j) s.hist (t j) k').mono ?_ le_rfl le_rfl)
      rintro ⟨u, W, X''⟩ ⟨u', V'', Y''⟩ ⟨a₁, a₂, a₃, g, p⟩
      dsimp only at a₁ a₂ a₃ g p
      subst a₁ a₂
      obtain rfl : V' = V'' := a₃.symm
      refine ⟨rfl, ⟨rfl, rfl, fun _ => g.mono fun z e => ⟨j, e⟩⟩, fun n _ c => k ▸ p (by simpa using n) c, fun i l ⟨_, _, q', a, a'⟩ => ?_⟩
      have ne : tagCell V'.store s.me i (x i) s.hist ≠ tagCell V'.store s.me j (x j) s.hist := fun c => by
        have := congrArg (fun z : Λ.Paired Λ.Name Λ.Hist => z.2.1) (Sum.inl.inj c)
        simp only [Wire.Guard.turned_snd] at this
        exact (ne_of_lt l) this.symm
      obtain ⟨e₁, e₂⟩ := g.gains.off ne
      exact ⟨rfl, rfl, g.gains.below.1, e₁.trans a, e₁.trans (a'.trans e₂.symm)⟩
    · simp only [if_neg m, lawWith_pure]
      exact (Coupled.pure ⟨rfl, ⟨rfl, rfl, fun q => .refl q⟩, fun _ m' => (m m').elim, fun _ _ p => by simpa using p⟩).mono (fun _ _ => id) le_rfl zero_le

/-! ## One call of G by a party -/
variable (h) in
/-- The tables of G agree and are free of forbidden first parts. -/
structure Good (k : Wire.Desk Λ) (B : Option (Finset Party)) (X : Ground Λ U) (Y : Tables Λ U) : Prop where
  below : Y.2 = X.1
  hashes : ∀ c, Y.1 (.inl c) = X.2.1.1 c
  prints : Prints N h k B X.2.1.1 X.2.1.2
variable (P) in
/-- From X to X' the table of G grows, and the streams stay. -/
structure Adds (X X' : Ground Λ U) (Y Y' : Tables Λ U) : Prop where
  gains : Gains P (fun _ => False) X X' Y Y'
  grows : ∀ c u, X.2.1.1 c = some u → X'.2.1.1 c = some u
theorem Adds.refl {X : Ground Λ U} {Y : Tables Λ U} (q : Y.2 = X.1) : Adds P X X Y Y := ⟨.refl q, fun _ _ => id⟩
theorem Adds.trans {X X' X'' : Ground Λ U} {Y Y' Y'' : Tables Λ U} (c : Adds P X X' Y Y') (c' : Adds P X' X'' Y' Y'') :
    Adds P X X'' Y Y'' := ⟨c.gains.trans c'.gains, fun z u m => c'.grows z u (c.grows z u m)⟩
theorem g_step {C : Finset Party} {k : Wire.Desk Λ} {B} {n : ℕ} (V : Vault Λ) (X : Ground Λ U) (Y : Tables Λ U)
    (c : Good h k B X Y) (size : {c | X.2.1.1 c ≠ none}.encard ≤ n) (z : Wire.Spot) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = { V with opened := update V.opened z.2.1 r'.1 } ∧
        Adds P X r.2.2 Y r'.2.2 ∧ r.2.2.2.1.1 z = some r.1 ∧ {c | r.2.2.2.1.1 c ≠ none}.encard ≤ (n + 1 : ℕ) ∧
        Good h k B r.2.2 r'.2.2 ∧ ∀ c, r.2.2.2.1.1 c ≠ none → X.2.1.1 c ≠ none ∨ c = z) 1 ((n + 1 : ℕ) / 2 ^ 512)
      (lawWith (storeL h U P o e S C) (prim (.G z)) (V.store, X)) (lawWith (storeR h U P e S C) (prim (.G z)) (V, Y)) := by
  refine call_on (c := .inr (.G z)) ?_
  have l : (laying h P o e C (.inr (.G z)) V.store : Pieces Λ T N F _) = (·, V.store) <$> call (R := Piece.Ans) (.inr (.inl (.G z))) := rfl
  have r : guarded N h (relay T N F P) C e S (.inr (.G z)) V =
      (fun u : Vow => (u, { V with opened := update V.opened z.2.1 u })) <$> note (.read (.inl z)) := rfl
  rw [l, r]
  refine map_on ?_
  rw [lawWith_call, note, lawWith_call]
  have dom : ∀ r ∈ (pieces h U e S (.inr (.inl (.G z))) X).support, ∀ c, r.2.2.1.1 c ≠ none → X.2.1.1 c ≠ none ∨ c = z := fun r m c l => by
    rw [pieces_vow, Keygen.Links.Vows.host, MoulinUnaided.EngineWire.value, PMF.map_comp, PMF.map_comp] at m
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    dsimp only [Function.comp] at l
    by_cases n : c = z
    exacts [.inr n, .inl (by rwa [put_ne n] at l)]
  exact (with_left (hash_same (P := P) (A := fun _ => False) z c.below c.hashes c.prints size) dom).mono
    (fun r r' a => ⟨a.2.1, rfl, rfl, ⟨a.2.2.1, a.2.2.2.2.1⟩, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, ⟨a.2.2.1.below.1, a.2.2.2.1, a.2.2.2.2.2.2.2⟩, a.1⟩)
    le_rfl le_rfl
/-- The value that an opening gives, from the value v of G. -/
def valueOf (s : Seat Λ) (j : Party) (v : Vow) : Option Moulin.F :=
  if v.1 = (s.vows j).1 then partialInv shareBits ((s.vows j).2 - v.2) else none
/-- The openings of a list, in both games. -/
theorem opened_step {C : Finset Party} {k : Wire.Desk Λ} {B} {n : ℕ} (V : Vault Λ) (X : Ground Λ U)
    (Y : Tables Λ U) (c : Good h k B X Y) (size : {c | X.2.1.1 c ≠ none}.encard ≤ n) (s : Seat Λ) (r : Party → Digest) :
    Coupled (fun u u' => u.1 = u'.1 ∧ u.2.1 = V.store ∧ u'.2.1 = { V with opened := u'.2.1.opened } ∧ Adds P X u.2.2 Y u'.2.2 ∧
        Good h k B u.2.2 u'.2.2 ∧ {c | u.2.2.2.1.1 c ≠ none}.encard ≤ (n + 128 : ℕ) ∧
        ∀ j : Party, j.val < N → u.2.2.2.1.1 (Λ.sid s.hist.1, j, r j) = some (u'.2.1.opened j) ∧ u.1 j = valueOf s j (u'.2.1.opened j))
      1 (128 * ((n + 128 : ℕ) / 2 ^ 512))
      (lawWith (storeL h U P o e S C) (each 128 fun j => if j.val < N then s.opened j (r j) else pure (some 0)) (V.store, X))
      (lawWith (storeR h U P e S C) (each 128 fun j => if j.val < N then s.opened j (r j) else pure (some 0)) (V, Y)) := by
  let sid := Λ.sid s.hist.1
  let G (u : (Store Λ × Ground Λ U) × (Vault Λ × Tables Λ U)) := u.1.2.2.1.1
  let Ok (u : (Store Λ × Ground Λ U) × (Vault Λ × Tables Λ U)) := Good h k B u.1.2 u.2.2
  let Size (u : (Store Λ × Ground Λ U) × (Vault Λ × Tables Λ U)) (m : ℕ) : Prop := {c | G u c ≠ none}.encard ≤ m
  let Le (u u' : (Store Λ × Ground Λ U) × (Vault Λ × Tables Λ U)) : Prop := u'.1.1 = u.1.1 ∧ u'.2.1 = { u.2.1 with opened := u'.2.1.opened } ∧
    (Ok u → Ok u' ∧ Adds P u.1.2 u'.1.2 u.2.2 u'.2.2 ∧ ∀ m, u'.2.1.opened m = u.2.1.opened m ∨ G u' (sid, m, r m) = some (u'.2.1.opened m))
  have cc := each_on (H := storeL h U P o e S C) (H' := storeR h U P e S C)
    (Le := fun u u' => Le u u' ∧ (Ok u → ∀ c, G u' c ≠ none → G u c ≠ none ∨ ∃ j, c = (sid, j, r j)))
    (fun u => ⟨⟨rfl, rfl, fun o => ⟨o, .refl o.below, fun _ => .inl rfl⟩⟩, fun _ _ => .inl⟩)
    (fun {u v z} ⟨l, d⟩ ⟨l', d'⟩ => ⟨⟨l'.1.trans l.1, by rw [l'.2.1, l.2.1], fun o => ⟨(l'.2.2 (l.2.2 o).1).1, (l.2.2 o).2.1.trans (l'.2.2 (l.2.2 o).1).2.1,
      fun m => by
        rcases (l.2.2 o).2.2 m with a | a <;> rcases (l'.2.2 (l.2.2 o).1).2.2 m with a' | a'
        exacts [.inl (a'.trans a), .inr a', .inr (a' ▸ (l'.2.2 (l.2.2 o).1).2.1.grows _ _ a), .inr a']⟩⟩,
      fun o c m => (d' (l.2.2 o).1 c m).elim (d o c) .inr⟩)
    (f := fun j => if j.val < N then s.opened j (r j) else pure (some 0))
    (f' := fun j => if j.val < N then s.opened j (r j) else pure (some 0))
    (Pre := fun j u => u.1.1 = V.store ∧ u.2.1.store = V.store ∧ Ok u ∧ Size u (n + j))
    (Post := fun j y u => Ok u ∧ (j.val < N → G u (sid, j, r j) = some (u.2.1.opened j) ∧ y = valueOf s j (u.2.1.opened j)))
    (ε := (n + 128 : ℕ) / 2 ^ 512) ?_ ?_ (s := ((V.store, X), (V, Y))) fun j => ⟨rfl, rfl, c, size.trans (by gcongr; exact Nat.le_add_right ..)⟩
  · refine cc.mono (fun u u' ⟨e₁, ⟨l, dom⟩, p⟩ => ?_) le_rfl le_rfl
    obtain ⟨o', ad, -⟩ := l.2.2 c
    refine ⟨e₁, l.1, l.2.1, ad, o', ?_, fun j lt => (p j).2 lt⟩
    have card : (Set.range fun j : Party => (sid, j, r j)).encard ≤ 128 := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le ..).trans (by simp [Set.encard_univ])
    refine (Set.encard_le_encard (t := {c | X.2.1.1 c ≠ none} ∪ Set.range fun j : Party => (sid, j, r j)) fun z m =>
      (dom c z m).imp id fun ⟨j, q⟩ => ⟨j, q.symm⟩).trans ((Set.encard_union_le ..).trans ?_)
    push_cast; exact add_le_add size card
  · rintro j y u u' ⟨l, -⟩ ⟨o, q⟩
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
      rw [← e₂]
      refine ((g_step (P := P) V' X' Y' o (n := n + j) sz (sid, j, r j)).mono ?_ le_rfl ?_)
      · rintro ⟨v, W, X''⟩ ⟨v', V'', Y''⟩ ⟨e0, eW, eV, ad, hit, sz', o'', dom⟩
        dsimp only at e0 eW eV ad hit sz' o'' dom
        subst e0 eW eV
        dsimp only
        refine ⟨rfl, ⟨⟨rfl, rfl, fun _ => ⟨o'', ad, fun m => ?_⟩⟩, fun _ c m => (dom c m).imp_right fun q => ⟨j, q⟩⟩,
          ⟨o'', fun _ => ⟨?_, ?_⟩⟩, fun i l ⟨_, _, _, _⟩ => ⟨rfl, rfl, o'', sz'.trans ?_⟩⟩
        · by_cases q : m = j
          · subst q; exact .inr (by dsimp only; rw [put_self]; exact hit)
          · exact .inl (put_ne q)
        · rw [put_self]; exact hit
        · rw [put_self]; rfl
        · push_cast; exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_left l n)
      · exact ENNReal.div_le_div_right (by exact_mod_cast (Nat.add_le_add_left (Nat.succ_le_of_lt j.2) n)) _
    · simp only [if_neg lt, lawWith_pure]
      exact (Coupled.pure ⟨rfl, ⟨⟨rfl, rfl, fun o => ⟨o, .refl o.below, fun _ => .inl rfl⟩⟩, fun _ _ => .inl⟩, ⟨o, fun l => (lt l).elim⟩,
        fun i l p => by simpa using p⟩).mono (fun _ _ => id) le_rfl zero_le

/-! ## All tests on a reply -/
theorem minmax_mem {i j : Party} {O : Finset Party} (a : i ∉ O) (b : j ∉ O) : min i j ∉ O ∧ max i j ∉ O := by
  rcases le_total i j with l | l
  · rw [min_eq_left l, max_eq_right l]; exact ⟨a, b⟩
  · rw [min_eq_right l, max_eq_left l]; exact ⟨b, a⟩
theorem tag_apart {k : Wire.Desk Λ} (w : Store Λ) (i j : Party) (u) (s : Λ.Hist) : ¬ Apart h k (tagCell w i j u s) := by
  unfold tagCell turned; split_ifs <;> exact tag_free
/-- The view of a party that sent on the same history in the same round. -/
theorem said_view {k : Wire.Desk Λ} {B t} (ord : Wire.Guard.Orderly N h k B t) {i j : Party} {w : View} (r : 23 ≤ (k.seats i).round)
    (c : k.said j (k.seats i).round = some ((k.seats i).hist, w)) : w = (k.seats i).view :=
  views_unique (ord.sent j _ _ _ c).view (ord.sent i _ _ _ (ord.now i r)).view
/-- A tag that passes from an honest peer was made by it on the history of the receiver. -/
theorem echo_of {k : Wire.Desk Λ} {B n} {x : Ground Λ U} {z} (c : Core h P e k B n x z) {i : Party} (hi : i ∈ honest N k.fallen)
    {x' : Party → Keygen.Links.Echoed} (r : 23 ≤ (k.seats i).round) (pass : ∀ j, Peer N i j → j ∉ k.vault.store.2 i →
      x.2.2.1 (tagCell k.vault.store i j (x' j) (k.seats i).hist) ≠ none) :
    ∀ j ∈ honest N k.fallen, j ≠ i → Wire.Guard.names k j i = Wire.Guard.names k i j ∧ Made k j (k.seats i).hist (x' j) := by
  intro j hj n
  have hi' := (mem_honest.1 hi).2; have hj' := (mem_honest.1 hj).2
  have oi : i ∉ k.vault.store.2 i := fun m => hi' (c.order.out i m)
  have oj : j ∉ k.vault.store.2 i := fun m => hj' (c.order.out i m)
  have p := pass j ⟨(mem_honest.1 hj).1, n⟩ oj
  rw [tagCell, turned, if_neg (not_or.2 (minmax_mem oi oj))] at p
  rcases c.tags _ i j _ _ hi' hj' p with ⟨a, m⟩ | z | ⟨-, l⟩
  · exact ⟨a.symm, m⟩
  · omega
  · exact (lt_irrefl _ l).elim
theorem tested_tag {k : Wire.Desk Λ} {i : Party} (me : (k.seats i).me = i) (w : Store Λ) (j : Party) (u) :
    Wire.Guard.Tested k i (tagCell w (k.seats i).me j u (k.seats i).hist) := by
  unfold tagCell turned; split_ifs <;> exact ⟨me, rfl⟩
/-- What the tests of tags on a reply keep, for a relation at the start. -/
theorem tags_keep {k : Wire.Desk Λ} {B} {n : ℕ} {i : Party} {x x' : Ground Λ U} {z z' : Tables Λ U}
    (me : (k.seats i).me = i) {x'' : Party → Keygen.Links.Echoed}
    (q : Quiet P (fun c => ∃ j, c = tagCell k.vault.store (k.seats i).me j (x'' j) (k.seats i).hist) x x' z z')
    (hs : ∀ c, z.1 (.inl c) = x.2.1.1 c) (size : {c | x.2.1.1 c ≠ none}.encard ≤ n) (pr : Prints N h k B x.2.1.1 x.2.1.2) :
    Gains P (Wire.Guard.Tested k i) x x' z z' ∧ (∀ c, z'.1 (.inl c) = x'.2.1.1 c) ∧ (∀ c u, x.2.1.1 c = some u → x'.2.1.1 c = some u) ∧
      {c | x'.2.1.1 c ≠ none}.encard ≤ (n + 128 : ℕ) ∧ Prints N h k B x'.2.1.1 x'.2.1.2 := by
  refine ⟨q.gains.mono fun c ⟨j, e⟩ => e ▸ tested_tag me _ j _, fun c => (q.right c).trans ((hs c).trans (congrFun q.left c).symm),
    fun c u m => by rw [q.left]; exact m, by rw [q.left]; exact size.trans (by push_cast; exact le_self_add), ?_⟩
  rw [q.left, q.gains.vowed]; exact pr
end Hearing
open Hearing
theorem hears : Hears := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k B n x z i p tags c hi ht
  generalize standing (y h).2 st = S
  have me : (k.seats i).me = i := c.order.me i
  have fits := fits_of_take ht
  have hz (x' : Party → Keygen.Links.Echoed) (j : Party) : x.2.2.1 (tagCell k.vault.store (k.seats i).me j (x' j) (k.seats i).hist) =
      z.1 (.inr (tagCell k.vault.store (k.seats i).me j (x' j) (k.seats i).hist)) := c.cells.same _ (tag_apart _ _ _ _ _)
  have er : 128 * (1 / 2 ^ 256 : ℝ≥0∞) ≤ 128 * ((n + 128 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256 := by rw [mul_one_div]; exact le_add_self
  have pass (x' : Party → Keygen.Links.Echoed) (q : ∀ j, Peer N (k.seats i).me j → j ∉ k.vault.store.2 (k.seats i).me →
      x.2.2.1 (tagCell k.vault.store (k.seats i).me j (x' j) (k.seats i).hist) ≠ none) (r : 23 ≤ (k.seats i).round) :=
    echo_of c hi r (x' := x') (by rw [me] at q; exact q)
  generalize hq : Part.cut N p = q at fits ⊢
  cases q
  case digits J =>
    refine ((tested_step (h := h) (P := P) (o := o) (e := e) (S := S) (C := k.fallen) k.vault x z c.below (k.seats i) (fun _ => .weights) tags
      (hz _)).mono ?_ le_rfl er)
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
    refine map_on ((tested_step (h := h) (P := P) (o := o) (e := e) (S := S) (C := k.fallen) k.vault x z c.below (k.seats i)
      (fun j => .vow (cc j)) tags (hz _)).mono ?_ le_rfl er)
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
    refine (seq_on ((tested_step (h := h) (P := P) (o := o) (e := e) (S := S) (C := k.fallen) k.vault x z c.below (k.seats i)
      (fun j => .opening (rr j)) tags (hz _))) fun u u' ⟨e₁, e₂, e₃, q, ps⟩ => ?_).mono (fun _ _ => id) le_rfl (by rw [add_comm, mul_one_div])
    obtain ⟨ok, w', X'⟩ := u
    obtain ⟨ok', V', Y'⟩ := u'
    dsimp only at e₁ e₂ e₃ q ps ⊢
    subst e₁ e₂ e₃
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := tags_keep me q c.hashes c.size c.prints
    refine (seq_on (ε' := 0) (opened_step (h := h) (P := P) (o := o) (e := e) (S := S) (C := k.fallen) (k := k) (B := B) (n := n) k.vault X' Y'
      ⟨g₁.below.1, g₂, g₅⟩ (by rw [q.left]; exact c.size) (k.seats i) rr)
      fun v v' ⟨f₁, f₂, f₃, ad, o, sz, op⟩ => ?_).mono (fun _ _ => id) le_rfl (add_zero _).le
    obtain ⟨xs, w'', X''⟩ := v
    obtain ⟨xs', V'', Y''⟩ := v'
    dsimp only at f₁ f₂ f₃ ad o sz op ⊢
    subst f₁ f₂
    rw [lawWith_pure, lawWith_pure]
    refine (Coupled.pure ⟨rfl, rfl, f₃, g₁.trans (ad.gains.mono fun _ => False.elim), o.hashes, fun z u m => ad.grows z u (g₃ z u m), sz,
      o.prints, fun ok => ⟨fun _ j hj n => ?_, ?_, ?_⟩⟩).mono (fun _ _ => id) le_rfl zero_le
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
    refine (Coupled.pure ⟨rfl, rfl, rfl, .refl c.below, c.hashes, fun _ _ => id, c.size.trans (by push_cast; exact le_self_add),
      c.prints, fun _ => ⟨fun rr _ _ _ => ?_, nofun, nofun⟩⟩).mono (fun _ _ => id) le_rfl zero_le
    simp only [Fits] at fits
    omega
end Graupel.Adaptive.Keygen.RoundsBack.Guard
