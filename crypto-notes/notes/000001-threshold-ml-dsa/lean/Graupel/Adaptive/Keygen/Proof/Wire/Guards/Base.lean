import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Plan
import Graupel.Adaptive.Keygen.Proof.Plays.Moves
import Graupel.Keygen.Links.Proof.Prints
/-! # From the game over three parts to the game over the tables: tools -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Public)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}

/-! ## Couplings -/
section
variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind_on {Rel : α → β → Prop} {S : γ → δ → Prop} {p : PMF α} {q : PMF β} {f : α → PMF γ} {g : β → PMF δ} {ε ε' : ℝ≥0∞}
    (c : Coupled Rel 1 ε p q) (k : ∀ x y, Rel x y → Coupled S 1 ε' (f x) (g y)) : Coupled S 1 (ε + ε') (p.bind f) (q.bind g) := by
  simpa only [mul_one] using c.bind k
/-- Two programs in sequence, under two hosts. -/
theorem seq_on {H : Hosting R σ} {H' : Hosting R' τ} {Rel : α × σ → β × τ → Prop} {S : γ × σ → δ × τ → Prop} {p : Prog Q R α}
    {q : Prog Q' R' β} {f : α → Prog Q R γ} {g : β → Prog Q' R' δ} {s t} {ε ε' : ℝ≥0∞}
    (c : Coupled Rel 1 ε (lawWith H p s) (lawWith H' q t))
    (k : ∀ x y, Rel x y → Coupled S 1 ε' (lawWith H (f x.1) x.2) (lawWith H' (g y.1) y.2)) :
    Coupled S 1 (ε + ε') (lawWith H (p >>= f) s) (lawWith H' (q >>= g) t) := by
  rw [lawWith_seq, lawWith_seq]; exact bind_on c k
theorem map_on {H : Hosting R σ} {H' : Hosting R' τ} {S : γ × σ → δ × τ → Prop} {p : Prog Q R α} {q : Prog Q' R' β} {f : α → γ}
    {g : β → δ} {s t} {ε : ℝ≥0∞} (c : Coupled (fun x y => S (f x.1, x.2) (g y.1, y.2)) 1 ε (lawWith H p s) (lawWith H' q t)) :
    Coupled S 1 ε (lawWith H (f <$> p) s) (lawWith H' (g <$> q) t) := by
  rw [lawWith_map, lawWith_map]; exact c.map
/-- A loop under two hosts. Each pass moves the states along Le, keeps what the later passes need, and gives a result that later
states keep. -/
theorem each_on {H : Hosting R σ} {H' : Hosting R' τ} {Le : σ × τ → σ × τ → Prop} (refl : ∀ s, Le s s)
    (trans : ∀ {s t u}, Le s t → Le t u → Le s u) {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α}
    {Pre : Fin n → σ × τ → Prop} {Post : Fin n → α → σ × τ → Prop} {ε : ℝ≥0∞} (mono : ∀ j y s t, Le s t → Post j y s → Post j y t)
    (step : ∀ j s, Pre j s → Coupled (fun r r' => r.1 = r'.1 ∧ Le s (r.2, r'.2) ∧ Post j r.1 (r.2, r'.2) ∧
      ∀ i, j < i → Pre i s → Pre i (r.2, r'.2)) 1 ε (lawWith H (f j) s.1) (lawWith H' (f' j) s.2))
    {s : σ × τ} (pre : ∀ j, Pre j s) : Coupled (fun r r' => r.1 = r'.1 ∧ Le s (r.2, r'.2) ∧ ∀ j, Post j (r.1 j) (r.2, r'.2)) 1 (n * ε)
      (lawWith H (each n f) s.1) (lawWith H' (each n f') s.2) := by
  induction n generalizing s with
  | zero => exact (Coupled.pure ⟨rfl, refl s, fun j => j.elim0⟩).mono (fun _ _ => id) le_rfl zero_le
  | succ n ih =>
    rw [each_succ, each_succ, Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    refine seq_on (step 0 s (pre 0)) fun x y ⟨e, l, p, c⟩ => ?_
    rw [← add_zero (n * ε)]
    refine seq_on (ih (f := fun j => f j.succ) (f' := fun j => f' j.succ) (Pre := fun j => Pre j.succ) (Post := fun j => Post j.succ)
      (fun j => mono j.succ) (fun j s p => (step j.succ s p).mono (fun r r' ⟨a, b, c, d⟩ =>
        ⟨a, b, c, fun i m => d i.succ (Fin.succ_lt_succ_iff.2 m)⟩) le_rfl le_rfl) (s := (x.2, y.2))
      fun j => c _ (Fin.succ_pos j) (pre _)) fun u v ⟨e', l', p'⟩ => Coupled.pure ⟨by rw [e, e'], trans l l', Fin.cases (mono 0 _ _ _ l' p) p'⟩
end

/-! ## Tables that gain equal values -/
/-- The same, where G stays as it is in both games. -/
structure Quiet (S : Secret Λ → Prop) (x x' : Lower Λ) (y y' : Tables Λ) : Prop where
  gains : Gains S x x' y y'
  left : x'.2.1.1 = x.2.1.1
  right : ∀ z, y'.2 (.inl z) = y.2 (.inl z)
section
variable {S S' : Secret Λ → Prop} {x x' x'' : Lower Λ} {y y' y'' : Tables Λ}
theorem Gains.refl (e : y.1 = x.1) : Gains S x x y y := ⟨⟨e, fun _ _ => id⟩, fun _ => .inl ⟨rfl, rfl⟩, rfl, rfl⟩
theorem Gains.trans (g : Gains S x x' y y') (g' : Gains S x' x'' y' y'') : Gains S x x'' y y'' := by
  refine ⟨⟨g'.answers.1, fun z u m => g'.answers.2 z u (g.answers.2 z u m)⟩, fun z => ?_, g'.used.trans g.used, g'.vowed.trans g.vowed⟩
  rcases g.cells z with ⟨a, b⟩ | ⟨s, a, b, c⟩ <;> rcases g'.cells z with ⟨a', b'⟩ | ⟨s', a', b', c'⟩
  exacts [.inl ⟨a'.trans a, b'.trans b⟩, .inr ⟨s', a ▸ a', b ▸ b', c'⟩, .inr ⟨s, a, b, b'.trans (c.trans a'.symm)⟩, .inr ⟨s, a, b, c'⟩]
theorem Gains.mono (g : Gains S x x' y y') (l : ∀ z, S z → S' z) : Gains S' x x' y y' :=
  ⟨g.answers, fun z => (g.cells z).imp_right fun c => ⟨l z c.1, c.2⟩, g.used, g.vowed⟩
theorem Gains.same (g : Gains S x x' y y') {z} (e : x.2.2.1 z = y.2 (.inr z)) : x'.2.2.1 z = y'.2 (.inr z) := by
  rcases g.cells z with ⟨a, b⟩ | ⟨-, -, -, c⟩
  exacts [a.trans (e.trans b.symm), c.symm]
theorem Gains.keeps (g : Gains S x x' y y') {z u} (e : x.2.2.1 z = some u) : x'.2.2.1 z = some u := by
  rcases g.cells z with ⟨a, -⟩ | ⟨-, a, -⟩
  exacts [a.trans e, nomatch e.symm.trans a]
theorem Gains.off (g : Gains S x x' y y') {z} (n : ¬ S z) : x'.2.2.1 z = x.2.2.1 z ∧ y'.2 (.inr z) = y.2 (.inr z) :=
  (g.cells z).resolve_right fun c => n c.1
theorem Quiet.refl (e : y.1 = x.1) : Quiet S x x y y := ⟨.refl e, rfl, fun _ => rfl⟩
theorem Quiet.trans (g : Quiet S x x' y y') (g' : Quiet S x' x'' y' y'') : Quiet S x x'' y y'' :=
  ⟨g.gains.trans g'.gains, g'.left.trans g.left, fun z => (g'.right z).trans (g.right z)⟩
theorem Quiet.mono (g : Quiet S x x' y y') (l : ∀ z, S z → S' z) : Quiet S' x x' y y' := ⟨g.gains.mono l, g.left, g.right⟩
end

/-! ## Single calls -/
theorem put_self {ι : Type} {β : ι → Type} {_ : DecidableEq ι} (f : ∀ i, β i) (i : ι) (v : β i) : update f i v i = v := update_self ..
theorem put_ne {ι : Type} {β : ι → Type} {_ : DecidableEq ι} {f : ∀ i, β i} {i j : ι} {v : β i} (n : j ≠ i) : update f i v j = f j :=
  update_of_ne n ..
theorem tables_note (z : Note Λ) (y : Tables Λ) : tables (.inr z) y =
    ((lawWith (ro dist) (noting Λ z y.2 : Keygen.Code _) fun _ => none).map Prod.fst).map fun r => (r.1, y.1, r.2) := rfl
theorem tables_read (z) (y : Tables Λ) : tables (.inr (.read z)) y =
    (ro (fun z => Cell.law Λ (.inr z)) z y.2).map fun r => (r.1, y.1, r.2) := by
  rw [tables_note, noting]
  rcases e : y.2 z with _ | u
  · rw [ro_none _ e, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · rw [ro_some _ e, Option.elim_some, lawWith_pure, PMF.pure_map]
theorem tables_write (z u) (y : Tables Λ) : tables (.inr (.write z u)) y = .pure ((), y.1, update y.2 z u) := by
  rw [tables_note, noting, lawWith_pure, PMF.pure_map, PMF.pure_map]
theorem tables_fill (z u) (y : Tables Λ) : tables (.inr (.fill z u)) y =
    .pure ((y.2 (.inr (.inl z))).getD u, y.1, update y.2 (.inr (.inl z)) (some ((y.2 (.inr (.inl z))).getD u))) := by
  rw [tables_note, noting, lawWith_pure, PMF.pure_map, PMF.pure_map]
theorem law_secret (z : Secret Λ) : Cell.law Λ (.inr (.inr z)) = unif _ := by rcases z with z | z <;> rfl
theorem pieces_read (c : Read Λ) (x : Lower Λ) : pieces T N h e P a b (.inr (.inr c)) x =
    (Keygen.Links.Plant.planted (values T N h e P a b) c x.2.2).map fun r => (r.1, x.1, x.2.1, r.2) := PMF.map_comp ..
theorem pieces_vow (c) (x : Lower Λ) : pieces T N h e P a b (.inr (.inl c)) x =
    (Keygen.Links.Vows.host false c x.2.1).map fun r => (r.1, x.1, r.2, x.2.2) := PMF.map_comp ..
/-- A call of an oracle. -/
theorem ask_same (z : Ask) {S} {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1) : Exact (fun r r' => r.1 = r'.1 ∧ Quiet S x r.2 y r'.2 ∧
    r.2.1 z = some r.1) (pieces T N h e P a b (.inl z) x) (tables (.inl z) y) := by
  show Exact _ ((ro dist z x.1).map _) ((ro dist z y.1).map _)
  rw [o]
  exact .same_map fun r m => ⟨rfl, ⟨⟨⟨rfl, (Keygen.Whole.Order.ro_keeps dist m).1⟩, fun _ => .inl ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, fun _ => rfl⟩,
    (Keygen.Whole.Order.ro_keeps dist m).2⟩
theorem quiet_put {z : Secret Λ} {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1) (m : x.2.2.1 z = none) (m' : y.2 (.inr z) = none) (u) {d d'} :
    Quiet (· = z) x (x.1, x.2.1, @update _ _ d x.2.2.1 z (some u), x.2.2.2) y (y.1, @update _ _ d' y.2 (.inr z) (some u)) := by
  refine ⟨⟨⟨o, fun _ _ => id⟩, fun z' => ?_, rfl, rfl⟩, rfl, fun _ => put_ne (f := y.2) Sum.inl_ne_inr⟩
  by_cases n : z' = z
  · subst n; exact .inr ⟨rfl, m, m', (put_self y.2 ..).trans (put_self x.2.2.1 ..).symm⟩
  · exact .inl ⟨put_ne (f := x.2.2.1) n, put_ne (f := y.2) fun c => n (Sum.inr.inj c)⟩
/-- A read that names no class, at a cell on which the tables agree. -/
theorem read_same (z : Secret Λ) {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1) (s : x.2.2.1 z = y.2 (.inr z)) :
    Exact (fun r r' => r.1 = r'.1 ∧ Quiet (· = z) x r.2 y r'.2 ∧ r.2.2.2.1 z = some r.1)
      (pieces T N h e P a b (.inr (.inr ⟨z, none⟩)) x) (tables (.inr (.read (.inr z))) y) := by
  rw [pieces_read, tables_read]
  unfold Keygen.Links.Plant.planted
  rcases m : x.2.2.1 z with _ | u
  · rw [ro_none _ (s.symm.trans m), law_secret, PMF.map_comp, PMF.map_comp]
    exact .same_map fun u _ => ⟨rfl, quiet_put o m (s.symm.trans m) u, by dsimp only [Function.comp]; exact put_self ..⟩
  · rw [ro_some _ (s.symm.trans m), PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, .refl o, m⟩

set_option exponentiation.threshold 600 in
theorem card_digest : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
/-- A new value of G has no first part that is forbidden, but for an error. -/
theorem Prints.put {k : Desk Λ} {B G u n} (p : Prints N h k B G u) (size : {z | G z ≠ none}.encard ≤ (n : ℕ)) {z : Spot} (m : G z = none)
    {d} : mean (unif Vow) (fun y => ind (¬ Prints N h k B (@update _ _ d G z (some y)) u)) ≤ (n + 1 : ℕ) / 2 ^ 512 := by
  let X : Set Digest := insert ((k.seats h).vows z.2.1).1 ((fun x => ((G x).getD 0).1) '' {x | G x ≠ none})
  have small : X.encard ≤ (n + 1 : ℕ) := (Set.encard_insert_le ..).trans (by
    push_cast; exact add_le_add_left ((Set.encard_image_le ..).trans size) _)
  refine le_trans (mean_ind_mono _ (E' := fun y => y.1 ∈ X) fun y _ bad => by_contra fun good => bad ?_) ?_
  · have old {x y'} (c : @update _ _ d G z (some y) x = some y') : x = z ∧ y' = y ∨ G x = some y' := by
      by_cases n : x = z
      · subst n; exact .inl ⟨rfl, Option.some.inj (c.symm.trans (put_self ..))⟩
      · exact .inr ((put_ne n).symm.trans c)
    have mem {x y'} (c : G x = some y') : y'.1 ∈ X := .inr ⟨x, by simp [c], by simp [c]⟩
    refine ⟨fun s j r r' y₁ y₂ n c c' q => ?_, fun s j r y' l c q => ?_, p.unvowed, p.vowed, fun B' m' => ?_⟩
    · rcases old c with ⟨a, rfl⟩ | a <;> rcases old c' with ⟨a', rfl⟩ | a'
      exacts [congrArg (·.2.2) (a.trans a'.symm), (good (q ▸ mem a')).elim, (good (q ▸ mem a)).elim, p.apart s j r r' _ _ n a a' q]
    · rcases old c with ⟨rfl, rfl⟩ | a
      exacts [(good (.inl q)).elim, p.bound s j r y' l a q]
    · obtain ⟨d', w, r, a₁, a₂, a₃, a₄, a₅⟩ := p.stored B' m'
      refine ⟨d', w, r, a₁, a₂, a₃, a₄, fun j l => let ⟨y', c, q⟩ := a₅ j l; ⟨y', (put_ne ?_).trans c, q⟩⟩
      rintro rfl; exact nomatch m.symm.trans c
  · rw [mean_unif_prod]
    simp only [mean_const]
    exact (mean_unif_set X _ small).trans_eq (by rw [card_digest])
/-- A call of G. -/
theorem hash_same (z : Spot) {S} {k : Desk Λ} {B} {n : ℕ} {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1) (s : ∀ z, y.2 (.inl z) = x.2.1.1 z)
    (p : Prints N h k B x.2.1.1 x.2.1.2) (size : {z | x.2.1.1 z ≠ none}.encard ≤ n) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Gains S x r.2 y r'.2 ∧ (∀ z, r'.2.2 (.inl z) = r.2.2.1.1 z) ∧
        (∀ z u, x.2.1.1 z = some u → r.2.2.1.1 z = some u) ∧ r.2.2.1.1 z = some r.1 ∧ {z | r.2.2.1.1 z ≠ none}.encard ≤ (n + 1 : ℕ) ∧
        Prints N h k B r.2.2.1.1 r.2.2.1.2) 1 ((n + 1 : ℕ) / 2 ^ 512)
      (pieces T N h e P a b (.inr (.inl (.G z))) x) (tables (.inr (.read (.inl z))) y) := by
  rw [pieces_vow, tables_read, Keygen.Links.Vows.host, MoulinUnaided.EngineWire.value, PMF.map_comp, PMF.map_comp]
  rcases m : x.2.1.1 z with _ | u
  · rw [ro_none _ ((s z).trans m), PMF.map_comp]
    intro φ φ' one le
    rw [one_mul, mean_map, mean_map]
    refine (mean_le_add_bad _ (B := fun u => ¬ Prints N h k B (@update _ _ (fun _ _ => propDecidable _) x.2.1.1 z (some u)) x.2.1.2) (fun _ => one _)
      fun u _ good => le _ _ ⟨rfl, ⟨⟨o, fun _ _ => id⟩, fun z' => .inl ⟨rfl, put_ne (f := y.2) Sum.inr_ne_inl⟩, rfl, rfl⟩, fun z' => ?_,
        fun z' u' c => ?_, by dsimp only [Function.comp]; exact put_self .., ?_, not_not.1 good⟩).trans
      (add_le_add_right (p.put size m) _)
    · dsimp only [Function.comp]
      by_cases n : z' = z
      · subst n; rw [put_self, put_self]
      · rw [put_ne n, put_ne fun c => n (Sum.inl.inj c), s]
    · dsimp only [Function.comp]
      exact (put_ne (by rintro rfl; exact nomatch m.symm.trans c)).trans c
    · push_cast; exact (Keygen.Links.Prints.encard_update ..).trans (add_le_add_left size _)
  · rw [ro_some _ ((s z).trans m), PMF.pure_map, Option.elim_some, PMF.pure_map]
    have same {d} : @update _ _ d x.2.1.1 z (some u) = x.2.1.1 := m ▸ @update_eq_self _ _ d ..
    refine (Coupled.pure ?_).mono (fun _ _ => id) le_rfl zero_le
    simp only [Function.comp, same]
    exact ⟨trivial, .refl o, s, fun _ _ => id, m, size.trans (by exact_mod_cast n.le_succ), p⟩

/-! ## The real store on cells where the tables agree -/
/-- The cell that a party with named keys for the peers of O reads. -/
def turn (O : Finset Party) : Secret Λ → Secret Λ | .inl z => .inl (turned O z) | .inr z => .inr z
/-- The program calls no G, and it reads streams at cells of S alone. -/
def Inside (O : Finset Party) (S : Secret Λ → Prop) {α : Type} : Keygen.Links.Base Λ α → Prop
  | .ret _ => True
  | .draw _ k => ∀ u, Inside O S (k u)
  | .ask (.inl (.inl _)) k => ∀ u, Inside O S (k u)
  | .ask (.inl (.inr _)) _ => False
  | .ask (.inr z) k => S (turn O z) ∧ ∀ u, Inside O S (k u)
section
variable {O : Finset Party} {S : Secret Λ → Prop} {α β : Type}
theorem Inside.bind {p : Keygen.Links.Base Λ α} {f : α → Keygen.Links.Base Λ β} (i : Inside O S p) (i' : ∀ u, Inside O S (f u)) :
    Inside O S (p >>= f) := by
  show Inside O S (p.bind f)
  induction p with
  | ret u => exact i' u
  | draw l k ih => exact fun u => ih u (i u)
  | ask z k ih =>
    rcases z with (z | z) | z
    exacts [fun u => ih u (i u), i, ⟨i.1, fun u => ih u (i.2 u)⟩]
theorem Inside.map {p : Keygen.Links.Base Λ α} {f : α → β} (i : Inside O S p) : Inside O S (f <$> p) := i.bind fun _ => trivial
theorem Inside.each : ∀ {n : ℕ} {f : Fin n → Keygen.Links.Base Λ α}, (∀ j, Inside O S (f j)) → Inside O S (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, i => (i 0).bind fun _ => (Inside.each fun j => i j.succ).bind fun _ => trivial
theorem inside_stream (w : Ring Λ) (i j x) (s : S (.inl (turned O ((w.names i j, min i j, max i j), x)))) : Inside O S (w.stream ∅ i j x) := by
  rw [Ring.stream, if_neg (notMem_empty j)]; exact ⟨s, fun _ => trivial⟩
theorem inside_share (w : Ring Λ) (i ι d) (s : ∀ n j j', S (.inl (n, j, j', .pad ι d))) : Inside O S (w.zeroShare N ∅ i ι d) :=
  .map (.each fun j => by
    split_ifs
    exacts [(inside_stream w i j _ (by unfold turned; split_ifs <;> exact s ..)).map, trivial])
/-- How the real store reaches the oracles through read. -/
def route {Q : Type} {R : Q → Type} (O : Finset Party) (read : (z : Cell Λ) → Prog Q R z.Ans) :
    (z : Public ⊕ Secret Λ) → Prog Q R (Two Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl (.inl (.inl z)) => read (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => read (.inl (.inr z))
  | .inl (.inr z) => read (.inr (.inl z)) | .inr (.inl z) => read (.inr (.inr (.inl (turned O z))))
  | .inr (.inr z) => read (.inr (.inr (.inr z)))
/-- The peers with named keys after a call. -/
def outs (C : Finset Party) (u : Party → Finset Party) : Keygen.Links.Prim Λ → Party → Finset Party
  | .link i _ keys => update u i {j ∈ C | keys j ≠ 0} | _ => u
theorem running_prim {Q : Type} {R : Q → Type} (read : (z : Cell Λ) → Prog Q R z.Ans) (C) (x : Keygen.Links.Prim Λ) (w : Store Λ) :
    running N read C (call (R := Asked Λ) (.inr x)) w = (fun r => (r.1, r.2, outs C w.2 x)) <$>
      (Ring.answer N ∅ x w.1).via (route (w.2 (caller x)) read) := by
  refine (serve_call ..).trans (congrArg₂ (· <$> Prog.via · _) (by cases x <;> rfl) (funext fun z => ?_))
  rcases z with ((z | z) | z) | z | z <;> rfl
theorem inside_same {p : Keygen.Links.Base Λ α} (i : Inside O S p) {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1)
    (s : ∀ z, S z → x.2.2.1 z = y.2 (.inr z)) : Exact (fun r r' => r.1 = r'.1 ∧ Quiet S x r.2 y r'.2)
      (lawWith (pieces T N h e P a b) (p.via (route O plain)) x) (lawWith tables (p.via (route O (reading call))) y) := by
  induction p generalizing x y with
  | ret u => exact .pure ⟨rfl, .refl o⟩
  | draw l k ih => exact .same fun u _ => ih u (i u) o s
  | ask z k ih =>
    have go {r : _ × Lower Λ} {r' : _ × Tables Λ} (c : r.1 = r'.1) (q : Quiet S x r.2 y r'.2) (i : Inside O S (k r.1)) :
        Exact (fun r r' => r.1 = r'.1 ∧ Quiet S x r.2 y r'.2) (lawWith (pieces T N h e P a b) ((k r.1).via (route O plain)) r.2)
          (lawWith tables ((k r'.1).via (route O (reading call))) r'.2) :=
      c ▸ (ih r.1 i q.gains.answers.1 fun z m => q.gains.same (s z m)).imp fun _ _ _ _ u => ⟨u.1, q.trans u.2⟩
    rcases z with ((z | z) | z) | z | z
    · exact (ask_same (.inl (.inl z)) o).bind fun _ _ _ _ u => go u.1 u.2.1 (i _)
    · exact (ask_same (.inr z) o).bind fun _ _ _ _ u => go u.1 u.2.1 (i _)
    · exact i.elim
    · exact (read_same (.inl (turned O z)) o (s _ i.1)).bind fun _ _ _ _ u => go u.1 (u.2.1.mono fun _ c => c ▸ i.1) (i.2 _)
    · exact (read_same (.inr z) o (s _ i.1)).bind fun _ _ _ _ u => go u.1 (u.2.1.mono fun _ c => c ▸ i.1) (i.2 _)
/-- A call of the real store in both games. -/
theorem real_same {C : Finset Party} {z : Keygen.Links.Prim Λ} {V : Vault Λ} (i : Inside (V.store.2 (caller z)) S (Ring.answer N ∅ z V.store.1))
    {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1) (s : ∀ z, S z → x.2.2.1 z = y.2 (.inr z)) :
    Exact (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = { V with store := r.1.2 } ∧ Quiet S x r.2 y r'.2 ∧
        ∀ p, Leaves p (Ring.answer N ∅ z V.store.1) → p (r.1.1, r.1.2.1) ∧ r.1.2.2 = outs C V.store.2 z)
      (lawWith (pieces T N h e P a b) (running N plain C (call (R := Asked Λ) (.inr z)) V.store) x)
      (lawWith tables (V.real N call C (.inr z)) y) := by
  rw [Vault.real, running_prim, running_prim, Functor.map_map]
  refine map_on ((inside_same i o s).imp fun r m r' _ u => ⟨congrArg Prod.fst u.1, by rw [u.1], u.2, fun p l => ⟨?_, rfl⟩⟩)
  exact lawWith_leaves (Plays.leaves_via _ l) _ r m
end
end Graupel.Adaptive.Keygen.Wire.Guard
