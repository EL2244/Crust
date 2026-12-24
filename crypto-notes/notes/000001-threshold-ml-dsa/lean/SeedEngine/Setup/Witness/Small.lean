import SeedEngine.Setup.Witness.Base
/-! # A small setting for the controls

Three holders share one key. Holder 0 makes it, holder 1 is the next holder, and holder 2 gets it under a pad. There are four
names of runs. The hashes are chosen so that keys and lists of digests never collide. -/
noncomputable section
namespace SeedEngine.Setup.Witness
open Finset Classical Common Common.Hop Setting Proof
open Function hiding eval
open scoped ENNReal

section General
variable {G : Setting} {L α : Type} {h : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L)} {g : Fn G L}
/-- A run takes the MACs and stores: any MACs, or, if `back` holds, its own. -/
def Takes (h : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L)) (g : Fn G L) (back : Bool) : Prop :=
  ∀ s m r x, s m = .echoed r → (back → x = tags g r) → h (.inl (.finish m x)) s = .pure (True, update s m (.stored r))
theorem runs_start {s m i τ} {k : Option G.Dg → Prog (G.Call L) Call.Ans α} {P}
    (hs : h (.inl (.start m i τ)) s = answers honest g (.inl (.start m i τ)) s) (e : s m = .unused) (a : i ∉ G.corrupt)
    (b : i ∈ G.holders τ) (n : ∀ x, Runs h (k (some x)) (update s m (.salted i τ x)) P) :
    Runs h (.ask (.inl (.start m i τ)) k) s P := runs_ask fun r hr => by
  obtain ⟨x, rfl⟩ := on_start e a b r (hs ▸ hr)
  exact n x
theorem mem_result_keys (r : G.Live L) (U) (e : r.party ∈ G.members r.named.1 U) : r.keys U ∈ r.result.keys U := if_pos e
theorem get_swap {r r' : G.Live L} {l l' w} (a : r.links l = r'.links l') (b : r.named = r'.named) (c : r.party = l')
    (d : r'.party = l) : get g r l w = get g r' l' w := by
  have k (y y' : L × G.Named × Sym2 G.H) (e : y = y') :
    @id G.K (g (y.1, y.2.1, y.2.2, .inl w)) = @id G.K (g (y'.1, y'.2.1, y'.2.2, .inl w)) := by rw [e]
  exact k (r.links l, r.named, s(r.party, l)) (r'.links l', r'.named, s(r'.party, l')) (by rw [a, b, c, d, Sym2.eq_swap])
theorem byLabel_quiet {O : Type} (g : (y : G.Keyed O) → y.Ans) (y : G.Link O × G.Plain) (q : Quiet y.2.2.1) :
    byLabel g y = g ((y.1.1, y.2.2.1), y.2.label) := by
  unfold byLabel hashed reach; rw [if_pos q]; rfl
/-- An event that comes whenever one answer has a given value. -/
theorem le_law {O : Type} [Fintype O] {A : Prog (G.Call (G.Link O)) Call.Ans Prop} (z : G.Keyed O) (w : z.Ans)
    (k : ∀ g, g z = w → Runs (answers honest (byLabel g)) A (fun _ => .unused) fun a _ => a) :
    (Fintype.card z.Ans : ℝ≥0∞)⁻¹ ≤ (G.real O).law A True := by
  rw [← realWith_honest, law_real, ro_eager (φ := fun a : Prop × _ => ind a.1), mean_update z]
  calc _ = mean (unif z.Ans) fun v => ind (v = w) := by rw [mean_ind_eq, unif_apply]
    _ ≤ _ := mean_mono _ fun v _ => le_mean _ fun u _ => by
      by_cases e : v = w
      · rw [ind_pos e, fill_none, fixed_real]
        exact le_mean _ fun r hr => (ind_pos (k _ (by simpa using e) r hr)).ge
      · rw [ind_neg e]; exact zero_le
end General

/-- The setting, for a corrupt set and a group of keys. -/
@[reducible] def small (C : Finset (Fin 3)) (K : Type) [AddCommGroup K] [Fintype K] : Setting where
  H := Fin 3
  Terms := Unit
  S := Unit
  Id := Fin 4
  holders _ := univ
  members _ _ := univ
  maker _ _ := 0
  next _ _ := 1
  corrupt := C
  K := K
  Dg := K × Fin 64
  X := Empty
  Out _ := Unit
  hashName _ := 0
  hashKey z := (z.1, 0)
  hashList l := l.headD 0

variable {C : Finset (Fin 3)} {K α β : Type} [AddCommGroup K] [Fintype K]

/-- The small setting meets the premise of the theorem. -/
theorem small_ok : (small C K).Ok := fun _ _ => ⟨Subset.refl _, fun _ => ⟨mem_univ _, mem_univ _, show (0 : Fin 3) ≠ 1 by decide⟩⟩

variable (C K) in
/-- Environments on the small setting, with one origin. -/
abbrev Play := Prog ((small C K).Call ((small C K).Link Unit)) Call.Ans

/-- One value for each holder. -/
def three (a b c : α) (j : Fin 3) : α := if j = 0 then a else if j = 1 then b else c

theorem cases3 (l : Fin 3) : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide

/-- A link whose answers toward a corrupt holder are all `c`. -/
def link (c : K) : (small C K).Link Unit := ((), fun | (_, _, .inl _) => c | (_, _, .inr _) => ())

theorem get_corrupt {g : Fn (small C K) ((small C K).Link Unit)} (hg : Respects g) (r : (small C K).Live _) {l} (h : l ∈ C) {c}
    (e : r.links l = link c) (w) : get g r l w = c := by
  rw [Proof.get, hg _ fun q => q l (by simp [Live.input]) h]
  simp only [Live.input, e]; rfl

theorem common_small (τ) (j l : Fin 3) : common (G := small C K) τ j l = {()} := by ext; simp [common]

/-- The call names a list of salts other than `a`. -/
abbrev other {G : Setting} {L : Type} (a : G.H → G.Dg) (c : G.Call L) : Bool :=
  decide (∃ m b, c = .inl (.name m b) ∧ b ≠ a)

theorem names_small {L : Type} {s : (small C K).State L} {a} (o : OneList a s) :
    ¬ Collide (small C K).hashName (s.names ×ˢ s.names) := by
  rintro ⟨p, ⟨⟨m, i, u⟩, ⟨m', i', u'⟩⟩, n, -⟩
  exact n ((o _ _ _ u).trans (o _ _ _ u').symm)
theorem keys_small {L : Type} (s : (small C K).State L) : ¬ Collide (small C K).hashKey s.keys := by
  rintro ⟨_, ⟨u, u', _, -, -, -, rfl⟩, n, e⟩
  exact n (Prod.ext (congrArg (fun y : K × Fin 64 => y.1) e) rfl)
theorem lists_small {L : Type} (s : (small C K).State L) : ¬ Collide (small C K).hashList s.lists := by
  rintro ⟨_, ⟨u, u', _, _, -, -, -, -, rfl⟩, n, e⟩
  simp only [digests, common_small, sort_singleton, List.map_singleton, List.headD_cons] at n e
  exact n (by rw [e])

/-- If all lists of salts are one, no finder prints a collision. -/
theorem bound_small {pre : Play C K (Fin 3 → K × Fin 64)} {rest : (Fin 3 → K × Fin 64) → Play C K α}
    (a : ∀ x, pre.Calls (other (G := small C K) x) 0) (b : ∀ x, (rest x).Calls (other (G := small C K) x) 0) :
    bound (pre >>= rest) = 1 / (4 * Fintype.card K) + 4 / Fintype.card K := by
  have k₁ : finds (small C K).hashName (fun s => s.names ×ˢ s.names) (pre >>= rest) = 0 := finds_zero fun g =>
    runs_bind (P' := fun x s => OneList x s) (fun r hr => oneList r.1 (a _) (fun _ _ _ h => by cases h) r hr) fun x t h =>
      (oneList x (b x) h).mono fun _ _ => names_small
  have k₂ : finds (small C K).hashKey State.keys (pre >>= rest) = 0 := finds_zero fun g r _ => keys_small r.2
  have k₃ : finds (small C K).hashList State.lists (pre >>= rest) = 0 := finds_zero fun g r _ => lists_small r.2
  rw [bound, k₁, k₂, k₃]
  have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.card_fin, Fintype.card_prod]
  push_cast; field_simp; ring

theorem bound_lt {pre : Play C (ZMod 16) (Fin 3 → ZMod 16 × Fin 64)} {rest : _ → Play C (ZMod 16) α}
    (a : ∀ x, pre.Calls (other (G := small C (ZMod 16)) x) 0) (b : ∀ x, (rest x).Calls (other (G := small C (ZMod 16)) x) 0) :
    bound (pre >>= rest) < 1 / 2 := by
  rw [bound_small a b, ZMod.card]; norm_num

theorem compare_bind {G : Setting} {B : Type} {RB : B → Type} (p : Prog (B ⊕ G.Look) (Two RB Look.Ans) β) (f m m') :
    (p >>= fun a => compare (f a) m m') = compare (p >>= f) m m' := (bind_assoc p f _).symm
theorem storesOn_bind {G : Setting} {B : Type} {RB : B → Type} (p : Prog (B ⊕ G.Look) (Two RB Look.Ans) β) (f m τ) :
    (p >>= fun a => storesOn (f a) m τ) = storesOn (p >>= f) m τ := (bind_assoc p f _).symm

end SeedEngine.Setup.Witness
