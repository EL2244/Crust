import MoulinMajority.Counted.Proof.Coordinator.JudgeDecode
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Judge
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ f : ℕ} {x : Party G → Vals} {s : List (Party G)}

def scales (f : ℕ) (x : Party G → Vals) (s : List (Party G)) : List (Vals × List (Twin × Vals)) :=
  s.map fun j => (x j, weighted ((s.take (f + 1)).map fun a => ((a, G.point a), x a)) (G.point j))
def Lies (W : List (Vals × List (Twin × Vals))) (k : ℕ) : Prop := ∀ y ∈ W, y.2.foldl (fun t z => t + z.1 * z.2 k) 0 = y.1 k
def firstOff (W : List (Vals × List (Twin × Vals))) (n : ℕ) : Option ℕ := (List.range n).find? fun k => ¬ Lies W k
theorem lies_iff [h : Fair G] (hs : s.Nodup) (hon : ∀ i ∈ s, i ∈ G.members ρ) (e : s ≠ [] → f = G.f ρ) :
    Lies (scales f x s) k ↔ fit G.point s.toFinset (G.f ρ) (x · k) ≠ none := by
  rw [fit_ne_none h.ok hs hon]
  rcases eq_or_ne s [] with rfl | g; · simp [Lies, scales]
  obtain rfl := e g
  have L : Programs.Lists (s.take (G.f ρ + 1)) (s.take (G.f ρ + 1)).toFinset := ⟨hs.sublist (List.take_sublist ..), by simp⟩
  simp only [Lies, scales, List.forall_mem_map, weighted, List.map_map, Function.comp_def, ← weight_eq L, through, ← L.sum,
    List.sum_eq_foldl, List.foldl_map, smul_eq_mul]
theorem misfit_eq [h : Fair G] (hs : s.Nodup) (hon : ∀ i ∈ s, i ∈ G.members ρ) (e : s ≠ [] → f = G.f ρ) (h0 : ∀ j k, long ≤ k → x j k = 0) :
    misfitValue ρ x s = (firstOff (scales f x s) long).map fun k j => x j k := by
  have hz (k) (hk : long ≤ k) : fit G.point s.toFinset (G.f ρ) (x · k) ≠ none := by
    rw [← Option.isSome_iff_ne_none, fit_isSome]; exact ⟨0, fun j _ => by simp [h0 j k hk, curve]⟩
  have ht (k) : ¬ Lies (scales f x s) k ↔ fit G.point s.toFinset (G.f ρ) (x · k) = none := by rw [lies_iff hs hon e, not_not]
  unfold misfitValue firstOff
  cases g : List.find? _ (List.range _) with
  | none =>
    rw [dif_neg]; · rfl
    rintro ⟨k, hk⟩
    rcases lt_or_ge k long with l | l
    · simpa [(ht k).2 hk] using List.find?_range_eq_none.1 g k l
    · exact hz k l hk
  | some k =>
    obtain ⟨h1, -, h3⟩ := List.find?_range_eq_some.1 g
    have he : ∃ k, fit G.point s.toFinset (G.f ρ) (x · k) = none := ⟨k, (ht k).1 (by simpa using h1)⟩
    rw [dif_pos he, (Nat.find_eq_iff he).2 ⟨(ht k).1 (by simpa using h1), fun m hm hf => by simpa [(ht m).2 hf] using h3 m hm⟩]
    rfl
theorem fit_none {S : Finset (Party G)} : fit G.point S f x = none ↔ ∃ k, fit G.point S f (x · k) = none := by
  rw [← not_iff_not, not_exists]
  simp only [← ne_eq, ← Option.isSome_iff_ne_none, fit_isSome]
  refine ⟨fun ⟨c, h⟩ k => ⟨(c · k), fun j u => by simp [h j u, curve]⟩, fun h => ?_⟩
  choose c h using h
  exact ⟨fun i k => c k i, fun j u => funext fun k => by simp [h k j u, curve]⟩
theorem fit_none_iff : fit G.point s.toFinset (G.f ρ) x = none ↔ (misfitValue ρ x s).isSome := by
  rw [fit_none, misfitValue]; split_ifs with h <;> simp [h]
abbrev scaled' : Cost.Rep (List (Vals × List (Twin × Vals))) := many (Cost.both cellsT (many (Cost.both twin cellsT) 64)) 128
instance (priority := 1100) {i : Party G} [h : Var v i placed c m] : Ev E v (i, G.point i) node c m := (h.out E).as fun _ => id
theorem weights_made : Made 5000 fun g => ∀ (G : Setup) [Fair G] E (z : Cost.Held (Cost.both (many (Cost.both node cellsT) 64) (sized 32) :
    Cost.Rep (List ((Party G × ℕ) × Vals) × ℕ))), Ev E z.w (weighted z.a.1 z.a.2) (many (Cost.both twin cellsT) 64) g (2 ^ 31 + 2 ^ 22) :=
  ⟨_, fun G _ E z => by
    have h (L : Cost.Held (many node 256 : Cost.Rep (List (Party G × ℕ)))) := (Ev.want : Ev E (pair z.w L.w)
      (z.a.1.map fun y => (weightOn L.a y.1 z.a.2, y.2)) (many (Cost.both twin cellsT) 64) _ _)
    have g := ((Ev.want : Ev E z.w (z.a.1.map Prod.fst) (many node 64) _ _).as (r' := many node 256) fun _ q => q.le (q.1.trans (by decide))).keep
      (y := weighted z.a.1 z.a.2) (r' := many (Cost.both twin cellsT) 64) fun u p => h ⟨_, u, p⟩
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem weighing_made : Made 6000 fun g => ∀ (G : Setup) [Fair G] E (z : Cost.Held (Cost.both (many (Cost.both node cellsT) 64) (Cost.both (table vals) spots) :
    Cost.Rep (List ((Party G × ℕ) × Vals) × (Party G → Vals) × List (Party G)))),
    Ev E z.w (z.a.2.2.map fun j => (z.a.2.1 j, weighted z.a.1 (G.point j))) scaled' g (2 ^ 38 + 2 ^ 30) :=
  ⟨_, fun G _ E z => by
    have wt {v e c m} [h : Want E v (z.a.1, e) (Cost.both (many (Cost.both node cellsT) 64) (sized 32)) c m] :=
      h.out.once (f := fun z => weighted z.1 z.2) (weights_made.spec G E)
    dsimp only at wt
    exact Ev.le (Ev.into' inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem scales_made : Made 7000 fun g => ∀ (G : Setup) [Fair G] E (z : Cost.Held (Cost.both (upto 63) (Cost.both (table vals) spots) :
    Cost.Rep (ℕ × (Party G → Vals) × List (Party G)))), Ev E z.w (scales z.a.1 z.a.2.1 z.a.2.2) scaled' g (2 ^ 38 + 2 ^ 31) :=
  ⟨_, fun G _ E z => by
    have h := (Ev.into' (inferInstance : Ev E z.w ((z.a.2.2.take (z.a.1 + 1)).map fun a => ((a, G.point a), z.a.2.1 a)) _ _ _) :
        Ev E z.w _ (many (Cost.both node cellsT) 256) _ _).as (r' := many (Cost.both node cellsT) 64) fun _ q => q.le (by have := z.ok.1.2; simp; omega)
    have g := (ev_pair h (Ev.want : Ev E z.w z.a.2 (Cost.both (table vals) spots) _ _)).comp (e' := scales z.a.1 z.a.2.1 z.a.2.2) (r' := scaled')
      fun u p => weighing_made.spec G E ⟨_, u, p⟩
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem lies_made : Made 1000 fun g => ∀ E (z : Cost.Held scaled') (i : Cost.Held (upto long)), Ev E (pair z.w i.w) (¬ Lies z.a i.a) (sized 2) g (102000000) :=
  ⟨_, fun E z i => Ev.le (by unfold Lies; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem firstOff_made : Made 1200 fun g => ∀ E (z : Cost.Held scaled'), Ev E z.w (firstOff z.a long) (maybe (upto long)) g (102001000 * 2 ^ 22) :=
  ⟨_, fun E z => by
    have g := ev_loop (E := E) (v := z.w) (f := firstOff z.a) (maybe (upto long)) (ev_upto long_le) evNone fun i _ u p =>
      (Ev.caseOption (r' := maybe (upto long)) (fun o => o.or (if ¬ Lies z.a i.a then some i.a else none)) (ev_snd p)
        (Ev.inRound (have := lies_made.spec E z i; Ev.into' (inferInstance : Ev E (pair z.w i.w) (if ¬ Lies z.a i.a then some i.a else none) _ _ _)))
        fun y => evSome y.ok).as fun _ q => by
          rw [firstOff, List.range_succ, List.find?_append, show [i.a].find? (fun k => ¬ Lies z.a k) = if ¬ Lies z.a i.a then some i.a else none by
            by_cases e : Lies z.a i.a <;> simp [e]]
          exact q
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem misfit_made : Made 9000 fun g => ∀ (G : Setup) [Fair G] E ρ (z : Cost.Held (Cost.both (upto 63) (Cost.both (table vals) spots) :
    Cost.Rep (ℕ × (Party G → Vals) × List (Party G)))), z.a.2.2.Nodup → (∀ i ∈ z.a.2.2, i ∈ G.members ρ) → (z.a.2.2 ≠ [] → z.a.1 = G.f ρ) →
    Ev E z.w (misfitValue ρ z.a.2.1 z.a.2.2) (maybe column) g (102100000 * 2 ^ 22) :=
  ⟨_, fun G _ E ρ z hs hon e => by
    rw [misfit_eq hs hon e fun j => (z.ok.2.1 j).2]
    have g := Ev.caseOption (r' := maybe column) (Option.map fun k j => z.a.2.1 j k)
      ((scales_made.spec G E z).once (f := (firstOff · long)) (firstOff_made.spec E)) evNone fun y =>
        (⟨pair (num 1) (pair z.w.snd.fst y.w), 10, rfl, ⟨rfl, _, _, rfl, z.ok.2.1, y.ok⟩, le_rfl⟩ :
          Ev E (pair z.w y.w) _ _ (.pair (.num 1) (.pair (.comp .fst (.comp .snd .fst)) .snd)) 10)
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev Bench (G : Setup) := List (Party G) × Option (Option (Party G → Twin))
def weigh (ρ : ℕ) (named s Y : List (Party G)) (n : ℕ) (y : Party G → Twin) (o : Option (ℕ → Twin)) : Bench G :=
  o.elim (named, some (some y)) fun c => if (Y.length - (off ρ y c Y).length : ℤ) < 2 * G.f ρ + 1 - named.length - n then (named, some (some y))
    else (named ++ off ρ y c s, none)
def hear (ρ : ℕ) (M : List (Finset (Party G))) (named s : List (Party G)) (o : Option (Party G → Twin)) : Bench G :=
  o.elim (named, some none) fun y => let X := M.filter (Disjoint · named.toFinset); let Y := s.filter fun i => ∀ e ∈ X, i ∉ e
    weigh ρ named s Y X.length y (decode ρ y Y)
def sit (ρ : ℕ) (M : List (Finset (Party G))) (S : List (Party G)) (x : Party G → Vals) (σ : Bench G) : Bench G :=
  σ.2.elim (hear ρ M σ.1 (S.filter (· ∉ σ.1)) (misfitValue ρ x (S.filter (· ∉ σ.1)))) fun _ => σ
theorem judge_eq (p : Selector G) (S : List (Party G)) : ∀ n named, blameByDecoding ρ p S x n named =
    (((sit ρ p.matched S x)^[n] (named, none)).1, ((sit ρ p.matched S x)^[n] (named, none)).2.join)
  | 0, _ => rfl
  | n + 1, named => by
    have fix (a o) : (sit ρ p.matched S x)^[n] (a, some o) = (a, some o) := Function.iterate_fixed rfl n
    rw [blameByDecoding, Function.iterate_succ_apply, sit, hear]
    dsimp only [Option.elim]
    cases misfitValue ρ x _ with
    | none => simp [fix]
    | some y =>
      dsimp only [weigh]
      cases decode ρ y _ with
      | none => simp [fix]
      | some c => dsimp only [Option.elim]; split_ifs; exacts [by simp [fix], judge_eq p S n _]
theorem ev_seats [Fair G] (h : Ev E v s spots c m) : Ev E v s (many seat 128) (walk (walk c (.num 0) (.pair (atCell (.comp .fst .snd))
    (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))) (m + 2 ^ 14) := by
  have := h.revMap (f := id) (s := seat) (c' := .comp .fst .snd) (m' := 3) fun z => ⟨_, _, rfl, ⟨z.ok.1.1, z.ok.1.1 ▸ seat_size z.a⟩, le_rfl⟩
  have g := (inferInstance : Ev E v (s.map id).reverse.reverse _ _ _)
  exact (g.as fun _ u => by simpa using u).le (by rw [show Nat.size 128 = 8 from rfl]; omega)
def bench (ρ : ℕ) : Cost.Rep (Bench G) := fun σ w => Cost.both (many seat 128) (maybe (maybe column)) σ w ∧ σ.1.Nodup ∧ ∀ j ∈ σ.1, j ∈ G.members ρ
theorem weigh_made : Made 8000 fun g => ∀ (G : Setup) [Fair G] E ρ (z : Cost.Held (Cost.both (Cost.both (many seat 128) (Cost.both spots spots))
    (Cost.both (upto 64) (Cost.both column (maybe (coefs (G.f ρ))))) : Cost.Rep ((List (Party G) × List (Party G) × List (Party G)) × ℕ × (Party G → Twin) × _))) u,
    upto 63 (G.f ρ) u → Ev E (pair u z.w) (weigh ρ z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2.1 z.a.2.2.1 z.a.2.2.2)
      (Cost.both (many seat 256) (maybe (maybe column))) g (2 ^ 35) :=
  ⟨_, fun G _ E ρ z u h => by
    have : Has (upto 63) (G.f ρ) u := ⟨h⟩
    have g := Ev.caseOption (r' := Cost.both (many seat 256) (maybe (maybe column))) (weigh ρ z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2.1 z.a.2.2.1)
      (Ev.want : Ev E (pair u z.w) z.a.2.2.2 (maybe (coefs (G.f ρ))) _ _) (Ev.into' (inferInstance : Ev E (pair u z.w) (z.a.1.1, some (some z.a.2.2.1)) _ _ _)) fun c =>
        have := ev_off (E := E) (v := pair (pair u z.w) c.w) (ρ := ρ) (y := z.a.2.2.1) (x := c.a) (s := z.a.1.2.2)
        have := ev_seats (ev_off (E := E) (v := pair (pair u z.w) c.w) (ρ := ρ) (y := z.a.2.2.1) (x := c.a) (s := z.a.1.2.1))
        Ev.into' (inferInstance : Ev E (pair (pair u z.w) c.w) (if (z.a.1.2.2.length - (off ρ z.a.2.2.1 c.a z.a.1.2.2).length : ℤ) <
          2 * G.f ρ + 1 - z.a.1.1.length - z.a.2.1 then (z.a.1.1, some (some z.a.2.2.1)) else (z.a.1.1 ++ off ρ z.a.2.2.1 c.a z.a.1.2.1, none)) _ _ _)
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Judge
