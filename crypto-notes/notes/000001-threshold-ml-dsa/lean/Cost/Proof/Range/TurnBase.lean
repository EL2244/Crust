import Cost.Proof.Range.ListPlan
import Cost.Proof.Range.SeedMoves
import Cost.Proof.Range.Late
/-! # One request of the forger for lists: its data, its port and the parts of the proof -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open RangeKeys.Lists (playTurn forward meet ownCode mine send keep tell shift movedDeal movedPlan firstWith Got filledShares flush onHold)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf ev_ff)
open Seeds (wts through_wts)
variable {P : Pool} {α β' : Type} {v : Val} {c c' c'' : Code} {m m' m'' b : ℕ}

/-! ## The renaming of places -/
abbrev Pool.list (P : Pool) (κ : Fin P.G.U) (S : Finset (Party P.G)) := P.B.inner κ S
abbrev Spot (P : Pool) := Fin P.N
abbrev Pool.H (P : Pool) : Setting := RangeKeys.Lists.bare P.G
abbrev Pool.Y (P : Pool) : Full.Dealing P.H := bareDealing P.X
def Pool.E (P : Pool) : Fin P.H.f ↪ Party P.H := P.first
variable (κ : Fin P.G.U) (S : Finset (Party P.G))
def moved (i : Spot P) : Spot P := (P.list κ S).perm i
def unmoved (i : Spot P) : Spot P := (P.list κ S).perm.symm i
/-- The true places of the points below. -/
abbrev trueAt : Fin P.H.f ↪ Party P.H := P.E.trans (P.list κ S).perm.symm.toEmbedding
/-- The renaming both ways, the weights for the true places, and those for the places below with the inverses of their first parts. -/
def chart : Rep Unit := fun _ w => table (sized 8) (moved κ S) w.fst ∧ table (sized 8) (unmoved κ S) w.snd.fst ∧ table (weighed P.H.f) (wts (G := P.H) (trueAt κ S)) w.snd.snd.fst ∧
  table (weighed P.H.f) (wts (G := P.H) P.E) w.snd.snd.snd.fst ∧ table (sized 24) (fun l => ((wts (G := P.H) P.E l).1)⁻¹) w.snd.snd.snd.snd
/-- The weights of `shift`. -/
def shifts (l' l : Spot P) : Fq × (Fin P.H.f → Fq) := let x := wts (G := P.H) (trueAt κ S) l; let y := wts (G := P.H) P.E l'
  (x.1 * y.1⁻¹, fun k => x.2 k - x.1 * y.1⁻¹ * y.2 k)
theorem shift_eq {M : Type} [AddCommGroup M] [Module Fq M] (l' : Spot P) (w : M) (u : Fin P.H.f → M) (l : Spot P) :
    shift (P.list κ S) P.E l' w u l = (shifts κ S l' l).1 • w + ∑ k, (shifts κ S l' l).2 k • u k := by
  have e : through (G := P.H) P.E (1 : Fq) 0 l' = (wts (G := P.H) P.E l').1 := by rw [through_wts]; simp
  change through (G := P.H) (trueAt κ S) ((through (G := P.H) P.E (1 : Fq) 0 l')⁻¹ • (w - through (G := P.H) P.E 0 u l')) u l = _
  rw [e, through_wts, through_wts]
  simp only [shifts, smul_zero, zero_add, smul_sub, smul_smul, smul_sum, sub_smul, sum_sub_distrib, mul_assoc]
  abel
theorem filled_iff (i : Spot P) : (P.list κ S).Filled i ↔ (moved κ S i).val < P.G.f := mem_filter.trans (and_iff_right (mem_univ _))
def ChartCode (P : Pool) : Prop := Made (2 ^ 19) fun c => ∀ κ (S : Finset (Party P.G)), Ev lib (code S) () (chart κ S) c (2 ^ 31)
def ShiftCode (P : Pool) : Prop := Made 500 fun c => ∀ κ (S : Finset (Party P.G)) w (l' l : Spot P), chart κ S () w →
  Ev lib (pair w (pair (code l') (code l))) (shifts κ S l' l) (weighed P.H.f) c (2 ^ 18)
def MovedCode (P : Pool) : Prop := (Made 1000 fun c => ∀ κ (S : Finset (Party P.G)) w (d : Deal (P.at κ S).G), chart κ S () w →
    Ev lib (pair w (code d)) (movedDeal (P.list κ S) d) (fun x z => z = code x ∧ z.size ≤ (code d).size) c (2 ^ 20)) ∧
  Made 2000 fun c => ∀ κ (S : Finset (Party P.G)) w (π : Plan (P.at κ S).G), chart κ S () w →
    Ev lib (pair w (code π)) (movedPlan (P.list κ S) π) (fun x z => z = code x ∧ z.size ≤ (code π).size + 2 ^ 11) c (2 ^ 21)
theorem tidy_moved {d : Deal (P.at κ S).G} (h : Tidy d) : Tidy (movedDeal (P.list κ S) d) := fun i n e => h _ n e
variable {κ S} [Sound P]
theorem ev_moved {i : Spot P} (h : Ev lib v () (chart κ S) c m) (h' : Ev lib v i (sized 8) c' m') : Ev lib v (moved κ S i) (sized 8) (ap .get (.comp .fst c) c') (m + m' + 20) :=
  (ev_get (h.comp (r' := table (sized 8)) (e' := moved κ S) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩) h').le (by omega)
theorem ev_filled {i : Spot P} (h : Ev lib v () (chart κ S) c m) (h' : Ev lib v i (sized 8) c' m') : Ev lib v ((P.list κ S).Filled i) (sized 2)
    (.ite (.ite (ap .sub (.num P.form.G.f) (ap .get (.comp .fst c) c')) (.num 0) (.num 1)) (.num 0) (.num 1)) (m + m' + 60) :=
  ((ev_not (ev_le (ev_num P.form.G.f 6 ((few (F := P.form)).trans_lt (by decide))) ((ev_moved h h').as (e' := (moved κ S i).val) fun _ => id))).test
    (not_le.trans (filled_iff κ S i).symm)).le (by omega)

/-! ## The port -/
/-- The prices on the port, and the bound on requests. -/
structure Rates where (W f f' f'' γ α δ β Γ : ℕ)
abbrev Kin (P : Pool) := Full.Point P.H P.Y
abbrev LowR (P : Pool) := Two (Full.Move.Reply (G := P.inner.G) (X := dealing P.inner.G P.r P.k)) (Full.Point.Ans (G := P.H) (X := P.Y))
abbrev Low (P : Pool) := Prog (Down P ⊕ Kin P) (LowR P)
/-- The same calls, with the types of this file. -/
def down (x : Down P) : Low P x.Reply := send (G := P.H) (X := P.Y) x
abbrev Dots (κ : Fin P.G.U) (S : Finset (Party P.G)) := Full.Point (P.at κ S).G (dealing (P.at κ S).G P.r P.k)
def mine' (κ : Fin P.G.U) (S : Finset (Party P.G)) (z : Dots κ S) : Low P z.Ans := mine (X := P.Y) (P.list κ S) z
abbrev port (P : Pool) (y : Rates) : Port (Down P ⊕ Kin P) (LowR P) :=
  narrowed (downPort P (Full.Point.Ans (G := P.H) (X := P.Y)) (y.W + 2 ^ 23) y.f y.f' y.f'' y.γ y.α y.δ (fun _ => y.β) y.Γ) Coin
/-- The price of a lot, and that of a move below. -/
abbrev Rates.lot (y : Rates) : ℕ := y.α + y.δ + 2 * y.β + 2 ^ 33
abbrev Rates.move (y : Rates) : ℕ := y.f + 2 ^ 24 + y.W + y.Γ
variable {y : Rates}
omit [Sound P] in
/-- A move below that is no query. -/
theorem ex_send {x : Down P} (hx : ¬ x.isHash) (hn : Seeds.Neat x) (hs : ∀ i m, x ≠ .base (.sign i m)) (h : Ev lib v x (sized (y.W + 2 ^ 23)) c m) :
    Ex lib 0 (port P y) v (down x) (fun r w => sized (wide P.form) r w ∧ ∀ z, (e : x = .base z) → Shows z (e ▸ r :)) (.comp .ask (.pair (.num 0) c))
      (m + y.move + (if heavy x then y.f' else 0) + if Seeds.isSeeds x then y.f'' else 0) := by
  obtain ⟨_, j, e, ⟨rfl, l⟩, hj⟩ := h.out
  have a : Ex lib 0 (port P y) (code (.inl x : Down P ⊕ Kin P)) (down x) (fun r w => sized (wide P.form) r w ∧ ∀ z, (e : x = .base z) → Shows z (e ▸ r :)) .ask
      (1 + (code x).size + 1 + (y.f + (if heavy x then y.f' else 0) + (if Seeds.isSeeds x then y.f'' else 0) + 50 + y.Γ)) :=
    ⟨Sim.ask (J := port P y) (x := .inl x) ⟨⟨rfl, fun _ e => .inr (Sum.inl.inj e ▸ ⟨⟨hn, l⟩, hs⟩)⟩, nofun⟩ fun r u hu => Sim.ret ⟨⟨hu.1, hu.2 hx⟩, by
      change 1 + (code x).size + 1 + (0 + if x.isHash then _ else y.f + (if heavy x then y.f' else 0) + (if Seeds.isSeeds x then y.f'' else 0) + 50 + y.Γ) ≤ _; rw [if_neg hx]; omega⟩⟩
  exact (a.after (k := 1 + j + 1) (by simp only [run, e]; rfl)).mono (fun _ _ => id) (by simp only [Rates.move]; omega)
/-- A request to the process at the moved place. -/
theorem ex_tell {l : Spot P} {x : Ask P.inner.G} (hn : Range.Neat (.ask κ (moved κ S l) x : Move P.inner.G)) (h₀ : Ev lib v () (chart κ S) c m) (h₁ : Ev lib v (κ, l) asCode c' m')
    (h₂ : Ev lib v x (sized (y.W + 2 ^ 22 + 2 ^ 21)) c'' m'') : Ex lib 0 (port P y) v (tell (X := P.Y) (P.list κ S) κ l x : Low P (Option x.Value))
      (fun (r : Option x.Value) w => w = code r ∧ Shows (.ask κ (moved κ S l) x : Move P.inner.G) r)
      (.comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 2) (.pair (.comp .fst c') (.pair (ap .get (.comp .fst c) (.comp .snd c')) c''))))))
      (m + 2 * m' + m'' + 50 + y.move + if heavy (.base (.ask κ (moved κ S l) x) : Down P) then y.f' else 0) := by
  have k := ev_part h₁ .fst 1 (y := κ)
  have i := ev_moved h₀ (sized_of_code (ev_part h₁ .snd 1 (y := l)) (size_party (F := P.form) l))
  have ⟨_, _, _, sx, _⟩ := h₂.out
  have a : Ev lib v (.base (.ask κ (moved κ S l) x) : Down P) (sized (y.W + 2 ^ 23)) _ _ := sized_of_code ((code_pair (x := (0 : ℕ)) (rd (.num 0) 1 rfl)
    (code_pair (x := (2 : ℕ)) (rd (.num 2) 3 rfl) (code_pair k (code_pair (code_of_sized i) (code_of_sized h₂))))).as fun _ u => u) (by
      have := size_session (F := P.form) κ; have := size_party (F := P.form) (moved κ S l); have := sx.1 ▸ sx.2
      change 1 + (Nat.size 2 + 1 + ((code κ).size + ((code (moved κ S l)).size + (code x).size + 1) + 1) + 1) + 1 ≤ _; rw [show Nat.size 2 = 2 by decide]; omega)
  exact (ex_send (x := .base (.ask κ (moved κ S l) x)) Bool.false_ne_true hn nofun a).mono (fun _ _ u => ⟨u.1.1, u.2 _ rfl⟩) (by simp only [Seeds.isSeeds, Bool.false_eq_true, if_false]; omega)
def far : Code := .comp (.pair (.pair (.comp .fst (.comp .fst .snd)) (.pair (ap .get .fst (.comp .fst (.comp .snd (.comp .fst .snd)))) (.comp .snd (.comp .snd (.comp .fst .snd))))) (.comp .snd .snd))
  (.pair (.comp .fst .fst) (.comp .snd .snd))
def mineCases : List Code := [.comp .ask (.pair (.num 0) (.pair (.num 0) .snd)),
  .comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 1) far))), .comp .ask (.pair (.num 0) (.pair (.num 1) far)),
  .comp .ask (.pair (.num 1) .snd), .comp .ask (.pair (.num 1) .snd), .comp .ask (.pair (.num 1) .snd)]
/-- On (the chart, the code of a point): hashes go below at the moved label, and coins are kept. -/
def mineCode : Code := pick (.comp .fst .snd) mineCases 0
instance : Sized mineCode 200 := ⟨by decide +kernel⟩
omit [Sound P] in
theorem ex_query {z : Down P} {φ : ℕ} (hz : z.isHash) (h : Ev lib v z asCode c m) (sz : (code z).size ≤ b) (fe : (port P y).fee (.inl z) = φ) :
    Ex lib 0 (port P y) v (down z) asCode (.comp .ask (.pair (.num 0) c)) (b + m + 6 + φ) :=
  have query : Ex lib 0 (port P y) (code (.inl z : Down P ⊕ Kin P)) (down z) asCode .ask ((code z).size + 2 + (port P y).fee (.inl z)) :=
    ⟨Sim.ask (J := port P y) (x := .inl z) ⟨⟨rfl, fun _ e => .inl (Sum.inl.inj e ▸ hz)⟩, nofun⟩ fun r u hu => Sim.ret ⟨hu.1.1, by change 1 + (code z).size + 1 + (0 + _) ≤ _; omega⟩⟩
  (Ex.from (code_pair (x := (0 : ℕ)) (rd (.num 0) 1 rfl) h) fun _ u => by obtain rfl : _ = _ := u; exact query).mono (fun _ _ => id) (by omega)
omit [Sound P] in
theorem ex_coin (z : Kin P) (hz : Coin z) : Ex lib 0 (port P y) (code (.inr z : Down P ⊕ Kin P)) (keep (G := P.H) (X := P.Y) z) asCode .ask ((code z).size + y.β + 53) :=
  ⟨Sim.ask (J := port P y) (x := .inr z) ⟨⟨rfl, nofun⟩, fun _ e => Sum.inr.inj e ▸ hz⟩ fun r u hu => Sim.ret ⟨hu, by change 2 + (code z).size + 1 + (0 + (y.β + 50)) ≤ _; omega⟩⟩
theorem ev_far {w : Val} (h : chart κ S () w) (j : ℕ) (e : Label (P.at κ S).G) (op : Fin 17 → Fq) : Ev lib (pair w (code (j, e, op))) ((e.1, moved κ S e.2.1, e.2.2), op) asCode far 60 :=
  (evAfter (c' := .pair (.comp .fst .fst) (.comp .snd .snd)) (v := pair w (code (j, e, op))) (u := pair w.fst (code (e, op))) (k := 7)
    (code_pair (code_pair (rd (x := e.1) (.comp .fst (.comp .fst .snd)) 5 rfl) (code_pair (code_of_sized (ev_get (rd .fst 1 h.1)
      (rd (r := sized 8) (x := e.2.1) (.comp .fst (.comp .snd (.comp .fst .snd))) 7 ⟨rfl, size_party (F := P.form) _⟩))) (rd (x := e.2.2) (.comp .snd (.comp .snd (.comp .fst .snd))) 7 rfl)))
      (rd (x := op) (.comp .snd .snd) 3 rfl)) rfl).le (by decide)
theorem size_lotQuery (e : Label P.inner.G) (op : Fin 17 → Fq) : (code (e, op)).size ≤ 971 := by
  have := size_label (F := P.form) e; have := opening_size op; change (code e).size + (code op).size + 1 ≤ _; omega
abbrev coins' (κ : Fin P.G.U) (S : Finset (Party P.G)) (y : Rates) := fullPort (P.at κ S).G (dealing (P.at κ S).G P.r P.k) (y.γ + 2 ^ 11) (y.α + 2 ^ 11) (y.δ + 2 ^ 11) (y.β + 2 ^ 11)
theorem mine_ex {w : Val} (h : chart κ S () w) (x : Dots κ S) : ∃ j ≤ 5, ∃ c n, (code x).fst = num j ∧ mineCases[j]? = some c ∧
    Ex lib 0 (port P y) (pair w (code x)) (mine' κ S x) asCode c n ∧ n + 200 ≤ (coins' κ S y).fee x := by
  rcases x with x | ⟨e, op⟩ | ⟨e, op⟩ | e | e | ⟨k, i⟩
  · refine ⟨0, by decide, _, _, rfl, rfl, ex_query (z := .base (.hash x)) rfl (rd (.pair (.num 0) .snd) 3 rfl) (b := 1 + (code (0, x)).size + 1)
      (φ := toll y.γ (code (0, x)).size + 50) le_rfl rfl, ?_⟩
    have := toll_up y.γ (code (0, x)).size
    change _ ≤ toll (y.γ + 2 ^ 11) (code (0, x)).size; omega
  · refine ⟨1, by decide, _, _, rfl, rfl, ex_query (z := .base (.commit (e.1, moved κ S e.2.1, e.2.2) op)) rfl ((code_pair (x := (0 : ℕ)) (rd (.num 0) 1 rfl)
      (code_pair (x := (1 : ℕ)) (rd (.num 1) 2 rfl) (ev_far h 1 e op))).as fun _ u => u) (b := 1 + (2 + 971 + 1) + 1) (φ := y.α + 50)
      (show (pair (num 0) (pair (num 1) (code ((e.1, moved κ S e.2.1, e.2.2), op)))).size ≤ _ by
        have := size_lotQuery (P := P) (e.1, moved κ S e.2.1, e.2.2) op; simp only [Val.size, Nat.size_zero, Nat.size_one]; omega) rfl, ?_⟩
    change _ ≤ y.α + 2 ^ 11; omega
  · refine ⟨2, by decide, _, _, rfl, rfl, ex_query (z := .draw (e.1, moved κ S e.2.1, e.2.2) op) rfl ((code_pair (x := (1 : ℕ)) (rd (.num 1) 2 rfl) (ev_far h 2 e op)).as fun _ u => u)
      (b := 2 + 971 + 1) (φ := y.δ + 50) (show (pair (num 1) (code ((e.1, moved κ S e.2.1, e.2.2), op))).size ≤ _ by
        have := size_lotQuery (P := P) (e.1, moved κ S e.2.1, e.2.2) op; simp only [Val.size, Nat.size_one]; omega) rfl, ?_⟩
    change _ ≤ y.δ + 2 ^ 11; omega
  · refine ⟨3, by decide, _, _, rfl, rfl, (ex_coin (.seed e) trivial).after (k := 4) rfl, ?_⟩
    have := size_label (F := P.form) e; change Nat.size 3 + 1 + (code e).size + 1 + y.β + 53 + 4 + 1 + 200 ≤ y.β + 2 ^ 11; rw [show Nat.size 3 = 2 by decide]; omega
  · refine ⟨4, by decide, _, _, rfl, rfl, (ex_coin (.coef e) trivial).after (k := 4) rfl, ?_⟩
    have := size_label (F := P.form) e; change Nat.size 4 + 1 + (code e).size + 1 + y.β + 53 + 4 + 1 + 200 ≤ y.β + 2 ^ 11; rw [show Nat.size 4 = 3 by decide]; omega
  · refine ⟨5, by decide, _, _, rfl, rfl, (ex_coin (.mask k i) trivial).after (k := 4) rfl, ?_⟩
    have := size_pair (F := P.form) k i; change Nat.size 5 + 1 + (code (k, i)).size + 1 + y.β + 53 + 4 + 1 + 200 ≤ y.β + 2 ^ 11; rw [show Nat.size 5 = 3 by decide]; omega
theorem mine_vias {w : Val} (h : chart κ S () w) : Vias lib 0 (coins' κ S y) (port P y) w (mine' κ S) mineCode := Vias.of (fun _ _ h => nomatch h) fun x v hx => by
  obtain rfl : v = code x := Sum.inl.inj hx
  obtain ⟨j, hj, c, n, e, hc, H, l⟩ := mine_ex (y := y) h x
  have := Nat.size_le.2 (show j < 2 ^ 3 by omega)
  have := Nat.mul_le_mul (show j + 1 ≤ 6 by omega) (show 3 + 3 * j.size + 6 ≤ 18 by omega)
  exact ⟨_, Ex.pick (tag := .comp .fst .snd) (m := 3) (congrArg (fun y => (pure (y, 3) : Run _)) e) hc H, by omega⟩
/-- The port of the oracles of the base game (`lean/RangeKeys/Statement/Game.lean`), as filled dealers meet it. -/
abbrev dots (κ : Fin P.G.U) (S : Finset (Party P.G)) (y : Rates) := dotPort (P.at κ S).G (y.γ + 2 ^ 11 + 2 ^ 11) (y.α + 2 ^ 11 + 2 ^ 11) (y.δ + 2 ^ 11 + 2 * (y.β + 2 ^ 11) + 2 ^ 31)
abbrev ownBy (r c ch : Code) : Code := viaCode (viaCode c (.num 0) r) ch mineCode
theorem ex_mine {p : Full.Code (P.at κ S).G (dealing (P.at κ S).G P.r P.k) α} {r : Rep α} (h₀ : Ev lib v () (chart κ S) c' m')
    (h : Ex lib 0 (coins' κ S y) v p r c m) :
    Ex lib 0 (port P y) v (p.via (mine' κ S)) r (viaCode c c' mineCode) (m + m' + 6) :=
  let ⟨w, j, e, u, l⟩ := h₀.out; Ex.via (H := ⟨w, j, e, l, mine_vias u⟩) (h := h)
theorem ex_own (hR : RouteCode P.form) {p : O (P.at κ S).G α} {r : Rep α} (h₀ : Ev lib v () (chart κ S) c' m') (h : Ex lib 0 (dots κ S y) v p r c m) :
    Ex lib 0 (port P y) v (ownCode (X := P.Y) (P.list κ S) p : Low P α) r (ownBy hR.code c c') (m + m' + 13) :=
  (ex_mine h₀ (Ex.via (H := ⟨num 0, 1, rfl, le_rfl, hR.spec (P.at κ S) P.k _ _ _ _ _⟩) (h := h))).mono (fun _ _ => id) (by omega)

/-! ## The data of a request -/
/-- The chart, the world, the state, the notes and the name. -/
def hub (κ : Fin P.G.U) (S : Finset (Party P.G)) (W : ℕ) (a : Rho × Mat) (s : State (P.at κ S).G) (n : RangeKeys.Lists.Notes P.H) (z : Val) : Prop :=
  chart κ S () z.fst ∧ world a z.snd.fst ∧ full (P.at κ S) W s z.snd.snd.fst ∧ noted n z.snd.snd.snd.fst ∧ z.snd.snd.snd.snd = code κ
/-- What came from below, as options that may be empty. -/
def got : Rep (Got P.H) := fun g w => (∃ o : Option (Spot P → Fin P.Λ → Dealt × Pair × (Fin 17 → Fq)), w.fst = code o ∧ g.spares = o.getD 0 ∧ ∀ x ∈ o, ∀ i b, Little 24 (x i b).2.1) ∧
  (∃ o : Option (Fin P.H.D → Fin 17 → Fq), w.snd.fst = code o ∧ g.ops = o.getD 0) ∧ ∃ o : Option (Vec 5 Fq), w.snd.snd = code o ∧ g.z = o.getD 0
omit [Sound P] in
theorem got_zero : got (P := P) ⟨0, 0, 0⟩ (num 0) := ⟨⟨none, rfl, rfl, nofun⟩, ⟨none, rfl, rfl⟩, none, rfl, rfl⟩
/-- The first place that is not filled and holds the deal of `l`. On (the data, the code of `l`). -/
def FirstCode (P : Pool) : Prop := Made 1000 fun c => ∀ κ S W a s n z (l : Spot P), hub κ S W a s n z → Ev lib (pair z (code l))
  (firstWith fun j => ¬ (P.list κ S).Filled j ∧ (s.proc κ j).deal = (s.proc κ l).deal) (maybe (sized 8)) c (2 ^ 38 + 2 ^ 30)
/-- What a step sends below. On (the data, the code of (l, request)). -/
def ForwardCode (P : Pool) : Prop := Made (2 ^ 18) fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) (x : Ask (P.at κ S).G), Range.Neat (.ask κ l x : Move (P.at κ S).G) → (code x).size ≤ y.W →
  hub κ S y.W a s n z → Ex lib 0 (port P y) (pair z (code (l, x))) (forward (X := P.Y) (P.list κ S) a s κ l n x : Low P _) (both (got (P := P)) (noted (P := P))) c (P.Λ * y.lot + 2 ^ 40 + (P.N + 2) * y.move + y.f' + y.W)
/-- A request for seeds. On (the data, the code of `l`). -/
def SeedsCode (P : Pool) : Prop := Made (2 ^ 16) fun c => ∀ (y : Rates) κ S a (s : Full.State (P.at κ S).G) n z (l : Spot P), hub κ S y.W a s.1 n z →
  Ex lib 0 (port P y) (pair z (code l)) (playTurn (X := P.Y) (P.list κ S) P.E a κ s n (.seeds l) : Low P _) (fun r w => sized (α := Option (Spot P → Fin P.Λ → Fin 17 → Fq)) (wide P.form) r.1.1 w ∧ r.1.2 = s ∧ r.2 = n) c
    (P.N * P.Λ * (y.β + 2 ^ 23) + 2 ^ 40 + (P.N + 1) * y.move + y.f' + y.f'')
end Cost.Range.Lists
