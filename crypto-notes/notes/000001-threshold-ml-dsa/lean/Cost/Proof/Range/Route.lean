import Cost.Proof.Range.ListPlan
import Cost.Proof.Range.SeedMoves
import Cost.Proof.Range.Late
import RangeKeys.Proof.Sampler
/-! # The coins of a lot from its seed -/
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
open Cost.Nilas (marks near near_sized signed_made num_body code_pair code_some code_of_sized sized_of_code ex_bind' ex_if ex_then ex_pure)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open RangeKeys.Sampler (coef shapeOf coef_cons)
variable {F : Form} {V : View F} {G : Setting} {X : Full.Dealing G} {E : Library} {v : Val} {γ α δ β k : ℕ}

theorem code_cons {A : Type} [Data A] {n : ℕ} (u : Fin (n + 1) → A) : code (List.ofFn u) = pair (code (u 0)) (code (List.ofFn (Fin.tail u))) := by
  rw [List.ofFn_succ]; rfl
theorem scale_made (j : ℕ) (s : j.size ≤ 12) : Made 220 fun c => ∀ E (x y : ℤ) n w w', near 143 x w → near (143 * n) y w' → n < 2 ^ 12 →
    Ev E (pair w w') (j * x + y) (near (143 * (j + n))) c 2000 := by
  have : Sized (.num j) 13 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun E x y n w w' hx hy hn => ?_, ?_⟩
  · have a : Ev E (pair w w') x (sized 24) _ _ := ev_fst (near_sized hx (by omega))
    have b : Ev E (pair w w') y (sized 24) _ _ := ev_snd (near_sized hy (by omega))
    have d : Ev E (pair w w') j (sized 13) (.num j) 13 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ s⟩, Nat.succ_le_succ s⟩
    exact ((inferInstance : Ev E (pair w w') (j * x + y) (sized _) _ _).as fun _ z => ⟨z.1, (Int.natAbs_add_le ..).trans (by
      have := hy.2; have := Nat.mul_le_mul_left j hx.2
      rw [Int.natAbs_mul, Int.natAbs_natCast]; omega)⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (the thresholds, the code of the blocks): the coefficient. -/
theorem coef_made (k : ℕ) : ∀ ws : List ℕ, ws.sum < 2 ^ 12 → Made (k * 750 + 10) fun c => ∀ E t (u : Fin k → Sampler.Block), marks () t →
    Ev E (pair t (code (List.ofFn u))) (coef ws u) (near (143 * ws.sum)) c (k * 75000 + 10) := by
  induction k with
  | zero => exact fun ws _ => ⟨.pair (.num 0) (.num 0), fun E t u _ => ⟨_, _, rfl, ⟨by simp [coef]; rfl, by simp [coef]⟩, by decide⟩, by decide⟩
  | succ k ih =>
    intro ws h
    have e : ws.getD 0 0 + ws.tail.sum = ws.sum := by cases ws <;> simp
    have ih := ih ws.tail (by omega)
    have s : (ws.getD 0 0).size ≤ 12 := Nat.size_le.2 (by omega)
    apply Exists.intro
    refine ⟨fun E t u p => ?_, ?_⟩
    · rw [code_cons, ← Fin.cons_self_tail u, coef_cons, Fin.cons_self_tail]
      let z := pair t (pair (code (u 0)) (code (List.ofFn (Fin.tail u))))
      have a : Ev E z (List.ofFn (u 0)) (sized 130) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, Small.out (u 0)⟩, le_rfl⟩
      have x : Ev E z (ShortLived.Draw.signed (ShortLived.Draw.num (u 0))) (near 143) _ _ :=
        ((ev_fst (r := marks) p).via (a.body.as fun _ => sized_le (by decide)) (signed_made.spec _ _)).as fun _ z => by rw [num_body]; exact z
      have y := evAfter (v := z) (c' := .pair .fst (.comp .snd .snd)) (k := 5) (ih.spec E t (Fin.tail u) p) rfl
      generalize ShortLived.Draw.signed (ShortLived.Draw.num (u 0)) = x₀ at x ⊢
      generalize coef ws.tail (Fin.tail u) = y₀ at y ⊢
      exact ((x.via y fun w w' hx hy => (scale_made _ s).spec E x₀ y₀ ws.tail.sum w w' hx hy (by omega)).as fun _ z => by rw [← e]; exact z).le (by rw [Nat.succ_mul]; norm_num [wd_eq, size_log]; omega)
    · exact Sized.out.trans (by rw [Nat.succ_mul]; norm_num [wd_eq, size_log]; try omega)
/-- On (the thresholds, the code of the blocks of one part). -/
theorem part_made (n k : ℕ) (hn : n ≤ 1536) (hk : k ≤ 5) (ws : List ℕ) (h : ws.sum < 2 ^ 12) : Made 4200 fun c => ∀ E t (u : Fin n → Fin k → Sampler.Block), marks () t →
    Ev E (pair t (code u)) (fun i => coef ws (u i)) (table (sized 24)) c (n * (k * 75000 + 300) + 100) := by
  have := sized_num hn
  have one := coef_made k ws h
  apply Exists.intro
  refine ⟨fun E t u p => ?_, ?_⟩
  · refine ((Seeds.ev_loaded (E := E) (v := pair t (code u)) (f := u) (by omega) (ev_snd rfl)).keep fun w hw => Seeds.ev_tabled (r := sized 24) (f := fun i => coef ws (u i)) (by omega) fun i =>
      (((rd (x := ()) (r := marks) (.comp .fst (.comp .fst .fst)) 5 p).two (ev_get (ev_sf hw) (ev_snd (r := sized 12) ⟨rfl, Nilas.size_nat (k := 11) (by omega)⟩))).comp
        fun _ ⟨_, _, e, a, b⟩ => by subst e b; exact one.spec E _ (u i) a).as fun _ (z : near (143 * ws.sum) _ _) => near_sized z (by omega)).le ?_
    have := Nat.mul_le_mul_left n (show 100 + (5 + (3 + 1 + 2 * 12 + 2) + 1 + (k * 75000 + 10) + 1 + 90) ≤ k * 75000 + 300 by omega)
    rw [Nat.mul_add] at this; omega
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
theorem shape_made (ws ws' : List ℕ) (h : ws.sum < 2 ^ 12) (h' : ws'.sum < 2 ^ 12) : Made 8500 fun c => ∀ E t (u : Blocks), marks () t →
    Ev E (pair t (code u)) (shapeOf ws ws' u) (pairOf 24) c 950000000 :=
  ⟨_, fun E t u p => (ev_both (evAfter (c' := .pair .fst (.comp .fst .snd)) (k := 5) ((part_made (5 * 256) 5 (by decide) le_rfl ws h).spec E t u.1 p) rfl)
    (evAfter (c' := .pair .fst (.comp .snd .snd)) (k := 5) ((part_made (6 * 256) 4 le_rfl (by decide) ws' h').spec E t u.2 p) rfl)).le (n := 950000000) (by decide), Sized.out.trans (by decide +kernel)⟩
theorem ask_full [Data X.Bits] (x : Full.Point G X) : Ex lib 0 (fullPort G X γ α δ β) (code x) (Full.read x) asCode .ask ((code x).size + (fullPort G X γ α δ β).fee x) :=
  ⟨Sim.ask (J := fullPort G X γ α δ β) (x := x) rfl fun r u hu => Sim.ret ⟨hu, by change (code x).size + (0 + _) ≤ _; omega⟩⟩
theorem ask_tag [Data X.Bits] {A : Type} [Data A] {y : A} (x : Full.Point G X) (j : ℕ) (hj : j < 8) (e : code x = code (j, y)) {b c m} (h : Ev lib v y asCode c m) (l : (code y).size ≤ b)
    {n : ℕ} (hn : (fullPort G X γ α δ β).fee x = n) : Ex lib 0 (fullPort G X γ α δ β) v (Full.read x) asCode (.comp .ask (.pair (.num j) c)) (m + b + n + 12) :=
  hn ▸ (Ex.from (tag_of j hj h l) fun _ u => by rw [u.1, ← e]; exact (ask_full x).mono (fun _ _ => id) (Nat.add_le_add_right (e ▸ u.1 ▸ u.2) _)).mono (fun _ _ => id) (by omega)
variable [Roomy F]
variable (F) in
/-- On (the code of a lot, the code of its blocks). -/
theorem vector_made : Made 38000 fun c => ∀ E (V : View F) k (a : Lot V.G) (u : Blocks), Ev E (pair (code a) (code u)) ((dealing V.G F.r k).shape a u) (pairOf 24) c 951000000 := by
  obtain ⟨hr, -, -, -, -, hΛ, hk, -⟩ := Roomy.out (F := F)
  have w := (by decide +kernel : ∀ r ∈ rows, r.s1.sum < 2 ^ 12 ∧ r.s2.sum < 2 ^ 12 ∧ r.y1.sum < 2 ^ 12 ∧ r.y2.sum < 2 ^ 12) _ hr
  have s : F.ks.size ≤ 14 := Nat.size_le.2 (by omega)
  have : Sized (.num F.ks) 15 := ⟨Nat.succ_le_succ s⟩
  have l : (code ShortLived.Draw.thresholds).size ≤ 20000 := by decide +kernel
  have : Sized (quote (code ShortLived.Draw.thresholds)) 20000 := ⟨(size_quote _).trans_le l⟩
  apply Exists.intro
  refine ⟨fun E V k a u => ?_, ?_⟩
  · let t := code ShortLived.Draw.thresholds
    have p : marks () t := (many_code (r := sized 128) fun x hx => ⟨rfl, (by decide +kernel : ∀ x ∈ ShortLived.Draw.thresholds, x.size + 1 ≤ 128) x hx⟩).le Nilas.marks_length.le
    have q : Ev E (pair (code a) (code u)) () marks (quote t) 20000 := ⟨_, _, run_quote .., p, l⟩
    refine (q.keep fun t p => by
      have x : Ev E (pair (pair (code a) (code u)) t) a.val (sized 15) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Nilas.size_nat (k := 14) (by have := a.2; change a.val < F.Λ at this; omega)⟩, le_rfl⟩
      have y : Ev E (pair (pair (code a) (code u)) t) F.ks (sized 15) (.num F.ks) 15 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ s⟩, Nat.succ_le_succ s⟩
      exact ev_if (p := a.val < F.ks) (inferInstance : Ev E _ (a.val < F.ks) (sized _) _ _)
        (evAfter (c' := .pair .snd (.comp .snd .fst)) (k := 5) ((shape_made F.r.s1 F.r.s2 w.1 w.2.1).spec E t u p) rfl)
        (evAfter (c' := .pair .snd (.comp .snd .fst)) (k := 5) ((shape_made F.r.y1 F.r.y2 w.2.2.1 w.2.2.2).spec E t u p) rfl)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem dealts_made : Made 500 fun c => ∀ E (u : Fin F.G.f → Dealt), Ev E (code u) u (table dealt) c 6000000 :=
  ⟨_, fun E u => ((ev_id (listed_code (r := asCode) (fun _ => rfl) u)).load (N := 42) (r' := dealt) fun z => ev_both
    (evAfter (c' := .fst) (k := 1) ((loadNums 17 17 le_rfl (by decide)).spec E z.a.1) (by rw [z.ok]; rfl))
    (evAfter (c' := .snd) (k := 1) ((loadNums (5 * 256) 1280 le_rfl (by decide)).spec E z.a.2) (by rw [z.ok]; rfl))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (F) in
/-- On the code of a label. -/
theorem coins_made : Made 40000 fun c => ∀ (V : View F) k γ α δ β (e : Label V.G),
    Ex lib 0 (fullPort V.G (dealing V.G F.r k) γ α δ β) (code e) (Full.route (.coins e)) coin c (δ + 2 * β + 2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun V k γ α δ β e => ?_, ?_⟩
  · have l := Seeds.size_label e
    let J := fullPort V.G (dealing V.G F.r k) γ α δ β
    have last (σ : Val) (y : Blocks × (Fin 17 → Fq)) (u : Fin F.G.f → Dealt) : Ev lib (pair (pair (pair (code e) σ) (code y)) (code u))
        (⟨(dealing V.G F.r k).shape e.2.2 y.1, y.2, u⟩ : Coins V.G) coin _ 960000000 :=
      Ev.le ((evAfter (c' := .pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .fst (.comp .snd .fst))) (k := 15)
        ((vector_made F).spec lib V k e.2.2 y.1) rfl).keep fun t p => (((ev_snd p).two ((evAfter (c' := .comp .snd (.comp .snd (.comp .fst .fst))) (k := 7)
          ((loadNums 17 17 le_rfl (by decide)).spec lib y.2) rfl).two (((rd (.comp .fst .snd) 3 p.1).comp (modq5.spec 24 _ _)).two
            (evAfter (c' := .comp .snd .fst) (k := 3) ((dealts_made F).spec lib u) rfl)))).as
            fun _ ⟨_, _, e₁, a, _, _, e₂, b, _, _, e₃, c, d⟩ => by subst e₁ e₂ e₃; exact ⟨a, b, c, d⟩)) (by decide)
    have third (σ : Val) (y : Blocks × (Fin 17 → Fq)) : Ex lib 0 J (pair (pair (code e) σ) (code y)) (Full.read (.coef e) >>= fun u =>
        pure (⟨(dealing V.G F.r k).shape e.2.2 y.1, y.2, u⟩ : Coins V.G)) coin _ (β + 960001000) :=
      (ex_bind' (m' := 960000000) (ask_tag (.coef e) 4 (by decide) rfl (rd (x := e) (.comp .fst .fst) 3 rfl) l (n := β) rfl) fun ⟨u, _, ok⟩ => by obtain rfl : _ = _ := ok; exact ex_pure (last σ y u)).mono
        (fun _ _ => id) (by omega)
    have second (σ : (Fin 17 → Fq) × (Fin F.G.f → Fin 17 → Fq)) : Ex lib 0 J (pair (code e) (code σ)) (Full.read (.draw e σ.1) >>= fun y => Full.read (.coef e) >>= fun u =>
        pure (⟨(dealing V.G F.r k).shape e.2.2 y.1, y.2, u⟩ : Coins V.G)) coin _ (δ + β + 960003000) :=
      (ex_bind' (m' := β + 960001000) (ask_tag (.draw e σ.1) 2 (by decide) rfl (b := 964) (rd (x := (e, σ.1)) (.pair .fst (.comp .fst .snd)) 5 rfl)
        (by have := Seeds.op_size σ.1; change (code e).size + (code σ.1).size + 1 ≤ _; omega) (n := δ) rfl) fun ⟨y, _, ok⟩ => by obtain rfl : _ = _ := ok; exact third _ y).mono
        (fun _ _ => id) (by omega)
    refine (ex_bind' (m' := δ + β + 960003000) (ask_tag (.seed e) 3 (by decide) rfl (ev_id rfl) l (n := β) rfl) fun ⟨σ, _, ok⟩ => by obtain rfl : _ = _ := ok; exact second σ).mono (fun _ _ => id) ?_
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem routeCode (F : Form) [Roomy F] : RouteCode F := by
  refine ⟨.ite (ap .eq (.comp .fst .snd) (.num 2)) (.comp (coins_made F).code (.comp .snd .snd)) (.comp .ask .snd), fun V k γ α δ β u => ?_, Sized.out.trans (by decide +kernel)⟩
  refine Vias.of (fun _ _ => nofun) fun x v hx => ?_
  obtain rfl : v = dotted x := Sum.inl.inj hx
  have test (j : ℕ) (t : Val) : run lib (ap .eq (.comp .fst .snd) (.num 2)) (pair u (pair (num j) t)) =
    pure (num (if num j = num 2 then 1 else 0), 3 + (Nat.size 2 + 1) + 1 + (j.size + 1 + (Nat.size 2 + 1)) + 1) := rfl
  have s2 : Nat.size 2 = 2 := by decide
  rcases x with x | ⟨e, op⟩ | e
  · exact ⟨_, ex_zero ((test 0 _).trans (by rw [if_neg (by simp)])) ((ask_full (.h x)).after (k := 1) rfl), by
      have := toll_up γ (code (0, x)).size; change _ + ((code (0, x)).size + toll γ (code (0, x)).size + _ + _) + _ + _ ≤ toll (γ + 2 ^ 11) (code (0, x)).size; rw [s2, Nat.size_zero]; omega⟩
  · have : (code (1, e, op)).size ≤ 981 := by
      have := Seeds.size_label e; have := Seeds.op_size op; change Nat.size 1 + 1 + ((code e).size + (code op).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
    exact ⟨_, ex_zero ((test 1 _).trans (by rw [if_neg (by simp)])) ((ask_full (.g e op)).after (k := 1) rfl), by
      change _ + ((code (1, e, op)).size + α + _ + _) + _ + _ ≤ α + 2 ^ 11; rw [s2, Nat.size_one]; omega⟩
  · exact ⟨_, ex_pos (test 2 _) (by simp) (((coins_made F).spec V k γ α δ β e).after (k := 3) rfl), by change _ ≤ δ + 2 * β + 2 ^ 31; rw [s2]; omega⟩
end Cost.Range.Lists
