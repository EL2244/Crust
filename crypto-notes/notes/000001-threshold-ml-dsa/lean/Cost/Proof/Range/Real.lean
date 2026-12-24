import Cost.Proof.Range.Shares
import Cost.Proof.Range.Procs
import Cost.Proof.Nilas.Commit
import Cost.Proof.StepPick
/-! # The needs of the steps, met as the protocol meets them -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (code_pair code_some code_of_sized sized_of_code ex_bind' ex_if)
variable {F : Form} {V : View F} {G : Setting} {E : Library} {v : Val}

def dotted : Point G → Val | .h x => code (0, x) | .g e op => code (1, e, op) | .coins e => code (2, e)
/-- The oracles of the game. A call of H pays at γ, of G α, and of the coins β. -/
def dotPort (G : Setting) (γ α β : ℕ) : Port (Point G) Point.Ans where
  call x u := u = .inl (dotted x)
  reply | .h _, r, w => w = code (α := Out) r | .g .., r, w => w = code (α := Dig × Cover G) r | .coins _, r, w => coin r w
  fee | .h x => toll γ (code (0, x)).size | .g .. => α | .coins _ => β
abbrev dot (z : Point G) : O G z.Ans := call (R := Point.Ans) z
variable {W γ α β σ : ℕ}
theorem ask_dot (x : Point G) : Ex lib 0 (dotPort G γ α β) (dotted x) (call x) ((dotPort G γ α β).reply x) .ask ((dotted x).size + (dotPort G γ α β).fee x) :=
  ⟨Sim.ask (J := dotPort G γ α β) (x := x) rfl fun r u hu => Sim.ret ⟨hu, by change (dotted x).size + (0 + _) ≤ _; omega⟩⟩
section
variable [Roomy F]
theorem ask_coins {e : Label V.G} {c m} (h : Ev lib v e asCode c m) :
    Ex lib 0 (dotPort V.G γ α β) v (dot (.coins e)) coin (.comp .ask (.pair (.num 2) c)) (m + β + 600) :=
  (Ex.from (code_pair (⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib v 2 asCode (.num 2) 3) h) fun _ u => by obtain rfl : _ = _ := u; exact ask_dot (.coins e)).mono (fun _ _ => id) (by
    have : (dotted (.coins e : Point V.G)).size ≤ 544 := by have := size_label e; change Nat.size 2 + 1 + (code e).size + 1 ≤ _; norm_num [size_log]; omega
    simp only [dotPort]; omega)
omit [Roomy F] in
theorem wd_17 : wd 17 = 6 := by decide +kernel
omit [Roomy F] in
theorem size_17 : Nat.size 17 = 5 := by decide +kernel
omit [Roomy F] in
theorem size_43 : Nat.size 43 = 6 := by decide +kernel
theorem size_op (op : Fin 17 → Fq) : (code op).size ≤ 430 := (Small.out op).trans (by decide +kernel)
theorem ask_g {e : Label V.G} {op : Fin 17 → Fq} {c m} (h : Ev lib v (e, op) asCode c m) :
    Ex lib 0 (dotPort V.G γ α β) v (dot (.g e op)) asCode (.comp .ask (.pair (.num 1) c)) (m + α + 1100) :=
  (Ex.from (code_pair (⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib v 1 asCode (.num 1) 2) h) fun _ u => by obtain rfl : _ = _ := u; exact ask_dot (.g e op)).mono (fun _ _ => id) (by
    have : (dotted (.g e op : Point V.G)).size ≤ 981 := by
      have := size_label e; have := size_op op; change Nat.size 1 + 1 + ((code e).size + (code op).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
    simp only [dotPort]; omega)
variable (F)
/-- On ((the matrix, the short vector), (the code of the lot, the code of the pad)). -/
theorem body_made : Made 7500 fun c => ∀ {V : View F} E (A : Mat) (x : Pair) (a : Lot V.G) (o : Cover V.G) u w, mat A u → pairOf 24 x w →
    Ev E (pair (pair u w) (pair (code a) (code o))) (content A a x + o) asCode c 320000000 := by
  apply Exists.intro
  refine ⟨fun {V} E A x a o u w p p' => ?_, ?_⟩
  · let z := pair (pair u w) (pair (code a) (code o))
    have i := evAfter (v := z) (c' := .fst) ((Short.image_wide 24).spec E A x u w p p') rfl
    refine (i.keep fun t p₀ => by
      have l : Ev E (pair z t) a.val (sized 14) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ ⟨rfl, size_lot a⟩
      have k := ev_num (E := E) (v := pair z t) F.ks 14 (by have := (ranges (F := F)).2.2.2.2.1; omega)
      have o₁ : Ev E (pair z t) o.1 asCode (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := rd _ _ rfl
      have o₂ : Ev E (pair z t) o.2 asCode (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := rd _ _ rfl
      have s₁ := ((ev_snd p₀).via (o₁.comp fun _ e => e ▸ loadSix.spec E o.1) ((addMod q wd_q).spec E _ _)).store (N := 6 * 256)
      have s₂ := (ev_snd (E := E) (v := z) p₀).via o₂ fun _ _ a b => b ▸ (Nilas.body_made (small (F := F)).2.1).spec E _ o.2 _ a
      exact Ev.branch (e := content A a x + o) (r := asCode) (p := ¬ a.val < F.ks) (ev_le k l) (fun _ e => by rw [e.1]; simp [code])
        (fun h => (code_pair o₁ s₂).as fun _ e => e.trans (by rw [content, if_neg h]; exact congrArg code (Prod.ext (zero_add _).symm rfl)))
        fun h => (code_pair s₁ o₂).as fun _ e => e.trans (by rw [content, if_pos (not_not.1 h)]; exact congrArg code (Prod.ext rfl (zero_add _).symm))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (the world, the code of a label). -/
theorem sealed_made : Made 7700 fun c => ∀ {V : View F} γ α β a u (e : Label V.G), world a u →
    Ex lib 0 (dotPort V.G γ α β) (pair u (code e)) ((sealed a.2 e).via dot) asCode c (α + β + 321000000) := by
  apply Exists.intro
  refine ⟨fun {V} γ α β a u e h => ?_, ?_⟩
  · change Ex _ _ _ _ (dot (.coins e) >>= fun c => dot (.g e c.op) >>= fun o => pure (o.1, content a.2 e.2.2 c.x + o.2)) _ _ _
    exact (ex_bind' (ask_coins (ev_snd rfl)) fun k => ex_bind' (ask_g (code_pair (Short.ev_sf rfl)
      ((rd (r := ops) (.comp .fst (.comp .snd .snd)) 5 k.ok.2.1).store (N := 17)))) fun o => Nilas.ex_pure (x := (o.a.1, content a.2 e.2.2 k.a.x + o.a.2)) (code_pair (rd (.comp .fst .snd) 3 (congrArg Val.fst o.ok))
        (evAfter (c' := .pair (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) (.comp .fst (.comp .snd .fst)))
          (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) (.comp .snd .snd))) (k := 27)
          ((body_made F).spec lib a.2 k.a.x e.2.2 o.a.2 _ _ h.2 k.ok.1) (by rw [show o.w = _ from o.ok]; rfl)))).mono (fun _ _ => id) (by simp only [wd_17, size_17]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem size_dealt (x : Dealt) : (code x).size ≤ 33000 := (Small.out x).trans (by decide +kernel)
/-- On (the coins, the code of a party): the code of the share. -/
theorem shared_made : Made 1800 fun c => ∀ {V : View F} E (k : Coins V.G) (l : Party V.G) w, coin k w → Ev E (pair w (code l)) (k.share l) asCode c 171000000 :=
  ⟨_, fun {V} E k l w h => ((shareOf.spec E k l w h).comp (storeDealt.spec E _)).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem points_made : Made 2000 fun c => ∀ {V : View F} γ α β (e : Label V.G),
    Ex lib 0 (dotPort V.G γ α β) (code e) (((·.share) <$> coins e).via dot) asCode c (β + F.N * 2 ^ 28 + 100000) := by
  have n := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun {V} γ α β e => ?_, ?_⟩
  · change Ex _ _ _ _ ((·.share) <$> dot (.coins e)) _ _ _
    have s : F.N.size ≤ 8 := Nat.size_le.2 (by omega)
    exact (Ex.mapBy (ask_coins (ev_id rfl)) fun k => ev_store (n := F.N) n (evTable (n := F.N) (N := F.N) (hn := up_num le_rfl) (s := fun _ => asCode) (f := k.a.share) (h := fun l =>
      evAfter (c' := .pair (.comp .snd .fst) .snd) (k := 5) ((shared_made F).spec lib k.a l.a _ k.ok) (by rw [l.ok.1]; rfl)))).mono (fun _ _ => id) (by
        have := Nat.mul_le_mul_left F.N (show 171000000 + 5 + 1 + 2 * F.N.size + 11 + 2 * F.N.size + 17 ≤ 2 ^ 28 by omega)
        have e : Nat.size 128 = 8 := by norm_num [size_log]
        generalize F.N * (171000000 + 5 + 1 + 2 * F.N.size + 11 + 2 * F.N.size + 17) = y, Nat.size 128 = z at *; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem spare_made : Made 2500 fun c => ∀ {V : View F} γ α β (e : Label V.G) (l : Party V.G), Ex lib 0 (dotPort V.G γ α β) (code (e, l))
    (((fun c => (c.share l, c.x, c.op)) <$> coins e).via dot) (fun r w => w = code r ∧ Little 24 r.2.1) c (β + 172000000) := by
  apply Exists.intro
  refine ⟨fun {V} γ α β e l => ?_, ?_⟩
  · change Ex _ _ _ _ ((fun c : Coins V.G => (c.share l, c.x, c.op)) <$> dot (.coins e)) _ _ _
    exact (Ex.mapBy (ask_coins (rd .fst 1 rfl)) fun k => ((evAfter (c' := .pair .snd (.comp .snd .fst)) (k := 5) ((shared_made F).spec lib k.a l _ k.ok) rfl).two
      ((evAfter (c' := .comp .fst .snd) (k := 3) (Nilas.storePair.spec lib 24 _ _ k.ok.1) rfl).two
        ((rd (r := ops) (.comp .fst (.comp .snd .snd)) 5 k.ok.2.1).store (N := 17)))).as fun _ ⟨_, _, e₁, a, _, _, e₂, b, c⟩ => by
        subst e₁ e₂ a c; exact ⟨by rw [b.1]; rfl, b.2⟩).mono (fun _ _ => id) (by simp only [wd_17, size_17, size_43]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On the code of (κ, π, w, l). -/
theorem shares_made : Made 7500 fun c => ∀ {V : View F} γ α β κ (π : Plan V.G) (w : Option ℕ) (l : Party V.G), Tidy π.deal → (∀ v ∈ w, v < 2 ^ 13) → ∀ t, asSet V.C t →
    Ex lib 0 (dotPort V.G γ α β) (pair t (code (κ, π, w, l))) ((shares κ l π w).via dot) (table dealt) c (43 * β + 7400000000) := by
  have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  apply Exists.intro
  refine ⟨fun {V} γ α β κ π w l t hw u hu => ?_, ?_⟩
  · rw [shares, Common.via_each]
    let v := pair u (code (κ, π, w, l))
    refine (Ex.each (N := 43) (hk := up_as F.G.D d) (s := fun _ => dealt) (h := fun i => by
      have p := evAfter (v := pair v i.w) (c' := .pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) .snd)) (k := 19)
        ((place_made F).spec lib π w i.a t hw) (by rw [i.ok.1]; rfl)
      rw [apply_ite (Prog.via dot)]
      exact Ex.from (ev_id (r := fun _ z => z = pair v i.w) (x := ()) rfl |>.two p) fun _ ⟨_, _, e, a, b⟩ => by
        subst e a; obtain ⟨rfl, -⟩ := b
        exact ex_if (evMem (h := rd (.comp .fst (.comp .fst .fst)) 5 hu) (h' := rd (r := sized 8) (.comp .fst .snd) 3 ⟨rfl, size_party _⟩))
          (fun _ => Ex.pure (h := (⟨_, _, rfl, ⟨fun _ => by rw [show (num 0).fst = num 0 from rfl, get_zero]; exact ⟨rfl, Small.out (0 : Fq)⟩,
            fun _ => by rw [show (num 0).snd = num 0 from rfl, get_zero]; exact ⟨rfl, Small.out (0 : Fq)⟩⟩, le_rfl⟩ : Ev lib _ (0 : Dealt) dealt (.num 0) 1)))
          fun _ => Ex.mapBy (f := (·.share l)) (ask_coins (code_pair (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl) (ev_snd rfl))) fun k =>
            evAfter (c' := .pair .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))))) (k := 15) (shareOf.spec lib k.a l _ k.ok) rfl)).mono
      (fun _ _ => id) (by simp only [wd_17, size_17, size_43]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem openings_made : Made 8000 fun c => ∀ {V : View F} γ α β κ (π : Plan V.G) (w : Option (ℕ × Request V.G)) (l : Party V.G), Tidy π.deal → (∀ x ∈ w, x.1 < 2 ^ 13) → ∀ t, asSet V.C t →
    Ex lib 0 (dotPort V.G γ α β) (pair t (code (κ, π, w, l))) (((fun v i => (v i).1) <$> shares κ l π (w.map (·.1))).via dot) asCode c (43 * β + 7500000000) := by
  have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  apply Exists.intro
  refine ⟨fun {V} γ α β κ π w l t hw u hu => ?_, ?_⟩
  · rw [Common.via_map]
    have a : Ev lib (code (κ, π, w, l)) (w.map (·.1)) asCode (.ite (.comp .fst (.comp .snd .snd)) (.pair (.num 1) (.comp (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))) (.num 0)) 20 :=
      (Ev.branch (p := w ≠ none) (t := w) (rt := asCode) (m' := 12) (m'' := 1) (rd _ 5 rfl) (fun _ e => by subst e; cases w; exacts [⟨fun _ h => h rfl, fun _ => rfl⟩, ⟨nofun, fun h => (h nofun).elim⟩])
        (fun hp => by obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hp; exact ⟨_, _, rfl, rfl, le_rfl⟩)
        fun hp => by obtain rfl : w = none := not_not.1 hp; exact ⟨_, _, rfl, rfl, le_rfl⟩).le (by decide)
    have b := code_pair (rd (E := lib) (v := code (κ, π, w, l)) (x := κ) .fst 1 rfl) (code_pair (rd (x := π) (.comp .fst .snd) 3 rfl)
      (code_pair a (rd (x := l) (.comp .snd (.comp .snd .snd)) 5 rfl)))
    exact (Ex.mapBy (Ex.from ((Short.ev_fst (r := asSet) (x := V.C) hu).two (evAfter (c' := .snd) (k := 1) b rfl)) fun _ ⟨z, _, e, e₁, e₂⟩ => by
        subst e e₂; exact (shares_made F).spec γ α β κ π _ l t (by simpa using fun a b h => hw (a, b) h) z e₁) fun y =>
      ev_store (n := F.G.D) (f := fun i => (y.a i).1) d (evTable (N := 43) (hn := up_as F.G.D d) (r := asCode) (s := fun _ => asCode) (e₀ := ⟨rfl⟩) (f := fun i => (y.a i).1) (h := fun i =>
        ((ev_get (r := dealt) (Short.ev_sf y.ok) (ev_snd i.ok)).comp (c' := .fst) fun z (u : dealt _ z) => (⟨_, _, rfl, u.1, le_rfl⟩ : Ev lib z (y.a i.a).1 ops _ 1)).store (N := 17)))).mono
      (fun _ _ => id) (by simp only [wd_eq, size_17, size_43]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem sum_made : Made 500 fun c => ∀ {V : View F} E (y : Fin V.G.D → Dealt) w, table dealt y w → Ev E w (∑ i, (y i).2) (vec 5) c 52000000 := by
  have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  exact ⟨_, fun {V} E y w h => (evSumVec (N := 43) (hn := up_as F.G.D d) (s := fun _ => sized (wd q)) (f := fun i => (y i).2) (s' := fun _ => sized (wd q))
    (h := fun i => (ev_get (Short.ev_fst h) (ev_snd i.ok)).comp (c' := .snd) fun _ u => (⟨_, _, rfl, u.2, le_rfl⟩ : Ev E _ (y i.a).2 (vec 5) _ 1))
    (h' := fun z => inferInstance)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem response_made : Made 21000 fun c => ∀ {V : View F} γ α β A κ (π : Plan V.G) (v : ℕ) (l : Party V.G) (k : Fin 256 → ℤ), Tidy π.deal → v < 2 ^ 13 → (∀ j, (code (k j)).size ≤ 5) → ∀ u, asSet V.C u →
    Ex lib 0 (dotPort V.G γ α β) (pair u (code (κ, π, v, l, k))) ((real A (.response κ π v l k)).via dot) asCode c (86 * β + 15100000000) := by
  apply Exists.intro
  refine ⟨fun {V} γ α β A κ π v l k t hv hk s hs => ?_, ?_⟩
  · rw [real, Common.via_bind]
    let v₀ := pair s (code (κ, π, v, l, k))
    refine (ex_bind' (((shares_made F).spec γ α β κ π (some v) l t (by simpa) s hs).after (v := v₀) (c' := .pair .fst (.comp (.pair .fst (.pair (.comp .fst .snd)
      (.pair (.pair (.num 1) (.comp .fst (.comp .snd .snd))) (.comp .fst (.comp .snd (.comp .snd .snd)))))) .snd)) (k := 26) rfl) fun y => by
        rw [Common.via_bind]
        exact ex_bind' (((shares_made F).spec γ α β κ π none l t nofun s hs).after (c' := .pair (.comp .fst .fst) (.comp (.pair .fst (.pair (.comp .fst .snd)
          (.pair (.num 0) (.comp .fst (.comp .snd (.comp .snd .snd)))))) (.comp .snd .fst))) (k := 23) rfl) fun z => by
          let u := pair (pair v₀ y.w) z.w
          have a := evAfter (v := u) (c' := .comp .snd .fst) (k := 3) ((sum_made F).spec lib _ _ y.ok) rfl
          have b := evAfter (v := u) (c' := .snd) (k := 1) ((sum_made F).spec lib _ _ z.ok) rfl
          have c : Ev lib u k ball _ _ := (rd (E := lib) (v := u) (x := k) (w := code k) (r := Cost.listed (sized 5)) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) 13
            (Exists.intro _ (And.intro (code_listed k) fun j => And.intro rfl (hk j)))).load fun z => ev_id z.ok
          exact Nilas.ex_pure ((a.via (inferInstance : Ev lib u (scale k (∑ i, (z.a i).2)) (vec 5) _ _) (addFive.spec lib _ _)).store (N := 5 * 256))).mono (fun _ _ => id)
      (by simp only [wd_eq, show Nat.size 256 = 9 by decide, show Nat.size (5 * 256) = 11 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev rest : Code := .comp .snd .snd
/-- On (the context, the code of a need). -/
def needsCode : Code := pick (.comp .fst .snd) [.comp .ask .snd, .comp .ask .snd, .comp (.pair (.num 1) .id) (.comp .ask (.pair (.num 1) rest)),
  .comp (sealed_made F).code (.pair (.comp .fst .fst) rest), .comp (points_made F).code rest, .comp (spare_made F).code rest,
  .comp (openings_made F).code (.pair (.comp .fst (.comp .snd .fst)) rest), .comp (response_made F).code (.pair (.comp .fst (.comp .snd .fst)) rest)] 0
instance : Sized (needsCode F) 42000 := ⟨by unfold needsCode; exact Sized.out.trans (by decide +kernel)⟩
omit [Roomy F] in
theorem toll_up (γ n : ℕ) : toll γ n + n + 3000 ≤ toll (γ + 2 ^ 11) n := by
  simp only [toll, Nat.add_mul]; omega
/-- The prices of needs over those of points. -/
def realFees (W γ α β σ : ℕ) : Fees := ⟨γ + 2 ^ 11, α + β + 2 ^ 29, β + F.N * 2 ^ 28 + 2 ^ 20, 86 * β + 2 ^ 34, σ + W + 2 ^ 10⟩
variable {F}
/-- Only openings and responses read the corrupt set. -/
def Opens : Need G → Prop | .openings .. | .response .. => True | _ => False
theorem real_ex {a : Rho × Mat} {u : Val} (x : Need V.G) (hx : Ready W x) (h : world a u.fst) (hC : Opens x → asSet V.C u.snd.fst) :
    ∃ n, Ex lib 0 (dotPort V.G γ α β) (pair u (needed x)) (real a.2 x) (fun r w => w = code r ∧ Met x r) (needsCode F) n ∧
      n + 100 ≤ (stepPort V.G W (realFees F W γ α β σ)).fee x ∧ (Opens x → n + 6000 ≤ (stepPort V.G W (realFees F W γ α β σ)).fee x) := by
  rw [← Common.via_self (real a.2 x)]
  have fin (k : ℕ) {c n} (e : (needed x).fst = num k) (hk : k ≤ 7) (hc : [.comp .ask .snd, .comp .ask .snd, .comp (.pair (.num 1) .id) (.comp .ask (.pair (.num 1) rest)),
      .comp (sealed_made F).code (.pair (.comp .fst .fst) rest), .comp (points_made F).code rest, .comp (spare_made F).code rest,
      .comp (openings_made F).code (.pair (.comp .fst (.comp .snd .fst)) rest), .comp (response_made F).code (.pair (.comp .fst (.comp .snd .fst)) rest)][k]? = some c)
      (H : Ex lib 0 (dotPort V.G γ α β) (pair u (needed x)) ((real a.2 x).via dot) (fun r w => w = code r ∧ Met x r) c n)
      (l : n + 300 ≤ (stepPort V.G W (realFees F W γ α β σ)).fee x) (l' : Opens x → n + 6200 ≤ (stepPort V.G W (realFees F W γ α β σ)).fee x) :
      ∃ n, Ex lib 0 (dotPort V.G γ α β) (pair u (needed x)) ((real a.2 x).via dot) (fun r w => w = code r ∧ Met x r) (needsCode F) n ∧
        n + 100 ≤ (stepPort V.G W (realFees F W γ α β σ)).fee x ∧ (Opens x → n + 6000 ≤ (stepPort V.G W (realFees F W γ α β σ)).fee x) :=
    have := Nat.size_le.2 (show k < 2 ^ 3 by omega)
    have := Nat.mul_le_mul (show k + 1 ≤ 8 by omega) (show 3 + 3 * k.size + 6 ≤ 18 by omega)
    ⟨_, Ex.pick (tag := .comp .fst .snd) (m := 3) (congrArg (fun y => (pure (y, 3) : Run _)) e) hc H, by omega, fun o => by have := l' o; omega⟩
  rcases x with x | ⟨e, op⟩ | ⟨e, op⟩ | e | e | ⟨e, l⟩ | ⟨κ, π, w, l⟩ | ⟨κ, π, v, l, k⟩
  · exact fin 0 rfl (by decide) rfl (((ask_dot (.h x)).after (k := 1) rfl).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl) (by
      have := toll_up γ (code (0, x)).size; simp only [dotPort, stepPort, realFees, dotted]; omega) nofun
  · have : (dotted (.g e op : Point V.G)).size ≤ 981 := by
      have := size_label e; have := size_op op; change Nat.size 1 + 1 + ((code e).size + (code op).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
    exact fin 1 rfl (by decide) rfl (((ask_dot (.g e op)).after (k := 1) rfl).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl) (by
      simp only [dotPort, stepPort, realFees]; omega) nofun
  · exact fin 2 rfl (by decide) rfl (n := 3 + α + 1100 + 5) ⟨((ask_g (rd (x := (e, op)) rest 3 rfl)).out.maps some fun r => (pair (num 1) r.1, r.2 + 4 + 1)).mono (by
      rintro _ _ j ⟨o, z, ⟨p, p'⟩, rfl, rfl⟩; exact ⟨⟨congrArg (pair (num 1)) p, trivial⟩, by simp only; omega⟩)⟩ (by simp only [stepPort, realFees]; omega) nofun
  · exact fin 3 rfl (by decide) rfl ((((sealed_made F).spec γ α β a u.fst e h).after (k := 7) rfl).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl) (by simp only [stepPort, realFees]; omega) nofun
  · exact fin 4 rfl (by decide) rfl ((((points_made F).spec γ α β e).after (k := 3) rfl).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl) (by simp only [stepPort, realFees]; omega) nofun
  · exact fin 5 rfl (by decide) rfl (((spare_made F).spec γ α β e l).after (k := 3) rfl) (by simp only [stepPort, realFees]; omega) nofun
  · exact fin 6 rfl (by decide) rfl ((((openings_made F).spec γ α β κ π w l hx.1 (fun x h => (hx.2 x h).1) _ (hC trivial)).after (k := 9) rfl).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl)
      (by simp only [stepPort, realFees]; omega) fun _ => by simp only [stepPort, realFees]; omega
  · exact fin 7 rfl (by decide) rfl ((((response_made F).spec γ α β a.2 κ π v l k hx.1 hx.2.1 hx.2.2 _ (hC trivial)).after (k := 9) rfl).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl)
      (by simp only [stepPort, realFees]; omega) fun _ => by simp only [stepPort, realFees]; omega
/-- One server of real needs for all views. -/
theorem real_needs {a : Rho × Mat} {u : Val} (h : ctx V a u) :
    Vias lib 0 (stepPort V.G W (realFees F W γ α β σ)) (dotPort V.G γ α β) u (real a.2) (needsCode F) := Vias.of (fun _ _ h => nomatch h.1) fun x v hx => by
  obtain rfl : v = needed x := Sum.inl.inj hx.1
  obtain ⟨n, e, l, -⟩ := real_ex (γ := γ) (α := α) (β := β) (σ := σ) x hx.2 h.1 fun _ => h.2.1
  exact ⟨n, e, by omega⟩

end

/-! ## The base game (`lean/RangeKeys/Statement/Game.lean`), with identity keys -/
abbrev Points (F : Form) := Two (Point.Ans (G := F.G)) fun _ : Party F.G × Bytes => Option Sig
def pointed : Point F.G ⊕ Party F.G × Bytes → Val
  | .inl (.h x) => code (0, x) | .inl (.g e op) => code (1, e, op) | .inl (.coins e) => code (2, e) | .inr y => code (8, y)
/-- The oracles of the game and the identity keys. A call of H pays at γ, of G α, of the coins β, and a signature σ. -/
def pointPort (F : Form) (W γ α β σ : ℕ) : Port (Point F.G ⊕ Party F.G × Bytes) (Points F) where
  call x u := u = .inl (pointed x) ∧ ∀ y, x = .inr y → (code y.2).size ≤ W
  reply | .inl (.h _), r, w => w = code (α := Out) r | .inl (.g ..), r, w => w = code (α := Dig × Cover F.G) r | .inl (.coins _), r, w => coin r w
        | .inr _, r, w => w = code (α := Option Sig) r ∧ w.size ≤ wide F
  fee | .inl (.h x) => toll γ (code (0, x)).size | .inl (.g ..) => α | .inl (.coins _) => β | .inr _ => σ
def up (z : Point F.G) : Prog _ (Points F) z.Ans := call (R := Points F) (.inl z)
def realOn (A : Mat) : (x : Asked F) → Prog _ (Points F) (RangeKeys.Below F.G x)
  | .inl y => (real A y).via up | .inr y => call (R := Points F) (.inr y)
theorem ask_point (x : Point F.G ⊕ Party F.G × Bytes) (h : ∀ y, x = .inr y → (code y.2).size ≤ W) :
    Ex lib 0 (pointPort F W γ α β σ) (pointed x) (call (R := Points F) x) ((pointPort F W γ α β σ).reply x) .ask ((pointed x).size + (pointPort F W γ α β σ).fee x) :=
  ⟨Sim.ask (J := pointPort F W γ α β σ) (x := x) ⟨rfl, h⟩ fun r u hu => Sim.ret ⟨hu, by change (pointed x).size + (0 + _) ≤ _; omega⟩⟩
theorem sim_dot {β' γ' : Type} {T : β' → γ' → ℕ → Prop} {p : O F.G β'} {m : Cost.Run γ'} (h : Sim 0 (dotPort F.G γ α β) T p m) : Sim 0 (pointPort F W γ α β σ) T (p.via up) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih => cases x <;> exact Sim.ask (J := pointPort F W γ α β σ) (x := Sum.inl _) ⟨hc, nofun⟩ fun r w hr => ih r w hr
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
variable [Fine F]
variable (F) in
def realCode : Code := .ite (ap .sub (.comp .fst .snd) (.num 5)) (.ite (ap .sub (.comp .fst .snd) (.num 7)) (.comp .ask .snd)
  (.comp (needsCode F) (.pair (.pair .fst (.pair (corrupt_made F.C).code (.num 0))) .snd))) (.comp (needsCode F) (.pair (.pair .fst (.num 0)) .snd))
instance : Sized (realCode F) 90000 := ⟨by unfold realCode; exact Sized.out.trans (by decide +kernel)⟩
theorem real_vias {a : Rho × Mat} {u : Val} (h : world a u) :
    Vias lib 0 (needPort F W (realFees F W γ α β σ)) (pointPort F W γ α β σ) u (realOn a.2) (realCode F) := Vias.of (fun _ _ h => nomatch h.1) fun x v hx => by
  obtain rfl : v = asked x := Sum.inl.inj hx.1
  have cut (k j : ℕ) (t : Val) : run lib (ap .sub (.comp .fst .snd) (.num j)) (pair u (pair (num k) t)) = pure (num (k - j), 3 + (j.size + 1) + 1 + (k.size + j.size + 1) + 1) := rfl
  have s5 : Nat.size 5 = 3 := by decide
  have s7 : Nat.size 7 = 3 := by decide
  rcases x with y | y
  · obtain ⟨k, t, e, hk, ho⟩ : ∃ k t, needed y = pair (num k) t ∧ k ≤ 7 ∧ (Opens y ↔ 6 ≤ k) := by cases y <;> exact ⟨_, _, rfl, by simp, by simp [Opens]⟩
    have e₁ : asked (.inl y) = needed y := by cases y <;> rfl
    have e₂ : (needPort F W (realFees F W γ α β σ)).fee (.inl y) = (stepPort F.view.G W (realFees F W γ α β σ)).fee y := by cases y <;> rfl
    have ready : Ready W y := by cases y <;> exact hx.2
    have sk := Nat.size_le.2 (show k < 2 ^ 3 by omega)
    have conv {v n} (H : Ex lib 0 (dotPort F.G γ α β) v (real a.2 y) (fun r w => w = code r ∧ Met y r) (needsCode F) n) :
        Ex lib 0 (pointPort F W γ α β σ) v (realOn a.2 (.inl y)) ((needPort F W (realFees F W γ α β σ)).reply (.inl y)) (needsCode F) n :=
      Ex.mono (r := fun r w => w = code (α := y.Ans) r ∧ Met y r) ⟨sim_dot H.out⟩ (fun _ _ p => by cases y <;> exact p) le_rfl
    rw [e₁, e₂]
    by_cases o : Opens y
    · obtain ⟨w, j, r, p, l⟩ := ((corrupt_made F.C).spec lib (pair u (needed y))).out
      obtain ⟨n, H, -, l'⟩ := real_ex (V := F.view) (γ := γ) (α := α) (β := β) (σ := σ) (u := pair u (pair w (num 0))) y ready h fun _ => p
      have := l' o; have := ho.1 o
      refine ⟨_, ex_pos (e ▸ cut k 5 t) (fun z => by have := num.inj z; omega) (ex_zero ((show k - 7 = 0 by omega) ▸ e ▸ cut k 7 t)
        ((conv H).after (k := 1 + (j + 1 + 1) + 1 + 1 + 1) (by simp only [run, r]; rfl))), by omega⟩
    · obtain ⟨n, H, l, -⟩ := real_ex (V := F.view) (γ := γ) (α := α) (β := β) (σ := σ) (u := pair u (num 0)) y ready h fun z => absurd z o
      have := ho.not.1 o
      exact ⟨_, ex_zero ((show k - 5 = 0 by omega) ▸ e ▸ cut k 5 t) ((conv H).after (k := 5) rfl), by omega⟩
  · have l : (code y.2).size ≤ W := hx.2
    have : (pointed (.inr y)).size ≤ W + 20 := by
      have := size_party y.1; change Nat.size 8 + 1 + ((code y.1).size + (code y.2).size + 1) + 1 ≤ _; rw [show Nat.size 8 = 4 by decide]; omega
    exact ⟨_, ex_pos (cut 8 5 _) (by simp) (ex_pos (cut 8 7 _) (by simp) (((ask_point (.inr y) fun _ e => Sum.inr.inj e ▸ l).after (k := 1) rfl).mono
      (fun _ _ p => ⟨p.1, (congrArg Val.size p.1).symm.trans_le p.2⟩) le_rfl)), by rw [show Nat.size 8 = 4 by decide]; simp only [pointPort, needPort, realFees]; omega⟩
end Cost.Range
