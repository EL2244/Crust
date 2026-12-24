import SeedEngine.Statement.Hidden
import SeedEngine.Proof.Game.MendHides
import SeedEngine.Proof.HonestFigures
import Common.Tools.StatDist
/-! What the functionality hides, carried to the engine. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting

namespace Hidden
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α : Type}

/-! ## The simulator names a pass at Verdict only -/

def passing : G.Adv → Bool
  | .judge _ _ (some _) => true
  | _ => false

section
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)} (ha : ∀ z, (ask z).Calls o 0)
include ha

theorem grow_free (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls o 0) :
    ∀ n, (grow ask g j part n).Calls o 0
  | 0 => trivial
  | n + 1 => .bind (b := 0) (grow_free g j hp n) fun _ => .bind (b := 0) (hp _ _) fun _ => .bind (b := 0) (ha _) fun _ => trivial

theorem trees_free (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l : List G.H, (trees ask P g m l).Calls o 0
  | [] => trivial
  | j :: l => .bind (b := 0) (grow_free ha g j (fun _ _ => .pure _ _) _) fun _ => .bind (b := 0) (trees_free P g m l) fun _ => trivial

theorem advance_free (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) : (advance ask X P j v sent e).Calls o 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine .ite trivial (.bind (b := 0) (ha _) fun a => ?_)
    refine .ite (.bind (b := 0) (.map (ha _)) fun _ => ?_)
      (.ite (.bind (b := 0) (.map (ha _)) fun _ => ?_) (.bind (b := 0) (.pure _ 0) fun _ => ?_))
    all_goals exact .ite (.bind (b := 0) (trees_free ha ..) fun _ => trivial) trivial
end

theorem hash_free (z : G.Hash) : (call (Adv.hash z) : G.Acts _).Calls passing 0 := .call_zero rfl 0

theorem free_seq {β : Type} {p : G.Acts α} {f : α → G.Acts β} (hp : p.Calls passing 0) (hf : ∀ a, (f a).Calls passing 0) :
    (p >>= f).Calls passing 0 := hp.bind hf

theorem fails_free (s : G.Sim) (i : G.H) (n : ℕ) : (fails s i n).Calls passing 0 := .map (.call_zero rfl 0)

theorem follows_free (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls passing 0 := by
  unfold follows
  dsimp only
  split_ifs
  all_goals first
    | exact And.intro le_rfl fun _ _ => And.intro le_rfl fun _ => trivial
    | exact And.intro le_rfl fun _ _ => trivial
    | exact And.intro le_rfl fun _ => trivial
    | trivial

theorem spoils_free (N : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (spoils N P t rid T).Calls passing 0 := by
  unfold spoils
  refine .ite (.bind (b := 0) (.call_zero rfl 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]

theorem sends_free (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    (sends X N s j n L T).Calls passing 0 := by
  unfold sends
  dsimp only
  refine .ite (.ite (.bind (b := 0) ?_ fun _ => trivial) trivial) (And.intro le_rfl fun _ => And.intro le_rfl fun _ _ => trivial)
  unfold sendsRound
  refine free_seq (.call_zero rfl 0) fun las => free_seq (.call_zero rfl 0) fun a => free_seq (.sample _ _) fun u =>
    free_seq (.sample _ _) fun u' => free_seq (.call_zero rfl 0) fun b => ?_
  exact free_seq (grow_free hash_free _ _ (fun _ _ => .ite (.pure _ _) (.sample _ _)) _) fun _ => trivial

theorem simulator_free (c : G.Bare) (hc : ∀ i n y, c ≠ .verdict i n y) (s : G.Sim) : (simulator X M c s).Calls passing 0 := by
  cases c with
  | fix k => exact .map (.call_zero rfl 0)
  | started i n x rid =>
    simp only [simulator]
    split
    exacts [trivial, fun _ => trivial]
  | join i n y =>
    simp only [simulator]
    split
    · split
      exacts [.ite (.bind (b := 0) (.call_zero rfl 0) fun _ => sends_free ..) (.map (fails_free ..)), trivial]
    · trivial
  | reply i n e =>
    simp only [simulator]
    split
    · split
      · refine .ite (.bind (b := 0) (advance_free hash_free ..) fun a => ?_) (.map (fails_free ..))
        cases a with
        | none => exact .map (fails_free ..)
        | some v =>
          exact .ite (.bind (b := 0) (.bind (b := 0) (follows_free ..) fun _ => spoils_free ..) fun _ => sends_free ..)
            (.bind (b := 0) (.pure _ 0) fun _ => sends_free ..)
      · trivial
    · trivial
  | aside i n p y =>
    simp only [simulator]
    split
    exacts [.ite trivial (.map (fails_free ..)), trivial]
  | verdict i n y => exact absurd rfl (hc i n y)

/-- The calls of the ideal world under a mark `o` that may take passes and results only. -/
theorem front_calls {o : G.Both → Bool} {a b : Bool} (user : ∀ c, o (.inl c) = (a && match c with | .result .. => true | _ => false))
    (adv : ∀ c, o (.inr c) = (b && passing c)) (c : G.Call) (hr : ∀ i n, c = .result i n → a = false)
    (hv : ∀ i n y, c = .verdict i n y → b = false) (s : G.Sim) : (front X M c s).Calls o 0 := by
  have act : ∀ {β : Type} {p : G.Acts β}, b = false ∨ p.Calls passing 0 → (acts p).Calls o 0 := fun {β p} h => by
    rcases h with rfl | h
    · exact Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero (adv c) _) (.none p 0)
    · refine Prog.Calls.via (k := 1) (fun c => ?_) h
      cases e : passing c
      · exact .call_zero (by rw [adv, e, Bool.and_false]) _
      · exact .call_one _
  have no : ∀ {u : G.User}, (match u with | .result .. => true | _ => false) = false →
      (call (Sum.inl u) : Prog G.Both (Both.Ans G) _).Calls o 0 := fun e => .call_zero (by rw [user, e, Bool.and_false]) _
  cases c with
  | hash z => exact .map (.call_zero (by rw [adv]; exact Bool.and_false _) _)
  | fix k => exact act (.inr (simulator_free _ (fun _ _ _ k => by cases k) _))
  | store | draw | peek => exact .map (no rfl)
  | start i x priv =>
    refine .bind (a := 0) (b := 0) (no rfl) fun a => ?_
    rcases a with _ | ⟨rid, n⟩
    exacts [trivial, .map (act (.inr (simulator_free _ (fun _ _ _ k => by cases k) _)))]
  | join | reply => exact .bind (a := 0) (b := 0) (no rfl) fun _ => act (.inr (simulator_free _ (fun _ _ _ k => by cases k) _))
  | aside => exact act (.inr (simulator_free _ (fun _ _ _ k => by cases k) _))
  | verdict i n y => exact act (.inl (hv i n y rfl))
  | result i n => exact .map (.call_zero (by rw [user, hr i n rfl, Bool.false_and]) _)

/-! ## Offers and choices over the functionality -/

variable (G) in
/-- The answers to calls on both sides, to offers and to choices. -/
abbrev Ans : G.Both ⊕ (G.Offer ⊕ G.Choice) → Type := Two (Both.Ans G) (Two (fun _ => Unit) fun _ => Option (G.Dg × ℕ))

variable (G) in
abbrev Mixed := Prog (G.Both ⊕ (G.Offer ⊕ G.Choice)) (Ans G)

def plain (p : Prog G.Both (Both.Ans G) α) : Mixed G α := p.via fun z => call (R := Ans G) (Sum.inl z)

variable (X M) in
/-- The ideal world's answers, with offers and choices handed on. -/
def host : (c : G.Call ⊕ (G.Offer ⊕ G.Choice)) → G.Sim → Mixed G (Two (Call.Ans G) (Pick.Ans G) c × G.Sim)
  | .inl c, s => plain (front X M c s)
  | .inr (.inl o), s => (·, s) <$> call (R := Ans G) (.inr (.inl o))
  | .inr (.inr c), s => do
    let a : Option (G.Dg × ℕ) ← call (R := Ans G) (.inr (.inr c))
    match a with
    | none => pure (none, s)
    | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> plain (acts (simulator X M (.started c.i n c.x rid) s))

variable (X) in
/-- Sharing `b` of offers and value `b'` of choices. -/
def both (b b' : Bool) : (c : G.Both ⊕ (G.Offer ⊕ G.Choice)) → Prog G.Both (Both.Ans G) (Ans G c)
  | .inl c => call c
  | .inr (.inl o) => choosing b (.inr o)
  | .inr (.inr c) => picking X b' (.inr c)

variable (X) in
def offers (b' : Bool) : (c : G.Both ⊕ (G.Offer ⊕ G.Choice)) → G.Offering (Ans G c)
  | .inl c => call (R := Two (Both.Ans G) fun _ => Unit) (.inl c)
  | .inr (.inl o) => call (R := Two (Both.Ans G) fun _ => Unit) (.inr o)
  | .inr (.inr c) => (picking X b' (.inr c)).via fun z => call (R := Two (Both.Ans G) fun _ => Unit) (.inl z)

def choices (b : Bool) : (c : G.Both ⊕ (G.Offer ⊕ G.Choice)) → G.Choosing (Ans G c)
  | .inl c => call (R := Two (Both.Ans G) fun _ => Option (G.Dg × ℕ)) (.inl c)
  | .inr (.inl o) => (choosing b (.inr o)).via fun z => call (R := Two (Both.Ans G) fun _ => Option (G.Dg × ℕ)) (.inl z)
  | .inr (.inr c) => call (R := Two (Both.Ans G) fun _ => Option (G.Dg × ℕ)) (.inr c)

theorem offers_via (B : Mixed G α) (b b' : Bool) : (B.via (offers X b')).via (choosing b) = B.via (both X b b') := by
  rw [via_via]
  refine congrArg B.via (funext fun c => ?_)
  rcases c with c | o | c
  · simp only [offers, via_call, choosing, both]
  · simp only [offers, via_call, both]
  · simp only [offers, via_via, via_call, choosing, both, via_self]

theorem choices_via (B : Mixed G α) (b b' : Bool) : (B.via (choices b)).via (picking X b') = B.via (both X b b') := by
  rw [via_via]
  refine congrArg B.via (funext fun c => ?_)
  rcases c with c | o | c
  · simp only [choices, via_call, picking, both]
  · simp only [choices, via_via, via_call, picking, both, via_self]
  · simp only [choices, via_call, both]

theorem plain_via (p : Prog G.Both (Both.Ans G) α) (b b' : Bool) : (plain p).via (both X b b') = p := by
  simp only [plain, via_via, via_call, both, via_self]

theorem host_eq (b : Bool) (c s) : (host X M c s).via (both X b b) = (taking X b c).serve (front X M) s := by
  rcases c with c | o | c
  · simp only [host, plain_via, taking, serve_call]
  · by_cases h : o.Fair
    · simp only [host, taking, via_map, via_call, both, choosing, if_pos h, serve_call, front]
    · simp only [host, taking, via_map, via_call, both, choosing, if_neg h]; rfl
  · by_cases h : c.Fair X
    · simp only [host, taking, via_bind, via_call, both, picking, if_pos h, serve_call, front]
      refine congrArg _ (funext fun a => ?_)
      rcases a with _ | ⟨rid, n⟩
      · rfl
      · simp only [via_map, plain_via]
    · simp only [host, taking, via_bind, via_call, both, picking, if_neg h]; rfl

/-- Two rules that agree on unmarked calls give one program, if it makes no marked call. -/
theorem via_same {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {g g' : (x : Q) → Prog Q' R' (R x)}
    (h : ∀ x, o x = false → g x = g' x) {p : Prog Q R α} (hp : p.Calls o 0) : p.via g = p.via g' := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih =>
    have z : o x = false := by simpa using hp.1
    show (g x).bind _ = (g' x).bind _
    rw [h x z]
    exact congrArg _ (funext fun r => ih r (by simpa [z] using hp.2 r))

/-- A mark on calls on both sides, which takes no offer and no choice. -/
def lifted (o : G.Both → Bool) : G.Both ⊕ (G.Offer ⊕ G.Choice) → Bool
  | .inl c => o c
  | _ => false

theorem plain_calls {o : G.Both → Bool} {p : Prog G.Both (Both.Ans G) α} (h : p.Calls o 0) : (plain p).Calls (lifted o) 0 :=
  Prog.Calls.via (k := 1) (fun c => by rw [one_mul]; exact .call _) h

theorem serve_calls {o : G.Both → Bool} {a b : Bool} (user : ∀ c, o (.inl c) = (a && match c with | .result .. => true | _ => false))
    (adv : ∀ c, o (.inr c) = (b && passing c)) {A : G.Testing α} {m : G.Call ⊕ (G.Offer ⊕ G.Choice) → Bool} (hA : A.Calls m 0)
    (hr : ∀ i n, m (.inl (.result i n)) = false → a = false) (hv : ∀ i n y, m (.inl (.verdict i n y)) = false → b = false)
    (s : G.Sim) : (Prod.fst <$> A.serve (host X M) s).Calls (lifted o) 0 := by
  have key : ∀ c s, m c = false → (host X M c s).Calls (lifted o) 0 := fun c s z => by
    rcases c with c | u | c
    · exact plain_calls (front_calls user adv c (fun i n e => hr i n (e ▸ z)) (fun i n y e => hv i n y (e ▸ z)) s)
    · exact .map (.call_zero rfl _)
    · refine .bind (a := 0) (b := 0) (.call_zero rfl _) fun r => ?_
      rcases r with _ | ⟨rid, n⟩
      · trivial
      · refine .map (plain_calls (Prog.Calls.via (k := 1) (fun d => ?_) (simulator_free _ (fun _ _ _ k => by cases k) s)))
        cases e : passing d
        · exact .call_zero (by rw [adv, e, Bool.and_false]) _
        · exact .call_one _
  refine .map ?_
  induction A generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hA b) s
  | ask c k ih =>
    have z : m c = false := by simpa using hA.1
    exact Prog.Calls.bind (a := 0) (b := 0) (key c s z) fun r => ih r.1 (by simpa [z] using hA.2 r.1) r.2

theorem serve_unchosen {A : G.Testing α} (hA : A.Calls (fun | .inr (.inr _) => true | _ => false) 0) (s : G.Sim) :
    (Prod.fst <$> A.serve (host X M) s).Calls (fun | .inr (.inr _) => true | _ => false) 0 := by
  have un : ∀ {β : Type} (p : Prog G.Both (Both.Ans G) β), (plain p).Calls (fun | .inr (.inr _) => true | _ => false) 0 :=
    fun p => Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none p 0)
  refine .map (Prog.Calls.serve (k := 1) (fun c s => ?_) hA s)
  rcases c with c | u | c
  · exact un _
  · exact .map (.call_zero rfl _)
  · refine .bind (a := 1) (b := 0) (.call_one _) fun r => ?_
    rcases r with _ | ⟨rid, n⟩
    exacts [trivial, .map (un _)]

theorem offers_calls {o : G.Both → Bool} (st : ∀ i x a, o (.inl (.start i x a)) = false) {o' : G.Both ⊕ G.Offer → Bool}
    (e : ∀ c, o' (.inl c) = o c) (e' : ∀ c, o' (.inr c) = false) {B : Mixed G α} (h : B.Calls (lifted o) 0) (b : Bool) :
    (B.via (offers X b)).Calls o' 0 := by
  refine Prog.Calls.via (k := 1) (fun c => ?_) h
  rcases c with c | u | c
  · rw [one_mul]; exact (Prog.Calls.call _).mono (by rw [e]; rfl)
  · exact .call_zero (e' u) _
  · simp only [offers, picking]
    split_ifs
    · rw [via_call]; exact .call_zero ((e _).trans (st ..)) _
    · trivial

theorem choices_calls {o : G.Both → Bool} (st : ∀ s l v y, o (.inl (.store s l v y)) = false) {o' : G.Both ⊕ G.Choice → Bool}
    (e : ∀ c, o' (.inl c) = o c) (e' : ∀ c, o' (.inr c) = false) {B : Mixed G α} (h : B.Calls (lifted o) 0) (b : Bool) :
    (B.via (choices b)).Calls o' 0 := by
  refine Prog.Calls.via (k := 1) (fun c => ?_) h
  rcases c with c | u | c
  · rw [one_mul]; exact (Prog.Calls.call _).mono (by rw [e]; rfl)
  · simp only [choices, choosing]
    split_ifs
    · rw [via_call]; exact .call_zero ((e _).trans (st ..)) _
    · trivial
  · exact .call_zero (e' c) _

/-- In the ideal world the choice does not show. -/
theorem ideal_same (h₁ : HidesBefore) (h₂ : Hides) (h₃ : HidesPrivate) (within : G.corrupt ⊆ G.plus.1)
    (good : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) {A : G.Testing α} (care : A.Careful X M) :
    (ideal X M).law (A.via (taking X false)) = (ideal X M).law (A.via (taking X true)) := by
  let s₀ : G.Sim := ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩
  let B := Prod.fst <$> A.serve (host X M) s₀
  have e (b : Bool) : (ideal X M).law (A.via (taking X b)) = (func X M).law (B.via (both X b b)) := by
    rw [ideal, ← Env.law_serve, via_map, via_serve, serve_via]
    simp only [host_eq]
    rfl
  rw [e, e]
  rcases care with no | ⟨no, sh, care⟩
  · have c : B.Calls (lifted fun | .inr (.judge _ _ (some _)) => true | _ => false) 0 :=
      serve_calls (a := false) (b := true) (fun _ => rfl) (fun c => by cases c <;> first | rfl | (rename_i o; cases o <;> rfl)) no
        (fun _ _ _ => rfl) nofun s₀
    have a := h₁ G within X M good α _ (offers_calls (X := X) (fun _ _ _ => rfl)
      (fun c => by rcases c with c | c <;> cases c <;> first | rfl | (rename_i o; cases o <;> rfl)) (fun _ => rfl) c false)
    have b := h₃ G within X M good α _ (.inl (choices_calls (fun _ _ _ _ => rfl)
      (fun c => by rcases c with c | c <;> cases c <;> first | rfl | (rename_i o; cases o <;> rfl)) (fun _ => rfl) c true))
    rw [offers_via, offers_via] at a
    rw [choices_via, choices_via] at b
    exact a.trans b
  · have c : B.Calls (lifted fun | .inl (.result ..) => true | _ => false) 0 :=
      serve_calls (a := true) (b := false) (fun c => by cases c <;> rfl) (fun _ => rfl) no nofun (fun _ _ _ _ => rfl) s₀
    have a := h₂ G within X M (fun x y p => ⟨good x y p, sh x y p⟩) α _ (offers_calls (X := X) (fun _ _ _ => rfl)
      (fun c => by rcases c with c | c <;> cases c <;> rfl) (fun _ => rfl) c false)
    rw [offers_via, offers_via] at a
    rcases care with un | gu
    · rw [a, via_same (g' := both X true true) (fun c z => by rcases c with c | u | c <;> first | rfl | cases z)
        (serve_unchosen un s₀)]
    · have b := h₃ G within X M good α _ (.inr ⟨choices_calls (fun _ _ _ _ => rfl)
        (fun c => by rcases c with c | c <;> cases c <;> rfl) (fun _ => rfl) c true, gu⟩)
      rw [choices_via, choices_via] at b
      exact a.trans b
end Hidden

theorem hidesReal_of (h : Realizes) (h₁ : HidesBefore) (h₂ : Hides) (h₃ : HidesPrivate) : HidesReal :=
  fun G _ ok X M hX k link one res hl α A N cnt care => by
  have same := Hidden.ideal_same h₁ h₂ h₃ ok.within (fun x y p => (hX.good x y p).1) care
  have r (b : Bool) := h G ok X M hX k link one res hl α _ N (cnt b)
  have t := statDist_triangle ((real X).law (A.via (taking X false))) ((ideal X M).law (A.via (taking X false)))
    ((real X).law (A.via (taking X true)))
  have r₁ := r true
  rw [statDist_comm, ← same] at r₁
  linarith [r false]

theorem hidesAtSize_of (h : HidesReal) : HidesAtSize := fun G _ ok X M hX l s r α A N hN cap care => by
  have two : 2 * (1 / 2 ^ 120 : ℝ) = 1 / 2 ^ 119 := by norm_num
  rcases s with s | s
  · exact (h G ok X M hX (q ^ 11) 1 (by norm_num) (least s r) (.inl rfl) α A N hN care).trans_lt
      ((mul_lt_mul_of_pos_left (wholeBound G X l s (rings_mono hX.rowed r) N 1 le_rfl cap) two_pos).trans_eq two)
  · exact (h G ok X M hX (q ^ 11) 1 (by norm_num) (least_paired s r) (.inl rfl) α A N hN care).trans_lt
      ((mul_lt_mul_of_pos_left (whole_paired s (rings_mono hX.rowed r) cap) two_pos).trans_eq two)

end SeedEngine.Proof.Game
