import Seed.Proof.SessionKemLink
/-! # One link: its coins are fresh when its maker deals, and the bound for the link -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

variable (kem : Kem Sd Cn EK DK Ct K) (c : Link Pr F) {W W' : World w} {z : Draws w Dg Y} {σ σ' : State w Dg}
  {xs ys : List (KCall w Dg)} {real : Bool} {N : ℕ}

/-- The run of the link's maker. -/
def runOfLink (σ : State w Dg) : w.τ.Run := (w.attempt c.1, (σ.mem c.1).joins)
/-- The maker has dealt in a run that holds the link. -/
def Made (W : World w) (σ : State w Dg) : Prop := 2 ≤ (σ.mem c.1).rank ∧
  c.Is W.fr (runOfLink (w := w) c σ) (w.point c.1) (c.point w) c.2.isRight
def linkCoins (x : Secrets w) (σ : State w Dg) : Cn := x.2.2 (runOfLink c σ) (w.point c.1) (c.point w) c.2.isRight
/-- The link's coins m fail, or the last call hands its key to H before the link opens. -/
def Struck (W : World w) (z : Draws w Dg Y) (m : Cn) (xs : List (KCall w Dg)) : Prop :=
  Fails kem (W.1.1 (c.holder w)) m ∨ ∃ x ys, xs = x :: ys ∧ ¬ Opened c (kst W z ys) ∧
    x.key = some (kem.encaps (kem.keygen (W.1.1 (c.holder w))).1 m).2
/-- The longest part of a path on which the maker is not exposed. -/
def cut' (W : World w) (z : Draws w Dg Y) : List (KCall w Dg) → List (KCall w Dg)
  | [] => []
  | x :: xs => if c.1 ∉ (kst W z (x :: xs)).book.exposed then x :: xs else cut' W z xs
theorem cut'_spec (xs : List (KCall w Dg)) : cut' c W z xs <:+ xs ∧ c.1 ∉ (kst W z (cut' c W z xs)).book.exposed ∧
    ∀ ys, ys <:+ xs → c.1 ∉ (kst W z ys).book.exposed → ys <:+ cut' c W z xs := by
  induction xs with
  | nil => exact ⟨List.suffix_rfl, notMem_empty _, fun _ h _ => h⟩
  | cons x xs ih =>
    unfold cut'
    split_ifs with h
    · refine ⟨ih.1.trans (List.suffix_cons _ _), ih.2.1, fun ys a b => ?_⟩
      rcases List.suffix_cons_iff.1 a with rfl | a
      · exact absurd h b
      · exact ih.2.2 ys a b
    · exact ⟨List.suffix_rfl, h, fun _ a _ => a⟩
theorem cut'_congr (h : ∀ a, W'.fr.ek a = W.fr.ek a) (z' : Draws w Dg Y) : cut' c W' z' xs = cut' c W z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cut', ih, book_kst (z := z) h z']
/-- The draws with the coins at the link's place in the state σ and the spare coins swapped. -/
def trade (σ : State w Dg) (ω : (Secrets w × Draws w Dg Y) × Cn) : (Secrets w × Draws w Dg Y) × Cn :=
  if Made c (RW kem ω.1.1) σ then (((ω.1.1.1, ω.1.1.2.1, fun r i j b =>
    if (r, i, j, b) = (runOfLink c σ, w.point c.1, c.point w, c.2.isRight) then ω.2 else ω.1.1.2.2 r i j b), ω.1.2),
    linkCoins c ω.1.1 σ) else ω
theorem trade_keeps (ω : (Secrets w × Draws w Dg Y) × Cn) : (trade kem c σ ω).1.1.1 = ω.1.1.1 ∧
    (trade kem c σ ω).1.1.2.1 = ω.1.1.2.1 ∧ (trade kem c σ ω).1.2 = ω.1.2 := by
  unfold trade
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem trade_trade (ω : (Secrets w × Draws w Dg Y) × Cn) : trade kem c σ (trade kem c σ ω) = ω := by
  by_cases h : Made c (RW kem ω.1.1) σ
  · have e : trade kem c σ ω = _ := if_pos h
    rw [e, trade, if_pos (by exact h)]
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl) (if_pos rfl)
    funext r i j b
    dsimp only
    split_ifs with h'
    · cases h'; rfl
    · rfl
  · have e : trade kem c σ ω = ω := if_neg h
    rw [e, e]
variable {kem c}
theorem ek_trade (ω : (Secrets w × Draws w Dg Y) × Cn) (a : Pr ⊕ P) :
    (MW kem c (trade kem c σ ω).1.1 (trade kem c σ ω).2).fr.ek a = (RW kem ω.1.1).fr.ek a :=
  congrArg (fun s : Pr ⊕ P → Sd => (kem.keygen (s a)).1) (trade_keeps kem c ω).1
theorem alike_trade (ω : (Secrets w × Draws w Dg Y) × Cn) {zs : List (KCall w Dg)} {x : KCall w Dg}
    (hl : c.1 ∉ (kst (RW kem ω.1.1) ω.1.2 ys).book.exposed) (hz : isRound x → x :: ys <:+ zs) :
    let ω' := trade kem c (kst (RW kem ω.1.1) ω.1.2 zs) ω
    Alike (RW kem ω.1.1) (MW kem c ω'.1.1 ω'.2) ω.1.2 ω.1.2.key ω.1.2.stream ys x := by
  intro ω'
  set R := RW kem ω.1.1
  set σ := kst R ω.1.2 zs
  have ht : Tidy R ω.1.2 (kst R ω.1.2 ys) := tidy_kst
  have e1 := (trade_keeps kem c (σ := σ) ω).1
  have e2 := (trade_keeps kem c (σ := σ) ω).2.1
  have is : ∀ r i j b, c.Is (RW kem ω'.1.1).fr r i j b ↔ c.Is R.fr r i j b := fun _ _ _ _ =>
    is_congr (W' := RW kem ω'.1.1) (ek_trade ω)
  have off : ∀ r i j b, ¬ c.Is R.fr r i j b → (MW kem c ω'.1.1 ω'.2).1.2.2 r i j b = R.1.2.2 r i j b :=
    fun r i j b h => by
      refine (if_neg fun a => h ((is ..).1 a)).trans ?_
      simp only [ω', trade]
      split_ifs with hm
      · exact if_neg fun a => h (by cases a; exact hm.2)
      · rfl
  have on : ∀ r i j b, c.Is R.fr r i j b → 2 ≤ (σ.mem c.1).rank → r = runOfLink c σ →
      (MW kem c ω'.1.1 ω'.2).1.2.2 r i j b = R.1.2.2 r i j b := fun r i j b h h2 e => by
    refine (if_pos ((is ..).2 h)).trans ?_
    obtain ⟨-, rfl, -, rfl, rfl, -⟩ := id h
    subst e
    simp only [ω', trade]
    rw [if_pos ⟨h2, h⟩]
    rfl
  refine ⟨fun o hm => ?_, ?_⟩
  · suffices o.ct (MW kem c ω'.1.1 ω'.2) = o.ct R ∧ o.key (MW kem c ω'.1.1 ω'.2) = o.key R from
      ⟨this.1, fun _ _ _ => by rw [this.2], fun _ _ _ _ => by rw [this.2]⟩
    cases o with
    | slot ek r i j b =>
      suffices (MW kem c ω'.1.1 ω'.2).1.2.2 r i j b = R.1.2.2 r i j b by
        simp only [Op.ct, Op.key, this]; exact ⟨rfl, rfl⟩
      by_cases h : c.Is R.fr r i j b
      · obtain ⟨-, y, rfl, hA, rfl⟩ := slot_is ht hm h
        have a := acts_run hA
        rw [← kst_cons] at a
        have l := (later_kst (W := R) (z := ω.1.2) (hz rfl)).mem c.1
        exact on _ _ _ _ h (a.1.trans l.rank) (by rw [runOfLink, l.joins a.1, a.2])
      · exact off _ _ _ _ h
    | own a => exact ⟨rfl, congrFun e2 a⟩
    | dec a t => exact ⟨rfl, congrArg (fun s : Pr ⊕ P → Sd => kem.decaps (kem.keygen (s a)).2 t) e1⟩
    | _ => exact ⟨rfl, rfl⟩
  · rcases x with x | a | a | a | ⟨r, i, j, b⟩
    · cases x with
      | round π y =>
        intro m d t a e j hj
        by_cases h : c.Is R.fr (w.attempt π, ((kst R ω.1.2 ys).mem π).joins) (w.point π) j false
        · have h2 := answer_rank e
          obtain rfl : π = c.1 := Sum.inl.inj (congrArg Prod.snd (Option.some.inj ((ht.own π h2).symm.trans h.2.2.1)))
          have l := (later_kst (W := R) (z := ω.1.2) ((List.suffix_cons _ _).trans (hz rfl))).mem c.1
          exact on _ _ _ _ h (h2.trans l.rank) (by rw [runOfLink, l.joins h2])
        · exact off _ _ _ _ h
      | _ => trivial
    · trivial
    · exact fun _ => congrFun e1 a
    · exact fun _ => congrFun e2 a
    · exact fun e => off _ _ _ _ fun hi => hl (not_is_of_exposed hi e)
theorem round_book {x : KCall w Dg} (h : isRound x) : (kst W z (x :: xs)).book = (kst W z xs).book := by
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π y => rw [kst_cons, kstep_round]; rcases kout W z _ π y with _ | _ <;> rfl
    | _ => cases h
  all_goals cases h

theorem struck_le (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) :
    Tree.prob (repOf real (fun ω : (Secrets w × Draws w Dg Y) × Cn => RW kem ω.1.1) (·.1.2)) 𝒜 (fun _ ω xs =>
      ∃ ys, ys <:+ xs ∧ c.1 ∉ (kst (RW kem ω.1.1) ω.1.2 ys).book.exposed ∧ Made c (RW kem ω.1.1)
        (kst (RW kem ω.1.1) ω.1.2 ys) ∧ Struck kem c (RW kem ω.1.1) ω.1.2
          (linkCoins c ω.1.1 (kst (RW kem ω.1.1) ω.1.2 ys)) ys) ≤
    Tree.prob (repOf real (fun ω : (Secrets w × Draws w Dg Y) × Cn => MW kem c ω.1.1 ω.2) (·.1.2)) 𝒜 fun _ ω xs =>
      ∃ ys, ys <:+ xs ∧ c.1 ∉ (kst (MW kem c ω.1.1 ω.2) ω.1.2 ys).book.exposed ∧
        Struck kem c (MW kem c ω.1.1 ω.2) ω.1.2 ω.2 ys := by
  let Φ (xs : List (KCall w Dg)) (ω : (Secrets w × Draws w Dg Y) × Cn) :=
    trade kem c (kst (RW kem ω.1.1) ω.1.2 (cut' c (RW kem ω.1.1) ω.1.2 xs)) ω
  have al : ∀ xs ω x ys, x :: ys <:+ xs → c.1 ∉ (kst (RW kem ω.1.1) ω.1.2 ys).book.exposed →
      ∀ y zs, y :: zs <:+ x :: ys → Alike (RW kem ω.1.1) (MW kem c (Φ xs ω).1.1 (Φ xs ω).2) ω.1.2 ω.1.2.key
        ω.1.2.stream zs y := fun xs ω x ys hx hl y zs hy => by
    have hz : c.1 ∉ (kst (RW kem ω.1.1) ω.1.2 zs).book.exposed := fun e => hl ((later_kst
      ((List.suffix_cons_iff.1 ((List.suffix_cons _ _).trans hy)).resolve_left fun e => by
        have := hy.length_le; simp [e] at this)).exposed e)
    exact alike_trade ω hz fun h => (cut'_spec c xs).2.2 _ (hy.trans hx) (by rwa [round_book h])
  have st : ∀ xs ω ys, ys <:+ xs → c.1 ∉ (kst (RW kem ω.1.1) ω.1.2 ys).book.exposed →
      kst (MW kem c (Φ xs ω).1.1 (Φ xs ω).2) ω.1.2 ys = kst (RW kem ω.1.1) ω.1.2 ys := fun xs ω ys hy hl =>
    kst_congr (W := RW kem ω.1.1) (ek_trade ω) fun y zs hz => al xs ω y zs (hz.trans hy)
      (fun e => hl ((later_kst ((List.suffix_cons _ _).trans hz)).exposed e)) y zs List.suffix_rfl
  have z2 : ∀ xs ω, (Φ xs ω).1.2 = ω.1.2 := fun xs ω => (trade_keeps kem c ω).2.2
  refine Tree.live_le _ _ _ _ Φ (fun _ _ _ h a e => a ((later_kst h).exposed e)) (fun _ => notMem_empty _)
    (fun _ _ _ h a e => a ((later_kst h).exposed e)) (fun _ => notMem_empty _) (fun xs ω ω' e => ?_)
    (fun xs ω ys _ => by rw [book_kst (W := RW kem ω.1.1) (z := ω.1.2) (ek_trade ω)]) (fun xs ω x ys hx hl => ?_)
    (fun xs ω ys hy hl ⟨hm, hs⟩ => ?_) 𝒜
  · have e1 : ω'.1.1.1 = ω.1.1.1 :=
      (trade_keeps kem c ω').1.symm.trans ((congrArg (·.1.1.1) e.symm).trans (trade_keeps kem c ω).1)
    have e2 : ω'.1.2 = ω.1.2 := by rw [← z2 xs ω, e, z2]
    have e3 : cut' c (RW kem ω'.1.1) ω'.1.2 xs = cut' c (RW kem ω.1.1) ω.1.2 xs :=
      cut'_congr c (W := RW kem ω.1.1) (W' := RW kem ω'.1.1) (fun a => congrArg (fun s : Pr ⊕ P → Sd =>
          (kem.keygen (s a)).1) e1) _
    have e4 := st xs ω _ (cut'_spec c xs).1 (cut'_spec c xs).2.1
    have e5 := st xs ω' _ (cut'_spec c xs).1 (cut'_spec c xs).2.1
    rw [← e, e3, e2, e4] at e5
    simp only [Φ] at e
    rw [e3, e2, ← e5] at e
    exact Function.LeftInverse.injective (trade_trade kem c) e
  · simp only [repOf, z2]
    exact answer_congr (W := RW kem ω.1.1) (ek_trade ω) (al xs ω x ys hx hl)
  · have l := (later_kst (W := RW kem ω.1.1) (z := ω.1.2) ((cut'_spec c xs).2.2 ys hy hl)).mem c.1
    have r0 : runOfLink c (kst (RW kem ω.1.1) ω.1.2 (cut' c (RW kem ω.1.1) ω.1.2 xs)) =
        runOfLink c (kst (RW kem ω.1.1) ω.1.2 ys) := by rw [runOfLink, l.joins hm.1]; rfl
    have e : (Φ xs ω).2 = linkCoins c ω.1.1 (kst (RW kem ω.1.1) ω.1.2 ys) := by
      simp only [Φ, trade]
      rw [if_pos ⟨hm.1.trans l.rank, r0 ▸ hm.2⟩, linkCoins, linkCoins, r0]
    have e1 : (MW kem c (Φ xs ω).1.1 (Φ xs ω).2).1.1 = ω.1.1.1 := (trade_keeps kem c ω).1
    unfold Struck at hs ⊢
    rw [e1, z2]
    refine hs.imp (fun a => e ▸ a) fun ⟨x, zs, a1, a2, a3⟩ => ⟨x, zs, a1, ?_, e ▸ a3⟩
    subst a1
    rwa [st xs ω zs ((List.suffix_cons _ _).trans hy) fun e => hl ((later_kst (List.suffix_cons _ _)).exposed e)]
end Seed.Session.Real
