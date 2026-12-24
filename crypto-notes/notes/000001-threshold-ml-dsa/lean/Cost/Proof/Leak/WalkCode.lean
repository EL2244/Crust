import Cost.Proof.Leak.WalkParts
/-! # The walk as code: one call -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
open Cost.Short (forthBy idx rev sized_up sqrt_made asIs_eq)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}

/-! ## All polynomials of a part -/
def partBy (S : Shared) (W g : Vec n ℤ) : Vec n ℤ × Vec n ℤ :=
  (flat fun i => (polyBy S (poly W i) (poly g i)).1, flat fun i => (polyBy S (poly W i) (poly g i)).2)
def halves (P : Fin n → (Fin 256 → ℤ) × (Fin 256 → ℤ)) : Vec n ℤ × Vec n ℤ := (fun i => (P i.divNat).1 i.modNat, fun i => (P i.divNat).2 i.modNat)
theorem part_made : ∀ n ∈ [5, 6], Made 16000 fun k => ∀ E (Z : Shared × Vec n ℤ × Vec n ℤ) w, Good Z.1 →
    both shared (both (table (sized 855)) (table (sized 530))) Z w →
    Ev E w (partBy Z.1 Z.2.1 Z.2.2) (both (table (sized 650)) (table (sized 855))) k 502000000000 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor <;> exact ⟨_, fun E Z w hG p => have : Has _ Z w := ⟨p⟩
    Ev.le (Ev.once (f := halves) (evTable (f := fun i => polyBy Z.1 (poly Z.2.1 i) (poly Z.2.2 i)) (s := fun _ => both (ints 650) (ints 855))
      (h := fun i => Ev.comp (e := (Z.1, poly Z.2.1 i.a, poly Z.2.2 i.a)) (r := both shared (both (ints 855) (ints 530))) (by unfold poly; infer_instance)
        fun u q => poly_made.spec E (Z.1, poly Z.2.1 i.a, poly Z.2.2 i.a) u hG q))
      fun y => by unfold halves; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## The challenge at the roots -/
abbrev Seen := (Fin 512 → ℤ) × (Fin 256 → ℤ) × (Fin 256 → ℤ) × (Fin 256 → ℕ)
abbrev seen : Rep Seen := both casRep (both (ints 783) (both (ints 783) (nats 805)))
def sides (χ : Fin 256 → ℤ) : (Fin 256 → ℤ) × (Fin 256 → ℤ) := (fun j => χ j + χ (rev j), fun j => χ j - χ (rev j))
theorem sides_made : Made 500 fun k => ∀ E χ w, (∀ j, |χ j| ≤ 2 ^ 777) → ints 791 χ w → Ev E w (sides χ) (both (ints 783) (ints 783)) k 11000000 :=
  ⟨_, fun E χ w h p => have : Has _ χ w := ⟨p⟩
    Ev.mono (r := both (table (sized _)) (table (sized _))) (by unfold sides; infer_instance) (fun _ y =>
      ⟨fun i => ⟨(y.1 i).1, (y.1 i).1 ▸ fits (a := 778) ((abs_add_le _ _).trans ((add_le_add (h _) (h _)).trans (by norm_num)))⟩,
        fun i => ⟨(y.2 i).1, (y.2 i).1 ▸ fits (a := 778) ((abs_sub _ _).trans ((add_le_add (h _) (h _)).trans (by norm_num)))⟩⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def loadBy (A B : Fin 256 → ℤ) : Fin 256 → ℕ := fun j => ((A j ^ 2 + B j ^ 2) / 2 ^ 770).toNat
theorem load_made : Made 1200 fun k => ∀ E (Z : (Fin 256 → ℤ) × (Fin 256 → ℤ)) w, both (ints 783) (ints 783) Z w → Ev E w (loadBy Z.1 Z.2) (nats 805) k 800000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold loadBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem seen_made : Made 400000 fun k => ∀ E (x : Fin 256 → ℤ) w, (∀ i, |x i| ≤ 1) → ball x w → Ev E w (casInt, re x, im x, load x) seen k 2500000000 :=
  ⟨_, fun E x w h p => by
    have last := fun u (q : casRep casInt u) =>
      have T : Ev E (pair w u) casInt casRep .snd 1 := ⟨_, _, rfl, q, le_rfl⟩
      have X : Ev E (pair w u) x (ints 5) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
      ((T.via X (forthSmall_made.spec E _ _)).comp fun y => sides_made.spec E _ y fun j => (sum_le casInt_le h _).trans (by norm_num)).keep
        fun y (s : both (ints 783) (ints 783) (sides (forthBy casInt x)) y) =>
        have T : Ev E (pair (pair w u) y) casInt casRep (.comp .snd .fst) 3 := ⟨_, _, rfl, q, le_rfl⟩
        have A : Ev E (pair (pair w u) y) (re x) (ints 783) (.comp .fst .snd) 3 := ⟨_, _, rfl, s.1, le_rfl⟩
        have B : Ev E (pair (pair w u) y) (im x) (ints 783) (.comp .snd .snd) 3 := ⟨_, _, rfl, s.2, le_rfl⟩
        have L : Ev E (pair (pair w u) y) (load x) (nats 805) _ _ := (ev_pair A B).comp (load_made.spec E (re x, im x))
        ev_pair T (ev_pair A (ev_pair B L))
    exact ((basis_made.spec E w).keep last).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## One part -/
def rootBy (w L D : ℕ) : ℕ := Nat.sqrt ((w * 2 ^ 768 / 25 - L * 2 ^ 768 / D) * 2 ^ 768)
theorem root_made : Made 2700 fun k => ∀ E (w L D : ℕ) u, both (sized 45) (both (sized 805) (sized 770)) (w, L, D) u → Ev E u (rootBy w L D) (sized 801) k 533000000 :=
  ⟨_, fun E w L D u p => Ev.le (Ev.comp (Ev.once (x := (w, L, D)) (f := fun y => (y.1 * 2 ^ 768 / 25 - y.2.1 * 2 ^ 768 / y.2.2) * 2 ^ 768) (r' := sized 1601) (ev_id p)
    fun y => Ev.mono (r := sized _) inferInstance (fun _ => sized_up (by decide +kernel)) le_rfl) fun x q => sqrt_made.spec E _ x q)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {w L D s} [g : Ev E v (w, L, D) s c m] [e : Sub s (both (sized 45) (both (sized 805) (sized 770)))] :
    Ev E v (rootBy w L D) (sized 801) (.comp root_made.code c) (m + 533000000 + 1) := g.comp fun u p => root_made.spec E w L D u (e.out _ _ p)
def heldBy (β : Fin 256 → ℕ) : Fin 256 → ℕ := fun j => asIs (max (β j) (2 ^ 741))
theorem held_made : Made 900 fun k => ∀ E β w, nats 770 β w → Ev E w (heldBy β) (nats 770) k 700000 :=
  ⟨_, fun E β w p => have : Has _ β w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold heldBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def rootsBy (w : ℕ) (L D : Fin 256 → ℕ) : Fin 256 → ℕ := fun j => asIs (rootBy w (L j) (D j))
theorem roots_made : Made 2800 fun k => ∀ E (Z : ℕ × (Fin 256 → ℕ) × (Fin 256 → ℕ)) w, both (sized 45) (both (nats 805) (nats 770)) Z w →
    Ev E w (rootsBy Z.1 Z.2.1 Z.2.2) (nats 801) k 136500000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.le (by unfold rootsBy; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def lessBy (w : ℕ) (L β : Fin 256 → ℕ) : Fin 256 → ℕ := fun j => β j - L j * 25 / max w 1
theorem less_made : Made 200 fun k => ∀ E (Z : ℕ × (Fin 256 → ℕ) × (Fin 256 → ℕ)) w, both (sized 45) (both (nats 805) (nats 770)) Z w →
    Ev E w (lessBy Z.1 Z.2.1 Z.2.2) (nats 770) k 12000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.le (by unfold lessBy; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def sharedOf (x : Fin 256 → ℤ) (w : ℕ) (s : Part n) : Shared := (casInt, re x, im x, load x, w, held s, root x w s)
theorem part_eq (x : Fin 256 → ℤ) (w : ℕ) (s : Part n) (g : Vec n ℤ) :
    partBy (sharedOf x w s) s.1 g = (centre x w s g, (next x w s g).1) := by
  simp only [partBy, polyBy, sharedOf, centre, next]
  rfl
theorem ev_eq {α : Type} {x y : α} {r : Rep α} (h : Ev E v x r c m) (e : x = y) : Ev E v y r c m := e ▸ h
theorem held_eq (s : Part n) : heldBy s.2 = held s := funext fun j => by rw [heldBy, asIs_eq, held]
theorem root_eq (x : Fin 256 → ℤ) (w : ℕ) (s : Part n) : rootsBy w (load x) (held s) = root x w s := funext fun j => by rw [rootsBy, asIs_eq, rootBy, root]
theorem less_eq (x : Fin 256 → ℤ) (w : ℕ) (s : Part n) (g : Vec n ℤ) : lessBy w (load x) s.2 = (next x w s g).2 := funext fun j => by rw [lessBy, next]
theorem held_ge (s : Part n) (j) : 2 ^ 741 ≤ held s j := le_max_right _ _
attribute [local irreducible] casInt re im load held root centre next partBy rootsBy lessBy heldBy kept
theorem side_made : ∀ n ∈ [5, 6], Made 21000 fun k => ∀ E (x : Fin 256 → ℤ) (w : ℕ) (s : Part n) (g : Vec n ℤ) u,
    both seen (both (sized 45) (both part (table (sized 530)))) ((casInt, re x, im x, load x), w, s, g) u →
    Ev E u (centre x w s g, next x w s g) (both (table (sized 650)) part) k 639000000000 := fun n hn => by
  have P := part_made n hn
  apply Exists.intro
  refine ⟨fun E x w s g u p => ?_, ?_⟩
  · have β : Ev E u s.2 (nats 770) (.comp .snd (.comp .fst (.comp .snd .snd))) 7 := ⟨_, _, rfl, p.2.2.1.2, le_rfl⟩
    have last := fun d (q : nats 770 (held s) d) =>
      let v := pair u d
      have T : Ev E v casInt casRep (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.1.1, le_rfl⟩
      have A : Ev E v (re x) (ints 783) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, p.1.2.1, le_rfl⟩
      have B : Ev E v (im x) (ints 783) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, p.1.2.2.1, le_rfl⟩
      have L : Ev E v (load x) (nats 805) (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, p.1.2.2.2, le_rfl⟩
      have w' : Ev E v w (sized 45) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.2.1, le_rfl⟩
      have D : Ev E v (held s) (nats 770) .snd 1 := ⟨_, _, rfl, q, le_rfl⟩
      have W : Ev E v s.1 (table (sized 855)) (.comp .fst (.comp .fst (.comp .snd (.comp .snd .fst)))) 9 := ⟨_, _, rfl, p.2.2.1.1, le_rfl⟩
      have β : Ev E v s.2 (nats 770) (.comp .snd (.comp .fst (.comp .snd (.comp .snd .fst)))) 9 := ⟨_, _, rfl, p.2.2.1.2, le_rfl⟩
      have G : Ev E v g (table (sized 530)) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := ⟨_, _, rfl, p.2.2.2, le_rfl⟩
      have R : Ev E v (root x w s) (nats 801) _ _ := ev_eq ((ev_pair w' (ev_pair L D)).comp (roots_made.spec E (w, load x, held s))) (root_eq x w s)
      have S : Ev E v (sharedOf x w s) shared _ _ := ev_pair T (ev_pair A (ev_pair B (ev_pair L (ev_pair w' (ev_pair D R)))))
      have Y : Ev E v (centre x w s g, (next x w s g).1) (both (table (sized 650)) (table (sized 855))) _ _ :=
        ev_eq ((ev_pair S (ev_pair W G)).comp fun z => P.spec E (sharedOf x w s, s.1, g) z ⟨casInt_le, held_ge s⟩) (part_eq x w s g)
      have N : Ev E v (next x w s g).2 (nats 770) _ _ := ev_eq ((ev_pair w' (ev_pair L β)).comp (less_made.spec E (w, load x, s.2))) (less_eq x w s g)
      (ev_pair Y N).comp (e' := (centre x w s g, next x w s g)) (r' := both (table (sized 650)) part) fun z h =>
        (⟨pair z.fst.fst (pair z.fst.snd z.snd), 9, rfl, ⟨h.1.1, h.1.2, h.2⟩, le_rfl⟩ : Ev E z _ _ (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) 9)
    exact ((ev_eq (β.comp (held_made.spec E _)) (held_eq s)).keep last).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## A call -/
def keptAt (t : Fin 129) : ℕ × ℕ := kept t
theorem kept_small : ∀ t, (keptAt t).1.size + 1 ≤ 36 ∧ (keptAt t).2.size + 1 ≤ 36 := by decide +kernel
theorem kept_made : Made 9800 fun k => ∀ E T, T ≤ 128 → Ev E (num T) (kept T) (both (sized 36) (sized 36)) k 30000 := by
  have fit (t) : both (sized 36) (sized 36) (keptAt t) (code (keptAt t)) := ⟨⟨rfl, (kept_small t).1⟩, rfl, (kept_small t).2⟩
  have s : (code keptAt).size ≤ 129 * 74 + 1 := by
    have := (code_of_many (many_code (l := List.ofFn keptAt) (r := sized 73) fun x hx => by
      obtain ⟨t, rfl⟩ := (List.mem_ofFn ..).1 hx
      exact ⟨rfl, by have := kept_small t; change (keptAt t).1.size + 1 + ((keptAt t).2.size + 1) + 1 ≤ _; omega⟩)).2
    rwa [List.length_ofFn] at this
  have : Sized (quote (code keptAt)) (129 * 74 + 1) := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E T h => (Short.ev_at ((⟨_, _, run_quote _ _ _, ⟨_, code_listed keptAt, fit⟩, s⟩ :
      Ev E (num T) keptAt (listed (both (sized 36) (sized 36))) (quote (code keptAt)) _).load fun z => ev_id z.ok)
    (ev_id (x := (⟨T, by omega⟩ : Fin 129)) (r := sized 9) ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (show T < 2 ^ 8 by omega))⟩)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_mul {x y : ℕ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x * y) (sized (a + b)) (ap .mul c c') (m + m' + 1 + a * b + 1) := inferInstance
theorem stepCode : StepCode := by
  have P := side_made 5 (by simp); have P' := side_made 6 (by simp)
  apply Exists.intro
  refine ⟨fun x s g u w z hx pu pw pz => ?_, ?_⟩
  · let v := pair (pair (num x.T) (pair (num x.k) u)) (pair w z)
    have S := evAfter (v := v) (c' := .comp .snd (.comp .snd .fst)) (k := 5) (seen_made.spec lib x.c u hx.2.2 pu) rfl
    have K := evAfter (v := v) (c' := .comp .fst .fst) (k := 3) (kept_made.spec lib x.T hx.1) rfl
    have last := fun y (q : both seen (both (sized 36) (sized 36)) ((casInt, re x.c, im x.c, load x.c), kept x.T) y) =>
      let v' := pair v y
      have S : Ev lib v' (casInt, re x.c, im x.c, load x.c) seen (.comp .fst .snd) 3 := ⟨_, _, rfl, q.1, le_rfl⟩
      have k : Ev lib v' x.k (sized 9) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 :=
        ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (show x.k < 2 ^ 8 by have := hx.2.1; omega))⟩, le_rfl⟩
      have m₁ : Ev lib v' (kept x.T).1 (sized 36) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, q.2.1, le_rfl⟩
      have m₂ : Ev lib v' (kept x.T).2 (sized 36) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, q.2.2, le_rfl⟩
      have s₁ : Ev lib v' s.1 part (.comp .fst (.comp .fst (.comp .snd .fst))) 7 := ⟨_, _, rfl, pw.1, le_rfl⟩
      have s₂ : Ev lib v' s.2 part (.comp .snd (.comp .fst (.comp .snd .fst))) 7 := ⟨_, _, rfl, pw.2, le_rfl⟩
      have g₁ : Ev lib v' g.1 (table (sized 530)) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := ⟨_, _, rfl, pz.1, le_rfl⟩
      have g₂ : Ev lib v' g.2 (table (sized 530)) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := ⟨_, _, rfl, pz.2, le_rfl⟩
      have w₁ : Ev lib v' (x.k * (kept x.T).1) (sized (9 + 36)) _ _ := ev_mul k m₁
      have w₂ : Ev lib v' (x.k * (kept x.T).2) (sized (9 + 36)) _ _ := ev_mul k m₂
      (ev_pair ((ev_pair S (ev_pair w₁ (ev_pair s₁ g₁))).comp (P.spec lib x.c _ s.1 g.1))
        ((ev_pair S (ev_pair w₂ (ev_pair s₂ g₂))).comp (P'.spec lib x.c _ s.2 g.2))).comp (e' := (centres x s g, after x s g)) (r' := both (pairOf 650) mem) fun z h =>
        (⟨pair (pair z.fst.fst z.snd.fst) (pair z.fst.snd z.snd.snd), 15, rfl, ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, le_rfl⟩ :
          Ev lib z _ _ (.pair (.pair (.comp .fst .fst) (.comp .fst .snd)) (.pair (.comp .snd .fst) (.comp .snd .snd))) 15)
    exact ((ev_pair S K).keep last).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Leak
