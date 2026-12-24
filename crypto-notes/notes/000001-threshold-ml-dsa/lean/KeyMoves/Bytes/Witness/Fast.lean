import KeyMoves.Bytes.Witness.Run

/-! # The worlds in a form that can be computed, and chosen oracles for the small frame -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {F : Frame T} {α σ : Type} (P : Public) (C : Picks (On T))

instance (st : State (On T)) (K j) : Decidable (Sound P st F K j) := by unfold Sound; infer_instance
/-- The steps, with a written test in `publish`. -/
def publish' (st : State (On T)) (σ : Setting (On T)) (G : Genesis (On T)) : Step F := do
  guard ((st.gens σ).isNone ∧ ∀ j ∈ G.first.all, Sound P st F G.first j → ∃ p ∈ owner P F G.first j, ((st.place p).firsts G.kid).map (·.1) = some G.key)
  pure ([], [], { st with gens := update st.gens σ (some G) })
theorem publish'_eq (st σ G) : publish' (F := F) P st σ G = publish P st σ G := by unfold publish' publish; congr
def step' (k : ℕ → T.V) (x : Act (On T)) (ev : Proofs) (st : State (On T)) : Step F := match x with
  | .publish σ G => publish' P st σ G
  | x => step P C k x ev st
theorem step'_eq : step' (F := F) P C = step P C := by
  funext k x ev st; cases x
  case publish => exact publish'_eq ..
  all_goals rfl
def idealStep' (k : ℕ → T.V) (x : Act (On T)) (ev : Proofs) (z : State (On T) × Named (On T)) :
    Code F (List (Val (On T)) × List ℕ × State (On T) × Named (On T)) := match x with
  | .publish σ G => (fun r => (r.1, r.2.1, r.2.2, z.2)) <$> publish' P z.1 σ G
  | x => idealStep P C k x ev z
theorem idealStep'_eq : idealStep' (F := F) P C = idealStep P C := by
  funext k x ev st; cases x
  case publish => exact congrArg (_ <$> ·) (publish'_eq ..)
  all_goals rfl
/-- The world with no test that a message holds strings only. -/
def world' (f : (ℕ → T.V) → Act (On T) → Proofs → σ → Code F (List (Val (On T)) × List ℕ × σ)) (m : @Move T) (z : σ × (ℕ → T.V)) :
    Prog (Call F) Call.Ans (@Answer T × σ × (ℕ → T.V)) := match m with
  | .act x ev => let k := match x with | .bear g _ key => update z.2 g key | _ => z.2
    (fun r => r.elim (none, z) fun r => (some (r.1, r.2.1), r.2.2, k)) <$> (f k x ev z.1).run
  | m => world f m z
theorem world_tidy (f) (m : @Move T) (z : σ × (ℕ → T.V)) : world (F := F) f (tidy m) z = world' f (tidy m) z := by
  cases m
  case act x ev => exact (if_pos (tidy_wire x)).trans (by cases x <;> rfl)
  all_goals rfl

open KeyMoves.Witness (T₀ pr code name)
/-- Seven honest places with sixteen nonces each, on the rings `R`, and on the rings with seven points. -/
abbrev frameOn (R : Rings T₀) : Frame T₀ := { small 7 16 (toy false false) with rings := fun _ => R }
abbrev F₀ : Frame T₀ := small 7 16 (toy false false)
/-- The number is computed before the program goes on. -/
def force {β : Type} (n : ℕ) (k : ℕ → β) : β := n.rec (k 0) fun m _ => k m.succ
theorem force_eq {β : Type} (n : ℕ) (k : ℕ → β) : force n k = k n := by cases n <;> rfl
/-- The prime `2 ^ 255 - 19`, and a polynomial modulo it. -/
def modulus : ℕ := 57896044618658097711785492504343953926634992332820282019728792003956564819949
def mix (n : ℕ) : ℕ := force (n.mod modulus) fun y => ((((y.mul y).add 7).mul y).add 11).mod modulus
theorem mix_lt (n : ℕ) : mix n < 2 ^ 256 := by rw [mix, force_eq]; exact (Nat.mod_lt _ (by decide)).trans (by decide)
def oraCode : Ora T₀ → ℕ
  | .hash w => pr (name w) 0 | .key b k nc i j => pr (code (k, b, nc, i, j)) 1 | .seed k nc i => pr (code (k, nc, i)) 2 | .cell s c => pr (code (s, c)) 3
  | .mark d W k => pr (code (d, W, k)) 4 | .print d j l k => pr (code (d, j, l, k)) 5 | .prf k d => pr (pr k d) 6 | .mac k d => pr (pr k d) 7
  | .pad k i => pr (pr k i) 8 | .own u p n => pr (code (u.val, p, n)) 9
def valOf (h : ℕ) : Val T₀ := (((h, (h.shiftRight 64 : ℕ)), (h.shiftRight 128 : ℕ)), (h.shiftRight 192 : ℕ))
def long (n : ℕ) : Long := ⟨mix n, mix_lt n⟩
variable (R : Rings T₀)
/-- The chosen table, keys and coins. -/
def table₀ : (z : @Table T₀) → Table.Val (frameOn R) z
  | .inl z => valOf (mix (pr (code (show Option (Key T₀) from z.1)) z.2))
  | .inr (.inl o) => long (oraCode o)
  | .inr (.inr z) => long (code (show ℕ × Com T₀ × ℕ × ℕ from z))
def keysAt (a : Fin 4096) (p : Fin F₀.n) : ℕ × Long := (a.val + p.val, ⟨a.val + p.val, (add_lt_add a.2 p.2).trans (by decide)⟩)
def coins₀ (x : F₀.Slot) : Long := long (code (x.1.val, x.2.1.val, x.2.2.1, x.2.2.2.val))
def P₀ : Public := ⟨spread F₀ fun p => (keysAt 1000 p).1, spread F₀ fun p => (keysAt 2000 p).1⟩
def kem₀ : (a : GyreHelped.Links.Kem.Ask F₀.suite.capsule (Fin F₀.n) F₀.Slot) → a.Reply
  | .link x => F₀.suite.enc (keysAt 1000 x.host).1 (coins₀ x)
  | .open p c => F₀.suite.dec (keysAt 1000 p).2 c
def sign₀ (p d : ℕ) : ℕ := if p < 7 then stamp (2000 + p) (message d) else 0
def fixed₀ (ideal : Bool) : Fixed (frameOn R) := ⟨table₀ R, kem₀, fun x => cond ideal none (some (coins₀ x)), sign₀⟩
/-- The same answers, each computed before it is handed on. -/
def fast (ideal : Bool) : (c : Call (frameOn R)) → Sigs → (c.Ans → Sigs → Option (α × Sigs)) → Option (α × Sigs)
  | .str o, s, k => force (mix (oraCode o)) fun v => if h : v < 2 ^ 256 then k ⟨v, h⟩ s else none
  | .val z, s, k => force (mix (pr (code (show Option (Key T₀) from z.1)) z.2)) fun v => k (valOf v) s
  | .sign p d, s, k => force (sign₀ p d) fun v => k v ((p, d) :: s.1, s.2)
  | c, s, k => k ((fixed₀ R ideal).answer P₀ ideal c s).1 ((fixed₀ R ideal).answer P₀ ideal c s).2
theorem fast_eq (ideal : Bool) : runWith (α := α) (fast R ideal) = (fixed₀ R ideal).run P₀ ideal := by
  refine congrArg runWith (funext fun c => funext fun s => funext fun k => ?_)
  cases c
  case str o => rw [fast, force_eq, dif_pos (mix_lt _)]; rfl
  case val | sign => rw [fast, force_eq]; rfl
  all_goals rfl
/-- The result of a clipped environment with the last state, in the real and in the ideal world on the chosen oracles. -/
def realEnd (B : Prog (@Move T₀) (fun _ => @Answer T₀) α) (m : ℕ) : Option (Option α × State (On T₀) × (ℕ → T₀.V)) :=
  (runWith (fast R false) ((clip 7 B m).serve (world' (step' P₀ (picks (frameOn R) P₀))) ({}, 0)) ([], [])).map (·.1)
def idealEnd (B : Prog (@Move T₀) (fun _ => @Answer T₀) α) (m : ℕ) : Option (Option α) :=
  (runWith (fast R true) ((clip 7 B m).serve (world' (idealStep' P₀ (picks (frameOn R) P₀))) (({}, {}), 0)) ([], [])).map (·.1.1)
theorem realEnd_eq (B : Prog (@Move T₀) (fun _ => @Answer T₀) α) (m : ℕ) : realEnd R B m =
    ((fixed₀ R false).run P₀ false ((clip 7 B m).serve (world (step P₀ (picks (frameOn R) P₀))) ({}, 0)) ([], [])).map (·.1) := by
  rw [realEnd, fast_eq, step'_eq, serve_clip (world_tidy _)]
theorem idealEnd_eq (B : Prog (@Move T₀) (fun _ => @Answer T₀) α) (m : ℕ) : idealEnd R B m =
    ((fixed₀ R true).run P₀ true ((clip 7 B m).serve (world (idealStep P₀ (picks (frameOn R) P₀))) (({}, {}), 0)) ([], [])).map (·.1.1) := by
  rw [idealEnd, fast_eq, idealStep'_eq, serve_clip (world_tidy _)]

end KeyMoves.Bytes.Witness
