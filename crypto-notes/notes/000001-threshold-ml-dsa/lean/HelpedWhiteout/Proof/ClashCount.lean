import HelpedWhiteout.Proof.ClashLog
import Common.Hops.Main
/-! # The game in one piece, and the count of its own calls of the two hashes -/
noncomputable section
namespace HelpedWhiteout.Plan.Clash
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## One game on the oracles -/
abbrev Whole (G : Setting) := (Input G × Bytes) × Mem G × Secrets G
abbrev On (G : Setting) := Prog (Point G) Point.Ans
def askH (y : Bytes) : On G Out := call (Point.h y)
def opening : On G (Input G × Whole G) := sample (unif _ >>= dealer) >>= fun y =>
  (fun o => (y.1, (y.1, take 64 o), .start, y.2)) <$> askH (PK.of y.1.a y.1.t).encode
def moves (x : Move G) (s : Whole G) : On G (x.Reply × Whole G) :=
  (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (step s.1.2 s.2.1 x).serve real s.2.2
def closing (E : Event G w) (f : Output w) (s : Whole G) : On G Bool :=
  (fun r => decide (E f r.1 r.2 s.2.1)) <$> verified askH (.of s.1.1.a s.1.1.t) f
def flat (E : Event G w) : Game (Input G) (Move.Reply (G := G)) (Output w) := .on Point.law opening moves (closing E)
theorem serve_verified (pk) (f : Output w) (t : Secrets G) : (verified hashH pk f).serve real t = (·, t) <$> verified askH pk f := by
  have e : verified hashH pk f = (verified askH pk f).via fun z => (call (Hook.ask z) : Code G _) := by
    simp only [verified, Common.via_bind, via_each, via_verify', via_recompute', Common.via_pure, askH, via_call]; rfl
  rw [e, serve_via]
  simp only [serve_call]
  exact (serve_still call ..).trans (congrArg _ (via_self _))
theorem odds_flat (𝒜 : Adversary G w) (E : Event G w) : odds 𝒜 E = (flat E).chance 𝒜 := by
  rw [odds, vault, flat, chance_on, chance_on]
  congr 3
  simp only [play, opening, LawfulMonad.bind_assoc, bind_map_left, desk_run, serve_seq]
  refine congrArg _ (funext fun y => congrArg (Prog.ask _) (funext fun o : Out => ?_))
  have e := serve_abs (fun u : Mem G × Secrets G => ((y.1, take 64 o), u)) (h' := moves)
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (step (take 64 o) u.1 x).serve real u.2)
    (fun x u => Functor.map_map ..) (𝒜 y.1) (.start, y.2)
  show (((𝒜 y.1).serve (fun x s => step (take 64 o) s x) .start).serve real y.2 >>= fun r =>
    (judge E y.1 r.1.1 r.1.2).serve real r.2 >>= fun r => pure r.1) =
    (𝒜 y.1).serve moves ((y.1, take 64 o), .start, y.2) >>= fun r => closing E r.1 r.2
  rw [← e, serve_serve_pair, bind_map_left, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  simp only [judge, closing, serve_map, serve_verified, Functor.map_map, bind_map_left, bind_pure_comp]

/-! ## Counts -/
def watch : Point G → Bool | .h _ => true | .order _ => true | _ => false
/-- The calls of the public part that may reach a watched point. -/
def hot : Hook G → Bool | .ask _ => true | .answer .. => true | _ => false
section Free
variable {c : Q → Bool} {n : ℕ}
theorem calls_left {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) n := calls_add h h'
theorem calls_right {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) n) :
    Law.Calls c (p >>= f) n := calls_le h h' (Nat.zero_add n).le
theorem none_row {k : ℕ} {V : Type} [Zero V] {J : Finset (Fin k)} {f : Fin k → Prog Q R V} (h : ∀ j, Law.Calls c (f j) 0) :
    Law.Calls c (row J f) 0 := calls_row J h
theorem calls_elim {γ : Type} (o : Option γ) {p : Prog Q R α} {f : γ → Prog Q R α} (hp : Law.Calls c p n)
    (h : ∀ a, Law.Calls c (f a) n) : Law.Calls c (o.elim p f) n := by cases o; exacts [hp, h _]
theorem calls_served {c' : Q' → Bool} {k : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c' (h x s) (k * (c x).toNat)) {p : Prog Q R α} (hp : Law.Calls c p n) (s : σ) :
    Law.Calls c' (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih =>
    refine calls_le (p := h x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
theorem calls_reads (l : List Q) : Law.Calls c (reads l : Prog Q R _) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    exact ⟨(Bool.toNat_le _).trans (by simp), fun _ => Law.calls_map.2
      (Law.calls_mono ih (by have := Bool.toNat_le (c z); simp only [List.length_cons]; omega))⟩
theorem spends_lower {p : Prog Q R α} {P : α → Prop} {P' : α → ℕ → Prop} {k : ℕ} (h : Law.Calls c p k) (l : Leaves P p) (le : k ≤ n)
    (i : ∀ a m, P a → n - k ≤ m → P' a m) : Law.Spends (onSide c) (lower p) n P' := by
  induction p generalizing k n with
  | ret a => exact i _ _ l (Nat.sub_le ..)
  | draw q f ih => exact fun b hb => ih b (h b hb) (l b) le i
  | ask x f ih =>
    exact ⟨h.1.trans le, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right le _) fun a m pa hm =>
      i a m pa (by have := h.1; simp only [Sum.elim_inr] at hm; omega)⟩
theorem calls_verified {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (hash y) 1) (pk) (f : Output w) :
    Law.Calls c (verified hash pk f) (7 * w) := by
  have re (s) : Law.Calls c (recompute hash pk f.msg s) 3 :=
    calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (h _) fun _ => calls_left (h _) fun _ => trivial)
      fun _ => calls_left (h _) fun _ => trivial
  refine calls_le (calls_each (n := 4) fun _ => calls_add (n := 3) (m := 1) (re _) fun _ => calls_left (h _) fun _ => trivial)
    (fun _ => calls_left (calls_each fun _ => re _) fun _ => trivial) ?_
  have := f.few; omega
end Free
theorem calls_real (x : Hook G) (s : Secrets G) : Law.Calls watch (real x s) (2 * (hot x).toNat) := by
  have one (y : Point G) (h : watch y = false) : Law.Calls watch (call y : On G _) 0 := calls_call y (by simp [h])
  cases x with
  | ask z => exact Law.calls_map.2 (Law.calls_mono (calls_one _) (by simp [hot]))
  | lend j β k =>
    exact Law.calls_map.2 (calls_left (one _ rfl) fun _ => calls_left (Law.calls_map.2 (none_row fun _ => one _ rfl)) fun _ => trivial)
  | commit p i β k => exact fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
  | reveal => trivial
  | answer p i β rq sd =>
    refine calls_left (n := 2) (calls_right (none_row fun _ => one _ rfl) fun _ => calls_ite (Law.calls_map.2
      (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_left (calls_one _) fun _ => trivial)) trivial) ?_
    rintro (_ | ⟨ct, c⟩)
    · trivial
    · exact calls_ite (calls_left (calls_left (none_row fun _ => one _ rfl) fun _ => calls_left (none_row fun _ => one _ rfl)
        fun _ => trivial) fun _ => trivial) trivial
  | tag u => exact Law.calls_map.2 (one _ rfl)
  | check u v => exact Law.calls_map.2 (one _ rfl)
theorem calls_step (tr) (s : Mem G) (x : Move G) : Law.Calls hot (step tr s x) 1 := by
  have one (y : Hook G) (h : hot y = false) : Law.Calls hot (call y : Code G _) 0 := calls_call y (by simp [h])
  have inside {n p x f} (h : ∀ a, Law.Calls hot (f a) n) : Law.Calls hot (within s p x f) n := calls_ite (calls_elim _ trivial h) trivial
  have test (J u tag) : Law.Calls hot (allTrue (G := G) J u tag) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (one _ rfl) trivial)
  have up {γ} {p : Code G γ} (h : Law.Calls hot p 0) : Law.Calls hot p 1 := Law.calls_mono h zero_le_one
  cases x with
  | ask x => exact Law.calls_map.2 (calls_one _)
  | peek => trivial
  | start => trivial
  | restore => trivial
  | hello p => exact fun _ _ => inside fun _ => trivial
  | deal p r keep =>
    exact calls_left (calls_one _) fun _ => inside fun a => calls_ite (calls_left (calls_each (n := 0) fun _ => calls_ite
      (Law.calls_map.2 (one _ rfl)) (Law.calls_map.2 (one _ rfl))) fun _ => calls_left (none_row fun _ => one _ rfl) fun _ => trivial) trivial
  | admit p rid all tag => exact up (inside fun a => calls_elim _ trivial fun _ => calls_left (test ..) fun _ => calls_ite trivial trivial)
  | reveal p msg rid k L sum =>
    exact calls_left (calls_one _) fun _ => inside fun a => calls_elim _ trivial fun _ => calls_left (one _ rfl) fun _ => trivial
  | answer p rid k sd =>
    exact inside fun a => calls_elim _ trivial fun _ => calls_elim _ trivial fun _ => calls_left (calls_one _) fun _ => trivial
  | close p rid => exact up (inside fun a => calls_elim _ trivial fun _ => calls_left (none_row fun _ => one _ rfl) fun _ => trivial)
  | settle p t R tag =>
    exact up (inside fun a => calls_left (calls_elim _ trivial fun _ => test ..) fun _ => calls_ite trivial trivial)
theorem calls_moves (x : Move G) (s : Whole G) : Law.Calls watch (moves x s) 2 :=
  Law.calls_map.2 (calls_served calls_real (calls_step ..) _)
theorem along_moves {ok : (z : Point G) → z.Ans → Prop} (x : Move G) (s : Whole G) :
    Along ok (fun r => r.2.1 = s.1 ∧ Grows ok s.1.2 s.2.1 r.2.2.1) (moves x s) :=
  along_bind (along_served x _) fun _ h => ⟨rfl, h⟩
theorem along_opening {ok : (z : Point G) → z.Ans → Prop} : Along ok (fun y => y.2.2.1.log = [] ∧
    ∃ o, ok (.h (PK.of y.2.1.1.a y.2.1.1.t).encode) o ∧ y.2.1.2 = take 64 o) (opening (G := G)) :=
  fun _ o h => ⟨rfl, o, h, rfl⟩
theorem calls_lower {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (onSide c) (lower p) n :=
  Law.calls_iff.2 (spends_lower h (leaves_true _) le_rfl fun _ _ _ _ => trivial)
/-- A last step with `7 w + 1` calls and one more for each event keeps the count. -/
theorem own_flat {qS : ℕ} {𝒜 : Adversary G w} (h : Sends Move.isAsk 𝒜 qS) (E : Event G w) {l}
    (hl : ∀ f (s : Whole G), Law.Calls (onSide watch) (l f s) (7 * w + (s.2.1.log.length + 1))) :
    Layer.Own ({ flat E with last := l } : Game _ _ _) Move.isAsk (onSide watch) 𝒜 (6 * (qS + 1) + 7 * w) := by
  refine (Hop.owns _ _ _ _ _ _ _ _ ({ flat E with last := l } : Game _ _ _) _ _ 𝒜 qS h).2.1
    (fun s m => 7 * w + (s.2.1.log.length + 1) + 3 * m) _ ⟨fun _ => ?_, fun x s m _ => ?_, fun f s m => ?_⟩
  · refine spends_lower (k := 1) (fun _ _ => Law.calls_map.2 (calls_one _)) along_opening.leaves (by omega) fun y r e le => ?_
    rw [e.1]; simp only [List.length_nil]; omega
  · refine spends_lower (calls_moves x s) (along_moves x s).leaves (by omega) fun y r ⟨_, l, e, n, _⟩ le => ?_
    rw [e, List.length_append]; omega
  · exact Law.calls_mono (hl f s) (by omega)
end HelpedWhiteout.Plan.Clash
