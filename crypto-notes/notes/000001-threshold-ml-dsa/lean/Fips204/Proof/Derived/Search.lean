import Fips204.Proof.Derived.Logged
import Fips204.Proof.Derived.Counts
import Common.Hops.Main
/-! # Game 1 beside the ideal game, for a forger whose gains from calls of H are bounded

Game 1 is a game of Common.Hops. The chance that its log is bad is the gain of a search, with the game's own reads as the
classical calls. -/
noncomputable section
namespace Fips204.Derived
open Common Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {α β σ τ Q : Type} {A : Q → Type} (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) {T : Table} {l : Seen}

/-! ## A game on H with the log of its own reads -/
section Generic
variable {I : Type} (o : Q → Bool) (f : LongProg (I × σ)) (h : (x : Q) → σ → LongProg (A x × σ)) (la : α → σ → LongProg Bool)
  (B : I → Prog Q A α)
theorem chance_on : (Game.on longs f h la).chance B =
    (mean (run (Hop.play f h la B) fun _ => none) fun r => ind (r.1 = true)).toReal := by
  rw [(Hop.fixes _ _ _ _ _ _ _ longs f h la B).2.1, lazy_eq_lawWith, ← mean_ind_eq, mean_map]; rfl
def logHost (x : Q) (s : σ × Seen) : LongProg (A x × σ × Seen) := if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1
  else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve logAll s.2
def logPlay : LongProg (Bool × Seen) := Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve logAll []) (logHost o h)
  (fun a s => (la a s.1).serve logAll s.2) B
theorem logged_on (fin : Bool → Seen → Prop) :
    ((Game.on longs f h la).logged o (fun _ => true) fun v _ l => fin v l).chance B =
      (mean (run (logPlay o f h la B) fun _ => none) fun r => ind (fin r.1.1 r.1.2)).toReal := by
  refine (chance_on _ _ _ B).trans (congrArg _ ?_)
  simp only [Game.on, Hop.raise_lower]
  rw [show (fun r : (Bool × Seen) × Table => ind (fin r.1.1 r.1.2)) = fun r => ind (decide (fin r.1.1 r.1.2) = true) by simp,
    ← mean_lawWith_map (f := fun r : Bool × Seen => decide (fin r.1 r.2)) (φ := fun r => ind (r.1 = true))]
  simp only [logPlay, Hop.play, _root_.map_bind]
  rfl
theorem play_logged : (mean (run (Hop.play f h la B) fun _ => none) fun r => ind (r.1 = true)).toReal =
    (mean (run (logPlay o f h la B) fun _ => none) fun r => ind (r.1.1 = true)).toReal :=
  (chance_on f h la B).symm.trans ((Hop.collides _ _ _ _ (Game.on longs f h la) o (fun _ => true) B).1.symm.trans
    (logged_on o f h la B fun v _ => v = true))
theorem spends_add {c : Q → Bool} {p : Prog Q A α} {a : ℕ} (h : p.Calls c a) (n : ℕ) :
    Law.Spends c p (a + n) fun _ r => n ≤ r := by
  induction p generalizing a with
  | ret _ => exact Nat.le_add_left _ _
  | draw l k ih => exact fun x _ => ih x (h x)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => by
      rw [Nat.add_comm, Nat.add_sub_assoc h.1, Nat.add_comm]; exact ih r (h.2 r)⟩
theorem calls_lower {p : LongProg α} {a : ℕ} (h : p.Calls (fun _ => true) a) :
    (Hop.lower p).Calls (onSide fun _ => true) a :=
  (h.via (k := 1) fun _ => Prog.Calls.call_one _).mono (by omega)
variable {o f h la B}
theorem bad_on {v : Gains} {N a c e : ℕ} (hv : v.Bounds o B) (hB : Sends o B N)
    (one : ∀ x s, o x → ∃ y, ∃ m : Long → A x, h x s = (fun r => (m r, s)) <$> call y) (h1 : f.Calls (fun _ => true) a)
    (h2 : ∀ x s, ¬ o x → (h x s).Calls (fun _ => true) c) (h3 : ∀ x s, (la x s).Calls (fun _ => true) e) :
    (mean (run (logPlay o f h la B) fun _ => none) fun r => ind (Bad b r.1.2)).toReal ≤
      max 0 (v.search 1 (a + (N * c + e)) (ballFails b)) := by
  rw [← logged_on o f h la B fun _ l => Bad b l]
  refine (((Hop.collides _ _ _ _ (Game.on longs f h la) o (fun _ => true) B).2 v 1 _ ?_ hv).2
    (fun y => {o | List.length (y : Bytes) = 48 ∧ ballOf b o = none}) (ballFails b) ENNReal.toReal_nonneg (fun y _ => ?_) ?_)
  · intro x s hx
    obtain ⟨y, m, e⟩ := one x s hx
    refine ⟨.ask (.inr y) fun r => .ret (m r), ?_, fun k => ⟨le_rfl, fun _ => trivial⟩⟩
    show Hop.lower (h x s) = _
    rw [e]; rfl
  · show (unif Long).toOuterMeasure _ ≤ _
    rw [ballFails_eq, ENNReal.ofReal_toReal (a := ballRate b) (mean_ind_ne_top _ _)]
    exact (mean_ind _ _).ge.trans (mean_mono _ fun o _ => ind_mono And.right)
  · refine (Hop.owns _ _ _ _ _ _ _ _ (Game.on longs f h la) _ _ B N hB).2.1 (fun _ m => m * c + e) _
      ⟨fun _ => spends_add (calls_lower h1) _, fun x s m hx => ?_, fun x s m => ((calls_lower (h3 x s)).mono (by omega)).law⟩
    have := spends_add (calls_lower (h2 x s hx)) (m * c + e)
    rwa [show c + (m * c + e) = (m + 1) * c + e by ring] at this
end Generic

/-! ## Game 1 -/
abbrev Keys := (Bytes × Vector R 6) × Bytes
def firstG : LongProg ((Bytes × Vector R 6) × Keys × RealLog) := (fun k => (k.1, k, [])) <$> realKey full G b
def hostG (x : Bytes ⊕ Bytes) (s : Keys × RealLog) : LongProg (Replies x × Keys × RealLog) :=
  (fun r => (r.1, s.1, r.2)) <$> realOracle G b s.1.2 x s.2
def lastG (a : Bytes × Bytes) (s : Keys × RealLog) : LongProg Bool := (decide ·) <$> realLast strong G b s.1.1.1 a.1 a.2 s.2
abbrev State := (Keys × RealLog) × Seen
def hostL : (x : Bytes ⊕ Bytes) → State → LongProg (Replies x × State)
  | .inl y, s => (·, s) <$> call y
  | .inr m, s => (fun r => (r.1, (s.1.1, (m, r.1) :: s.1.2), r.2)) <$> (realSign G b s.1.1.2 m).serve logAll s.2
/-- Game 1 with the log of its own reads. -/
def playL (B : RealForger) : LongProg (Bool × Seen) := (realKey full G b).serve logAll [] >>= fun k =>
  (B k.1.1).serve (hostL G b) ((k.1, []), k.2) >>= fun r => (lastG strong G b r.1 r.2.1).serve logAll r.2.2
theorem logPlay_eq (B : RealForger) :
    logPlay Sum.isLeft (firstG full G b) (hostG G b) (lastG strong G b) B = playL strong full G b B := by
  have e : logHost Sum.isLeft (hostG G b) = hostL G b := funext fun x => funext fun s => by
    cases x <;> simp only [logHost, hostG, realOracle, hostL, serve_map, Functor.map_map, Sum.isLeft, if_true,
      Bool.false_eq_true, if_false]
  rw [logPlay, e, Hop.play, firstG, serve_map, Functor.map_map, bind_map_left, playL]
theorem game1_eq (B : RealForger) :
    game1 strong full G b B = (mean (run (playL strong full G b B) fun _ => none) fun r => ind (r.1.1 = true)).toReal := by
  rw [← logPlay_eq, ← play_logged, real_eq]
  have e : Hop.play (firstG full G b) (hostG G b) (lastG strong G b) B = (decide ·) <$> (realKey full G b >>= fun k =>
      (B k.1).serve (realOracle G b k.2) [] >>= fun r => realLast strong G b k.1.1 r.1.1 r.1.2 r.2) := by
    rw [Hop.play, firstG, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun k => ?_)
    rw [← serve_abs (fun log => (k, log)) (h := realOracle G b k.2) (h' := hostG G b) (fun _ _ => rfl), bind_map_left, _root_.map_bind]
    rfl
  rw [e, run, run, mean_lawWith_map]
  simp only [decide_eq_true_eq]
theorem calls_pub (y : Bytes) : (call y : LongProg Long).Calls (fun _ => true) 1 := .call_one _
theorem calls_priv (y : Bytes) : (fresh y).Calls (fun _ => true) 0 := .sample _ _
theorem calls_key (xi : Bytes) : (keyGenP G b call fresh xi).Calls (fun _ => true) 1 :=
  (calls_keyGenP calls_pub calls_priv xi).mono (by omega)
theorem calls_realKey : (realKey full G b).Calls (fun _ => true) 1 := by
  have e : realKey full G b = _ := keygen_eq
  have c := calls_key G b
  rw [e]
  generalize keyGenP G b call fresh = p at c ⊢
  exact Prog.Calls.sample_bind fun xi => Prog.Calls.bind (b := 0) (c (List.ofFn xi)) fun _ => trivial
theorem calls_firstG : (firstG full G b).Calls (fun _ => true) 1 := (calls_realKey full G b).map
theorem calls_realSign (sk M : Bytes) : (realSign G b sk M).Calls (fun _ => true) (2 * b.tries + 1) :=
  .sample_bind fun rnd => (calls_signP calls_pub calls_priv sk M (List.ofFn rnd)).mono (by omega)
theorem calls_lastG (a s) : (lastG strong G b a s).Calls (fun _ => true) 4 :=
  Prog.Calls.map ((calls_verifyP calls_pub _ _ _).bind (b := 0) fun _ => .pure _ _)
/-- The log is bad with at most the gain of a search. -/
theorem bad_le {B : RealForger} {v : Gains} {N : ℕ} (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) :
    (mean (run (playL strong full G b B) fun _ => none) fun r => ind (Bad b r.1.2)).toReal ≤
      max 0 (v.search 1 (N * (2 * b.tries + 1) + 5) (ballFails b)) := by
  rw [← logPlay_eq, show N * (2 * b.tries + 1) + 5 = 1 + (N * (2 * b.tries + 1) + 4) by omega]
  refine bad_on b hv hB ?_ (calls_firstG full G b) ?_ (calls_lastG strong G b)
  · rintro (y | M) s hx
    · exact ⟨y, id, rfl⟩
    · cases hx
  · rintro (y | M) s hx
    · exact (hx rfl).elim
    · exact Prog.Calls.map (Prog.Calls.map (calls_realSign G b _ _))

end Fips204.Derived
