import Cost.Proof.Short.Host
/-! # The answer to each move, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
open Common.Ladder (Written)
variable {E : Library} {O : Oracles} {v : Val} {c c' c'' : Code} {m m' cap B : ℕ} {S : Signer} [Coded S]

def hostBy (O : Oracles) (S : Signer) (sis : Bool) : (x : Move S.X S.Off) → Mem S.cap → Prog O.Q O.R (x.Reply × Mem S.cap)
  | .hash x, s => (·, s) <$> O.overlay s.2.1 x
  | .key _ o, s => pure ((keyed sis s.1.2.1 o s.2.2).1, s.1, s.2.1, (keyed sis s.1.2.1 o s.2.2).2)
  | .open k msg g o, s => if h : k < S.cap then s.2.2.1.elim (pure (none, s)) fun t =>
      (s.2.2.2 ⟨k, h⟩).elim (core O S s ⟨k, h⟩ t msg g o) fun _ => pure (none, s) else pure (none, s)
  | .answer k, s => pure (if h : k < S.cap then answered S.B s.1 s.2.2 ⟨k, h⟩ else none, s)
theorem slot_test [Few cap] {k b : ℕ} (h : Ev E v k (sized b) c m) :
    Ev E v (k < cap) (sized 2) (.ite (ap .sub (.num cap) c) (.num 1) (.num 0)) (m + b + 35) :=
  have : Ev E v cap (sized 15) (.num cap) 15 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ Few.size⟩, Nat.succ_le_succ Few.size⟩
  (inferInstance : Ev E v (k < cap) (sized 2) _ _).le (by omega)
theorem slot_rep [Few cap] (k : Fin cap) : slotRep cap k (code k) := (index k Few.out).ok
theorem idle {β : Type} [Data β] {s : Mem cap} {x w : Val} (h : memory s w) :
    Ev E (pair x w) ((none : Option β), s) (after w.fst) (.pair (.num 0) .snd) 3 :=
  ⟨_, _, rfl, ⟨⟨rfl, show 1 ≤ 2 ^ 17 by decide⟩, h, .inl rfl⟩, le_rfl⟩
theorem ex_elim {α β : Type} {o : Option α} {p : Prog O.Q O.R β} {k : α → Prog O.Q O.R β} {r : Rep α} {r' : Rep β} {n : ℕ}
    (h : Ev O.library v o (maybe r) c m) (h' : o = none → Ex O.library 0 O.port v p r' c' n)
    (h'' : ∀ z : Held r, Ex O.library 0 O.port (pair v z.w) (k z.a) r' c'' n) :
    Ex O.library 0 O.port v (o.elim p k) r' (orElse c c'' c') (m + n + 11) := by
  cases o with
  | none => exact (Ex.elim (f := fun _ => r') (h := h) (h' := h' rfl) (h'' := h'')).mono (fun _ _ => id) (by omega)
  | some a =>
    obtain ⟨w, j, h1, h2, h3⟩ := h.out
    refine Ex.mono (Ex.after (c' := .pair .id c) (u := pair v w) (k := 1 + j + 1) (ex_pos (k := 1) (w := w) rfl
      (by rintro rfl; exact absurd h2.1 (by simp [Val.fst])) ((h'' ⟨a, w.snd, h2.2⟩).after (k := 5) rfl)) (by simp only [run, h1]; rfl))
      (fun _ _ => id) (by omega)
theorem ex_dite {β : Type} {P : Prop} {_ : Decidable P} {p : P → Prog O.Q O.R β} {p' : ¬ P → Prog O.Q O.R β} {r : Rep β} {n b : ℕ}
    (h : Ev O.library v P (sized b) c m) (h' : ∀ e, Ex O.library 0 O.port v (p e) r c' n) (h'' : ∀ e, Ex O.library 0 O.port v (p' e) r c'' n) :
    Ex O.library 0 O.port v (dite P p p') r (.ite c c' c'') (m + n + 1) :=
  (Ex.dite (f := fun _ => r) (f' := fun _ => r) (h := h) (h' := fun e => h' e.down) (h'' := fun e => h'' e.down)).mono (fun _ _ => id) (by omega)
theorem key_move (sis : Bool) : Made 1000 fun d => ∀ E cap r o (s : Mem cap) w, memory s w → Ev E (pair (code (1, (r : ℕ), o)) w)
    ((keyed sis s.1.2.1 o s.2.2).1, s.1, s.2.1, (keyed sis s.1.2.1 o s.2.2).2) (after w.fst) d 3200000 := by
  apply Exists.intro
  refine ⟨fun E cap r o s _ ⟨tbl, pw, dw, e, h1, h2, h3, h4⟩ => ?_, ?_⟩
  · subst e
    let v := pair (code (1, r, o)) (pair tbl (pair pw dw))
    have a : Ev E v s.1.2.1 (vec 6) (.comp .fst (.comp .snd (.comp .fst (.comp .snd .snd)))) 9 := ⟨_, _, rfl, h2.2.1, le_rfl⟩
    have b := evAfter (v := v) (c' := .comp .snd (.comp .snd .fst)) (loadSix.spec E o) rfl
    have d : Ev E v s.2.2 dyn (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, h3, le_rfl⟩
    refine Ev.le (((a.two b).via d fun _ _ ⟨_, _, e, p, p'⟩ q => e ▸ (keyed_made sis).spec E cap _ _ _ _ _ _ p p' q).keep (m' := 21)
      (c' := .pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.comp .snd .snd))))
      fun y g => ⟨_, _, rfl, ⟨g.1, ⟨tbl, pw, _, rfl, h1, h2, g.2, ?_⟩, .inl rfl⟩, le_rfl⟩) (by decide +kernel)
    rw [show (keyed sis s.1.2.1 o s.2.2).2.2 = s.2.2.2 by unfold keyed; cases s.2.2.1 <;> rfl]; exact h4
  · exact Sized.out.trans (by decide +kernel)
theorem answer_move (cap B : ℕ) [Few cap] (hB : B ≤ 2 ^ 20) : Made 700 fun d => ∀ E (k : ℕ) (s : Mem cap) w, memory s w →
    Ev E (pair (code (3, k)) w) (if h : k < cap then answered B s.1 s.2.2 ⟨k, h⟩ else none, s) (after w.fst) d (451000100 + (code k).size) := by
  apply Exists.intro
  refine ⟨fun E k s _ ⟨tbl, pw, dw, e, h1, h2, h3, h4⟩ => ?_, ?_⟩
  · subst e
    let v := pair (code (3, k)) (pair tbl (pair pw dw))
    have a : Ev E v k (sized (code k).size) (.comp .snd .fst) 3 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
    have b : Ev E v (if h : k < cap then answered B s.1 s.2.2 ⟨k, h⟩ else none) (sized (2 ^ 17)) _ _ := (slot_test (cap := cap) a).branch
      (fun _ => test_zero) (fun h => Ev.as (evAfter (k := 15) (c' := .pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .snd (.comp .snd .snd))
        (.comp .snd .fst))) ((answered_made cap B hB).spec E s.1 s.2.2 ⟨k, h⟩ (pair pw (pair dw (num k))) ⟨h2, h3, slot_rep ⟨k, h⟩⟩) rfl) fun _ u => by rwa [dif_pos h])
      fun h => Ev.as (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E v (none : Option (Vec 5 ℤ)) (sized (2 ^ 17)) (.num 0) 1) fun _ u => by rwa [dif_neg h]
    exact Ev.le ((b.two (ev_snd (r := fun (_ : Unit) u => u = pair tbl (pair pw dw)) (x := ()) rfl)).as fun _ ⟨_, _, e, p, p'⟩ => by
      subst e p'; exact ⟨p, ⟨tbl, pw, dw, rfl, h1, h2, h3, h4⟩, .inl rfl⟩) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem open_move (cap : ℕ) [Few cap] (c c' : Code) : Made (c.size + c'.size + 21200) fun d => ∀ (O : Oracles) (S : Signer) [Coded S] sis t,
    S.cap = cap → Computes O c S.form t → Computes O c' (fun x : S.Off × S.X => S.point x.1 x.2) t → ∀ (s : Mem S.cap) k msg g o w, memory s w →
    Ex O.library 0 O.port (pair (code (.open k msg g o : Move S.X S.Off)) w) (hostBy O S sis (.open k msg g o) s) (after w.fst) d
      (445000200 + 2 * t + 2 * O.fix + 16200 * O.slope + 12 * (code msg).size + O.slope * (code msg).size + (code k).size) := by
  refine ⟨.ite (.ite (ap .sub (.num cap) (.comp .fst (.comp .snd .fst))) (.num 1) (.num 0))
    (orElse (.comp .fst (.comp .snd (.comp .snd .snd))) (orElse (ap .get (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))
      (.comp .fst (.comp .snd (.comp .fst .fst)))) (.comp (.pair (.num 0) .snd) (.comp .fst .fst)) (.comp (core_made c c').code
        (.pair (.pair (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd (.comp .snd (.comp .snd .fst)))))
          (.comp .snd (.comp .fst .fst))))) (.pair (.num 0) .snd)) (.pair (.num 0) .snd),
    fun O S _ sis t e hf hp s k msg g o w hs => ?_, Sized.out.trans (by norm_num [size_log]; omega)⟩
  subst e
  have nil : Ex O.library 0 O.port (pair (code (.open k msg g o : Move S.X S.Off)) w) (pure ((none : Option S.X), s)) (after w.fst) _ _ :=
    Ex.pure (h := idle hs)
  obtain ⟨tbl, pw, dw, rfl, h1, h2, h3, h4⟩ := hs
  let v := pair (code (.open k msg g o : Move S.X S.Off)) (pair tbl (pair pw dw))
  have a : Ev O.library v k (sized (code k).size) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
  refine (ex_dite (slot_test a) (n := 445000150 + 2 * t + 2 * O.fix + 16200 * O.slope + 12 * (code msg).size + O.slope * (code msg).size)
    (fun h => ?_) fun _ => nil.mono (fun _ _ => id) (by omega)).mono (fun _ _ => id) (by omega)
  refine (ex_elim (⟨_, _, rfl, h3.1, le_rfl⟩ : Ev O.library v s.2.2.1 _ (.comp .fst (.comp .snd (.comp .snd .snd))) 7)
    (n := 445000110 + 2 * t + 2 * O.fix + 16200 * O.slope + 12 * (code msg).size + O.slope * (code msg).size)
    (fun _ => nil.mono (fun _ _ => id) (by omega)) fun u => ?_).mono (fun _ _ => id) (by omega)
  have b := ev_at (⟨_, _, rfl, h3.2, le_rfl⟩ : Ev O.library (pair v u.w) s.2.2.2 _ (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9)
    (⟨_, _, rfl, slot_rep ⟨k, h⟩, le_rfl⟩ : Ev O.library (pair v u.w) (⟨k, h⟩ : Fin S.cap) (slotRep _) (.comp .fst (.comp .snd (.comp .fst .fst))) 7)
  have ww : wd 8192 = 15 := by decide +kernel
  exact (ex_elim b (n := 445000030 + 2 * t + 2 * O.fix + 16200 * O.slope + 12 * (code msg).size + O.slope * (code msg).size)
    (fun e => (Ex.after (k := 29) ((core_made c c').spec O S t hf hp s ⟨k, h⟩ u.a msg g o tbl pw dw u.w h1 h2 h3 h4 u.ok (slot_rep _) e) rfl).mono
      (fun _ _ => id) (by omega)) fun z => (nil.after (c' := .comp .fst .fst) (k := 3) rfl).mono (fun _ _ => id) (by omega)).mono (fun _ _ => id) (by omega)
end Cost.Short
