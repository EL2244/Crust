import Aggregate.Counted.Proof.Planted.Host
/-! # The last step, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace Aggregate.Planted
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)
open Forgers hiding cell first host last Move Reply State Log Low Ctx logAt held keysAt library check Prices Caps Player cell_made
  first_made sign_made corrupt_made hash_made hostCode hostCode_size host_sim credited ev_state ev_read ev_write ex_sign ex_keygen
  ev_blank ev_unsigned ex_request logOf asks hosts ex_check ev_pairs pick_made close_made lastCode lastCode_size last_sim

variable {C : Ctx} {v : Val} {c c' c'' : Code} {a a' b m m' m'' U : ℕ}

theorem logOf_eq {T t} (h : grown b a T t) : logOf C.X t = T := funext (grown_cell h)
theorem tableOf_eq {T t} (h : grown C.κ a T t) : tableOf C.X t = filled T := funext fun β => by
  rw [filled, ← grown_cell h β, tableOf]; split_ifs <;> rfl
/-- The charge for one call of the check. -/
def Ctx.each (C : Ctx) : ℕ := C.p.draw + 4 * C.s + 61 + C.p.index * (4 * C.s + C.v + 3)
theorem hosts : Hosts C.E 0 (byCodes (fun _ : C.X.F.proof.In => C.X.F.proof.Out) C.s C.each) C.J
    (fun k T t => ∃ a, grown C.v a T t ∧ C.p.index * a ≤ k) cell cell_made.code where
  call x w T t k hx := fun ⟨a, hT, hk⟩ => by
    obtain rfl : w = code x := Sum.inl.inj hx.1
    refine (cell_made.spec C _ _ C.J a C.s x T _ t ⟨rfl, hx.2⟩ hT).out.mono fun y z g ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨h1.1, _, ⟨_, h2, le_rfl⟩, ?_⟩
    change _ ≤ C.each + k
    unfold Ctx.each; ring_nf at *; omega
  pass x z s hx := nomatch hx.1
theorem ex_check {y T l} {w t w' : Val} (h : sized b y w) (hT : grown C.κ a T t) (hl : sized a' l w') :
    Ex C.E 0 (byCodes (fun _ : C.X.F.proof.In => C.X.F.proof.Out) C.s C.each) (pair (pair w t) w') (check y (filled T) l) (sized 2) (.box 3)
      (C.p.check + C.p.bit * (b + a + 1) + C.p.index * a' + 1 + C.c * C.each) := ⟨by
  obtain ⟨rfl, h⟩ := h; obtain ⟨rfl, hl⟩ := hl
  rw [run, C.box 3, C.fee 3]
  change Sim _ _ _ _ (Prog.bind (Prog.via _ (boxed (fun z : _ × _ => check z.1 (tableOf C.X t) z.2) (code (y, l)))) _)
  rw [boxed_code, tableOf_eq hT]
  refine (sim_coded _ _ (C.fits.calls y _ l) (C.fits.cells y _ l)).right _ ?_
  rintro ok _ g ⟨rfl, hg⟩
  exact ⟨⟨rfl, Small.out ok⟩, Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add h hT.2))) _) (Nat.mul_le_mul_left _ hl))) hg⟩⟩
theorem ev_pairs {y : C.X.Y} (h : Ev C.E v y (sized (code y).size) c m) : Ev C.E v (C.X.F.asserts (C.X.said y).1)
    (many (sized (2 * (code y).size + 1)) (code y).size) (.comp (.box 4) c) (m + (C.p.check + C.p.bit * (code y).size + 1) + 1) :=
  ev_box h fun w ⟨e, _⟩ => by
    subst e
    refine ⟨code (C.X.F.asserts (C.X.said y).1), ?_, (many_code fun x hx => ⟨rfl, (C.fits.pairs y).2 x hx⟩).le (C.fits.pairs y).1, (C.fee 4 _).le⟩
    exact (C.box 4 _).trans (boxed_code (fun y => (pure (C.X.F.asserts (C.X.said y).1) : Closed _)) y)
theorem ev_names {y : C.X.Y} (h : Ev C.E v y (sized (code y).size) c m) : Ev C.E v (C.X.names (C.X.said y).1)
    (many (sized C.κ) C.X.most) (.comp (.box 10) c) (m + (C.p.check + C.p.bit * (code y).size + 1) + 1) :=
  ev_box h fun w ⟨e, _⟩ => by
    subst e
    refine ⟨code (C.X.names (C.X.said y).1), ?_, (many_code fun x hx => ⟨rfl, C.fits.short.2.1.2 x⟩).le (C.fits.named y), (C.fee 10 _).le⟩
    exact (C.box 10 _).trans (boxed_code (fun y => (pure (C.X.names (C.X.said y).1) : Closed _)) y)
theorem ev_finish {z T L} {d : ℕ} (h : Ev C.E v z (sized b) c m) (h' : Ev C.E v T (grown C.κ a) c' m') (h'' : Ev C.E v L (grown C.v a') c'' m'')
    (hd : (code z).size ≤ b → (code z.1).size + (code z.2.1).size ≤ d) :
    Ev C.E v (C.ρ.finish z (filled T) L) (sized (d + C.ω)) (.comp (.box 5) (.pair (.pair c c') c''))
      (m + m' + 1 + m'' + 1 + (C.p.decode + C.p.bit * (b + a + 1) + C.p.index * a' + 1) + 1) :=
  ev_box ((h.two h').two h'') fun w ⟨_, t', e₀, ⟨_, t, e₁, ⟨e₂, h1⟩, h2⟩, h3⟩ => by
    subst e₀ e₁ e₂
    refine ⟨code (C.ρ.finish z (filled T) L), ?_, ⟨rfl, (C.role.ends _ _ _).trans (Nat.add_le_add_right (hd h1) _)⟩,
      (C.fee 5 _).trans_le (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add h1 h2.2))) _)
        (Nat.mul_le_mul_left _ h3.2))⟩
    rw [← show tableOf C.X t = filled T from tableOf_eq h2, ← show logOf C.X t' = L from logOf_eq h3]
    exact (C.box 5 _).trans (boxed_code (fun z => (pure (C.ρ.finish z (tableOf C.X t) (logOf C.X t')) : Closed _)) z)
theorem pick_made : Made 150 fun c => ∀ (C : Ctx) pk signed l w d k,
    both (sized C.κ) (both (table (sized 2)) (many (sized d) k)) (pk, signed, l) w →
    Ev C.E w (pick (Γ := C.X.Γ) pk signed l) (maybe (sized d)) c (k * (3 * d + C.κ + k.size + 100) + 30) :=
  ⟨_, fun C pk signed l w d k hw =>
    have e := ev_id (E := C.E) hw
    (Ev.foldl (maybe (sized d)) (ev_right (ev_right e)) ev_none fun z => ev_elim (ev_left (ev_snd z.ok))
      (ev_ite (ev_and (ev_eq (ev_one (ev_right (ev_snd z.ok))) (ev_left e).inRound)
        (ev_not (ev_get (ev_left (ev_right e)).inRound (ev_other (ev_right (ev_snd z.ok)))))) (ev_some (ev_right (ev_snd z.ok))) ev_none)
      fun z' => ev_some (ev_snd z'.ok)).le (by
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left k
          (show _ ≤ 3 * d + C.κ + k.size + 100 by omega)) _) _) (by omega)),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_getD {α : Type} {E : Library} {o : Option α} {x : α} {r : Rep α} (h : Ev E v o (maybe r) c m) (h' : Ev E v x r c' m') :
    Ev E v (o.getD x) r (onSome c c' .snd) (m + max m' 1 + 11) := Ev.caseOption (fun o => o.getD x) h h' fun z => ev_snd z.ok
theorem gather_made (cg : Code) : Made (260 + cg.size) fun c => ∀ U (C : Ctx) I (W : Below C.ρ U I C.R) cr cs g,
    Coded C W cr cs cg g → ∀ a a' (y : C.X.Y) s t, held C U a a' s t →
    Ex C.E 0 C.J (pair (code y) t) (gather (read W s.1.2.2.1 s.1.2.2.2) (C.X.names (C.X.said y).1))
      (grown C.κ (C.X.most * (5 * C.κ + 3) + 1)) c
      (C.p.check + C.p.bit * (code y).size + C.X.most * (g.1 + 2 * C.p.entry + 8 * C.κ + C.X.most.size + 200) + 30) :=
  ⟨_, fun U C I W cr cs g H a a' y s t hs =>
    have e₁ : Ev C.E (pair (code y) t) y (sized (code y).size) .fst 1 := ⟨_, 1, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
    have e₃ := ev_right (ev_right (ev_left (ev_state (w := code y) hs)))
    ex_le (Ex.fold (fun i => grown C.κ ((C.X.most - i) * (5 * C.κ + 3) + 1)) (ev_names e₁)
      (ev_blank.as fun _ h => grown_le h (Nat.le_add_left _ _)) fun i hi T z =>
        ex_le (n' := g.1 + 2 * C.p.entry + 8 * C.κ + 170) (ex_map (ex_on (ev_both (ev_left e₃).inRound.inRound (ev_both (ev_right e₃).inRound.inRound (ev_snd z.ok)))
          ((read_made cg).spec C U I W cr cs g H _ _ _)) fun x =>
          (ev_write (ev_snd T.ok).inRound.inRound (ev_snd z.ok).inRound
            (ev_getD (ev_read (ev_snd T.ok).inRound.inRound (ev_snd z.ok).inRound) (ev_snd x.ok))).as fun _ h => grown_le h (by
              have := C.fits.named y
              rw [show C.X.most - i = C.X.most - (i + 1) + 1 by omega]; ring_nf; omega)) (by omega))
      (by ring_nf; omega), Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 10 = 4 from rfl]; omega)⟩
theorem close_made (u : Fin U) : Made (400 + U.size) fun c => ∀ (C : Ctx) (y : C.X.Y) s t a a' T w e (r : Prop × Log C.X) w' d,
    held C U a a' s t → grown C.κ e T w → both (sized 2) (grown C.v d) r w' → Ev C.E (pair (pair (pair (code y) t) w) w')
      (C.ρ.finish (y, if r.1 ∧ ¬ s.2.1.2.1 then pick (s.1.1 u).1 s.2.1.1 (C.X.F.asserts (C.X.said y).1) else none, s.1.2.1, s.1.2.2.1)
        (filled T) r.2) (sized (3 * (code y).size + 4 + C.ω)) c (C.p.check + C.p.decode + C.p.index * d + C.p.bit * (4 * (code y).size + 2 * C.κ + e + 8) +
        (code y).size * (7 * (code y).size + C.κ + 103) + 3 * U.size + 200) :=
  ⟨_, fun C y s t a a' T w e r w' d hs hT hr =>
    have e₁ : Ev C.E (pair (pair (pair (code y) t) w) w') y (sized (code y).size) (.comp .fst (.comp .fst .fst)) 5 :=
      ⟨_, 5, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
    have e₂ := ((ev_state (w := code y) hs).inRound (s := w)).inRound (s := w')
    have e₃ := ev_snd (E := C.E) (v := pair (pair (code y) t) w) hr
    have e₄ := ev_left (ev_right e₂)
    have e₅ := (ev_ite (ev_and (ev_left e₃) (ev_not (ev_left (ev_right e₄))))
      ((ev_both (ev_left (ev_get (ev_left (ev_left e₂)) (ev_place u))) (ev_both (ev_left e₄) (ev_pairs e₁))).comp
        (pick_made.spec C _ _ _ · _ _)) ev_none).encoded (s := encodesMaybe)
    (ev_finish (ev_coded e₁ (ev_coded e₅ (ev_coded (ev_left (ev_right (ev_left e₂))) (ev_left (ev_right (ev_right (ev_left e₂)))))))
      (ev_snd hT).inRound (ev_right e₃) fun _ => by
        obtain ⟨_, _, _, ⟨rfl, h⟩, _⟩ := e₅.out
        exact (Nat.add_le_add_left h _).trans (by simp only; omega)).le (by
      have : (code y).size * (code y).size.size ≤ (code y).size * (code y).size :=
        Nat.mul_le_mul_left _ (Nat.size_le.2 Nat.lt_two_pow_self)
      simp only [wd_eq]; ring_nf at *; omega),
    have := sized_place u
    Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 4 = 3 from rfl, show Nat.size 5 = 3 from rfl]; omega)⟩
/-- The input of the check, beside the log. -/
abbrev forCheck : Code := .pair (.pair (.pair (.pair (.comp .fst .fst) (.comp .fst (.comp .snd (.comp .fst (.comp .snd .fst))))) .snd)
  (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) (.comp .snd (.comp .snd (.comp .fst (.comp .snd (.comp .snd .fst)))))
def lastCode (u : Fin U) (cg : Code) : Code := .comp (.comp (close_made u).code (.pair .id (.comp (.serve (.box 3) cell_made.code) forCheck)))
  (.pair .id (gather_made cg).code)
theorem lastCode_size (u : Fin U) (cg : Code) : (lastCode u cg).size ≤ 850 + U.size + cg.size := by
  unfold lastCode; exact Sized.out.trans (by simp only [show Nat.size 3 = 2 from rfl]; omega)
/-- The charge for an output of o bits. -/
def Ctx.ends (C : Ctx) (U g o : ℕ) : ℕ := C.c * C.each + C.X.most * (g + 2 * C.p.entry + (10 * C.p.bit + 8) * (C.κ + 1) + C.X.most.size + 200) +
  (3 * C.p.check + C.p.decode + 4 * C.p.bit * (C.κ + 2) + C.ω + (o + 1) * (8 * C.p.bit + 2 ^ 4 * o + C.κ + 2 ^ 9)) + 3 * U.size
theorem last_sim {I : Type} {W : Below C.ρ U I C.R} {cr cs cg g} (H : Coded C W cr cs cg g) (u : Fin U) (y : C.X.Y) (s t k)
    (h : credited C U k s t) :
    Sim 0 C.J (fun b (z : Val × ℕ) j => z.1 = code b ∧ z.2 + (code y).size + z.1.size + j ≤ C.ends U g.1 (code y).size + k)
      (last W u y s) (run C.E (lastCode u cg) (pair (code y) t)) := by
  obtain ⟨a, a', hs, hk⟩ := h
  refine Sim.next ((gather_made cg).spec U C I W cr cs g H a a' y s t hs) fun T w m j hT hm => ?_
  have hy : sized ((code y).size + C.κ + 1) (y, s.1.2.1) (pair (code y) t.fst.snd.fst) :=
    ⟨by rw [hs.1.2.1.1]; rfl, Nat.succ_le_succ (Nat.add_le_add_left hs.1.2.1.2 _)⟩
  refine sim_then (sim_after (u := pair (pair (pair (pair (code y) t.fst.snd.fst) w) t.snd.snd.snd) t.snd.fst.snd.snd) (k := 37) rfl
    (Ex.serve hosts (ex_check hy hT hs.2.2.2) ⟨a, hs.2.1.2.2, le_rfl⟩)) ?_
  rintro r _ j' ⟨z, ⟨h1, k', ⟨d, h2, h3⟩, h4⟩, rfl⟩
  obtain ⟨w', m', h5, h6, h7⟩ := ((close_made u).spec C y s t a a' T w _ r z.1 d hs hT ⟨h1, h2⟩).out
  refine ⟨w', m', h5, h6.1, ?_⟩
  have h8 := h6.2
  unfold Ctx.ends; ring_nf at *; omega
end Aggregate.Planted
