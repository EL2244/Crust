import Cost.Proof.Stock.Attempt
import Cost.Proof.Programmed
/-! # The simulator's answer to a request for a signature, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Cost.Mldsa Finset
open Data (code)
variable {E : Library} {O : Oracles} {v : Val} {c c' : Code} {m m' : ℕ} {ν : (z : O.Z) → PMF (O.V z)}

theorem _root_.Cost.Sim.leaves {Q α γ : Type} {R : Q → Type} {δ} {J : Port Q R} {F : α → Prop} {P : α → γ → ℕ → Prop}
    {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) : Leaves F p → Sim δ J (fun a y g => P a y g ∧ F a) p m := by
  induction h with
  | ret h => exact fun u => .ret ⟨h, u⟩
  | ask hc _ ih => exact fun u => .ask hc fun r w hr => ih r w hr (u r)
  | draw C b hC _ ih => exact fun u => .draw C b hC fun z hz => ih z hz (u _)
  | alike h h' _ ih => exact fun u => .alike h h' (ih (h.2.leaves u))
theorem leaves_bind {Q α β : Type} {R : Q → Type} {F : α → Prop} {G : β → Prop} {f : α → Prog Q R β} (h : ∀ a, F a → Leaves G (f a)) :
    ∀ {p : Prog Q R α}, Leaves F p → Leaves G (p.bind f)
  | .ret a, u => h a u | .draw _ _, u => fun b => leaves_bind h (u b) | .ask _ _, u => fun r => leaves_bind h (u r)
theorem leaves_all {Q α : Type} {R : Q → Type} : ∀ p : Prog Q R α, Leaves (fun _ => True) p
  | .ret _ => trivial | .draw _ k => fun b => leaves_all (k b) | .ask _ k => fun r => leaves_all (k r)

/-- At most L attempts. -/
def tries (O : Oracles) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (T : Written) (L : ℕ) : Prog O.Q O.R (Option Entry) :=
  rounds (fun _ : Unit => (fun e : Option Entry => e.elim (.inl ()) fun e => .inr (some e)) <$> attempt O A t mu T) (fun _ => none) L ()
def finish (T : Written) (e : Option Entry) : Option Sig × Written := (e.map (·.2.2), e.elim T (· :: T))
theorem simAttempts_eq (A t mu T) : ∀ L, simAttempts ν A t mu T L = finish T <$> tries O A t mu T L
  | 0 => rfl
  | L + 1 => by
    rw [simAttempts, simAttempts_eq A t mu T L, overlay_layered]
    simp only [tries, rounds, attempt, Law.map_eq, bind_eq, bind_bind]
    refine congrArg _ (funext fun o => congrArg _ (funext fun o' => congrArg _ (funext fun z => ?_)))
    change ite _ _ _ = Prog.bind (Prog.bind (.ret (Option.elim (judged A t mu o z (sampleInBall o')) _ _)) _) _
    by_cases h : Accepted z (A.app z - scale (sampleInBall o') t) (scale (sampleInBall o') (modq (Common.low t)))
    · refine (if_pos h).trans ?_; rw [show judged A t mu o z (sampleInBall o') = some _ from if_pos h]; rfl
    · refine (if_neg h).trans ?_; rw [show judged A t mu o z (sampleInBall o') = none from if_neg h]; rfl
theorem tries_made (L : ℕ) (hL : L < 2 ^ 32) : Made 34700 fun c => ∀ (O : Oracles) A t mu T w,
    both mat (both (vec 6) (both (sized 514) values)) (A, t, mu, T) w → Ex O.library 0 O.port w (tries O A t mu T L) (maybe entry) c
      (L * (594000100 + O.fix + 388 * O.slope) + 100) := by
  have s : L.size ≤ 32 := Nat.size_le.2 hL
  have : Sized (.num L) 33 := ⟨Nat.succ_le_succ s⟩
  refine ⟨roundsCode (.num L) (.num 0) (.comp (.ite .id (.pair (.num 1) .id) (.pair (.num 0) (.num 0))) (.comp attempt_made.code .fst)) (.num 0),
    fun O A t mu T w p => ?_, Sized.out.trans (by decide +kernel)⟩
  have cap : L * (594000012 + O.fix + 388 * O.slope + L.size + 23) + 33 + 1 + 1 + 14 ≤ L * (594000100 + O.fix + 388 * O.slope) + 100 := by
    have := Nat.mul_le_mul_left L (show 594000012 + O.fix + 388 * O.slope + L.size + 23 ≤ 594000100 + O.fix + 388 * O.slope by omega)
    omega
  refine Ex.mono (Ex.rounds (S := any) (r' := maybe entry) (N := L) (n' := 33) (a := 1) (b := 1) (last := fun _ => none)
    (n := 594000012 + O.fix + 388 * O.slope) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, Nat.succ_le_succ s⟩ ⟨num 0, 1, rfl, trivial, le_rfl⟩
    (fun z => ⟨?_⟩) fun z => ⟨num 0, 1, rfl, rfl, le_rfl⟩) (fun _ _ => id) cap
  refine ((attempt_made.spec O A t mu T w p).after (c' := .fst) (v := pair w z.w) rfl).out.bind fun e y g ⟨h1, h2⟩ => ?_
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1 = num 0 then _ else _) _) _)
  cases e with
  | none => rw [if_pos (show y.1 = num 0 from h1)]; exact .ret ⟨⟨rfl, trivial⟩, by simp only [Nat.size_zero]; omega⟩
  | some e =>
    rw [if_neg (fun e => by have := h1.1; rw [e] at this; simp [Val.fst] at this)]
    exact .ret ⟨⟨rfl, h1⟩, by simp only [Nat.size_one]; omega⟩
theorem tries_length (A t) {mu : Bytes} (h : mu.length = 64) (T) : ∀ L, Leaves (fun e => ∀ x ∈ e, x.1.length = 832) (tries O A t mu T L)
  | 0 => fun _ u => nomatch u
  | L + 1 => by
    have key (o z k) : ∀ x ∈ judged A t mu o z k, x.1.length = 832 := fun x u => by
      unfold judged hinted verdict at u
      split_ifs at u
      · cases u; simp [h, w1Encode_form, length_pack]
      · cases u
    have one : Leaves (fun e => ∀ x ∈ e, x.1.length = 832) (attempt O A t mu T) := fun o =>
      leaves_bind (p := layered O T (take 48 o)) (F := fun _ => True) (G := fun e : Option Entry => ∀ x ∈ e, x.1.length = 832)
        (f := fun o' => .draw nonce fun z => .ret (judged A t mu o z (sampleInBall o'))) (fun o' _ z => key o z (sampleInBall o')) (leaves_all _)
    refine leaves_bind (F := fun s => ∀ e, s = .inr e → ∀ x ∈ e, x.1.length = 832) ?_ (leaves_bind (fun e u => ?_) one)
    · rintro (_ | e) u; exacts [tries_length A t h T L, u e rfl]
    · cases e with
      | none => exact fun _ u => nomatch u
      | some e => rintro _ ⟨⟩; exact u

/-- The state beside the table of values: the written responses, and the key. -/
def responses : Rep Written := fun T => table (maybe (vec 5)) fun x : Bytes => (T.lookup x).map (·.2.z)
abbrev held : Rep Instance := both (both bytes32 mat) (vec 6)
def state : Rep (Instance × Written) := fun s w => ∃ tbl zs k, w = pair tbl (pair zs k) ∧ Tbl s.2.length s.2 tbl ∧
  responses s.2 zs ∧ held s.1 k
theorem lookup_cons (e : Entry) (T : Written) (x : Bytes) : (e :: T).lookup x = if x = e.1 then some e.2 else T.lookup x := by
  rw [List.lookup_cons]; by_cases h : x = e.1 <;> simp [h, beq_eq_decide]
theorem responses.put {T : Written} {zs u : Val} (h : responses T zs) (e : Entry) (hu : vec 5 e.2.2.z u) :
    responses (e :: T) (zs.put (code e.1).path (pair (num 1) u)) := fun x => by
  beta_reduce
  rw [get_put, lookup_cons]
  by_cases hx : x = e.1
  · rw [if_pos (congrArg _ hx), if_pos hx]; exact ⟨rfl, hu⟩
  · rw [if_neg fun e => hx (Inj.out e), if_neg hx]; exact h x
theorem sig_made : Made 400 fun c => ∀ E (s : Sig) w, sigOf 386 s w → Ev E w s (sized 37000) c 400000 :=
  ⟨_, fun E s w p => by
    have h1 : Ev E w s.ct (sized 386) .fst 1 := ⟨_, _, rfl, p.1, le_rfl⟩
    have h2 : Ev E w s.z (vec 5) (.comp .fst .snd) 3 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have h3 : Ev E w s.h (table (sized 2)) (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    have h4 : Ev E w s (sized 37000) _ _ := (h1.two (h2.store.two h3.store)).as fun _ ⟨_, _, e, q, _, _, e', q', q''⟩ => by
      subst e e' q' q''
      have := q.2; have a : (code s.z).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
      have b : (code s.h).size ≤ 4609 := (Small.out _).trans (by decide +kernel)
      exact ⟨by rw [q.1]; rfl, by simp only [Val.size]; omega⟩
    exact h4.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- What a request leaves: the reply, the state, and at most one write to the table. -/
def after (s : Instance × Written) (tbl : Val) : Rep (Option Sig × Instance × Written) := fun y w =>
  sized (2 ^ 16) y.1 w.fst ∧ state y.2 w.snd ∧ y.2.2.length ≤ s.2.length + 1 ∧
    ∃ tbl' rest', w.snd = pair tbl' rest' ∧ (tbl' = tbl ∨ ∃ (x : Bytes) (o : Out), x.length = 832 ∧ tbl' = written tbl x o)
/-- On (state, entry or none). -/
def finishCode : Code := .ite .snd (.pair (.pair (.num 1) (.comp sig_made.code (.comp .snd (.comp .snd (.comp .snd .snd)))))
  (.pair (ap .put (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .snd)) (.pair (.num 1) (.comp .fst (.comp .snd (.comp .snd .snd))))))
    (.pair (ap .put (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd .snd))
      (.pair (.num 1) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))))))) (.comp .snd (.comp .snd .fst)))))
  (.pair (.num 0) .fst)
instance : Sized finishCode 500 := ⟨by unfold finishCode; exact Sized.out.trans (by decide +kernel)⟩
theorem finish_ev {k : Instance} {T : Written} {tbl zs kw u : Val} {e : Option Entry} (h1 : Tbl T.length T tbl) (h2 : responses T zs)
    (h3 : held k kw) (he : maybe entry e u) (hl : ∀ x ∈ e, x.1.length = 832) : Ev E (pair (pair tbl (pair zs kw)) u)
      ((finish T e).1, k, (finish T e).2) (after (k, T) tbl) finishCode 430000 := by
  cases e with
  | none =>
    obtain rfl : u = num 0 := he
    exact ⟨pair (num 0) (pair tbl (pair zs kw)), 1 + (Nat.size 0 + 1 + 1 + 1) + 1, by
      simp only [finishCode, run]; change Prog.bind (if num 0 = num 0 then _ else _) _ = _; rw [if_pos rfl]; rfl,
      ⟨⟨rfl, show 1 ≤ 2 ^ 16 by decide⟩, ⟨tbl, zs, kw, rfl, h1, h2, h3⟩, Nat.le_succ _, tbl, _, rfl, .inl rfl⟩, by decide +kernel⟩
  | some e =>
    obtain ⟨w, j, g1, g2, g3⟩ := (sig_made.spec E e.2.2 u.snd.snd.snd he.2.2.2).out
    have l := hl e rfl
    have a : u.snd.fst = code e.1 := he.2.1.1
    have b : u.snd.snd.fst = code e.2.1 := he.2.2.1.1
    have sz := he.2.1.2
    have ne : u ≠ num 0 := fun z => by have := he.1; rw [z] at this; simp [Val.fst] at this
    refine ⟨pair (pair (num 1) w) (pair (written tbl e.1 e.2.1) (pair (zs.put (code e.1).path (pair (num 1) u.snd.snd.snd.snd.fst)) kw)),
      j + 4 * u.snd.fst.size + 69, ?_, ⟨⟨by rw [g2.1]; rfl, by have := g2.2; simp only [Val.fst, Val.size, Nat.size_one]; omega⟩,
        ⟨_, _, _, rfl, h1.put l _ _, h2.put e he.2.2.2.2.1, h3⟩, le_rfl, _, _, rfl, .inr ⟨_, _, l, rfl⟩⟩, by omega⟩
    simp only [finishCode, run]
    change Prog.bind (if u = num 0 then _ else _) _ = _
    rw [if_neg ne]
    change Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E sig_made.code u.snd.snd.snd) _) _) _) _ = _
    rw [g1]
    exact congrArg Prog.ret (Prod.ext (by simp only [written, ← a, ← b]; rfl) (by
      simp only [Op.run, Val.fst, Val.snd, Nat.size_one]; omega))
theorem digest_made : Made 6000 fun c => ∀ (O : Oracles) (B : ℕ) (k : Instance) (msg : Bytes) T w,
    both held (both (sized B) values) (k, msg, T) w → Ex O.library 0 O.port w (digest (layered O T) (.of k.1 k.2) msg) (sized 514) c
      (14000000 + 2 * O.fix + 16200 * O.slope + 12 * B + O.slope * B) := by
  apply Exists.intro
  refine ⟨fun O B k msg T w p => ?_, ?_⟩
  · exact (Ex.once (x := (k, msg, T)) (fun z => digest (layered O z.2.2) (.of z.1.1 z.1.2) z.2.1) (ev_id p) fun z => by
      unfold digest take PK.of; infer_instance).mono (fun _ _ => id) (by norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The answer to a request. -/
def request (O : Oracles) (L : ℕ) (m : Bytes) (s : Instance × Written) : Prog O.Q O.R (Option Sig × Instance × Written) := do
  let mu ← digest (layered O s.2) (.of s.1.1 s.1.2) m
  (fun e => ((finish s.2 e).1, s.1, (finish s.2 e).2)) <$> tries O s.1.1.2 s.1.2 mu s.2 L
/-- On (the code of a request, the state). -/
def requestCode (L : ℕ) (hL : L < 2 ^ 32) : Code :=
  .comp (.comp finishCode (.pair (.comp .snd .fst) (.comp (tries_made L hL).code (.pair (.comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))))
    (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) (.pair .snd (.comp .fst (.comp .snd .fst))))))))
    (.pair .id (.comp digest_made.code (.pair (.comp .snd (.comp .snd .snd)) (.pair (.comp .snd .fst) (.comp .fst .snd)))))
instance {L hL} : Sized (requestCode L hL) 41500 := ⟨by unfold requestCode; exact Sized.out.trans (by decide +kernel)⟩
theorem request_ex (L : ℕ) (hL : L < 2 ^ 32) (msg : Bytes) {k : Instance} {T : Written} {tbl zs kw : Val} (h1 : Tbl T.length T tbl)
    (h2 : responses T zs) (h3 : held k kw) : Ex O.library 0 O.port (pair (code (.inr msg : O.Call)) (pair tbl (pair zs kw)))
      (request O L msg (k, T)) (after (k, T) tbl) (requestCode L hL) (L * (594000100 + O.fix + 388 * O.slope) +
        (14431000 + 2 * O.fix + 16200 * O.slope + 12 * (code msg).size + O.slope * (code msg).size)) := by
  let v := pair (code (.inr msg : O.Call)) (pair tbl (pair zs kw))
  have d := (digest_made.spec O (code msg).size k msg T (pair kw (pair (code msg) tbl)) ⟨h3, ⟨rfl, le_rfl⟩, h1.1⟩).after (v := v)
    (c' := .pair (.comp .snd (.comp .snd .snd)) (.pair (.comp .snd .fst) (.comp .fst .snd))) (k := 13) rfl
  have d' : Ex O.library 0 O.port v (digest (layered O T) (.of k.1 k.2) msg) (fun mu w => sized 514 mu w ∧ mu.length = 64) _ _ :=
    ⟨(d.out.leaves (F := fun mu => mu.length = 64) (leaves_bind (fun _ _ => leaves_bind (fun o _ => by
      change (take 64 o).length = 64; simp [take]) (leaves_all _)) (leaves_all _))).mono fun _ _ _ u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩⟩
  refine ⟨Sim.next d' fun mu w j g ⟨p, l⟩ hj => ?_⟩
  have t := (tries_made L hL).spec O k.1.2 k.2 mu T (pair kw.fst.snd (pair kw.snd (pair w tbl))) ⟨h3.1.2, h3.2, p, h1.1⟩
  have t' := (t.after (v := pair v w) (c' := .pair (.comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))))
    (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) (.pair .snd (.comp .fst (.comp .snd .fst))))) (k := 29) rfl).out.leaves
    (tries_length k.1.2 k.2 l T L)
  refine Sim.bind (t'.right' _) ?_
  rintro e _ g' ⟨y, ⟨⟨u1, u2⟩, u3⟩, rfl⟩
  obtain ⟨x, i, e1, e2, e3⟩ := (finish_ev (E := O.library) h1 h2 h3 u1 u3).out
  change Sim _ _ _ _ (Prog.bind (run O.library finishCode (pair (pair tbl (pair zs kw)) y.1)) _)
  rw [e1]
  exact .ret ⟨e2, by simp only; omega⟩
end Cost.Ladder
