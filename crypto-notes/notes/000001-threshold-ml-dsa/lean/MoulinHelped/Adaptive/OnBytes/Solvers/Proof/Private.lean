import MoulinHelped.Adaptive.OnBytes.Solvers.Statement
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountAll
import MoulinHelped.Adaptive.Proof.TopClashFalls
import MoulinHelped.Proof.RealXAboveMarks
/-! # The solver's calls of its private oracles -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Solvers
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinHelped.Byte
open Common.Hop (calls_add calls_le calls_one calls_sample)
open MoulinHelped.ByteMove (spends_serve_inv spends_serve_all spends_via_side calls_right_all wspends_map)
open MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Count
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β γ I Q I' Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- An oracle call costs a and any other move w. -/
theorem calls_opened (L : Layer I R α I' R' β) (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (Inv : L.σ → Prop) (a w : ℕ)
    (ora : ∀ x s, o x → Inv s → Law.Spends c (L.host x s) a fun r _ => Inv r.2) (st : L.Steps o c Inv w)
    {A : I → Prog Q R α} {n M : ℕ} (hn : ∀ i, Law.Calls o (A i) n) (hM : Common.Sends o A M) (i : I') :
    Law.Calls c (opened L A i) (a * n + w * (M + 2)) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n M, Inv s → Law.Calls o p n → Law.Calls (!o ·) p M →
      Law.Calls c ((p.serve L.host s).bind fun r => L.last r.1 r.2) (a * n + w * (M + 1)) := by
    induction p with
    | ret b => exact fun s n M u _ _ => Law.calls_mono (st.last b s u) (by nlinarith [Nat.zero_le (a * n), Nat.zero_le (w * M)])
    | draw p f ih => exact fun s n M u c c' b hb => ih b s n M u (c b hb) (c' b hb)
    | ask x f ih =>
      intro s n M u ⟨c1, c2⟩ ⟨d1, d2⟩
      rw [show (Prog.ask x f : Prog Q R α).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      by_cases hx : o x
      · simp only [hx, Bool.toNat_true, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at c1 c2 d2
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' c1
        exact Hop.Pass.spends_up (ora x s hx u) (by nlinarith [Nat.zero_le (a * n), Nat.zero_le (w * (M + 1))])
          fun r m m' e l => Law.calls_mono (ih r.1 r.2 n M e (c2 r.1) (d2 r.1)) (by rw [Nat.mul_add a, Nat.mul_one] at l; omega)
      · have hx' : o x = false := by simpa using hx
        simp only [hx', Bool.toNat_true, Bool.not_false, Bool.toNat_false, Nat.sub_zero] at c2 d1 d2
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' d1
        exact Hop.Pass.spends_up (st.host x s hx u) (by nlinarith [Nat.zero_le (a * n), Nat.zero_le (w * (M + 1))])
          fun r m m' e l => Law.calls_mono (ih r.1 r.2 n M e (c2 r.1) (d2 r.1)) (by rw [Nat.mul_add w (M + 1), Nat.mul_one] at l; omega)
  exact Law.calls_bind.2 (Hop.Pass.spends_up (st.first i) (by nlinarith [Nat.zero_le (a * n), Nat.zero_le (w * (M + 1))])
    fun y m m' e l => Law.calls_mono (all _ _ _ _ e (hn y.1) (hM y.1)) (by rw [show w * (M + 2) = w * (M + 1) + w by ring] at l; omega))

abbrev All : Q → Bool := fun _ => true
theorem wspends_of_spends {p : Prog Q R β} {n : ℕ} {P : β → Prop} (h : Law.Spends All p n fun a _ => P a) :
    WSpends (fun _ => 1) p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem wspends_side (w : Q → ℕ) {p : Prog Z V β} {n : ℕ} {P : β → Prop} (h : Law.Spends All p n fun a _ => P a) :
    WSpends (Sum.elim w fun _ => 1) (p.via fun y => (.ask (.inr y) .ret : Prog (Q ⊕ Z) (Two R V) (V y))) n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

variable (k : Kit G)
/-! ## The lowest layer -/
theorem log_calls {p : Sk β} {n : ℕ} (h : Law.Calls (Sum.elim (fun _ => false) All) p n) (l) :
    Law.Calls (Sum.elim (fun _ => false) All) (p.serve logPoints l) n := by
  induction p generalizing n l with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) l
  | ask x f ih => rcases x with x | x <;> exact ⟨h.1, fun r => ih r (h.2 r) _⟩
theorem kem_calls (p) (x : RingCall G) (s : (toKem k p).σ) : Law.Calls (Sum.elim (fun _ => false) All) ((toKem k p).host x s) 1 := by
  obtain ⟨s, y, l, stop⟩ := s
  dsimp only [toKem]
  split_ifs
  · trivial
  refine Law.calls_map.2 (log_calls ?_ l)
  cases x with
  | ask | mine => exact ⟨le_rfl, fun _ => trivial⟩
  | fall => trivial
  | enc g h coins =>
    simp only [Ring.step]
    split_ifs
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    all_goals first | trivial | (cases coins; exacts [fun _ _ => trivial, trivial])
  | theirs h ct z =>
    simp only [Ring.step]
    split
    · exact ⟨le_rfl, fun _ => trivial⟩
    · split_ifs
      · exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · exact ⟨le_rfl, fun _ => trivial⟩

/-! ## The safe -/
theorem each_calls (m : ℕ) (f : Fin m → Sf G β) (h : ∀ i, Law.Calls All (f i) 1) : Law.Calls All (each m f) m := by
  induction m with
  | zero => trivial
  | succ m ih => exact calls_le (n := 1) (m := m) (h 0) (fun _ => calls_le (n := m) (m := 0) (ih _ fun i => h i.succ) (fun _ => trivial) le_rfl) (by omega)
theorem room0 (s : Safe G) (n : ℕ) : Law.Calls All (s.room false n) 0 := by unfold Safe.room; split_ifs <;> trivial
theorem next0 (s : Safe G) (n : ℕ) : Law.Calls All (s.next false n) 0 := calls_add (n := 0) (m := 0) (room0 s n) fun _ _ _ => trivial
theorem reveal0 (coins : ℕ → Bytes) (l : List ℕ) (s : Safe G) : Law.Calls All (l.foldlM (Safe.reveal coins) s) 0 := by
  induction l generalizing s with
  | nil => trivial
  | cons n l ih =>
    refine calls_add (n := 0) (m := 0) ?_ fun s => ih s
    unfold Safe.reveal
    cases s.sources[n]?.filter (·.coin = none)
    exacts [trivial, fun _ _ => trivial]
theorem ask1 (s : Safe G) (f : Fun) : Law.Calls All (s.ask f) 1 := by
  cases f with
  | hash y => exact ⟨le_rfl, fun _ => trivial⟩
  | prf key w y => dsimp only [Safe.ask]; split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩
  | g w y => dsimp only [Safe.ask]; split <;> exact ⟨le_rfl, fun _ => trivial⟩
/-- The weight of a call of the safe. -/
def ws (x : SecretCall G) : ℕ := if Sec.isOra x then 1 else 8
theorem safe_calls (x : SecretCall G) (s : Safe G) : Law.Calls All (s.answer k false x) (ws x) := by
  have one {p : Sf G Stream} (h : Law.Calls All p 1) {γ : Type} (f : Stream → γ) : Law.Calls All (f <$> p) 8 :=
    Law.calls_map.2 (Law.calls_mono h (by norm_num))
  have z {γ : Type} {p : Sf G γ} (h : Law.Calls All p 0) : Law.Calls All p 8 := Law.calls_mono h (by norm_num)
  cases x with
  | ask f => exact Law.calls_map.2 (ask1 s f)
  | hash y => exact ⟨show 1 ≤ 8 by norm_num, fun _ => trivial⟩
  | hedge | source | disclose => trivial
  | nonce => exact z (next0 ..)
  | seed => exact Law.calls_map.2 (z (next0 ..))
  | enc h =>
    rcases h with h | key
    · show Law.Calls _ (s.owner.elim _ _) 8
      cases s.owner with
      | none => trivial
      | some g =>
        refine ⟨show 1 ≤ 8 by norm_num, fun r => ?_⟩
        rcases r with _ | x
        · exact Law.calls_mono (Law.calls_map.2 (next0 s 32)) (Nat.zero_le _)
        · exact Law.calls_mono (Law.calls_map.2 (room0 s 32)) (Nat.zero_le _)
    · exact Law.calls_map.2 (z (next0 ..))
  | pair h ct n x y =>
    show Law.Calls _ ((s.kems.getD n (.inr [])).elim _ _ >>= _) 8
    rcases s.kems.getD n (.inr []) with a | b
    all_goals exact ⟨show 1 ≤ 8 by norm_num, fun _ => ⟨show 1 ≤ 7 by norm_num, fun _ => trivial⟩⟩
  | outside | run | tag | check | commitHash | onlinePad => exact one (calls_one _) _
  | draws n x =>
    show Law.Calls _ (x.input.elim _ _) 8
    cases x.input
    exacts [trivial, one (calls_one _) _]
  | dither n y r => exact Law.calls_map.2 (each_calls 8 _ fun _ => calls_one _)
  | wide n => exact Law.calls_map.2 (Law.calls_mono (each_calls 4 _ fun _ => calls_one _) (show 4 ≤ 8 by norm_num))
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · show Law.Calls _ (x.input.elim _ _) 8
      cases x.input
      exacts [trivial, one (calls_one _) _]
    · exact one (calls_one _) _
  | fall h set pads =>
    refine ⟨show 1 ≤ 8 by norm_num, fun r => ?_⟩
    refine Law.calls_mono (n := 0) ?_ (Nat.zero_le _)
    exact calls_add (p := List.foldlM (Safe.reveal r.2) s _) (n := 0) (m := 0) (reveal0 r.2 _ s) fun _ => trivial
abbrev Mark {Z : Type} : ManyKeys.Ask Unit ⊕ Z → Bool := Sum.elim (fun _ => false) All
theorem low_calls (p) (x : SecretCall G) (s : ((safe k false).comp (toKem k p)).σ) :
    Law.Calls Mark (((safe k false).comp (toKem k p)).host x s) (ws x) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_all (toKem k p) _ (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (kem_calls k p) s.2
    (P := fun _ => True) ?_))
  have := wspends_of_spends (P := fun _ => True) (Law.calls_iff.1 (safe_calls k x s.1))
  rwa [show (fun _ => 1 : RingCall G ⊕ Fun ⊕ ℕ × Bytes → ℕ) = Sum.elim (fun _ => 1) fun _ => 1 from funext fun y => by cases y <;> rfl] at this

/-! ## The steps -/
def Still (z : Stand G) : Prop := z.w.Oks ∧ z.s.Tame
/-- The weight of a call below the vault. -/
def wl : StepCall G ⊕ SecretCall G → ℕ
  | .inl (.move (.online (.ora _))) => 1 | .inl (.fall _) => 0 | .inl _ => 1024 | .inr x => ws x
theorem counts_given [Bad] (v : Vals) (c : Ora → Bool) : ({ realHooks with wideMask := fun _ => pure v } : Hooks G X).Counts c 1 0 where
  lift p n h := by rw [Nat.one_mul]; exact calls_true h
  leaves p P h := h
  wide _ := trivial
  before _ _ _ hs := hs
  pad a f x s hs := Fast.Top.spends_padded c a f x s hs
theorem counts_bared [Bad] (c : Ora → Bool) : (bared : Hooks G X).Counts c 1 0 where
  lift p n h := by rw [Nat.one_mul]; exact calls_true h
  leaves p P h := h
  wide _ := Law.calls_map.2 (calls_sample _)
  before _ _ _ hs := hs
  pad a f x s hs := by
    show Law.Spends _ (pure (if _ then _ else _)) _ _
    split_ifs <;> first | exact ⟨hs.runs, hs.waits⟩ | exact hs
theorem fast_spends (i y x) (z : Stand G) (h : Still z) : Law.Spends All (fastStep i y x z) 1024 fun r _ => Still r.2 := by
  let _ := Bad.of z.fallen
  have hs := h.2
  rcases y with ⟨ts, msg⟩ | r
  · refine Law.spends_map.2 ?_
    simp only [State.openFour]
    cases hr : z.s.runs[i]? with
    | none => exact h
    | some run =>
      dsimp only
      have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      rcases hk : run.result with _ | _ | pool
      · exact h
      · exact h
      · dsimp only
        split_ifs
        · refine Law.spends_map.2 (Law.Spends.imp (P := fun y _ => y.2.Tame) ?_ fun _ _ u => ⟨h.1, u⟩)
          exact Fast.Top.spends_brief (counts_bared _) _ x _ _ 1024 ⟨calm_append (calm_set hs.runs i
            { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
            ⟨run.party, ⟨run.transcript.task, { request := (ts, msg), fast := true } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl,
            hs.waits⟩ (Fast.Top.calm_short ..)
        · exact h
  · exact Law.spends_map.2 ((spends_answer (counts_bared _) (.fastNext i r x) z.s hs).imp fun _ _ u => ⟨h.1, u⟩)
theorem step_spends (x : StepCall G) (z : Stand G) (h : Still z) : Law.Spends All (x.answer z) (wl (.inl x)) fun r _ => Still r.2 := by
  let _ := Bad.of z.fallen
  cases x with
  | move x =>
    by_cases o : ∃ y, x = .online (.ora y)
    · obtain ⟨y, rfl⟩ := o
      exact ⟨le_rfl, fun _ => h⟩
    · have e : wl (.inl (.move x) : StepCall G ⊕ SecretCall G) = 1024 := by
        rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact (o ⟨_, rfl⟩).elim
      exact e ▸ answer_spends _ (.move x) z h
  | fastSign c ts msg x => exact fast_spends _ _ _ z h
  | fastNext c r x => exact fast_spends _ _ _ z h
  | sends c y => exact Law.spends_map.2 ((fast_spends c y 0 z h).imp fun _ _ _ => h)
  | fall j =>
    simp only [StepCall.answer]
    split_ifs
    exacts [without_calm h j, h]
  | reply c r p d v =>
    refine Law.spends_map.2 ?_
    unfold replyEarly
    split
    · rename_i a hr
      have ha : a.transcript.task.Ok := h.1 a (List.mem_iff_getElem?.2 ⟨c, hr⟩)
      split
      · rename_i y hy
        exact Law.spends_map.2 (Hop.spends_mono (spends_wsettle (mode_counts (counts_given v _) (fun _ _ _ => pure 0)
          (F := 0) (fun _ _ _ _ => trivial)) z.w c _ y z.s h.1 ha h.2) (Nat.zero_le _))
      · exact ⟨oks_set h.1 c _ ha, h.2⟩
    · exact h
  | next c r p =>
    refine Law.spends_map.2 ?_
    unfold replyLate
    split
    · rename_i a hr
      have hrun := h.2.runs a (List.mem_iff_getElem?.2 ⟨c, hr⟩)
      split
      · rename_i y hy
        have hs' : State.Tame { z.s with runs := z.s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } :=
          ⟨calm_set h.2.runs c _ fun k hk => (by cases hk), h.2.waits⟩
        cases y with
        | inl x => exact ⟨h.1, hs'⟩
        | inr q =>
          obtain ⟨kk, hk, l, rfl⟩ := take_gives_inr hy
          exact (spends_settle (counts_real _) c _
            { z.s with runs := z.s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } 1024 hs'
            (hrun kk hk r l)).imp fun _ _ u => ⟨h.1, u⟩
      · exact h
    · exact h
abbrev lower (α : Type) (p : Party G × Party G) := (core (mute (α := α))).comp ((safe k false).comp (toKem k p))
theorem lower_spends (p) (y : StepCall G ⊕ SecretCall G) (t : (lower k α p).σ) (h : Still t.1) :
    Law.Spends Mark ((lower k α p).host y t) (wl y) fun r _ => Still r.2.1 := by
  refine Law.spends_map.2 (spends_serve_all ((safe k false).comp (toKem k p)) _ ws (fun _ => 1) (fun _ => le_rfl) (low_calls k p) t.2
    (f := (core mute).host y t.1) (P := fun r => Still r.2) ?_)
  rcases y with x | x
  · exact wspends_side ws (step_spends x t.1 h)
  · exact ⟨le_rfl, fun _ => h⟩
/-- The weight of a call of the vault. -/
def wv (x : Vault G) : ℕ := if Vault.isOra x then 1 else Count.weight 8 1024 0 x
theorem vault_spends (p) (y : Vault G) (t : ((vault false (Party G → Bytes) α).comp (lower k α p)).σ) (h : Still t.2.1) :
    Law.Spends Mark (((vault false (Party G → Bytes) α).comp (lower k α p)).host y t) (wv y) fun r _ => Still r.2.2.1 := by
  refine Law.spends_map.2 ((spends_serve_inv (lower k α p) _ wl (fun _ => 0) (fun z : Empty => z.elim) (fun t => Still t.1) (lower_spends k p) t.2 h
    (P := fun _ => True) (wspends_map _ (wspends_via wl ?_))).imp fun _ _ u => u.2)
  unfold wv
  split_ifs with o
  · cases y with
    | ora z => exact ⟨le_rfl, fun _ => trivial⟩
    | sec x f => cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | cases o
    | _ => cases o
  · refine vault_weighs (w := wl) (fun x => ?_) (fun x => ?_) (fun _ => le_rfl) false y
    · show ws x ≤ 8; unfold ws; split_ifs <;> norm_num
    · rcases x with (_ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)) | _ | _ | _ | _ | _ | _ <;> simp [wl]
theorem solver_steps (hk : k.Ok) (p) : (kemSolver k α p).Steps ByteMove.isOra Mark (fun s => Count.Inv s.1 ∧ Still s.2.2.1) (2 ^ 24) := by
  refine ⟨fun i _ _ => ⟨(fun _ m => nomatch m), (fun _ m => nomatch m), (fun _ m => nomatch m), fun _ m => nomatch m⟩, fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  refine spends_serve_inv ((vault false (Party G → Bytes) α).comp (lower k α p)) _ wv (fun _ => 0) (fun z : Empty => z.elim) (fun t => Still t.2.1)
    (vault_spends k p) s.2 i.2 (f := (wire k α).host x s.1) (P := fun a => Count.Inv a.2) (wspends_via _ (Count.answer_spends hk.1 x o s.1 i.1 wv 1 1024 (2 ^ 19) (2 ^ 24)
      (fun v o => ?_) (fun v o e u => ?_) (fun v l e h => ?_) (fun h _ _ _ => ?_) (by norm_num)))
  · simp [wv, o]
  · rw [wv, if_neg o]
    cases v <;> first | exact le_rfl | exact u.elim | exact (show 8 ≤ 1024 by norm_num) | cases e
  · have p := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    have h5 : l.task.partyList.length ≤ 256 := by rw [List.length_append] at h1; omega
    cases v <;> cases e <;> simp only [wv, Vault.isOra, Bool.false_eq_true, if_false, Count.weight] <;> omega
  · simp [wv, Vault.isOra, Count.weight]
theorem solver_ora (p) (x : ByteMove G) (s : (kemSolver k α p).σ) (o : ByteMove.isOra x) (i : Count.Inv s.1 ∧ Still s.2.2.1) :
    Law.Spends Mark ((kemSolver k α p).host x s) 2 fun r _ => Count.Inv r.2.1 ∧ Still r.2.2.2.1 := by
  refine Law.spends_map.2 (spends_serve_inv ((vault false (Party G → Bytes) α).comp (lower k α p)) _ wv (fun _ => 0) (fun z : Empty => z.elim)
    (fun t => Still t.2.1) (vault_spends k p) s.2 i.2 (f := (wire k α).host x s.1) (P := fun a => Count.Inv a.2) (wspends_via _ ?_))
  cases x with
  | ora z => exact ⟨show 1 ≤ 2 by norm_num, fun _ => i.1⟩
  | fn f =>
    refine wspends_map _ ?_
    cases f with
    | g a y =>
      refine ⟨show 1 ≤ 2 by norm_num, fun z => ?_⟩
      dsimp only
      split_ifs
      exacts [⟨le_rfl, fun _ => i.1⟩, i.1]
    | _ => exact ⟨show 1 ≤ 2 by norm_num, fun _ => i.1⟩
  | _ => cases o
theorem private_calls (hk : k.Ok) (p) {A : ByteAdversary G α} {n M : ℕ} (h : Counted A n M) (y) :
    Law.Calls (onSide fun _ => true) (opened (kemSolver k α p) A y) (2 * n + 2 ^ 24 * (M + 2)) :=
  calls_opened _ ByteMove.isOra _ _ 2 _ (solver_ora k p) (solver_steps k hk p) h.1 h.2 y
end MoulinHelped.Adaptive.OnBytes.Solvers
