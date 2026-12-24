import Block.Witness.ManyKeys
/-! # Two live keys -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise lines18)
open Middle (fetched fetched_got fixed_bind')
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- The moves of `keygen` after the naming, in the session `sid` and the run `n` of party 0. -/
def keygenAt (sid n : ℕ) : Relay Unit := do
  let (_, v) ← round n (.inl (.keygen com (.keygen sid))) ⟨sid, gen, none, []⟩
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, s) ← round n (.inr x₁) ⟨sid, gen, none, [x₁]⟩
  let sd : LateSeed := ungroup (s .seed)
  vow n (.seed sd) ⟨sid, gen, none, [.seed sd, x₁]⟩
  let (l, o) ← round n (.inr .go) ⟨sid, gen, none, [.go, .committed, .seed sd, x₁]⟩
  let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 (invFun slotsAt (o .opened).2.2)
  vow n x₃ ⟨sid, gen, none, [x₃, .go, .committed, .seed sd, x₁]⟩
  let _ ← go n (.inr (.listed fun j => if j = 0 then (l.map (·.2.2)).getD 0 else 0))
/-- The relay of `Delivers`, and then key generation in session 9. -/
def both (a : Slot) (msg : Bytes) : Relay Unit := do let _ ← relay a msg (seen {1}); keygenAt 9 5
/-- It names a first try of key generation as session 9. It makes a second key in session 0, has a block made under that key in session 1
and signs with it. Then it runs the first try. It stops at the first refused move, missing coin or missing sum, and says whether it
came to the end. -/
def twice (a : Slot) (msg : Bytes) : Adversary (many 2 caps) Bool := fun _ => do
  let _ ← call (Move.ideal (S := many 2 caps) none (.inl (.name 9 gen named0)))
  Option.isSome <$> (Stops.stopping (both a msg)).via toMany
section
variable {S : Scheme τ Oracle Oracle.Answer} (l : Log S)
/-- Party 0 ran key generation in the session `sid` as its run `n`, and noted a key. -/
def Keyed (n sid : ℕ) : Prop := l.Started 0 n (.keygen com (.keygen sid)) ∧ ∃ k, l.Noted 0 n (.key k)
/-- Party 0 answered a request on attempt `a` of the block of session 1 as its run 3. -/
def Answers (a : Slot) : Prop := (∃ h S msg, l.Started 0 3 (.sign ⟨h, S, msg, .attempt 1 a⟩)) ∧ l.Noted 0 3 (.release [])
/-- Party 0 noted nothing in its run `n`. -/
def Blank (n : ℕ) : Prop := ∀ y, ¬ l.Noted 0 n y
end
/-- Both keys are made, on the numbers 0 and 1. The block works on key number 1, and the honest coordinator noted a signature, which it
does only if the signature verifies. The goal ties this signature neither to key number 1 nor to the four rounds. -/
def Live (a : Slot) (w : Config (many 2 caps)) : Prop := (Keyed w.log 5 9 ∧ Ours 0 w.shared.1 9) ∧ (Keyed w.log 0 0 ∧ Ours 1 w.shared.1 0) ∧
  (Answers w.log a ∧ Ours 1 w.shared.1 1) ∧ ∃ σ, w.log.Noted 0 4 (.signature σ)
/-- The relay comes to its end with two live keys. Around each of the two reductions it comes to its end as well, while party 0 of the
game with one key notes nothing in the runs on the other key. So the sums that the relay saw there came from the reduction's own copy. -/
def PlaysBoth : Prop := ∀ a msg,
  0 < (capped _ caps).adv (.random Oracle.law) {1} (fun done w => pure (done = true ∧ Live a w)) (twice a msg) ∧
  0 < (model caps).adv (.random Oracle.law) {1} (fun done r => pure (done = true ∧ Keyed r.log 5 9 ∧ Blank r.log 0 ∧ Blank r.log 3))
    (atKey 0 {1} (twice a msg)) ∧
  0 < (model caps).adv (.random Oracle.law) {1} (fun done r => pure (done = true ∧ Keyed r.log 0 0 ∧ Answers r.log a ∧ Blank r.log 5))
    (atKey 1 {1} (twice a msg))
omit kit in
/-- **Two keys are live, with a block under the second**, at both kits on lines. The chances are shown only to be positive, on the path of
`Delivers` with both keys 0. No resharing is played. -/
def TwoLive : Prop := @PlaysBoth lines18 ∧ @PlaysBoth wide18

/-! ## Key generation in any session -/
section
variable (m : Machine) (sid n : ℕ)
def kmAt (L : List In) : Machine := (fetched m sid false got0).set n (Run.keying sid gen L)
variable {m sid n} (z : Prep × Pair) (B : Board rounds)
theorem kmAt_got (L) : (kmAt m sid n L).got sid false = got0 := by simp [kmAt, Machine.set, fetched_got]
theorem kmAt_step (L x) : (kmAt m sid n L).step 0 n (.inr x) = (kmAt m sid n L).keying 0 n sid gen (x :: L) := by
  simp only [Machine.step, kmAt, set_runs]
theorem kmAt_next (L L') : (kmAt m sid n L).set n (Run.keying sid gen L') = kmAt m sid n L' := set_set ..
theorem j₀ : Run0 table ((fetched m sid false got0).keying 0 n sid gen []) z B =
    Run0 table (kmAt m sid n []).quiet z (B.act bad 0 (.send (Place.at ⟨sid, gen, none, []⟩) 0)).2 := by
  have this (h : Auth) : got0.keying.first true got0.wide (gen.weight Fp 0 • h) = 0 := by
    simp only [got0, Keying.first_total, if_true, zero_add, keying0, Prod.fst_zero, KeyVec.s1_zero]
    exact (congrArg _ (by ext <;> simp)).trans (Field.of_zero _)
  exact run_send 0 (by rw [show (fetched m sid false got0).got sid false = got0 by simp [fetched_got]]; exact this _) _
theorem j₁ : Run0 table ((kmAt m sid n []).step 0 n (.inr (.sums 0 0 0))) z B =
    Run0 table (kmAt m sid n [.sums 0 0 0]).quiet z (B.act bad 0 (.send (Place.at ⟨sid, gen, none, [.sums 0 0 0]⟩) 0)).2 := by
  have : got0.keying.seed = 0 := by
    simp only [got0, Keying.seed_total, keying0, group_zero]; exact Field.of_zero _
  rw [kmAt_step, ← kmAt_next [] [.sums 0 0 0]]; exact run_send 0 (by rw [kmAt_got, this]) _
theorem j₂ : Run0 table ((kmAt m sid n [.sums 0 0 0]).step 0 n (.inr (.seed 0))) z B =
    Run0 table (kmAt m sid n view₂).quiet z (B.act bad 0 (.commit (Place.at ⟨sid, gen, none, view₂⟩) 0)).2 := by
  have : got0.keying.seedCheck true 0 0 = 0 := by simp [got0, Keying.seedCheck_total, keying0]
  rw [kmAt_step, ← kmAt_next [.sums 0 0 0] view₂]; exact run_commit (by rw [kmAt_got]; exact this) _
theorem j₃ (L) : (kmAt m sid n L).step 0 n (.inr .committed) =
    (kmAt m sid n L).given (act (.release (Place.at ⟨sid, gen, none, L⟩))) (kmAt m sid n (.committed :: L)).quiet := by
  rw [kmAt_step, ← kmAt_next L (.committed :: L)]; rfl
theorem j₄ (p : (B.act bad 0 (.passes (Place.at ⟨sid, gen, none, view₂⟩))).1) :
    Run0 table ((kmAt m sid n (.committed :: view₂)).step 0 n (.inr .go)) z B =
      .pure (((some (sid, 0, 0), []), kmAt m sid n (.go :: .committed :: view₂)), z,
      ((B.act bad 0 (.passes (Place.at ⟨sid, gen, none, view₂⟩))).2.act bad 0
        (.send (Place.at ⟨sid, gen, none, .go :: .committed :: view₂⟩) (Field.opened.of (0, bits, slotsAt 0)))).2) := by
  have e : got0.keying.opened true 0 0 = Field.opened.of (0, bits, slotsAt 0) := by
    simp only [got0, Keying.opened_total, X_zero, group_zero, if_true, bits_zero, show keying0.κ = 0 from rfl, image_zero]; rfl
  have l : listing 0 got0.dealt.2 = 0 := funext fun _ => by simp [listing, got0]
  rw [kmAt_step]
  refine (run_passes p).trans ((run_ora ..).trans ((run_ora ..).trans ((run_send (Field.opened.of (0, bits, slotsAt 0)) ?_ _).trans ?_)))
  · simp only [kmAt_got, table, if_true, shift_zero, group_zero, e]
    rw [show Field.opened.of ((fun _ => 0), 0) = 0 from Field.of_zero _, ite_self, add_zero]
  · simp only [kmAt_got, kmAt_next, table, if_true, l]; rfl
theorem j₅ : Run0 table ((kmAt m sid n (.go :: .committed :: view₂)).step 0 n (.inr (.opened 0 bits 0))) z B =
    Run0 table (kmAt m sid n view₅).quiet z (B.act bad 0 (.commit (Place.at ⟨sid, gen, none, view₅⟩) 0)).2 := by
  have this (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) : got0.keying.openedCheck true 0 0 X b t = 0 := by simp [got0, Keying.openedCheck_total, keying0]
  rw [kmAt_step]
  refine (run_ora ..).trans ((run_ora ..).trans ((run_commit (by rw [kmAt_got]; exact this ..) _).trans ?_))
  rw [kmAt_next]
theorem j₆ (p : (B.act bad 0 (.passes (Place.at ⟨sid, gen, none, view₅⟩))).1) :
    Run0 table ((kmAt m sid n (.committed :: view₅)).step 0 n (.inr (.listed fun j => if j = 0 then 0 else 0))) z B =
      .pure (((none, [.key key0]), (kmAt m sid n (.committed :: view₅)).store n sid ⟨hold0, false, 0, dqOf 0 0⟩), z,
        (B.act bad 0 (.passes (Place.at ⟨sid, gen, none, view₅⟩))).2) := by
  have ok : Accepted bits 0 ∧ Conforms com (table (.weights (label sid) 0)) 0 (dqOf 0 0) fun j => if j = 0 then 0 else 0 :=
    ⟨⟨rfl, rfl, fun _ => by simp [q]⟩, fun j => ⟨0, by simp, by simp [weigh, dq_zero], by simp⟩⟩
  rw [kmAt_step]
  exact (run_passes p).trans ((run_ora ..).trans ((congrArg (Run0 table · z _) (if_pos ok)).trans rfl))
end
theorem Stops.sure_keygenAt {cmd c sid n notes m b B} (one : One cmd) (h₀ : cmd n = .keygen com (.keygen sid)) (A : At cmd c n notes m b B)
    (may : b.may bad 0 sid gen false = some named0) (new : b.drawn sid = none) (F : Fresh B (16 * sid)) :
    Sure table (keygenAt sid n) c fun _ c' => Told cmd c'.log (n + 1) ((n, .key key0) :: notes) := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .conv = 0 ∧ (0 : Val) .seed = 0 := ⟨rfl, rfl, rfl⟩
  have pair (L) : Pair01 ⟨sid, gen, none, L⟩ := ⟨rfl, Finset.Subset.rfl⟩
  refine .bind ((sure_round (o := none) (l := []) (m' := kmAt m sid n []) (v := 0) one A (.inr ⟨h₀ ▸ rfl, rfl, rfl⟩) (pair _) F rfl
    (mem_fetch may new (mem_map keying0 zero_keying rfl) (by rw [deliver0]; exact mem_of_eq (j₀ ..)))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, Prod.fst_zero, Prod.snd_zero]
  refine .bind ((sure_round one A (.inl ⟨rfl, rfl⟩) (pair _) F rfl (mem_of_eq (j₁ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, ungroup_zero]
  refine .bind ((sure_vow one A (pair _) F rfl rfl (j₂ ..) (j₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((sure_round one A (.inl ⟨rfl, rfl⟩) (pair _) (F.mono (j' := 16 * sid + 4) (by omega)) rfl (mem_of_eq (j₄ _ _ p))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [Field.of_self, ungroup_zero, leftInverse_invFun slotsAt_injective 0]
  refine .bind ((sure_vow one A (pair _) F rfl rfl (j₅ ..) (j₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  exact .bind ((sure_go one A (.inl ⟨rfl, rfl⟩) (mem_of_eq (j₆ _ _ p))).mono fun _ _ ⟨_, A⟩ => .pure A.told)

/-! ## The first try stays as it was named while the relay works on the second key -/
theorem mem_of_half {α β : Type} {T : α → β → Prop} {p : Ora α} {p' : Ora β} (s : Half T p p') {a} (m : a ∈ (fixed table p).support) :
    ∃ b ∈ (fixed table p').support, T a b := by
  have h := (s (fun a' => .ret (a' = a)) (fun b => .ret (T a b)) fun _ _ t => .ret fun e => e ▸ t).pr (.fixed table)
  simp only [Env.Pr, Env.law_fixed] at h
  have pos : fixed table (p.bind fun a' => .ret (a' = a)) True ≠ 0 := mem_then a m (mem_true rfl)
  have := (ENNReal.toReal_pos_iff.1 ((ENNReal.toReal_pos pos (PMF.apply_ne_top _ _)).trans_le h)).1.ne'
  obtain ⟨b, hb, t⟩ := (PMF.mem_support_bind_iff ..).1 (fixed_bind' table p' (fun b => .ret (T a b)) ▸ this :)
  exact ⟨b, hb, of_eq_true ((PMF.mem_support_pure_iff ..).1 t).symm⟩
abbrev Duo := Cfg 2 caps
abbrev serves (x : Move (scheme caps)) (w : Duo) : Ora (x.Reply × Duo) := (toMany x).serve (capped _ caps).answer w
def named9 : Prep := accept .empty 9 gen named0
structure Frame (w : Duo) : Prop where
  prep : PrepCell 9 named9 w.shared.1.1
  board : BoardCell 9 (.init _) w.shared.2
  number : w.shared.1.2.number 9 = 0
  key : w.shared.1.2.key = [0, 0]
variable {w : Duo} {r : Config (scheme caps)}
theorem frame_move (H : Along (g := 1) bad (· = 9) w r) (F : Frame w) (x) (l : Off x = false) :
    Sim (fun a b => a = b ∧ Frame a.2) (serves x w) (serves x w) := by
  obtain ⟨avoid, l⟩ := not_or.1 (of_decide_eq_false l)
  have leaves {ι : Type} {p : Ora (ι × Duo)} (h : Leaves (fun a => Frame a.2) p) : Sim (fun a b => a = b ∧ Frame a.2) p p := (Sim.refl p).leaves h
  rcases x with _ | ⟨i, n, x⟩ | _ | ⟨c, y⟩ <;> simp only [serves, toMany, serve_call]
  · exact leaves fun _ => F
  · by_cases h : Guard w i n x
    swap; · rw [show (capped (many 2 caps) caps).answer (.step i n x) w = pure (none, w) from if_neg h]; exact .ret ⟨rfl, F⟩
    obtain ⟨s, R, hs⟩ := H.tidy.choose h.2.2 l
    have out : s ≠ some 9 := fun e => by
      obtain ⟨c, rfl | a, sc⟩ := hs 9 e
      exacts [avoid ⟨9, sc, rfl⟩, H.started _ _ _ _ a sc rfl]
    rw [many_step H.tidy.corrupt h l]
    refine .draw _ fun _ => Sim.surely (T := fun a _ => Frame a.2) ((step_sim (D' := all 2 caps bad) (m' := w.state i) (w' := w.shared) H.tidy R
      ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, rfl, fun _ _ => .refl, fun _ _ => .refl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩).map
      (f' := fun _ => ()) fun ρ ρ' ⟨d, _⟩ => ⟨F.prep.trans (d.moved.prep 9 out), F.board.trans (d.moved.board 9 out),
        (d.number (.inl out)).trans F.number, d.key.trans F.key⟩) fun _ _ => id
  · rw [Model.answer, if_neg fun e => e.1]; exact .ret ⟨rfl, F⟩
  · by_cases h : ∀ i ∈ c, bad i
    swap; · rw [ideal_no H.tidy.corrupt h]; exact .ret ⟨rfl, F⟩
    have go {v z} (a : (many 2 caps).ideal bad c y w.shared = pure (v, z)) (k : Frame ⟨w.log, w.state, z⟩) :
        Sim (fun a b => a = b ∧ Frame a.2) ((capped (many 2 caps) caps).answer (.ideal c y) w) ((capped (many 2 caps) caps).answer (.ideal c y) w) := by
      rw [ideal_yes H.tidy.corrupt h a]; exact .ret ⟨rfl, k⟩
    rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | a | a | _ | ⟨i, σ, p⟩
    · have ne : 9 ≠ sid := fun e => avoid (.inl e.symm)
      refine go (v := ()) (z := ((all 2 caps bad).name sid t N w.shared.1, w.shared.2)) rfl ⟨F.prep.trans ?_, F.board, ?_, ?_⟩ <;>
        simp only [all, nameUpTo_eq] <;> split_ifs
      exacts [⟨update_of_ne ne .., rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => rfl⟩, .refl, (update_of_ne ne ..).trans F.number, F.number,
        F.key, F.key]
    · cases c with
      | none => exact go rfl F
      | some i =>
        refine go (v := none) (z := w.shared) ?_ F
        have : w.shared.1.1.may bad i sid t new = none := by
          unfold Prep.may; cases w.shared.1.1.named sid; exacts [rfl, if_neg fun a => a.2.1 (h i rfl)]
        show _ <$> (w.shared.1.1.may bad i sid t new).elim _ _ = _
        rw [this]; rfl
    · refine go (v := ()) (z := w.shared) ?_ F
      show Prog.ret ((), (if ∃ j ∈ c, ¬ bad j then _ else _, _), _) = _
      rw [if_neg fun ⟨j, a, b⟩ => b (h j a)]; rfl
    · rw [Model.answer, H.tidy.corrupt, if_pos h]
      refine leaves ?_
      show Leaves _ (_ <$> _ <$> (if w.shared.1.1.Tosses caps sid then _ else _))
      split_ifs
      exacts [fun k => ⟨F.prep.trans (toss_frame avoid), F.board, F.number, F.key⟩, F]
    · cases c; exacts [go rfl F, go (congrArg pure (if_pos (h _ rfl))) F]
    · exact go rfl F
    · exact go rfl F
    · exact go rfl ⟨F.prep, F.board.trans (same_cells ..), F.number, F.key⟩
    · exact go rfl ⟨F.prep, F.board.trans (same_cells ..), F.number, F.key⟩
theorem framed {α : Type} (p : Relay α) (avoid : p.Calls Off 0) (H : Along (g := 1) bad (· = 9) w r) (F : Frame w) :
    Sim (fun a b => a.1 = b.1 ∧ Along (g := 1) bad (· = 9) a.2 b.2 ∧ Frame a.2) (p.serve serves w) (p.serve (model caps).answer r) :=
  Sim.serve (Rel := fun w r => Along (g := 1) bad (· = 9) w r ∧ Frame w) (fun x w r l ⟨H, F⟩ => by
    have := along H (call x) (Prog.Calls.call_zero (o := Off) l 0).law
    rw [serve_via, serve_call, serve_call] at this
    exact (this.also (frame_move H F x l)).mono fun _ _ t => ⟨t.1.1, t.1.2, t.2⟩) p avoid ⟨H, F⟩

/-! ## The first try runs as in a game with one key -/
def Here : Move (scheme caps) → Prop
  | .step i n x => i = 0 ∧ n = 5 ∧ ∀ c, x = .inl c → c = .keygen com (.keygen 9)
  | .ideal none (.inr (.inr (.sum a))) => a.1.sid = 9
  | .ideal none (.inr (.inr (.offer ..))) => True
  | _ => False
structure Beside (w : Duo) (r : Config (scheme caps)) : Prop where
  tied : ∃ u r', Tied bad 0 w u r'
  log : Agree w.log r.log
  near : Near (· = 9) w r.state r.shared
  run : (r.state 0).runs 5 = (w.state 0).runs 5
  key : w.shared.1.2.key = [0, 0]
  rkey : r.shared.1.2 = 0
  named : w.shared.1.1.named 9 = some (gen, named0)
  started : ∀ c, w.log.Started 0 5 c → session c = some 9
  ours : Ours 0 w.shared.1 9 ∧ Ours 1 w.shared.1 0 ∧ Ours 1 w.shared.1 1
theorem beside_move (H : Beside w r) (x) (l : Here x) : Sim (fun a b => a.1 = b.1 ∧ Beside a.2 b.2) (serves x w) ((model caps).answer x r) := by
  obtain ⟨u, r', T⟩ := H.tied
  have cr : r.log.Corrupt = bad := H.log.corrupt ▸ T.tidy.corrupt
  have keep (y) {ι : Type} {q : Ora (ι × Config (scheme caps))} {f : y.Reply → ι} (s : Sim (fun a b => f a.1 = b.1 ∧ ((∃ u r', Tied bad 0 a.2 u r') → Beside a.2 b.2))
      ((capped _ caps).answer y w) q) : Sim (fun a b => f a.1 = b.1 ∧ Beside a.2 b.2) ((capped _ caps).answer y w) q :=
    (s.also ((move T y).surely fun _ _ t => ⟨_, _, t.2⟩)).mono fun _ _ t => ⟨t.1.1, t.1.2 t.2⟩
  rcases x with _ | ⟨i, n, x⟩ | _ | ⟨_ | _, _ | _ | a | _ | _ | ⟨i, σ, p⟩⟩ <;> try exact l.elim
  all_goals simp only [serves, toMany, serve_call]
  · obtain ⟨rfl, rfl, l⟩ := l
    have gu : (¬ r.log.Corrupt 0 ∧ (model caps).allows r.log 0 5 x ∧ (x.isLeft → ∀ c, ¬ r.log.Started 0 5 c)) ↔ Guard w 0 5 x := by
      simp only [Guard, model, capped, H.log.corrupt, H.log.started]
    by_cases h : Guard w 0 5 x
    swap
    · rw [show (capped (many 2 caps) caps).answer (.step 0 5 x) w = pure (none, w) from if_neg h,
        show (model caps).answer (.step 0 5 x) r = pure (none, r) from if_neg (gu.not.2 h)]
      exact .ret ⟨rfl, H⟩
    have ok : ¬ Astray x := fun ⟨_, _, e, _⟩ => nomatch l _ e
    obtain ⟨s, R, hs⟩ := T.tidy.choose h.2.2 ok
    have nine (o) (e : s = some o) : o = 9 := by
      obtain ⟨c, a | a, sc⟩ := hs o e
      exacts [by cases l c a; exact (Option.some.inj sc).symm, Option.some.inj (sc.symm.trans (H.started c a))]
    have M : Meets (all 2 caps bad) (Many.one caps bad) s 5 (w.state 0) (r.state 0) w.shared r.shared := by
      refine ⟨fun o e => H.near.part 0 o (nine o e), fun sid t N o e nm ot => ?_, H.run, fun o e => H.near.prep o (nine o e),
        fun o e => H.near.board o (nine o e), H.near.offer, H.near.leave, fun o t N _ _ _ _ => H.rkey.trans ?_⟩
      · cases nine _ e; cases H.named.symm.trans nm; cases ot
      · simp only [all, H.key]
        rcases w.shared.1.2.number (t.old.getD o) with _ | _ | _ <;> rfl
    refine keep (.step 0 5 x) (f := id) ?_
    rw [many_step T.tidy.corrupt h ok, one_step cr (gu.2 h)]
    refine .draw _ fun _ => (step_sim T.tidy R M).map fun ρ ρ' ⟨d, E, I⟩ => ⟨congrArg some E.1, fun T => ⟨T, ?_, H.near.step E.2.1 I, ?_,
      d.key.trans H.key, ?_, (congrFun d.moved.named 9).trans H.named, fun c a => ?_, d.ours.2 H.ours.1, d.ours.2 H.ours.2.1, d.ours.2 H.ours.2.2⟩⟩
    · refine ⟨rfl, rfl, corrupt_add.trans (H.log.corrupt.trans corrupt_add.symm), ?_, ?_⟩
      · funext j k c; simp only [next, started_add, H.log.started]
      · funext j k c; simp only [next, noted_add, H.log.noted, E.1]
    · rw [next_self]; simp only [update_self]; exact E.2.1.run
    · exact (I.drew.elim (·.2.1) fun ⟨_, _, _, _, _, _, _, _, _, y⟩ => y).trans H.rkey
    · rcases started_add.1 a with b | ⟨-, -, b⟩
      exacts [H.started c b, by rw [l c b]; rfl]
  · rw [ideal_yes (c := none) T.tidy.corrupt nofun rfl, model, ideal_yes (c := none) cr nofun rfl]
    exact .ret ⟨congrArg some ((H.near.board _ l).look rfl).symm, H⟩
  · refine keep (.ideal none (.inr (.inr (.offer i σ p)))) (f := id) ?_
    rw [ideal_yes (c := none) T.tidy.corrupt nofun rfl, model, ideal_yes (c := none) cr nofun rfl]
    exact .ret ⟨rfl, fun T => { H with
      tied := T
      near := ⟨H.near.part, H.near.prep, fun o e => (same_cells ..).symm.trans ((H.near.board o e).trans (same_cells ..)),
        by simp only [Board.look, H.near.offer], by simp only [Board.look, H.near.leave]⟩ }⟩
theorem calls_stopping {α : Type} {o : Move (scheme caps) → Bool} {p : Relay α} (h : p.Calls o 0) : (Stops.stopping p).Calls o 0 := by
  induction p with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => Prog.Calls.ite trivial (by simpa only [Nat.zero_sub] using ih r (by simpa only [Nat.zero_sub] using h.2 r))⟩
theorem here_keygen : (keygenAt 9 5).Calls (¬ Here ·) 0 := by
  have m {y : Move (scheme caps)} (h : Here y) : (call y : Relay _).Calls (¬ Here ·) 0 := .call_zero (o := (¬ Here ·)) (decide_eq_false (not_not.2 h)) 0
  have g (y) : (go 5 (.inr y)).Calls (¬ Here ·) 0 := (m (by exact ⟨rfl, rfl, nofun⟩)).map
  have rd {y L} (h : (go 5 y).Calls (¬ Here ·) 0) : (round 5 y ⟨9, gen, none, L⟩).Calls (¬ Here ·) 0 :=
    .bind h fun _ => .bind (m (by exact rfl)) fun _ => .pure _ 0
  have v {y p} : (vow 5 y p).Calls (¬ Here ·) 0 := .bind (g _) fun _ => .bind (m (by exact trivial)) fun _ => .bind (g _) fun _ => .pure _ 0
  exact .bind (rd (m (by exact ⟨rfl, rfl, fun _ e => (Sum.inl.inj e).symm⟩)).map) fun _ => .bind (rd (g _)) fun _ => .bind v fun _ => .bind (rd (g _)) fun _ =>
    .bind v fun _ => .bind (g _) fun _ => .pure _ 0

/-! ## The path -/
theorem second_phase [Path] {msg k} (H : Along (g := 1) bad (· = 9) w r) (F : Frame w)
    (T : Told (cmd msg) r.log 5 [(4, .signature (sig0 k)), (3, .release []), (1, .token ()), (0, .key key0)]) :
    ∃ y ∈ (fixed table ((Stops.stopping (keygenAt 9 5)).serve serves w)).support, y.1.isSome = true ∧ Live a₀ y.2 := by
  have ours {n y o} (nt : (n, y) ∈ [(4, Note.signature (τ := τ) (sig0 k)), (3, .release []), (1, .token ()), (0, .key key0)]) (lt : n < 5)
      (sc : session (cmd msg n) = some o) (ne : o ≠ 9) : Ours 1 w.shared.1 o := by
    obtain ⟨c, st, d, -⟩ := H.tidy.noted 0 n y (H.log.noted ▸ (T.noted ..).2 ⟨rfl, nt⟩)
    obtain rfl := ((T.started ..).1 (H.log.started ▸ st)).2.2
    exact H.number o ne (.inl (d o sc)) ▸ H.tidy.rooted o (d o sc)
  have nm : w.shared.1.1.named 9 = some (gen, named0) := F.prep.named.trans (by simp [named9, accept])
  let cmd' := update (cmd msg) 5 (.keygen com (.keygen 9))
  let r₂ : Config (scheme caps) := ⟨r.log, w.state, (named9, 0), { Board.init _ with offer := w.shared.2.offer, leave := w.shared.2.leave }⟩
  have B : Beside w r₂ := ⟨H.tied, H.log, ⟨fun _ _ _ => rfl, fun _ e => e ▸ F.prep.symm, fun _ e => e ▸ F.board.symm.trans (same_cells ..), rfl, rfl⟩,
    rfl, F.key, rfl, nm, fun c st => absurd ((T.started ..).1 (H.log.started ▸ st)).2.1 (by decide),
    .born nm F.number, ours (n := 0) (y := .key key0) (by simp) (by decide) rfl (by decide), ours (n := 3) (y := .release []) (by simp) (by decide) rfl (by decide)⟩
  have one' : One cmd' := (one msg).anti fun x ⟨n, h, S, m, e⟩ => by
    by_cases c : n = 5
    · subst c; exact nomatch (update_self ..).symm.trans e
    · exact ⟨n, h, S, m, (update_of_ne c ..).symm.trans e⟩
  have A : At cmd' r₂ 5 _ (w.state 0) named9 r₂.shared.2 := ⟨⟨T.corrupt, fun i n c => (T.started i n c).trans
    (and_congr_right' (and_congr_right fun h => by rw [show cmd' n = cmd msg n from update_of_ne h.ne ..])), T.noted⟩, rfl, rfl⟩
  obtain ⟨y, hy, _, e, T'⟩ := Stops.sure_keygenAt one' (update_self ..) A
    (by simp [Prep.may, named9, accept, Prep.empty, bad, Task.S, com]) rfl fun _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩
  obtain ⟨x, hx, e', B'⟩ := mem_of_half (Sim.serve (Rel := Beside) (L := (¬ Here ·))
    (fun x _ _ l H => beside_move H x (not_not.1 (of_decide_eq_false l))) _ (calls_stopping here_keygen) B).2 hy
  have st (n) (h : n < 6) : x.2.log.Started 0 n (cmd' n) := B'.log.started ▸ (T'.started ..).2 ⟨rfl, h, rfl⟩
  have nt (n y) (h) : x.2.log.Noted 0 n y := B'.log.noted ▸ (T'.noted 0 n y).2 ⟨rfl, h⟩
  exact ⟨x, hx, by rw [e', e]; rfl, ⟨⟨st 5 (by decide), _, nt 5 (.key key0) (by simp)⟩, B'.ours.1⟩,
    ⟨⟨st 0 (by decide), _, nt 0 (.key key0) (by simp)⟩, B'.ours.2.1⟩,
    ⟨⟨⟨_, _, _, st 3 (by decide)⟩, nt 3 _ (by simp)⟩, B'.ours.2.2⟩, _, nt 4 (.signature (sig0 k)) (by simp)⟩
theorem reaches [Path] (zero : Vanishes Path.k) (msg) :
    ∃ y ∈ (fixed table ((capped _ caps).play {1} (twice a₀ msg))).support, y.1 = true ∧ Live a₀ y.2 := by
  have eb : (· ∈ ({1} : Finset ℕ)) = bad := funext fun _ => propext Finset.mem_singleton
  let w₀ : Duo := ⟨(first {1} [0, 0] : Duo).log, fun _ => .init, (named9, ⟨[0, 0], update 0 9 0⟩), .init _⟩
  let r₀ : Config (scheme caps) := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩
  have T := ((tied_first (G := 2) (Q := caps) (g := 0) (C := {1}) (k := [0, 0]) fun _ _ => rfl).renumber (sid := 9) rfl 0).accept
    (t := gen) (N := named0) rfl (eb ▸ fit) (show 1 ≤ 2 by decide) (update_self ..) nofun
  rw [eb] at T
  have H : Along (g := 1) bad (· = 9) w₀ r₀ := by
    refine ⟨⟨_, _, T⟩, ⟨rfl, rfl, by funext; simp [w₀, r₀, first, Log.Corrupt], by funext; simp [w₀, r₀, first, Log.Started],
      by funext; simp [w₀, r₀, first, Log.Noted]⟩, ⟨fun _ _ _ => rfl, fun o h => ⟨(update_of_ne h ..).symm, rfl, fun _ _ => .rfl, fun _ _ => .rfl,
      fun _ _ => rfl⟩, fun _ _ => .refl, rfl, rfl⟩, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, fun o h e => ?_,
      by simp [w₀, first, Log.Started], fun o t N _ h e => ?_, rfl⟩
    · exact e.elim (· rfl |>.elim) fun ⟨_, _, e⟩ => nomatch (update_of_ne h ..).symm.trans e
    · exact nomatch (update_of_ne h ..).symm.trans e
  have A : At (cmd msg) r₀ 0 [] .init .empty (.init _) :=
    ⟨⟨funext fun i => by simp [r₀, Log.Corrupt, bad], fun _ _ _ => by simp [r₀, Log.Started], fun _ _ _ => by simp [r₀, Log.Noted]⟩, rfl, rfl⟩
  obtain ⟨y, hy, a, e, k, T₁⟩ : Stops.Sure table (relay a₀ msg (seen {1})) r₀ fun _ c => ∃ k, Told (cmd msg) c.log 5
      [(4, .signature (sig0 k)), (3, .release []), (1, .token ()), (0, .key key0)] := by
    refine .bind ((Stops.sure_keygen (one msg) rfl A).mono ?_)
    rintro _ c ⟨rfl, B, F, A⟩
    exact .bind ((Stops.sure_sign zero F A).mono fun _ c h => .pure h.1)
  obtain ⟨x, hx, e', H₁, F₁⟩ := mem_of_half (framed _ (calls_stopping (p := relay a₀ msg (seen {1}))
    (.bind off_keygen fun _ => .bind (off_sign ..) fun _ => .pure _ 0)) H ⟨.refl, .refl, by simp [w₀], rfl⟩).2 hy
  obtain ⟨z, hz, done, live⟩ := second_phase H₁ F₁ T₁
  refine ⟨(z.1.isSome, z.2), ?_, done, live⟩
  obtain ⟨κ, hκ, eκ⟩ : ∃ κ ∈ (each 2 fun _ => Stock.key).support, List.ofFn κ = [0, 0] :=
    ⟨_, mem_bind 0 zero_key (mem_bind _ (mem_bind 0 zero_key (mem_bind _ (mem_pure _) (mem_pure _))) (mem_pure _)), rfl⟩
  rw [many_play]
  refine (PMF.mem_support_bind_iff ..).2 ⟨κ, hκ, ?_⟩
  beta_reduce
  rw [eκ, twice, serve_seq, serve_call, ideal_yes (c := none) (tidy_first _).corrupt (by simp)
    (v := ((), (all 2 caps (· ∈ ({1} : Finset ℕ))).name 9 gen named0 (.empty, ⟨[0, 0], 0⟩), .init _)) rfl, pure_bind]
  simp only [all, nameUpTo_eq]
  rw [if_pos ⟨rfl, eb ▸ fit, show ((0, 0, 0) + (1, 0, 0) : ℕ × ℕ × ℕ) ≤ (2, 0, 1) by decide, trivial, trivial⟩,
    if_pos (show Prep.empty.named 9 = none from rfl), serve_map, serve_via, both, Stops.stopping_bind, serve_seq, map_eq_pure_bind]
  exact mem_then z (mem_then x hx (by rw [e', e]; exact hz)) (mem_pure _)
theorem pos_of {p : Ora Prop} (h : True ∈ (fixed table p).support) : 0 < (Env.random Oracle.law).Pr p := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  exact mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) h _ nofun
theorem plays_both {k : kit.Pub} (zero : Vanishes k) : PlaysBoth := fun a msg => by
  obtain ⟨y, hy, done, live⟩ := @reaches kit ⟨a, k⟩ zero msg
  have guess (g : Fin 2) (P : Config (scheme caps) → Prop) (h : ∀ u r, Tied (· ∈ ({1} : Finset ℕ)) g y.2 u r → P r) :
      0 < (model caps).adv (.random Oracle.law) {1} (fun done r => pure (done = true ∧ P r)) (atKey g {1} (twice a msg)) := by
    obtain ⟨x, hx, e, u, H⟩ := mem_of_half (plays g _).1 hy
    exact pos_of (mem_then x hx (mem_true ⟨e ▸ done, h u _ H⟩))
  obtain ⟨⟨k9, o9⟩, ⟨k0, o0⟩, ⟨⟨⟨h, S, m, s1⟩, n1⟩, o1⟩, -⟩ := id live
  have kept {g n sid u r} (H : Tied (· ∈ ({1} : Finset ℕ)) g y.2 u r) (kd : Keyed y.2.log n sid) (o : Ours g y.2.shared.1 sid) : Keyed r.log n sid :=
    let ⟨κ, nt⟩ := kd.2; have := (H.back 0 n _ sid kd.1 rfl (Ours.free o)).2 _ nt; ⟨this.1, κ, this.2⟩
  have blank {g j n c sid u r} (H : Tied (· ∈ ({1} : Finset ℕ)) g y.2 u r) (st : y.2.log.Started 0 n c) (sc : session c = some sid)
      (o : Ours j y.2.shared.1 sid) (ne : g ≠ j) : Blank r.log n := fun z nt => by
    obtain ⟨c', sid', st', sc', o'⟩ := H.rours _ _ _ nt
    cases H.tidy.once _ _ _ _ st st'
    cases sc.symm.trans sc'
    exact ne (Ours.unique o' o)
  exact ⟨pos_of (mem_then y hy (mem_true ⟨done, live⟩)),
    guess 0 _ fun u r H => ⟨kept H k9 o9, blank H k0.1 rfl o0 (by decide), blank H s1 rfl o1 (by decide)⟩,
    guess 1 _ fun u r H => have := (H.back 0 3 _ 1 s1 rfl (Ours.free o1)).2 _ n1
      ⟨kept H k0 o0, ⟨⟨_, _, _, this.1⟩, this.2⟩, blank H k9.1 rfl o9 (by decide)⟩⟩
omit kit in
theorem twoLive : TwoLive := ⟨@plays_both lines18 _ vanishes18, @plays_both wide18 _ vanishesWide⟩
end Block.Witness
