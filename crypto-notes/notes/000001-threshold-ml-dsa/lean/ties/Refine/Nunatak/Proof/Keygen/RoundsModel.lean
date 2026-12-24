import Refine.Nunatak.Proof.Keygen.Plan
/-! # The model's side of the rounds: what later states keep, taking a body, and sending -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st st' : State H} {n : ℕ}

theorem role_iff (r : Role) : st.role = r ↔ st.me = st.roles r := Equiv.symm_apply_eq _
theorem roles_ne {a b : Role} (h : a ≠ b) : st.roles a ≠ st.roles b := fun e => h (st.roles.injective e)
theorem role_cases (st : State H) : st.role = 0 ∨ st.role = 1 ∨ st.role = 2 := by
  generalize st.role = r; revert r; decide

/-- The two states have one party, name and keys, and the same bodies of the rounds before n. -/
structure Agree (n : ℕ) (st st' : State H) : Prop where
  me : st'.me = st.me
  roles : st'.roles = st.roles
  sid : st'.sid = st.sid
  keys : st'.keys = st.keys
  got : ∀ r < n, st'.got r = st.got r
theorem Agree.refl (n : ℕ) (st : State H) : Agree n st st := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Agree.keep (h : Agree n st st') {r : ℕ} (l : n ≤ r) (j b) : Agree n st (st'.keep r j b) :=
  ⟨h.me, h.roles, h.sid, h.keys, fun k hk => (Function.update_of_ne (by omega) _ _).trans (h.got k hk)⟩
theorem Agree.stage (h : Agree n st st') (s : ℕ) : Agree n st { st' with stage := s } := ⟨h.me, h.roles, h.sid, h.keys, h.got⟩
theorem Agree.mono (h : Agree n st st') {m : ℕ} (l : m ≤ n) : Agree m st st' :=
  ⟨h.me, h.roles, h.sid, h.keys, fun r hr => h.got r (by omega)⟩
@[simp] theorem keep_me (r j b) : (st.keep r j b).me = st.me := rfl
@[simp] theorem keep_roles (r j b) : (st.keep r j b).roles = st.roles := rfl
@[simp] theorem keep_role (r j b) : (st.keep r j b).role = st.role := rfl
@[simp] theorem keep_sid (r j b) : (st.keep r j b).sid = st.sid := rfl
@[simp] theorem keep_keys (r j b) : (st.keep r j b).keys = st.keys := rfl
@[simp] theorem keep_stage (r j b) : (st.keep r j b).stage = st.stage := rfl
@[simp] theorem keep_others (r j b) : (st.keep r j b).others = st.others := rfl
@[simp] theorem keep_got (r j b) : (st.keep r j b).got r j = some b := by simp [PState.keep]
theorem keep_got_ne {r r' j j'} (b) (h : r' ≠ r ∨ j' ≠ j) : (st.keep r j b).got r' j' = st.got r' j' := by
  by_cases e : r' = r
  · subst e; simp [PState.keep, h.resolve_left (by simp)]
  · simp [PState.keep, e]

namespace Agree
variable (h : Agree n st st')
include h
theorem role : st'.role = st.role := by simp only [PState.role, h.me, h.roles]
theorem body {r : ℕ} (l : r < n) (j) : st'.body r j = st.body r j := by simp only [PState.body, h.got r l]
theorem valuesAt (p) : st'.valuesAt p = st.valuesAt p := by unfold PState.valuesAt; rw [h.sid, h.keys]
theorem values (K) : st'.values K = st.values K := by simp only [PState.values, PState.lacker, h.valuesAt, h.roles]
theorem digits (K) : st'.digits K = st.digits K := by simp only [PState.digits, h.values]
theorem dealtOne : st'.dealtOne = st.dealtOne := by simp only [PState.dealtOne, h.values]
theorem seedPiece (K) : st'.seedPiece K = st.seedPiece K := by simp only [PState.seedPiece, h.values]
theorem dealtTwoAtD : st'.dealtTwoAtD = st.dealtTwoAtD := by simp only [PState.dealtTwoAtD, h.digits, h.dealtOne]
theorem held (K o) : st'.held K o = st.held K o := by simp only [PState.held, h.values]
theorem dOneAtE₁ : st'.dOneAtE₁ = st.dOneAtE₁ := by simp only [PState.dOneAtE₁, h.digits, h.dealtOne, h.seedPiece]
theorem saltOf (p δ) : st'.saltOf p δ = st.saltOf p δ := by simp only [PState.saltOf, h.values]
theorem coinsOf (g) : st'.coinsOf g = st.coinsOf g := by unfold PState.coinsOf; rw [h.sid]
theorem prove (p u l v l' δ x) : st'.prove p u l v l' δ x = st.prove p u l v l' δ x := by
  unfold PState.prove PState.streamOf PState.pvOf; rw [h.sid, h.saltOf, h.values, h.values]
theorem final₁ (p u l g) : st'.final₁ p u l g = st.final₁ p u l g := by
  simp only [PState.final₁, h.coinsOf, PState.streamOf, h.values]
theorem digestsOf (p δ x lv) : st'.digestsOf p δ x lv = st.digestsOf p δ x lv := by unfold PState.digestsOf; rw [h.sid, h.saltOf]
theorem final₂ (p v l δ x lv) : st'.final₂ p v l δ x lv = st.final₂ p v l δ x lv := by
  simp only [PState.final₂, h.coinsOf, h.digestsOf, PState.pvOf, h.values]
theorem rhoPiece (e p) : st'.rhoPiece e p = st.rhoPiece e p := by simp only [PState.rhoPiece, h.valuesAt]
theorem rhoOpening (e p) : st'.rhoOpening e p = st.rhoOpening e p := by
  simp only [PState.rhoOpening, h.rhoPiece, h.valuesAt, h.me]
theorem dealtTwoAtE₂ (l : 3 ≤ n) : st'.dealtTwoAtE₂ = st.dealtTwoAtE₂ := by
  simp only [PState.dealtTwoAtE₂, h.body (show 2 < n by omega), h.roles]
theorem delta {r : Role} (l : (if st.role = 2 then 4 else if st.role = 1 ∧ r = 2 then 5 else 3) ≤ n + 1) (z : r ≠ 0) :
    st'.delta r = st.delta r := by
  have : r = 1 ∨ r = 2 := (by decide : ∀ r : Role, r ≠ 0 → r = 1 ∨ r = 2) r z
  unfold PState.delta
  rw [h.role, h.roles]
  rcases role_cases st with e | e | e <;> rcases this with rfl | rfl <;> simp only [e] at l ⊢ <;>
    simp +decide only [if_true, if_false, h.held, h.dealtOne, h.dealtTwoAtD] at l ⊢
  · rw [h.body (by omega)]
  · rw [h.body (by omega)]
  · rw [h.dealtTwoAtE₂ (by omega)]
theorem piece {p : Party} (l : (if st.role = 2 then 4 else if st.role = 1 ∧ p = st.roles 0 then 5 else 3) ≤ n + 1)
    (z : p ≠ st.me) : st'.piece p = st.piece p := by
  have L : st'.letter p = st.letter p := by simp only [PState.letter, h.roles]
  unfold PState.piece
  rw [L, h.seedPiece]
  split
  · rename_i e
    have d : p = st.roles 0 := by
      rw [← Equiv.symm_apply_eq]; revert e; unfold PState.letter; generalize st.roles.symm p = a; revert a; decide
    unfold PState.pieceCAt
    rw [h.role]
    rcases role_cases st with e | e | e
    · exact absurd (d.trans ((role_iff 0).1 e).symm) z
    · simp only [e, d] at l ⊢
      simp +decide only [if_true, if_false, and_self] at l ⊢
      simp only [h.dOneAtE₁, PState.dTwoAtE₁, h.body (show 3 < n by omega), h.roles, h.digits]
    · simp only [e] at l ⊢
      simp +decide only [if_true, if_false] at l ⊢
      simp only [PState.dOneAtE₂, PState.dTwoAtE₂, h.body (show 2 < n by omega), h.roles, h.digits,
        h.dealtTwoAtE₂ (by omega), h.seedPiece]
  · rfl
theorem myDigests {p : Fin 3} (l : (if p = 2 then 5 else 4) ≤ n + 1) : st'.myDigests p = st.myDigests p := by
  unfold PState.myDigests
  fin_cases p <;> simp +decide only [if_true, if_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at l ⊢
  · simp only [h.role, h.roles, h.body (show 2 < n by omega), h.digestsOf]
  · simp only [h.role, h.roles, h.body (show 2 < n by omega), h.digestsOf]
  · simp only [h.role, h.roles, h.body (show 3 < n by omega), h.digestsOf]
theorem finalAt {p : Fin 3} (l : (if p = 2 then 5 else 4) ≤ n + 1) : finalAt st' p = finalAt st p := by
  have two : 2 < n := by split at l <;> omega
  unfold Keygen.finalAt
  rw [h.role]
  split
  · simp only [PState.dealerFinal₁, h.body two, h.roles, h.final₁, h.dealtOne, h.seedPiece]
  · simp only [PState.dealerFinal₂, h.body (show 3 < n by simp at l; omega), h.roles, h.final₁, h.dealtTwoAtD, h.seedPiece]
  · simp only [PState.firstFinal₀, h.body two, h.roles, h.final₁, h.dealtOne, h.digits]
  · simp only [PState.firstFinal₂, h.body (show 3 < n by simp at l; omega), h.roles, h.final₂, h.digits]
  · simp only [PState.secondFinal₀, h.body two, h.roles, h.final₂, h.digits]
  · simp only [PState.secondFinal₁, h.body two, h.roles, h.final₂, h.digits]
  · rfl
theorem tPiece (l : 4 ≤ n) (A) {p : Party} (z : p ≠ st.me) : st'.tPiece noExt A p = st.tPiece noExt A p := by
  simp only [PState.tPiece, h.piece (by split_ifs <;> omega) z]
theorem ownT (l : 4 ≤ n) (ρ) : ownT H st' ρ = ownT H st ρ := by
  simp only [Keygen.ownT, h.me, h.tPiece l _ (show st.me + 1 ≠ st.me by generalize st.me = a; revert a; decide),
    h.tPiece l _ (show st.me + 2 ≠ st.me by generalize st.me = a; revert a; decide)]
theorem tOpening (l : 4 ≤ n) (A) {p : Party} (z : p ≠ st.me) : st'.tOpening noExt A p = st.tOpening noExt A p := by
  simp only [PState.tOpening, h.tPiece l _ z, h.me, h.valuesAt]
theorem rhoNow (l : (if st.role = 0 then 7 else 8) ≤ n + 1) : st'.rhoNow noExt = st.rhoNow noExt := by
  have b (j : Party) (z : j ≠ st.me) : st'.body (if st.roles.symm j = 0 then 6 else 5) j =
      st.body (if st.roles.symm j = 0 then 6 else 5) j := by
    refine h.body ?_ j
    split
    · rename_i e
      rw [if_neg fun x => z (((Equiv.symm_apply_eq _).1 e).trans ((role_iff 0).1 x).symm)] at l; omega
    · split at l <;> omega
  unfold PState.rhoNow PState.rhoReceived PState.takeRho
  rw [h.me, h.roles]
  simp only [h.valuesAt, h.rhoPiece,
    b _ (show st.me + 1 ≠ st.me by generalize st.me = a; revert a; decide),
    b _ (show st.me + 2 ≠ st.me by generalize st.me = a; revert a; decide)]
end Agree

/-! ## Heads -/

variable (own) in
/-- The heads of a message from the party in role a that carries the final f, as the party in the state st knows them. -/
def heads (st : State H) (a : Role) (f : Option (Fin 3)) : Option Heads :=
  (if a = 0 then some none else (run H own (st.delta a)).map some).bind fun δ =>
    (f.elim (some none) fun p => (run H own (st.myDigests p)).map some).map fun g => (δ, g)
theorem run_headsTo (r j) : run H own (st.headsTo r j) = heads own st st.role (finalOf r st.role (st.roles.symm j)) := by
  unfold PState.headsTo heads
  by_cases e : st.role = 0 <;> cases finalOf r st.role (st.roles.symm j) <;>
    simp [e, Option.map_eq_bind, Function.comp_def, Option.bind_assoc]
theorem run_headsFrom (r j) :
    run H own (headsFrom st r j) = heads own st (st.roles.symm j) (finalOf r (st.roles.symm j) st.role) := by
  unfold headsFrom heads
  dsimp only
  by_cases e : st.roles.symm j = 0 <;> cases finalOf r (st.roles.symm j) st.role <;>
    simp [e, Option.map_eq_bind, Function.comp_def, Option.bind_assoc]
theorem heads_congr {a f} (d : a ≠ 0 → st'.delta a = st.delta a) (g : ∀ p ∈ f, st'.myDigests p = st.myDigests p) :
    heads own st' a f = heads own st a f := by
  unfold heads
  congr 1
  · split
    exacts [rfl, by rw [d ‹_›]]
  · cases f with
    | none => rfl
    | some p => simp only [Option.elim, g p rfl]
theorem finalOf_bound {r a b p} (e : finalOf r a b = some p) : (if p = 2 then 5 else 4) = r + 1 ∧ p ≠ a ∧ (a ≠ b → p ≠ b) := by
  unfold finalOf at e
  split_ifs at e with x y z <;> cases e
  · exact ⟨by simp [x.1], x.2.1.symm, fun _ => x.2.2.symm⟩
  · refine ⟨by simp [y.1], ?_⟩
    simp only [y.1, true_and] at x
    obtain ⟨-, y⟩ := y
    revert a b; decide
  · exact ⟨by simp [z.1], z.2.1.symm, fun _ => z.2.2.symm⟩

/-! ## Taking a body -/

variable (H) in
/-- The body of party j in the input. -/
def bodyAt (st : State H) (P : Party → Bytes) (j : Party) : Body field :=
  (readBody st.roles (st.stage - 1) j st.me (P j)).getD (.rho 0)
variable {P : Party → Bytes} {j : Party}
theorem inbox_eq (s : 3 ≤ st.stage) (j : Party) : inbox H own st P j = if j = st.me then none else
    if bodyLength st.roles (st.stage - 1) j st.me = 0 then none else some (.body ((run H own
      (headsFrom (st.keep (st.stage - 1) j (bodyAt H st P j)) (st.stage - 1) j)).getD (none, none)) (bodyAt H st P j)) := by
  unfold inbox bodyAt
  obtain ⟨k, e⟩ : ∃ k, st.stage - 1 = k + 2 := ⟨st.stage - 3, by omega⟩
  rw [e]; rfl
theorem run_expect (s : 3 ≤ st.stage) (senders : List Party)
    (h : ∀ j ≠ st.me, bodyLength st.roles (st.stage - 1) j st.me ≠ 0 ↔ j ∈ senders) :
    run H own (st.expect (inbox H own st P) senders) = some () := by
  rw [PState.expect, run_need, if_pos]
  intro j z
  rw [inbox_eq s, if_neg z, ← h j z]
  split <;> simp_all
theorem readLevels_fit {p p' : Fin 3} {x lv} (h : readLevels p x = some lv) (e : shape p' = shape p) : LevelsFit p' lv := by
  unfold readLevels at h
  dsimp only at h
  split at h
  · cases h
    intro i k l
    rw [e] at l
    exact if_neg (not_lt.2 l)
  · cases h
theorem bodyAt_fit (st : State H) (P j) : ∀ lv, (bodyAt H st P j).levels = some lv → LevelsFit lv.1 lv.2 := by
  intro lv e
  unfold bodyAt at e
  cases o : readBody st.roles (st.stage - 1) j st.me (P j) with
  | none => rw [o] at e; cases e
  | some b =>
    rw [o] at e
    unfold readBody at o
    split at o <;> (try split_ifs at o) <;>
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
        Option.some.injEq] at o
    all_goals first
      | (subst o; cases e; done)
      | (obtain ⟨_, _, rfl⟩ := o; cases e; done)
      | (obtain ⟨_, _, _, a, rfl⟩ := o; cases e; exact readLevels_fit a rfl)
      | (obtain ⟨_, _, _, a, _, _, rfl⟩ := o; cases e; exact readLevels_fit a rfl)
theorem heads_keep {r : ℕ} (h : Agree r st st') (z : j ≠ st.me) (two : 2 ≤ r) (three : j = st.roles 2 → 3 ≤ r) (b) :
    heads own (st'.keep r j b) (st.roles.symm j) (finalOf r (st.roles.symm j) st.role) =
      heads own (st.keep r j b) (st.roles.symm j) (finalOf r (st.roles.symm j) st.role) := by
  have k : Agree r (st.keep r j b) (st'.keep r j b) :=
    ⟨h.me, h.roles, h.sid, h.keys, fun k hk => ((h.keep le_rfl j b).got k hk).trans (((Agree.refl r st).keep le_rfl j b).got k hk).symm⟩
  refine heads_congr (fun d => ?_) fun p e => k.myDigests (finalOf_bound e).1.le
  have o : st.role ≠ st.roles.symm j := fun e => z (st.roles.symm.injective e).symm
  by_cases e : st.role = 0
  · exact k.delta (by simp [e]; omega) d
  unfold PState.delta
  simp only [keep_role, keep_roles, h.role, h.roles, e, o, or_self, if_false, Equiv.apply_symm_apply]
  congr 1
  by_cases w : (if st.roles.symm j = 1 then 2 else 3) = r
  · rw [w]; simp only [PState.body, keep_got]
  · refine k.body ?_ _
    by_cases y : st.roles.symm j = 1
    · rw [if_pos y] at w ⊢; omega
    · rw [if_neg y] at w ⊢
      have := three ((Equiv.symm_apply_eq _).1 ((by decide : ∀ a : Role, a ≠ 0 → a ≠ 1 → a = 2) _ d y))
      omega
/-- Taking the body of j in round r = stage - 1, after other bodies of that round. -/
theorem run_take {r : ℕ} (s : st.stage = r + 1) (two : 2 ≤ r) (h : Agree r st st') (z : j ≠ st.me)
    (len : bodyLength st.roles r j st.me ≠ 0) : run H own (st'.take r j (inbox H own st P)) =
      (heads own (st.keep r j (bodyAt H st P j)) (st.roles.symm j) (finalOf r (st.roles.symm j) st.role)).map fun _ =>
        (bodyAt H st P j, st'.keep r j (bodyAt H st P j)) := by
  have three : j = st.roles 2 → 3 ≤ r := by
    rintro rfl
    by_contra x
    obtain rfl : r = 2 := by omega
    simp [bodyLength] at len
  have e : st.stage - 1 = r := by omega
  have i := inbox_eq (H := H) (own := own) (P := P) (st := st) (by omega) j
  rw [if_neg z, e, if_neg len, run_headsFrom, keep_roles, keep_role, ← heads_keep h z two three] at i
  rw [← heads_keep h z two three]
  unfold PState.take
  rw [i]
  simp only [run_bind, run_need, if_pos (bodyAt_fit st P j), Option.bind_some, h.roles, h.role]
  unfold heads
  by_cases a : st.roles.symm j = 0 <;> cases finalOf r (st.roles.symm j) st.role <;>
    simp only [a, if_true, if_false, run_bind, run_pure, run_map, run_need, Option.bind_some, Option.elim, Option.map_some,
      Option.getD_some]
  · cases run H own ((st'.keep r j (bodyAt H st P j)).myDigests _) <;> simp
  · cases run H own ((st'.keep r j (bodyAt H st P j)).delta _) <;> simp
  · cases run H own ((st'.keep r j (bodyAt H st P j)).delta _) <;>
      cases run H own ((st'.keep r j (bodyAt H st P j)).myDigests _) <;> simp

/-! ## Sending -/

theorem run_sendWith {r : ℕ} (hd : Party → Heads) (ms : List (Party × Body field))
    (h : ∀ m ∈ ms, run H own (st.headsTo r m.1) = some (hd m.1)) :
    run H own (st.sendWith r ms) = some fun j => (ms.find? (·.1 = j)).map fun m => .body (hd m.1) m.2 := by
  have : run H own (ms.mapM fun m => do pure (m.1, (Msg.body (← st.headsTo r m.1) m.2 : Msg field (kem H)))) =
      some (ms.map fun m => (m.1, .body (hd m.1) m.2)) := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [run_mapM_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), run_bind, h m (List.mem_cons_self ..)]; rfl
  unfold PState.sendWith
  rw [run_bind, this]
  simp only [Option.bind_some, run_pure, List.find?_map, Option.map_map]
  rfl

end Refine.Nunatak.Keygen
