import RobustTables.Proof.Ahead.Pairs.Fixed

/-! # Statements ahead of the message stay true -/
noncomputable section
namespace RobustTables.Pairs
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {F F' : X.Front} {B B' : Book p} {V V' : Vault p} {j : p.Party} {ε : ℝ}

/-- Fixed functions in place of all oracles. -/
abbrev All (X : Firm p) := (z : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) → Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val z
/-- The attempt of a statement. -/
def attemptOf : X.Fore → Name | .sums a .. => a | .keys a _ => a
variable (C') in
/-- Named items are made, a batch past its lock is named, and each statement on sent values is true. -/
structure Before (g : All X) (F : X.Front) (B : Book p) (V : Vault p) : Prop where
  names : ∀ y, F.names (some y) ≠ none → y ∈ B.made
  staged : ∀ j b, F.stage j b = .fresh ∨ F.stage j b = .gone ∨ ∀ y ∈ X.items b, F.names (some y) ≠ none
  told : ∀ j, ∀ c ∈ F.told j, F.names (some (.attempt (attemptOf c))) ≠ none ∧ fixed g (c.holds C' F V j) = pure True
variable {g : All X}
theorem Before.first : Before C' g {} {} {} := ⟨fun _ e => (e rfl).elim, fun _ _ => .inl rfl, nofun⟩
theorem fore_stay (c : X.Fore) (a : F'.names (some (.attempt (attemptOf c))) = F.names (some (.attempt (attemptOf c))))
    (b : F'.points (attemptOf c) = F.points (attemptOf c)) (d : V'.nonces (attemptOf c) = V.nonces (attemptOf c)) :
    c.holds C' F' V' j = c.holds C' F V j := by
  cases c <;> simp only [attemptOf] at a b d <;> simp only [Fore.holds, trueSums, Front.at', a, b, d]
/-- The book and the vault grow. -/
theorem Before.grow (h : Before C' g F B V) (m : B.made ⊆ B'.made) (n : ∀ a, .attempt a ∈ B.made → V'.nonces a = V.nonces a) : Before C' g F B' V' :=
  ⟨fun y e => m (h.names y e), h.staged, fun j c e => ⟨(h.told j c e).1, by
    rw [fore_stay c rfl rfl (n _ (h.names _ (h.told j c e).1))]; exact (h.told j c e).2⟩⟩
/-- Stages move, and names, points and statements stay. -/
theorem Before.stages (h : Before C' g F B V) (a : F'.names = F.names) (b : F'.points = F.points) (c : F'.told = F.told)
    (d : ∀ j n, F'.stage j n = F.stage j n ∨ F'.stage j n = .gone ∨ ∀ y ∈ X.items n, F.names (some y) ≠ none) : Before C' g F' B V := by
  refine ⟨a ▸ h.names, fun j n => ?_, fun j x e => ?_⟩
  · rw [a]; rcases d j n with e | e
    exacts [e ▸ h.staged j n, .inr e]
  · rw [c] at e; rw [a, fore_stay (F := F) (V := V) x (by rw [a]) (by rw [b]) rfl]; exact h.told j x e
theorem move_stage (F : X.Front) (j b s l n) : (F.move j b s).stage l n = if l = j ∧ n = b then s else F.stage l n := by
  by_cases e : l = j <;> simp [Front.move, e, update_apply]
theorem Before.moves (h : Before C' g F B V) {b s} (a : F'.names = F.names) (b' : F'.points = F.points) (c : F'.told = F.told)
    (d : F'.stage = (F.move j b s).stage) (e : s = .gone ∨ ∀ y ∈ X.items b, F.names (some y) ≠ none) : Before C' g F' B V :=
  h.stages a b' c fun l n => by
    rw [d, move_stage]; split_ifs with u
    exacts [.inr (u.2 ▸ e), .inl rfl]
theorem Before.named (h : Before C' g F B V) {b} (a : F.stage j b ≠ .fresh) (c : F.stage j b ≠ .gone) : ∀ y ∈ X.items b, F.names (some y) ≠ none :=
  ((h.staged j b).resolve_left a).resolve_left c
theorem Before.note (h : Before C' g F B V) {made} (m : made ⊆ B.made) (x : X.Move) : Before C' g (F.note made x) B V := by
  cases x with
  | name y n k =>
    simp only [Front.note]; split_ifs with e
    swap
    · exact h
    have old {z} (u : F.names z ≠ none) : update F.names y (some n) z = F.names z := update_of_ne (by rintro rfl; exact u e.1) ..
    refine ⟨fun z u => ?_, fun j b => (h.staged j b).imp_right (Or.imp_right fun a z u => (old (a z u)).trans_ne (a z u)), fun j c u => ?_⟩
    · by_cases w : some z = y
      · exact m (e.2 z w.symm)
      · exact h.names z fun c => u ((update_of_ne w ..).trans c)
    · have a := h.told j c u
      exact ⟨(old a.1).trans_ne a.1, (congrArg (fixed g) (fore_stay (F := F) (V := V) c (old a.1) (if_neg (by rintro rfl; exact a.1 e.1)) rfl)).trans a.2⟩
  | spoil b => simp only [Front.note]; split_ifs; exacts [h, h.stages rfl rfl rfl fun _ _ => .inl rfl]
  | ready j b =>
    simp only [Front.note]; split_ifs with e
    exacts [h.moves rfl rfl rfl rfl (.inr (h.named (j := j) (by simp [e.1]) (by simp [e.1]))), h]
  | pass j b K =>
    simp only [Front.note]; split_ifs with e
    exacts [h.moves rfl rfl rfl rfl (.inr (h.named (j := j) (by simp [e.1]) (by simp [e.1]))), h]
  | dismiss j b => exact h.moves rfl rfl rfl rfl (.inl rfl)
  | late x =>
    cases x with
    | call x named =>
      cases x with
      | restart j =>
        refine h.stages rfl rfl rfl fun l n => ?_
        by_cases e : l = j
        · subst e; simp only [Front.note, update_self]; split_ifs with u
          exacts [.inl u.symm, .inr (.inl rfl)]
        · exact .inl (congrFun (update_of_ne e ..) n)
      | _ => exact h
    | _ => exact h
  | _ => exact h
/-- An audited attempt is named. -/
theorem Before.audits (h : Before C' g F B V) (ok : X.Ok ε) {a} (e : F.Audits j a) : F.names (some (.attempt a)) ≠ none :=
  h.named (j := j) (by simp [e.1]) (by simp [e.1]) _ (((ok.items _).2 _).2 rfl)
/-- A party sends a true statement. -/
theorem Before.tell (h : Before C' g F B V) {c : X.Fore} (a : F.names (some (.attempt (attemptOf c))) ≠ none) (t : fixed g (c.holds C' F V j) = pure True)
    (s) : Before C' g { F.tell j c with summed := s } B V := by
  refine ⟨h.names, h.staged, fun l x e => ?_⟩
  suffices F.names (some (.attempt (attemptOf x))) ≠ none ∧ fixed g (x.holds C' F V l) = pure True from
    ⟨this.1, (congrArg (fixed g) (fore_stay (F := F) (V := V) x rfl rfl rfl)).trans this.2⟩
  by_cases u : l = j
  · subst u
    simp only [Front.tell, update_self] at e
    rcases e with rfl | e
    exacts [⟨a, t⟩, h.told l x e]
  · simp only [Front.tell, update_of_ne u] at e; exact h.told l x e
theorem fixed_sums (a K s) : ∃ y, fixed g (trueSums C' F V a K s j) = .pure y := ⟨_, rfl⟩
theorem sums_hold {a K s y} (e : y ∈ (fixed g (trueSums C' F V a K s j)).support) : fixed g ((Fore.sums a K s y).holds C' F V j) = pure True := by
  obtain ⟨z, u⟩ := fixed_sums (g := g) (C' := C') (F := F) (V := V) (j := j) a K s
  rw [u, PMF.mem_support_pure_iff] at e
  rw [Fore.holds, fixed_map, u, PMF.pure_map, e]; exact congrArg PMF.pure (eq_true rfl)
theorem keys_hold {a k} (e : k ∈ (fixed g (keysOf a)).support) : fixed g ((Fore.keys a (keyPoints C' (F.points a) a k j)).holds C' F V j) = pure True := by
  obtain rfl : k = g (.inr (.inr a)) := (PMF.mem_support_pure_iff _ _).1 e
  exact congrArg PMF.pure (eq_true rfl)

end RobustTables.Pairs
