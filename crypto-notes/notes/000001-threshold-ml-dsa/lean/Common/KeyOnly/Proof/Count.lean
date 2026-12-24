import Common.KeyOnly.Proof.Join
import Common.Tools.Calls
/-! # Counts of calls -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
variable {Q Q' α β σ S : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}

theorem spends_mono {p : Prog Q R α} {n n' : ℕ} {P P' : α → ℕ → Prop} (h : Law.Spends c p n P) (le : n ≤ n')
    (up : ∀ a m m', m ≤ m' → P a m → P' a m') : Law.Spends c p n' P' := by
  induction p generalizing n n' with
  | ret a => exact up a _ _ le h
  | draw p k ih => exact fun b hb => ih b (h b hb) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
theorem spends_bind {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends c p n fun a m => Law.Spends c (f a) m P) : Law.Spends c (p >>= f) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_of {p : Prog Q R α} {a : ℕ} {P : α → Prop} (h : p.Calls c a) (l : Leaves P p) (n : ℕ) :
    Law.Spends c p (a + n) fun r m => n ≤ m ∧ P r := by
  induction p generalizing a with
  | ret x => exact ⟨by omega, l⟩
  | draw p k ih => exact fun b _ => ih b (h b) (l b)
  | ask x k ih =>
    have := h.1
    exact ⟨by omega, fun r => spends_mono (ih r (h.2 r) (l r)) (by omega) fun _ _ _ e y => ⟨y.1.trans e, y.2⟩⟩
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret x => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind (p : Prog Q R α) {f : α → Prog Q R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret x => exact h x
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_via {p : Prog Q R α} {P : α → Prop} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret x => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind _ fun r => ih r (h r)
theorem spends_true {p : Prog Q R α} {a : ℕ} (h : p.Calls c a) : Law.Spends c p a fun _ _ => True :=
  spends_mono (spends_of h (leaves_true p) 0) le_rfl fun _ _ _ _ _ => trivial
theorem spends_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Φ : σ → ℕ} {j w : ℕ}
    (hh : ∀ y s n, Law.Spends c' (h y s) (j + Φ s + n) fun r m => Φ r.2 + n ≤ m) {p : Prog Q R α}
    (hp : p.Calls (fun _ => true) w) (s : σ) (n : ℕ) : Law.Spends c' (p.serve h s) (w * j + Φ s + n) fun r m => Φ r.2 + n ≤ m := by
  induction p generalizing w s with
  | ret a => show Φ s + n ≤ _; omega
  | draw p k ih => exact fun b _ => ih b (hp b) s
  | ask x k ih =>
    obtain ⟨w, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by have : 1 ≤ w := hp.1; omega⟩
    refine spends_bind (spends_mono (hh x s (w * j + n)) (le_of_eq (by ring)) fun r m m' e y => ?_)
    exact spends_mono (ih (w := w) r.1 (hp.2 r.1) r.2) (by omega) fun _ _ _ e y => y.trans e
theorem spends_lower {Z : Type} {V : Z → Type} {p : Prog Z V α} {n : ℕ} {P : α → ℕ → Prop}
    (h : Law.Spends (fun _ => true) p n P) : Law.Spends (onSide fun _ => true) (lower p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_mapM {f : α → Prog Q R β} (h : ∀ a, (f a).Calls c 1) (l : List α) : (l.mapM f).Calls c l.length := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a).bind_le (fun _ => ih.bind fun _ => Prog.Calls.pure _ 0) (by simp [add_comm])
theorem calls_read (T : Table) (x : Bytes) : (read T x).Calls (fun _ => true) 1 := by
  unfold read; cases T x with
  | none => exact Prog.Calls.call_one x
  | some o => trivial

/-! ## The players -/
abbrev asks {S : Type} : Redraw.Call Bytes S → Bool := (· matches .ask _)
theorem calls_look (x : Bytes) : (look (S := S) x).Calls (onBelow asks) 1 := Prog.Calls.call_one _
theorem calls_lookOver (U : Table) (x : Bytes) : (lookOver (S := S) U x).Calls (onBelow asks) 1 := by
  unfold lookOver; cases U x with
  | none => exact calls_look x
  | some o => trivial
variable (C : Caps)
theorem calls_looks (mu : Bytes) (l : List High) :
    ((l.take C.m).mapM fun w => (w, ·) <$> look (S := S) (mu ++ w1Encode w)).Calls (onBelow asks) C.m :=
  (calls_mapM (fun _ => (calls_look _).map) _).mono (List.length_take_le ..)
theorem calls_relay (pk : PK) (y : Ask S) (l) : (relay C pk y l).Calls (onBelow asks) ((C.m + 2) * 1) := by
  rcases y with ct | ⟨msg, p⟩
  · exact (calls_look _).map.mono (by omega)
  · refine Prog.Calls.ite ((Prog.Calls.digest calls_look pk msg).bind_le (b := C.m) (fun mu => ?_) (by omega)) trivial
    refine (Prog.Calls.call_zero rfl 0).bind_le (b := C.m) (fun r => ?_) (by omega)
    cases r with
    | none => trivial
    | some z => exact (calls_looks C ..).bind fun _ => Prog.Calls.pure _ 0
variable {F : Signer} (X : Sparing F) {w : ℕ}
theorem calls_resend (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) w) (pk : PK) (y : Ask X.Side) (l) :
    (resend C X pk y l).Calls (onBelow asks) ((C.m + w + 2) * 1) := by
  rcases y with ct | ⟨msg, p⟩
  · exact (calls_look _).map.mono (by omega)
  · refine Prog.Calls.ite ((Prog.Calls.digest (calls_lookOver _) pk msg).bind_le (b := C.m + w) (fun mu => ?_) (by omega)) trivial
    refine (Prog.Calls.call_zero rfl 0).bind_le (b := C.m + w) (fun r => ?_) (by omega)
    cases r with
    | none => trivial
    | some z =>
      exact (calls_looks C ..).bind fun _ => (Prog.Calls.via (k := 1) (fun _ => calls_look _) (fix _ _)).bind_le
        (fun _ => Prog.Calls.pure _ 0) (by omega)
abbrev hashes (F : Signer) : Bytes ⊕ F.Call → Bool := Sum.isLeft
theorem weigh_look (x : Bytes) (k : ℕ) : Weigh asks k (look (S := S) x) k := ⟨rfl, le_rfl, fun _ => trivial⟩
abbrev Last (F : Signer) := Bytes × Sig → Key × F.State × List Bytes → Prog (Below F.Side) (Below.Ans F.Side) Bool
def withLast (last : Last F) : Layer Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) Unit
    (Redraw.Call.Reply (X := Bytes) (S := List High × F.Side) Out) Bool := { toRedraw F C with last := last }
theorem profile_relaying (last : Last F) : (withLast C last).Profile (hashes F) asks fun k => k := by
  rintro (x | x) s h
  · exact ⟨look x, rfl, weigh_look x⟩
  · cases h
theorem steps_relaying (step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w) (last : Last F)
    (hl : ∀ a s, Prog.Calls (onBelow asks) (last a s) 7) :
    (withLast C last).Steps (hashes F) (onBelow asks) (fun _ => True) ((C.m + 2) * w + 7) where
  first _ _ _ := trivial
  host := by
    rintro (x | x) s h -
    · exact absurd rfl h
    · exact spends_true ((Prog.Calls.serve (calls_relay C _) (step ..) _).map.mono (by omega))
  last a s _ := ((hl a s).mono (by omega)).law
theorem profile_spare (χ) : (toRedrawSpare C X χ).Profile (hashes F) asks fun k => k := by
  rintro (x | x) s h
  · refine ⟨lookOver s.2.2.2.2 x, rfl, fun k => ?_⟩
    unfold lookOver; cases s.2.2.2.2 x with
    | none => exact weigh_look x k
    | some o => trivial
  · cases h
theorem steps_spare (χ) (step : ∀ k x s, (X.step k x s).Calls (fun _ => true) w) (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) w) :
    (toRedrawSpare C X χ).Steps (hashes F) (onBelow asks) (fun _ => True) ((C.m + w + 2) * w + 7) where
  first _ _ _ := trivial
  host := by
    rintro (x | x) s h -
    · exact absurd rfl h
    · exact spends_true ((Prog.Calls.serve (calls_resend C X fix _) (step ..) _).map.mono (by omega))
  last a s _ := ((Prog.Calls.recompute (calls_lookOver _) ..).bind_le
    (fun _ => (Prog.Calls.accepts (calls_lookOver _) ..).map) (by omega)).law

/-! ## The simulators, with the length of the log as a debt -/
theorem spends_record (pk : PK) (l : Writes) (s : List Bytes × Table) (n : ℕ) :
    Law.Spends (fun _ => true) (record pk l s) (3 * l.length + s.1.length + n) fun r m => r.1.length + n ≤ m := by
  induction l generalizing s with
  | nil => show _ ≤ _; omega
  | cons e l ih =>
    refine spends_bind (spends_mono (spends_of (Prog.Calls.digest (calls_read s.2) pk e.1) (leaves_true _)
      (3 * l.length + (s.1.length + 1) + n)) (by rw [List.length_cons]; omega) fun mu m m' le y => ?_)
    exact spends_mono (ih (e.1 :: s.1, _)) (y.1.trans le) fun _ _ _ e y => y.trans e
theorem spends_simHost (sim : ∀ k x s, (F.sim k x s).Calls (fun _ => true) w ∧ Leaves (·.1.2.length ≤ w) (F.sim k x s))
    (k : Public) (x : F.Call) (s) (n : ℕ) : Law.Spends (fun _ => true) (simHost F k (.inr x) s) (4 * w + s.2.1.length + n)
      fun r m => r.2.2.1.length + n ≤ m := by
  refine spends_bind (spends_mono (spends_of (Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (sim k x s.1).1)
    (leaves_via (sim k x s.1).2 _) (3 * w + s.2.1.length + n)) (by omega) fun r m m' le y => ?_)
  refine spends_bind (spends_mono (spends_record k.pk r.1.2 s.2 n) ?_ fun _ _ _ e y => y.trans e)
  have := y.1; have := y.2; omega
theorem spends_sparse (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) w) (pk : PK) (y : Ask X.Side) (s) (n : ℕ) :
    Law.Spends (fun _ => true) (sparseG C X pk y s) (C.m + w + 3 + s.1.length + n) fun r m => r.2.1.length + n ≤ m := by
  rcases y with ct | ⟨msg, p⟩
  · exact ⟨by show 1 ≤ _; omega, fun _ => by show s.1.length + n ≤ _ - 1; omega⟩
  · rw [sparseG]; split_ifs with h
    · refine spends_bind (spends_mono (spends_of (Prog.Calls.digest (calls_read s.2.2) pk msg) (leaves_true _)
        (C.m + w + 1 + s.1.length + n)) (by omega) fun mu m m' le y z hz => ?_)
      have := (h.2.1 z hz).2
      refine spends_mono (spends_of (a := z.1.length + w) (P := fun r : Option (Opened × X.Side) × List Bytes × Armed × Table => r.2.1.length = s.1.length + 1)
        ((calls_mapM (fun _ => (Prog.Calls.call_one _).map) _).bind fun _ =>
          (Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (fix _ _)).bind_le (fun _ => Prog.Calls.pure _ 0) (by omega))
        (leaves_bind _ fun _ => leaves_bind _ fun _ => by exact rfl) (s.1.length + 1 + n)) (by have := y.1; omega) fun _ _ _ e y => ?_
      have := y.1; have := y.2; omega
    · show s.1.length + n ≤ _; omega
theorem spends_sparseHost (step : ∀ k x s, (X.step k x s).Calls (fun _ => true) w)
    (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) w) (k : Public) (x : F.Call) (s) (n : ℕ) :
    Law.Spends (fun _ => true) (sparseHostG C X k (.inr x) s) (w * (C.m + w + 3) + s.2.1.length + n)
      fun r m => r.2.2.1.length + n ≤ m :=
  spends_bind (spends_serve (Φ := fun s : List Bytes × Armed × Table => s.1.length) (spends_sparse C X fix k.pk) (step ..) s.2 n)
theorem spends_free (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) w) (pk : PK) (y : Ask X.Side) (s) (n : ℕ) :
    Law.Spends (fun _ => true) (sparse C X pk y s) (C.m + w + 3 + s.1.length + n) fun r m => r.2.1.length + n ≤ m := by
  rcases y with ct | ⟨msg, p⟩
  · exact ⟨by show 1 ≤ _; omega, fun _ => by show s.1.length + n ≤ _ - 1; omega⟩
  · rw [sparse]; split_ifs with h
    · refine spends_bind (spends_mono (spends_of (Prog.Calls.digest (calls_read s.2.2) pk msg) (leaves_true _)
        (C.m + w + 1 + s.1.length + n)) (by omega) fun mu m m' le y z _ => ?_)
      have := List.length_take_le C.m z.1
      refine spends_mono (spends_of (a := (z.1.take C.m).length + w)
        (P := fun r : Option (Opened × X.Side) × List Bytes × Armed × Table => r.2.1.length = s.1.length + 1)
        ((calls_mapM (fun _ => (Prog.Calls.call_one _).map) _).bind fun _ =>
          (Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (fix _ _)).bind_le (fun _ => Prog.Calls.pure _ 0) (by omega))
        (leaves_bind _ fun _ => leaves_bind _ fun _ => by exact rfl) (s.1.length + 1 + n)) (by have := y.1; omega) fun _ _ _ e y => ?_
      have := y.1; have := y.2; omega
    · show s.1.length + n ≤ _; omega
/-- The count for the reduction's own host. -/
theorem spends_freeHost (step : ∀ k x s, (X.step k x s).Calls (fun _ => true) w)
    (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) w) (k : Public) (x : F.Call) (s) (n : ℕ) :
    Law.Spends (fun _ => true) (sparseHost C X k (.inr x) s) (w * (C.m + w + 3) + s.2.1.length + n)
      fun r m => r.2.2.1.length + n ≤ m :=
  spends_bind (spends_serve (Φ := fun s : List Bytes × Armed × Table => s.1.length) (spends_free C X fix k.pk) (step ..) s.2 n)
end Common.KeyOnly
