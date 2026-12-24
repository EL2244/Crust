import Refine.Nunatak.Proof.Signer.Reader
import Refine.Nunatak.Proof.Dealer.Bits
/-! # The bytes of a normal transcript name it -/
noncomputable section
namespace Refine.Nunatak.Engine
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Exchange

variable {α β : Type}
/-- The reader does not look past what it takes. -/
def Front (r : Reader α) : Prop := ∀ y v z w, r y = .ok (v, z) → r (y ++ w) = .ok (v, z ++ w)
theorem Front.pure (a : α) : Front (pure a : Reader α) := fun _ _ _ _ h => by
  obtain ⟨rfl, rfl⟩ := pure_ok.1 h; rfl
theorem Front.bind {r : Reader α} {f : α → Reader β} (h : Front r) (hf : ∀ a, Front (f a)) : Front (r >>= f) :=
  fun _ _ _ w e => by
    obtain ⟨a, u, x, y⟩ := bind_ok.1 e
    exact bind_ok.2 ⟨a, u ++ w, h _ _ _ w x, hf a _ _ _ w y⟩
theorem Front.map {r : Reader α} (f : α → β) (h : Front r) : Front (f <$> r) := fun _ _ _ w e => by
  obtain ⟨a, x, y⟩ := map_ok.1 e
  exact map_ok.2 ⟨a, h _ _ _ w x, y⟩
theorem Front.cut (n : ℕ) : Front (cut n) := fun y v z w e => by
  unfold Engine.cut at e ⊢
  split at e
  · cases e
  · rename_i l
    cases e
    rw [if_neg (by simp; omega), List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
theorem Front.flagged : Front flagged := (Front.cut 1).bind fun x => by
  split
  · exact .pure _
  · split
    exacts [.pure _, fun _ _ _ _ e => by cases e]
theorem Front.element : Front element := (Front.cut 32).map _
theorem Front.optional {r : Reader α} (h : Front r) : Front (optional r) := Front.flagged.bind fun b => by
  cases b
  exacts [.pure _, h.map _]
theorem Front.mapM {r : ℕ → Reader α} (h : ∀ i, Front (r i)) (l : List ℕ) : Front (l.mapM r) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _
theorem front_body (p : Plan) (a : At) : Front (rawBody p a) :=
  (Front.element.bind fun _ => Front.element.bind fun _ => Front.element.bind fun _ => .pure _).optional.bind fun _ =>
    (Front.cut 1).bind fun _ => (Front.mapM (fun _ => (Front.cut _).map _) _).bind fun _ =>
      (Front.element.bind fun _ => Front.element.bind fun _ => .pure _).optional.bind fun _ =>
        ((Front.cut _).map _).optional.bind fun _ => ((Front.cut _).map _).optional.bind fun _ => .pure _
theorem levelCount_le {p : Plan} (ok : p.Ok) (k : ℕ) : levelCount p k ≤ 128 := by
  by_cases h : k < 5
  · exact (count_le (signerSlots_le ok) h).trans (by norm_num)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have b : Check.before (signerSlots p) (k + 1) ≤ 1 := by
    rw [Check.before, if_neg (by omega), show 4 - k = 0 by omega]
    obtain ⟨x, y⟩ := least_spec 0 (Check.before (signerSlots p) k)
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul x).2 (by rw [pow_one] at y; omega))
  have w : Check.width (signerSlots p) (k + 1) ≤ 1 := least_le le_rfl (by simpa using b)
  unfold levelCount Check.count
  split_ifs <;> omega

/-- The bytes of bodies in turn. -/
def runBytes (p : Plan) : At → At → List (Body gfField) → Bytes
  | _, _, [] => []
  | a, a', b :: bs => bodyBytes gfEnc p a b ++ runBytes p a' (a.next b) bs
theorem fold_run (p : Plan) (l : List (Body gfField)) (n : ℕ) (x : Bytes) (a a' : At) :
    ((l.zipIdx n).foldl (fun (acc : Bytes × At × At) x =>
      if x.2 % 2 = 0 then (acc.1 ++ bodyBytes gfEnc p acc.2.1 x.1, acc.2.1.next x.1, acc.2.2)
      else (acc.1 ++ bodyBytes gfEnc p acc.2.2 x.1, acc.2.1, acc.2.2.next x.1)) (x, a, a')).1 =
    x ++ if n % 2 = 0 then runBytes p a a' l else runBytes p a' a l := by
  induction l generalizing n x a a' with
  | nil => simp [runBytes]
  | cons b l ih =>
    rw [List.zipIdx_cons, List.foldl_cons]
    by_cases h : n % 2 = 0
    · simp only [if_pos h, ih, if_neg (show ¬ (n + 1) % 2 = 0 by omega), runBytes, List.append_assoc]
    · simp only [if_neg h, ih, if_pos (show (n + 1) % 2 = 0 by omega), runBytes, List.append_assoc]
theorem transcript_run (p : Plan) (c : ℕ → ℕ) (gs l) :
    transcriptBytes gfEnc p c c (gs, l) = gs.flatMap b64Bytes ++ runBytes p ⟨0, 0, c⟩ ⟨0, 0, c⟩ l := by
  unfold transcriptBytes
  rw [fold_run]; rfl
theorem bodyBytes_ne (p a) (b : Body gfField) (z : Bytes) : bodyBytes gfEnc p a b ++ z ≠ [] := by simp [bodyBytes, flag]
theorem run_inj (C : Codes) {p : Plan} (ok : p.Ok) {l l' : List (Body gfField)} {a a' : At} (e : a.count = levelCount p)
    (e' : a'.count = levelCount p) (h : InTurn p a a' l) (h' : InTurn p a a' l') (x : runBytes p a a' l = runBytes p a a' l') :
    l = l' := by
  have rd {b : Body gfField} {a : At} (e : a.count = levelCount p) (n : Normal p a b) (z : Bytes) :
      rawBody p a (bodyBytes gfEnc p a b ++ z) = .ok (b, z) :=
    front_body p a _ _ _ z (bodyAt_iff.1 ((C p a ok.1 ok.2.2.1 (e ▸ levelCount_le ok _)).1 b n))
  induction l generalizing l' a a' with
  | nil => cases l' with
    | nil => rfl
    | cons b l' => exact absurd x.symm (bodyBytes_ne _ _ _ _)
  | cons b l ih => cases l' with
    | nil => exact absurd x (bodyBytes_ne _ _ _ _)
    | cons b' l' =>
      have := (rd e h.1 _).symm.trans ((congrArg (rawBody p a) x).trans (rd e h'.1 _))
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, y⟩ := this
      rw [ih (a' := a.next b) e' e h.2 h'.2 y]
theorem run_last (p : Plan) (l : List (Body gfField)) {b : Body gfField} (h : b.fin = none) (a a' : At) :
    ∃ x, runBytes p a a' (l ++ [b]) = x ++ [0] := by
  induction l generalizing a a' with
  | nil => exact ⟨_, by simp only [List.nil_append, runBytes, bodyBytes, h, List.append_nil, Option.elim]; rfl⟩
  | cons c l ih => obtain ⟨x, e⟩ := ih a' (a.next c); exact ⟨_, by rw [List.cons_append, runBytes, e, List.append_assoc]⟩
theorem digests_inj {gs gs' : List B64} {x x' : Bytes} (l : gs.length = gs'.length)
    (h : gs.flatMap b64Bytes ++ x = gs'.flatMap b64Bytes ++ x') : gs = gs' ∧ x = x' := by
  induction gs generalizing gs' with
  | nil => obtain rfl := List.length_eq_zero_iff.1 l.symm; exact ⟨rfl, h⟩
  | cons g gs ih => cases gs' with
    | nil => cases l
    | cons g' gs' =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨a, b⟩ := List.append_inj h (by simp only [b64Bytes_length])
      obtain ⟨rfl, c⟩ := ih (by simpa using l) b
      exact ⟨by rw [← toB64_b64Bytes g, a, toB64_b64Bytes], c⟩
/-- The data of an end names the digests and the bodies before it. -/
theorem end_inj (C : Codes) {p : Plan} (ok : p.Ok) {i i' gs gs' bs bs'} {b b' : Body gfField} (l : gs.length = 6)
    (l' : gs'.length = 6) (f : b.fin = none) (f' : b'.fin = none) (n : NormalRun p (bs ++ [b])) (n' : NormalRun p (bs' ++ [b']))
    (h : (exchangeMacInput gfEnc p (levelCount p) (levelCount p) i (gs, bs) b true).2 =
      (exchangeMacInput gfEnc p (levelCount p) (levelCount p) i' (gs', bs') b' true).2) : gs = gs' ∧ bs ++ [b] = bs' ++ [b'] := by
  simp only [exchangeMacInput, if_true, transcript_run] at h
  obtain ⟨x, e⟩ := run_last p bs f ⟨0, 0, levelCount p⟩ ⟨0, 0, levelCount p⟩
  obtain ⟨x', e'⟩ := run_last p bs' f' ⟨0, 0, levelCount p⟩ ⟨0, 0, levelCount p⟩
  rw [e, e', ← List.append_assoc, ← List.append_assoc, List.dropLast_concat, List.dropLast_concat] at h
  obtain ⟨a, c⟩ := digests_inj (l.trans l'.symm) (List.append_cancel_right h)
  exact ⟨a, run_inj C ok rfl rfl n n' (by rw [e, e', c])⟩
theorem chain_inj {gs gs' : List B64} {cs cs' : List GF} (l : gs.length = cs.length + 1) (l' : gs'.length = cs'.length + 1)
    (h : chainBytes gs cs = chainBytes gs' cs') : gs = gs' ∧ cs = cs' := by
  have b64 {g g' : B64} (a : b64Bytes g = b64Bytes g') : g = g' := by rw [← toB64_b64Bytes g, a, toB64_b64Bytes]
  induction gs generalizing gs' cs cs' with
  | nil => cases l
  | cons g gs ih => cases gs' with
    | nil => cases l'
    | cons g' gs' =>
      rcases cs with _ | ⟨c, cs⟩ <;> rcases cs' with _ | ⟨c', cs'⟩ <;> simp only [chainBytes, List.append_assoc] at h
      · obtain rfl := List.length_eq_zero_iff.1 (by simpa using l)
        obtain rfl := List.length_eq_zero_iff.1 (by simpa using l')
        exact ⟨by rw [b64 h], rfl⟩
      · have := congrArg List.length h; simp [b64Bytes_length, fieldBytes_length] at this
      · have := congrArg List.length h; simp [b64Bytes_length, fieldBytes_length] at this
      · obtain ⟨a, h⟩ := List.append_inj h (by simp only [b64Bytes_length])
        obtain ⟨b, h⟩ := List.append_inj h (by simp only [fieldBytes_length])
        obtain ⟨rfl, rfl⟩ := ih (by simpa using l) (by simpa using l') h
        have := (fieldAt_fieldBytes (y := []) c).symm.trans ((congrArg (fun x => fieldAt (x ++ []) 0) b).trans (fieldAt_fieldBytes c'))
        exact ⟨by rw [b64 a], by rw [this]⟩

end Refine.Nunatak.Engine
