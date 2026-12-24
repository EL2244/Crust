import Moulin.JBytes
import Oracle.VerifyA
/-! Words, common and private parts, tasks and names of echoes as bytes. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields

theorem encW_pre : Pre encW WordOk := fun w w' r r' h h' x => by
  cases w <;> cases w' <;> simp only [WordOk] at h h' <;> simp only [encW, List.cons_append, List.nil_append, List.append_assoc] at x <;>
    (replace x := List.cons.inj x; obtain ⟨x1, x⟩ := x) <;> first | exact absurd x1 (by decide) | skip
  · exact ⟨rfl, x⟩
  · replace x := octs_pre h h' x; obtain ⟨rfl, x⟩ := x; exact ⟨rfl, x⟩
  · (replace x := le_pre (n := 4) h h' x; obtain ⟨a, x⟩ := x)
    replace x := encQ_pre a x; obtain ⟨rfl, x⟩ := x; exact ⟨rfl, x⟩
  · (replace x := le_pre (n := 4) h h' x; obtain ⟨a, x⟩ := x)
    replace x := encP_pre a x; obtain ⟨rfl, x⟩ := x; exact ⟨rfl, x⟩
theorem encC_pre {c c' : Common} {r r' : Bytes} (h : VecOk c.sum ∧ (∀ j, VecOk (c.ents j)) ∧ WordOk c.word)
    (h' : VecOk c'.sum ∧ (∀ j, VecOk (c'.ents j)) ∧ WordOk c'.word) (x : encC c ++ r = encC c' ++ r') :
    c.sum = c'.sum ∧ c.ents = c'.ents ∧ c.word = c'.word ∧ r = r' := by
  simp only [encC, List.append_assoc] at x
  (replace x := encV_pre _ _ _ _ h.1 h'.1 x; obtain ⟨a, x⟩ := x)
  (replace x := encE_pre _ _ _ _ h.2.1 h'.2.1 x; obtain ⟨b, x⟩ := x)
  (replace x := encW_pre _ _ _ _ h.2.2 h'.2.2 x; obtain ⟨d, x⟩ := x)
  exact ⟨a, b, d, x⟩
theorem encAux_inj : ∀ {a b : List (List Y)}, a.length ≤ 1 → b.length ≤ 1 → encAux a = encAux b → a = b
  | [], [], _, _, _ => rfl
  | [_], [_], _, _, x => by rw [flatY_inj (List.cons.inj x).2]
  | [], [_], _, _, x | [_], [], _, _, x => absurd (List.cons.inj x).1 (by decide)
  | _ :: _ :: _, _, h, _, _ | _, _ :: _ :: _, _, h, _ => by simp at h
theorem view_inj {c c' : Common} (h : ComOk c) (h' : ComOk c') (x : encC c ++ encAux c.aux = encC c' ++ encAux c'.aux) : c = c' := by
  (replace x := encC_pre ⟨h.1, h.2.1, h.2.2.1⟩ ⟨h'.1, h'.2.1, h'.2.2.1⟩ x; obtain ⟨a, b, d, x⟩ := x)
  have e := encAux_inj h.2.2.2 h'.2.2.2 x
  cases c; cases c'; simp only at a b d e; rw [a, b, d, e]
theorem encR_pre {v v' : Priv} {t t' : Place → Bytes} {r r' : Bytes} (h : PrivOk v t) (h' : PrivOk v' t')
    (x : encR v t ++ r = encR v' t' ++ r') : v = v' ∧ t = t' ∧ r = r' := by
  simp only [encR, List.append_assoc] at x
  (replace x := encE_pre _ _ _ _ (fun j => (h.1 j).1) (fun j => (h'.1 j).1) x; obtain ⟨a, x⟩ := x)
  (replace x := encE_pre _ _ _ _ (fun j => (h.1 j).2.1) (fun j => (h'.1 j).2.1) x; obtain ⟨b, x⟩ := x)
  (replace x := encE_pre _ _ _ _ (fun j => (h.1 j).2.2.1) (fun j => (h'.1 j).2.2.1) x; obtain ⟨c, x⟩ := x)
  (replace x := encV_pre ⟨v.gS, []⟩ ⟨v'.gS, []⟩ _ _ ⟨h.2.1, Nat.two_pow_pos 32⟩ ⟨h'.2.1, Nat.two_pow_pos 32⟩ x; obtain ⟨d, x⟩ := x)
  (replace x := encV_pre _ _ _ _ h.2.2 h'.2.2 x; obtain ⟨e, x⟩ := x)
  (replace x := encT_pre _ _ _ _ (fun j => (h.1 j).2.2.2.2) (fun j => (h'.1 j).2.2.2.2) x; obtain ⟨f, x⟩ := x)
  have g : v.ok = v'.ok := funext fun j => (h.1 j).2.2.2.1.trans (h'.1 j).2.2.2.1.symm
  have d := congrArg E2E.Vec.p d
  cases v; cases v'; simp only at a b c d e g
  rw [a, b, c, d, e, g]
  exact ⟨rfl, f, x⟩

theorem rho_inj {ρ ρ' : Rho} (h : rhoBytes ρ = rhoBytes ρ') : ρ = ρ' :=
  Fin.ext (le_inj (n := 32) (Nat.lt_of_lt_of_le ρ.isLt (by decide)) (Nat.lt_of_lt_of_le ρ'.isLt (by decide)) h)
theorem length_rho (ρ : Rho) : (rhoBytes ρ).length = 32 := length_le 32 _
theorem encKey_pre : Pre encKey fun k => k.t.length = 2048 := fun ⟨ρ, t⟩ ⟨ρ', t'⟩ _ _ h h' x => by
  simp only [encKey, List.append_assoc] at x
  (replace x := List.append_inj x (by rw [length_rho, length_rho]); obtain ⟨a, x⟩ := x)
  replace x := encQ_pre (h.trans h'.symm) x; obtain ⟨rfl, x⟩ := x
  rw [rho_inj a]; exact ⟨rfl, x⟩
theorem key_inj' {k k' : Key} (h : k.pk ++ encQ k.t = k'.pk ++ encQ k'.t) : k = k' := by
  have a := List.append_inj h (by rw [(Orc.pk_facts k).1, (Orc.pk_facts k').1])
  have b := congrArg (List.take 32) a.1
  rw [(Orc.pk_facts k).2.1, (Orc.pk_facts k').2.1] at b
  have c := encQ_inj' a.2
  cases k; cases k'; simp only at b c; rw [rho_inj b, c]
theorem Pre.opt {α : Type} {enc : α → Bytes} {Ok : α → Prop} (h : Pre enc Ok) :
    Pre (fun x : Option α => (x.map (1 :: enc ·)).getD [0]) fun x => ∀ a, x = some a → Ok a := fun x y _ _ hx hy e => by
  cases x <;> cases y <;> (replace e := List.cons.inj e; obtain ⟨e1, e⟩ := e) <;> first | exact absurd e1 (by decide) | skip
  · exact ⟨rfl, e⟩
  · replace e := h _ _ _ _ (hx _ rfl) (hy _ rfl) e; obtain ⟨rfl, e⟩ := e; exact ⟨rfl, e⟩
theorem kindByte_inj {a b : Kind} (h : kindByte a = kindByte b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem encTask_pre {hd hd' : Head} {n n' : Option Y} {r r' : Bytes} (h : TaskOk hd) (h' : TaskOk hd')
    (x : encTask hd n ++ r = encTask hd' n' ++ r') : hd = hd' ∧ n = n' ∧ r = r' := by
  simp only [encTask, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at x
  obtain ⟨a1, a2, a3, a4, x⟩ := x
  (replace x := le_pre (n := 8) h.2.2.2.1 h'.2.2.2.1 x; obtain ⟨a5, x⟩ := x)
  (replace x := le_pre (n := 8) h.2.2.2.2.1 h'.2.2.2.2.1 x; obtain ⟨a6, x⟩ := x)
  (replace x := List.cons.inj x; obtain ⟨a7, x⟩ := x)
  (replace x := List.append_inj x (by simpa using a7); obtain ⟨a8, x⟩ := x)
  have a8 : hd.S = hd'.S := (List.map_inj_right fun _ _ => Fin.ext).1 a8
  replace x := Pre.opt (enc := bytesOf) (Ok := fun _ : Y => True) (fun _ _ _ _ _ _ => y_pre) n n' _ _ (fun _ _ => trivial)
    (fun _ _ => trivial) x
  obtain ⟨a9, x⟩ := x
  (replace x := encKey_pre.opt hd.kh hd'.kh _ _ h.2.2.2.2.2.2 h'.2.2.2.2.2.2 x; obtain ⟨a10, x⟩ := x)
  have a1 := kindByte_inj a1
  have w1 := h.2.2.1; have w2 := h'.2.2.1
  rw [← a1] at x a4 w2
  have a11 : hd.w = hd'.w ∧ r = r' := by
    by_cases k : hd.kind = .batch
    · rw [if_pos k, if_pos k] at x a4; exact ⟨a4, x⟩
    · rw [if_neg k] at w1 w2
      rw [if_neg k, if_neg k] at x
      exact le_pre (n := 64) (Nat.lt_of_lt_of_le w1 (by decide +kernel)) (Nat.lt_of_lt_of_le w2 (by decide +kernel)) x
  clear x a4 w1 w2
  obtain ⟨a4, x⟩ := a11
  cases hd; cases hd'; simp only at a1 a2 a3 a4 a5 a6 a8 a10
  rw [a1, a2, a3, a4, a5, a6, a8, a10]
  exact ⟨rfl, a9, x⟩
theorem getD_tab' {α : Type} (f : Nat → α) (a : α) {n k : Nat} (h : k < n) : (tab n f).getD k a = f k := by
  rw [tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
theorem encChal_inj {c c' : Sig.NP Int} (h : ∀ n, n < 256 → -1 ≤ c.coeff n ∧ c.coeff n ≤ 1)
    (h' : ∀ n, n < 256 → -1 ≤ c'.coeff n ∧ c'.coeff n ≤ 1) (x : encChal c = encChal c') : c = c' :=
  Sig.NP.ext_coeff fun n hn => by
    have := congrArg (·.getD n 0) x
    simp only [encChal, getD_tab' _ _ hn] at this
    have := h n hn; have := h' n hn
    omega
theorem encTn_pre : Pre encTn TnOk := fun a b r r' h h' x => by
  cases a <;> cases b <;> simp only [encTn, List.cons_append, List.nil_append] at x <;> (replace x := List.cons.inj x; obtain ⟨x1, x⟩ := x) <;>
    first | exact absurd x1 (by decide) | exact ⟨rfl, x⟩ | skip
  (replace x := List.cons.inj x; obtain ⟨x2, x⟩ := x)
  have z := (Pre.fixed (Ok := fun c => ∀ n, n < 256 → -1 ≤ c.coeff n ∧ c.coeff n ≤ 1) 256 (fun _ _ => by simp [encChal, tab])
    fun _ _ => encChal_inj).flat x2 h.2 h'.2 x
  exact ⟨by rw [z.1], z.2⟩
theorem toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem wtByte_inj {a b : Wt} (h : wtByte a = wtByte b) : a = b := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> first | rfl | exact absurd h (by decide)
def TyOk : Ty → Prop | .echo _ nm x => TnOk nm ∧ VecOk x | _ => True
theorem encTy_pre : Pre encTy TyOk := fun a b r r' h h' x => by
  cases a <;> cases b <;> simp only [encTy, List.cons_append, List.nil_append, List.append_assoc] at x <;>
    (replace x := List.cons.inj x; obtain ⟨x1, x⟩ := x) <;> first | exact absurd x1 (by decide) | skip
  all_goals (replace x := y_pre x; obtain ⟨rfl, x⟩ := x)
  · obtain ⟨a, x⟩ := List.cons.inj x
    rw [wtByte_inj a]; exact ⟨rfl, x⟩
  · replace x := encTn_pre _ _ _ _ h.1 h'.1 x; obtain ⟨rfl, x⟩ := x
    replace x := encV_pre _ _ _ _ h.2 h'.2 x; obtain ⟨rfl, x⟩ := x
    exact ⟨rfl, x⟩
  · exact ⟨rfl, x⟩
  · (replace x := List.cons.inj x; obtain ⟨rfl, x⟩ := x)
    (replace x := List.cons.inj x; obtain ⟨rfl, x⟩ := x)
    obtain ⟨a, y⟩ := encP_pre (by rfl) x
    cases a; exact ⟨rfl, y⟩
theorem encClaim_inj {a b : Claim} (h : ClaimOk a) (h' : ClaimOk b) (x : encClaim a = encClaim b) : a = b := by
  have k : ∀ c : Claim, ClaimOk c → TyOk c.ty := fun c h => by
    have := h.2
    cases e : c.ty <;> rw [e] at this <;> first | exact this.2 | trivial
  have k1 := k a h; have k2 := k b h'; have f1 := h.1; have f2 := h'.1
  cases a; cases b
  simp only [encClaim, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, true_and] at x
  dsimp only at k1 k2 f1 f2
  replace x := y_pre x; obtain ⟨rfl, x⟩ := x
  (replace x := List.cons.inj x; obtain ⟨c, x⟩ := x)
  (replace x := List.cons.inj x; obtain ⟨d, x⟩ := x)
  replace x := octs_pre f1 f2 x; obtain ⟨rfl, x⟩ := x
  obtain ⟨rfl, rfl⟩ := encTy_pre _ _ _ _ k1 k2 x
  rw [Fin.ext c, Fin.ext d]
theorem drawByte_inj {a b : Nat} (_ : a < 5) (_ : b < 5) (h : drawByte a = drawByte b) : a = b := Nat.add_right_cancel h
theorem labByte_inj : ∀ {a b : Lab}, labByte a = labByte b → a = b
  | .inl (a, b), .inl (c, d), h => by cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact absurd h (by decide)
  | .inr r, .inr s, h => by rw [Fin.ext (show r.val = s.val from Nat.add_left_cancel h)]
  | .inl (a, b), .inr r, h | .inr r, .inl (a, b), h => by cases a <;> cases b <;> simp only [labByte, Bool.toNat_false, Bool.toNat_true] at h <;> omega
theorem cx_pre : Pre (fun cx : Nat ⊕ Y => cx.elim (fun d => 0 :: le 64 d) (1 :: bytesOf ·)) fun cx => ∀ d, cx = .inl d → d < 2 ^ 64 :=
  fun x y _ _ hx hy e => by
    cases x <;> cases y <;> (replace e := List.cons.inj e; obtain ⟨e1, e⟩ := e) <;> first | exact absurd e1 (by decide) | skip
    · replace e := le_pre (n := 64) (Nat.lt_trans (hx _ rfl) (by decide)) (Nat.lt_trans (hy _ rfl) (by decide)) e; obtain ⟨rfl, e⟩ := e
      exact ⟨rfl, e⟩
    · replace e := y_pre e; obtain ⟨rfl, e⟩ := e; exact ⟨rfl, e⟩
end Threshold.Moulin
