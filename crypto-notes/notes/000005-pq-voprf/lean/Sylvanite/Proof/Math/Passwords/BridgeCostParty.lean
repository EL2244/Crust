import Sylvanite.Proof.Math.Passwords.BridgeCost
/-! Costs of the programs of Spec/Passwords/Common. -/
namespace Sylvanite.Pw
open Final Sylvanite.Comp
variable {K St SK α β ι : Type} {a : Price} {n m : ℕ}

def okP (P : α → Prop) : Except Err α → Prop
  | .ok x => P x
  | .error _ => True

/-- Costs at most `n`, and a result that is no error satisfies `P`. -/
structure SpP (a : Price) (P : α → Prop) (c : Party K St SK α) (n : ℕ) : Prop where
  run : Sp a (okP P) c.run n

theorem logged_cost {P : α → Prop} {c : Hon K St (Key SK) α} (h : Sp a P c n) (l) :
    Sp a (fun o => P o.1) (c.sim logged l) n := by
  refine (SP.sim (fun _ => True) (fun q s _ => ?_) h trivial).mono fun _ e => e.1
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact (SP.ask _).map (fun _ e => ⟨e, trivial⟩) le_rfl

namespace SpP
variable {P P' : α → Prop} {T : β → Prop} {c : Party K St SK α}
theorem mono (h : SpP a P c n) (hP : ∀ x, P x → P' x) (le : n ≤ m := by omega) : SpP a P' c m :=
  ⟨h.run.mono (fun x e => by cases x; exacts [trivial, hP _ e]) le⟩
theorem pure' {x : α} (h : P x) : SpP a P (pure x : Party K St SK α) n := ⟨h⟩
theorem throw' (e) : SpP a P (throw e : Party K St SK α) n := ⟨trivial⟩
theorem bind {f : α → Party K St SK β} (h : SpP a P c m) (hf : ∀ x, P x → SpP a T (f x) (n - m))
    (le : m ≤ n := by omega) : SpP a T (c >>= f) n :=
  ⟨SP.bind h.run (fun x e => by cases x; exacts [trivial, (hf _ e).run]) le⟩
theorem zb {f : α → Party K St SK β} (h : SpP a P c 0) (hf : ∀ x, P x → SpP a T (f x) n) : SpP a T (c >>= f) n :=
  h.bind hf
theorem map {f : α → β} (h : SpP a P c m) (hf : ∀ x, P x → T (f x)) (le : m ≤ n := by omega) : SpP a T (f <$> c) n := by
  rw [map_eq_pure_bind]; exact h.bind (fun x e => pure' (hf x e)) le
theorem discard' (h : SpP a P c n) : SpP a (fun _ => True) (discard c) n := by
  simp only [discard, Functor.mapConst, Function.comp_def]; exact h.map fun _ _ => trivial
theorem lift' {c : Hon K St SK α} (h : Sp a P c n) : SpP a P (ExceptT.lift c) n := ⟨SP.map h (fun _ e => e) le_rfl⟩
theorem ite {p : Prop} [Decidable p] {x y : Party K St SK α} (h : p → SpP a P x n) (h' : ¬ p → SpP a P y n) :
    SpP a P (if p then x else y) n := by split_ifs with e; exacts [h e, h' e]
theorem elim (o : Option ι) {x : Party K St SK α} {f} (h : SpP a P x n) (h' : ∀ i, o = some i → SpP a P (f i) n) :
    SpP a P (o.elim x f) n := by cases o; exacts [h, h' _ rfl]
theorem mapM {f : ι → Party K St SK α} (l : List ι) (h : ∀ i ∈ l, SpP a P (f i) m) :
    SpP a (fun o => o.length = l.length ∧ ∀ x ∈ o, P x) (l.mapM f) (m * l.length) := by
  induction l with
  | nil => exact pure' (by simp)
  | cons i l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.mul_succ]
    exact (h i (.head _)).bind fun x px => (ih fun j e => h j (.tail _ e)).bind fun o po =>
      pure' ⟨by simp [po.1], by simpa [px] using po.2⟩
theorem mapM_le {f : ι → Party K St SK α} (l : List ι) (k) (hl : l.length ≤ k) (h : ∀ i ∈ l, SpP a P (f i) m) :
    SpP a (fun o => o.length = l.length ∧ ∀ x ∈ o, P x) (l.mapM f) (m * k) :=
  (mapM l h).mono (fun _ e => e) (Nat.mul_le_mul_left _ hl)
theorem need (e) (o : Option α) : SpP a (o = some ·) (need e o : Party K St SK α) 0 := by
  cases o; exacts [throw' e, pure' rfl]
theorem check (e) (p : Bool) : SpP a (fun _ => p = true) (check e p : Party K St SK _) 0 :=
  .ite (fun h => pure' h) fun _ => throw' e
theorem lift (x : Except Err α) : SpP a (x = .ok ·) (lift x : Party K St SK α) 0 := ⟨by cases x; exacts [trivial, rfl]⟩
theorem call (q : Call K St SK) : SpP a q.fit (call q) (a.of q) := lift' (SP.ask q)
theorem rand (k) : SpP a (·.length = k) (rand k : Party K St SK _) a.rand := call (.rand k)
theorem hard (c s y) : SpP a (fun _ => True) (Pw.call (.hard c s y) : Party K St SK _) a.hard := call (.hard c s y)
theorem hash (k l f) : SpP a (·.length ≤ k) (hash k l f : Party K St SK _) a.block :=
  (call (.block _)).map (fun _ _ => List.length_take_le ..) le_rfl
theorem mask (k) {l f d} (h : d.length ≤ 136 * k) :
    SpP a (·.length ≤ d.length) (mask l f d : Party K St SK _) (a.block * k) :=
  (mapM_le _ k (by simp; omega) fun _ _ => hash ..).bind fun _ _ => pure' (by simp [xor])
theorem input (p) : SpP a (·.length ≤ num(digestBytes)) (input p : Party K St SK _) a.block := hash ..
theorem rw (c k t x y) : SpP a (·.length ≤ num(digestBytes)) (rw c k t x y : Party K St SK _) (a.block * 2 + a.hard) :=
  (hash ..).bind fun _ _ => (hard ..).bind fun _ _ => (hash ..).mono fun _ e => e
theorem enclose (k) {key c s} (h : s.length ≤ 136 * k) :
    SpP a (·.length ≤ s.length + num(32 + digestBytes)) (enclose key c s : Party K St SK _) (a.block * k + a.block + a.rand) :=
  (rand _).bind fun _ _ => (mask k h).bind fun _ _ => (hash ..).bind fun _ _ => pure' (by simp; omega)
theorem disclose (k c s) : SpP a (·.length ≤ 32) (disclose k c s : Party K St SK _) (a.block * 2) :=
  (check ..).zb fun _ _ => (hash ..).bind fun _ _ => (check ..).zb fun _ _ =>
    (mask 1 (by simp)).mono fun _ e => e.trans (by simp)
theorem enrolment (sh k) : SpP a (· ≤ 2) (enrolment sh k : Party K St SK _) 0 :=
  (need ..).zb fun _ _ => pure' (by split_ifs <;> omega)
theorem spend (r nm t f k c q) : SpP a (fun _ => True) (spend r nm t f k c q : Party K St SK _) a.block :=
  (hash ..).bind fun _ _ => (lift _).zb fun _ _ => (check ..).zb fun _ _ => pure' trivial
theorem ask (sh k t x) : SpP a (fun _ => True) (ask sh k t x : Party K St SK _) a.start :=
  (need ..).zb fun _ _ => (call (.oprf (.blind ..))).bind (fun _ _ => (need ..).zb fun _ _ =>
    (check ..).zb fun _ _ => pure' trivial) le_rfl
theorem finalize (k) {ps b} (h : ps.length ≤ k) :
    SpP a (·.1.length = ps.length) (finalize ps b : Party K St SK _) (a.fin * k) := by
  induction ps generalizing b k with
  | nil => exact pure' rfl
  | cons p ps ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at h; omega⟩
    rw [Nat.mul_succ]
    exact (check ..).zb fun _ _ => (call (.oprf (.finalize ..))).bind (m := a.fin) fun _ _ => (need ..).zb fun _ _ =>
      (ih k (by simpa using h)).bind fun _ e => pure' (by simp [e])
theorem agree (k) {ps b} (h : ps.length ≤ k) : SpP a (fun _ => True) (agree ps b : Party K St SK _) (a.fin * k) :=
  (finalize k h).bind fun _ _ => (need ..).zb fun _ _ => (check ..).zb fun _ _ => pure' trivial
theorem answers (k) {seen t ws} (h : ws.length ≤ k) :
    SpP a (fun _ => True) (answers seen t ws : Party K St SK _) (a.eval * k) := by
  induction ws generalizing k with
  | nil => exact pure' trivial
  | cons w ws ih =>
    obtain ⟨sk, req, id, len⟩ := w
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at h; omega⟩
    have := ih k (by simpa using h)
    simp only [Pw.answers, Nat.mul_succ]
    split
    · exact this.map fun _ _ => trivial
    · refine (call (.oprf (.evaluate ..))).bind (m := a.eval) fun r _ => ?_
      cases r
      · exact pure' trivial
      · exact .ite (fun _ => pure' trivial) fun _ => this.map fun _ _ => trivial
theorem evaluate {β} (k) {sh keys seen t asks bud} {b : β} {B : β → Prop} (h : asks.length ≤ k) (hB : B b)
    (hb : ∀ n c, SpP a B (bud n c b) m) :
    SpP a (fun o => B o.2.2) (evaluate sh keys seen t asks bud b : Party K St SK _) (a.block * k + a.eval * k + m * 2) := by
  unfold Pw.evaluate
  refine (mapM_le (P := fun _ => True) (m := a.block) _ k h fun _ _ => (need ..).zb fun _ _ => (need ..).zb fun _ _ =>
    (check ..).zb fun _ _ => (hash ..).bind fun _ _ => pure' trivial).bind fun w e => ?_
  have z : SpP a (fun o => B o.2.2) (Pw.answers seen t w >>= fun o => if o.2 = [] then pure (o.1, o.2, b) else
        bud o.2.length true b >>= fun b => pure (o.1, o.2, b) : Party K St SK _) (a.eval * k + m) :=
    (answers k (e.1 ▸ h)).bind fun _ _ => .ite (fun _ => pure' hB) fun _ => (hb ..).bind fun _ e => pure' e
  simp only [pure_bind]
  exact .ite (fun _ => (hb ..).discard'.bind fun _ _ => z.mono fun _ e => e) fun _ => z.mono fun _ e => e
end SpP

/-- What a parser returns on success. -/
def Parser.Post (p : Parser α) (P : α → Prop) : Prop := ∀ b x r, p b = .ok (x, r) → P x
namespace Parser.Post
variable {p : Parser α} {P : α → Prop} {T : β → Prop}
theorem bind {f : α → Parser β} (h : p.Post P) (hf : ∀ x, P x → (f x).Post T) : Parser.Post (p >>= f) T := by
  intro b x r e
  change (p b >>= fun o => f o.1 o.2) = _ at e
  cases e' : p b with
  | error _ => rw [e'] at e; cases e
  | ok o => rw [e'] at e; exact hf _ (h _ _ _ e') _ _ _ e
theorem any (p : Parser α) : p.Post fun _ => True := fun _ _ _ _ => trivial
theorem skip {f : α → Parser β} (hf : ∀ x, (f x).Post T) : Parser.Post (p >>= f) T := (any p).bind fun x _ => hf x
theorem pure' {x : α} (h : P x) : Parser.Post (pure x) P := fun _ _ _ e => by cases e; exact h
theorem ite {c : Prop} [Decidable c] {x y : Parser α} (h : c → x.Post P) (h' : ¬ c → y.Post P) :
    Parser.Post (if c then x else y) P := by split_ifs with e; exacts [h e, h' e]
theorem all (h : p.Post P) {b x} (e : p.all b = .ok x) : P x := by
  unfold Parser.all at e
  cases e' : p b with
  | error _ => rw [e'] at e; cases e
  | ok o =>
    rw [e'] at e
    change (if _ then _ else _) = _ at e
    split_ifs at e
    cases e
    exact h _ _ _ e'
theorem requests : Parser.Post requests (·.length ≤ 2) :=
  skip fun _ => skip fun _ => .ite (fun _ => pure' (by simp)) fun _ => skip fun _ => pure' (by simp)
end Parser.Post

end Sylvanite.Pw
