import Sylvanite.Proof.Math.Passwords.BridgeCostBase
import Sylvanite.Proof.Math.Passwords.EncRun
import Sylvanite.Proof.Math.Passwords.Thief
/-! A weakest precondition for the web server's programs, from a contract on the answers to their calls. -/
namespace Sylvanite.Pw.Harden
open Final Sylvanite.Comp
variable {K St SK W α β : Type}

/-- What is known in a state of the world: hashed strings, the references of keys, and what sessions run on. -/
structure Contract (K St W : Type) where
  f : Bytes → Block
  hard : Stretch → Bytes → Bytes → Bytes
  seen : W → Bytes → Prop
  key : W → K → Bytes → Prop
  st : W → St → Bytes → Bytes → Bytes → Prop
  out : Bytes → Bytes → Bytes → Bytes → Prop

/-- The calls of the web server. -/
def client : Call K St SK → Prop
  | .oprf .gen | .oprf (.corrupt _) | .oprf (.evaluate ..) => False
  | _ => True

namespace Contract
variable (C : Contract K St W)

structure Le (w w' : W) : Prop where
  seen : ∀ s, C.seen w s → C.seen w' s
  key : ∀ k r, C.key w k r → C.key w' k r
  st : ∀ s r t x, C.st w s r t x → C.st w' s r t x

theorem Le.refl (w) : C.Le w w := ⟨fun _ => id, fun _ _ => id, fun _ _ _ _ => id⟩
variable {C} in
theorem Le.trans {a b c} (h : C.Le a b) (h' : C.Le b c) : C.Le a c :=
  ⟨fun _ e => h'.seen _ (h.seen _ e), fun _ _ e => h'.key _ _ (h.key _ _ e), fun _ _ _ _ e => h'.st _ _ _ _ (h.st _ _ _ _ e)⟩

def Gives : ∀ q : Call K St SK, W → q.Ans → W → Prop
  | .block s, _, r, w' => r = C.f s ∧ C.seen w' s
  | .rand n, _, r, _ => r.length = n
  | .hard c s y, _, r, _ => r = C.hard c s y
  | .oprf (.validate _ kref), _, r, w' => ∀ k ∈ r, C.key w' k kref
  | .oprf (.blind k t x), w, r, w' => ∀ o ∈ r, ∀ ref, C.key w k ref → C.st w' o.2 ref t x
  | .oprf (.finalize s _), w, r, _ => ∀ y ∈ r, ∀ ref t x, C.st w s ref t x → C.out ref t x y
  | _, _, _, _ => True

def WP : Hon K St SK α → (α → W → Prop) → W → Prop
  | .pure a, Φ, w => Φ a w
  | .query q k, Φ, w => client q ∧ ∀ r w', C.Le w w' → C.Gives q w r w' → WP (k r) Φ w'
  | .sample _ k, Φ, w => ∀ b, WP (k b) Φ w

variable {C}
theorem WP.mono {c : Hon K St SK α} {Φ Ψ w} (h : C.WP c Φ w) (hm : ∀ a w, Φ a w → Ψ a w) : C.WP c Ψ w := by
  induction c generalizing w with
  | pure a => exact hm _ _ h
  | query q k ih => exact ⟨h.1, fun r w' l s => ih r (h.2 r w' l s)⟩
  | sample p k ih => exact fun b => ih b (h b)

theorem wp_bind (c : Hon K St SK α) (g : α → Hon K St SK β) (Φ w) :
    C.WP (c >>= g) Φ w ↔ C.WP c (fun a w => C.WP (g a) Φ w) w := by
  induction c generalizing w with
  | pure a => rfl
  | query q k ih => exact and_congr_right' (forall₄_congr fun r w' _ _ => ih r w')
  | sample p k ih => exact forall_congr' fun b => ih b w
theorem wp_map (g : α → β) (c : Hon K St SK α) (Φ w) :
    C.WP (g <$> c) Φ w ↔ C.WP c (fun a w => Φ (g a) w) w := wp_bind ..

theorem WP.sound {Q : Type} {R : Q → Type} {fit : ∀ q, R q → Prop} {h : ∀ q : Call K St SK, W → Comp Q R (q.Ans × W)}
    (J : W → Prop) (hh : ∀ q w, client q → J w → SP (fun _ => 0) fit (fun o => C.Le w o.2 ∧ C.Gives q w o.1 o.2 ∧ J o.2) (h q w) 0)
    {c : Hon K St SK α} {Φ w} (hc : C.WP c Φ w) (hw : J w) :
    SP (fun _ => 0) fit (fun o => Φ o.1 o.2 ∧ J o.2) (c.sim h w) 0 := by
  induction c generalizing w with
  | pure a => exact ⟨hc, hw⟩
  | query q k ih => exact (hh q w hc.1 hw).bind fun o e => ih _ (hc.2 _ _ e.1 e.2.1) e.2.2
  | sample p k ih => exact fun b _ => ih b (hc b) hw

variable (C) in
/-- From `w`, the world grows, a result satisfies `Φ` and an error `Ψ`. -/
def WE (c : Party K St SK α) (w : W) (Φ : α → W → Prop) (Ψ : Err → Prop) : Prop :=
  C.WP c.run (fun r w' => C.Le w w' ∧ match r with | .ok a => Φ a w' | .error e => Ψ e) w

namespace WE
variable {w : W} {Φ : α → W → Prop} {Ψ : Err → Prop}
theorem mono {c : Party K St SK α} {Φ' Ψ'} (h : C.WE c w Φ Ψ) (h₁ : ∀ a w', C.Le w w' → Φ a w' → Φ' a w')
    (h₂ : ∀ e, Ψ e → Ψ' e := by exact fun _ => id) : C.WE c w Φ' Ψ' :=
  WP.mono h fun | .ok a, w', e => ⟨e.1, h₁ a w' e.1 e.2⟩ | .error e, _, x => ⟨x.1, h₂ e x.2⟩
theorem pure' {a : α} (h : Φ a w) : C.WE (pure a : Party K St SK α) w Φ Ψ := ⟨.refl .., h⟩
theorem throw' {e} (h : Ψ e) : C.WE (throw e : Party K St SK α) w Φ Ψ := ⟨.refl .., h⟩
theorem bind {c : Party K St SK β} {g : β → Party K St SK α} {T} (h : C.WE c w T Ψ)
    (hg : ∀ b w', C.Le w w' → T b w' → C.WE (g b) w' Φ Ψ) : C.WE (c >>= g) w Φ Ψ := by
  unfold WE
  rw [ExceptT.run_bind, wp_bind]
  exact WP.mono h fun
    | .ok b, w', e => WP.mono (hg b w' e.1 e.2) fun _ _ x => ⟨e.1.trans x.1, x.2⟩
    | .error _, _, e => e
theorem map {c : Party K St SK β} {g : β → α} (h : C.WE c w (fun b => Φ (g b)) Ψ) : C.WE (g <$> c) w Φ Ψ := by
  rw [map_eq_pure_bind]; exact h.bind fun _ _ _ e => pure' e
theorem call (q : Call K St SK) (hq : client q := by trivial) : C.WE (call q) w (fun r w' => C.Gives q w r w') Ψ :=
  ⟨hq, fun _ _ l e => ⟨l, e⟩⟩
theorem need {e} (o : Option α) (h : Ψ e) : C.WE (need e o : Party K St SK α) w (fun a _ => o = some a) Ψ := by
  cases o; exacts [throw' h, pure' rfl]
theorem check {e} (p : Bool) (h : p = false → Ψ e) :
    C.WE (check e p : Party K St SK _) w (fun _ _ => p = true) Ψ := by
  cases p; exacts [throw' (h rfl), pure' rfl]
theorem lift (x : Except Err α) : C.WE (lift x : Party K St SK α) w (fun a _ => x = .ok a) fun _ => True := by
  cases x <;> exact ⟨.refl .., by trivial⟩
theorem hash (n l fs) : C.WE (hash n l fs : Party K St SK _) w
    (fun a w' => a = hashF C.f n l fs ∧ C.seen w' (frame l fs)) Ψ :=
  map ((call _).mono fun _ _ _ e => ⟨by rw [e.1]; rfl, e.2⟩)
theorem rand (n) : C.WE (rand n : Party K St SK _) w (fun a _ => a.length = n) Ψ := call _
theorem mapM {ι} {g : ι → Party K St SK α} {P : ι → α → W → Prop} {I : W → Prop}
    (hI : ∀ a b, C.Le a b → I a → I b) (hP : ∀ i x a b, C.Le a b → P i x a → P i x b)
    (h : ∀ i w, I w → C.WE (g i) w (P i) Ψ) (l : List ι) (hw : I w) :
    C.WE (l.mapM g) w (fun o w' => List.Forall₂ (P · · w') l o) Ψ := by
  induction l generalizing w with
  | nil => exact pure' .nil
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (h i w hw).bind fun a w₁ l₁ e => (ih (hI _ _ l₁ hw)).bind fun _ w₂ l₂ e' => pure' (.cons (hP _ _ _ _ l₂ e) e')
theorem mask (l fs d) : C.WE (mask l fs d : Party K St SK _) w (fun a _ => a = maskF C.f l fs d) Ψ := by
  refine (mapM (I := fun _ => True) (P := fun i a _ => hashF C.f 136 l (fs ++ [le64 i]) = a) (by simp) (by simp)
    (fun i w _ => (hash _ _ _).mono fun _ _ _ e => e.1.symm) _ trivial).bind fun o _ _ e => pure' ?_
  have := List.forall₂_map_left_iff.2 e
  rw [List.forall₂_eq_eq_eq] at this
  rw [maskF, padF, this]
end WE

/-- The string that gives rw, and the string of an envelope's tag. -/
def rwS (C : Contract K St W) (c : Stretch) (k t x y : Bytes) : Bytes :=
  frame "rw" [k, t, c.bytes, hashF C.f 32 "salt" [k, t], x, y, C.hard c (hashF C.f 32 "salt" [k, t]) y]
def tagS (key e account : Bytes) : Bytes := frame "envelope tag" [key, e.take 64, str "harden", account]

namespace WE
variable {w : W} {Ψ : Err → Prop}
theorem rw (c k t x y) : C.WE (rw c k t x y : Party K St SK _) w
    (fun a w' => a = rwF C.f C.hard c k t x y ∧ C.seen w' (C.rwS c k t x y)) Ψ :=
  (hash _ _ _).bind fun _ _ _ e => (call _).bind fun _ _ _ e' => (hash _ _ _).mono fun _ _ _ h => by
    obtain rfl := e.1; obtain rfl : _ = C.hard .. := e'; exact h
theorem disclose (k a e) : C.WE (disclose k [str "harden", a] e : Party K St SK _) w
    (fun s w' => discloseF C.f k [str "harden", a] e = .ok s ∧ C.seen w' (tagS k e a))
    fun _ => discloseF C.f k [str "harden", a] e = .error .denied :=
  (check _ fun h => by simp_all [discloseF]).bind fun _ _ _ h₁ => (hash _ _ _).bind fun _ _ _ h₂ =>
    (check _ fun h => by simp_all [discloseF]).bind fun _ _ l h₃ => (mask _ _ _).mono fun _ _ l' h₄ =>
      ⟨by simp_all [discloseF], l'.seen _ (l.seen _ h₂.2)⟩
theorem enclose (k a) {s : Bytes} (hs : s.length = 32) : C.WE (enclose k [str "harden", a] s : Party K St SK _) w
    (fun e w' => e.length = num(64 + digestBytes) ∧ discloseF C.f k [str "harden", a] e = .ok s ∧ C.seen w' (tagS k e a)) Ψ :=
  (rand _).bind fun n _ _ hn => (mask _ _ _).bind fun _ _ _ h₁ => (hash _ _ _).bind fun _ _ _ h₂ => pure' <| by
    obtain rfl := h₁; obtain ⟨rfl, h⟩ := h₂
    refine ⟨(length_encloseF ..).trans (by rw [hs, hn]), discloseF_encloseF _ _ _ hs hn, ?_⟩
    rwa [tagS, List.take_left' (by simp [hs, hn])]
theorem finalize {ref t x} (ps : List (Pending St)) (b) (h : ∀ p ∈ ps, C.st w p.1 ref t x) :
    C.WE (finalize ps b : Party K St SK _) w (fun o _ => ∀ y ∈ o.1, C.out ref t x y) (· ≠ .denied) := by
  induction ps generalizing b w with
  | nil => exact pure' (by simp)
  | cons p ps ih =>
    refine (check _ (by simp)).bind fun _ _ l₁ _ => (call _).bind fun _ _ l₂ e => (need _ (by simp)).bind
      fun y _ l₃ e' => (ih _ fun p m => l₃.st _ _ _ _ (l₂.st _ _ _ _ (l₁.st _ _ _ _ (h p (.tail _ m))))).bind
        fun _ _ _ o => pure' (List.forall_mem_cons.2 ⟨e y e' _ _ _ (l₁.st _ _ _ _ (h p (.head _))), o⟩)
theorem agree {ref t x} (ps : List (Pending St)) (b) (h : ∀ p ∈ ps, C.st w p.1 ref t x) :
    C.WE (agree ps b : Party K St SK _) w (fun y _ => C.out ref t x y) (· ≠ .denied) :=
  (finalize ps b h).bind fun _ _ _ o => (need _ (by simp)).bind fun y _ _ e => (check _ (by simp)).bind
    fun _ _ _ _ => pure' (o y (List.mem_of_mem_head? e))
end WE
end Contract

theorem Record.read_eq_ok {b r} : Record.read.all b = .ok r ↔
    r.handle.length = 32 ∧ r.stretch.ok ∧ r.envelope.length = num(64 + digestBytes) ∧ r.bytes = .ok b := by
  simp only [Parser.all_eq_ok, Record.read, Parser.bind_eq_ok]
  constructor
  · rintro ⟨n, r₁, h₁, h⟩
    obtain ⟨a, la, rfl, rfl⟩ := num_eq_ok.1 h₁
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 la
    by_cases e : ofBe [x] = 1
    · simp only [e, ne_eq, not_true, if_false, Parser.bind_eq_ok, field8_eq_ok, take_eq_ok, Stretch.read_eq_ok] at h
      obtain ⟨_, _, ⟨z, hz, rfl⟩, _, _, ⟨lh, rfl⟩, _, _, ⟨ok, rfl⟩, _, _, ⟨le, rfl⟩, h⟩ := h
      cases h
      have : x = 1 := by apply BitVec.eq_of_toNat_eq; simpa [ofBe] using e
      exact ⟨lh, ok, le, by simp [Record.bytes, hz, this, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩
    · simp only [e, ne_eq, not_false_eq_true, if_true, Parser.bind_eq_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      cases h
  · rintro ⟨lh, ok, le, h⟩
    cases hz : put8 r.kref with
    | error => simp [Record.bytes, hz, Bind.bind, Except.bind] at h
    | ok z =>
      simp only [Record.bytes, hz, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨1, z ++ (r.handle ++ (r.stretch.bytes ++ (r.envelope ++ []))), by simpa using num_byte 1 _, ?_⟩
      simp only [ne_eq, not_true, if_false, Parser.bind_eq_ok, field8_eq_ok, take_eq_ok, Stretch.read_eq_ok]
      exact ⟨_, _, ⟨z, hz, rfl⟩, _, _, ⟨lh, rfl⟩, _, _, ⟨ok, rfl⟩, _, [], ⟨le, rfl⟩, rfl⟩

end Sylvanite.Pw.Harden
