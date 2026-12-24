import Refine.Nilas.Proof.Game.Top
/-! # A step of the model reads the tables at points that fit their byte form -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function

/-- Along the run that `f` answers, the program calls points of `E` alone. -/
def Within' {Q α : Type} {R : Q → Type} (E : Q → Prop) (f : (x : Q) → R x) : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => True
  | .ask x k => E x ∧ Within' E f (k (f x))
section
variable {Q α β : Type} {R : Q → Type} {E : Q → Prop} {f f' : (x : Q) → R x}
theorem eval_congr (h : ∀ x, E x → f x = f' x) {p : Prog Q R α} (hp : Within' E f p) : eval f p = eval f' p := by
  induction p with
  | ret a => rfl
  | draw l k ih => rfl
  | ask x k ih => show eval f (k (f x)) = eval f' (k (f' x)); rw [← h x hp.1]; exact ih _ hp.2
theorem within_bind {p : Prog Q R α} {k : α → Prog Q R β} (hp : Within' E f p) (hk : ∀ a, eval f p = some a → Within' E f (k a)) :
    Within' E f (p >>= k) := by
  induction p with
  | ret a => exact hk a rfl
  | draw l c ih => trivial
  | ask x c ih => exact ⟨hp.1, ih _ hp.2 hk⟩
theorem within_pure (a : α) : Within' E f (pure a : Prog Q R α) := True.intro
theorem within_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : c → Within' E f p) (h' : ¬ c → Within' E f p') :
    Within' E f (if c then p else p') := by split <;> simp [*]
theorem within_mapM {γ : Type} (l : List γ) (z : γ → Prog Q R α) (h : ∀ x ∈ l, Within' E f (z x)) : Within' E f (l.mapM z) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact within_bind (h a (by simp)) fun _ _ => within_bind (ih fun x hx => h x (by simp [hx])) fun _ _ => trivial
end

variable {P : Nilas.Params} {set : ℕ} (f : (x : Nilas.Point Bytes P.b) → x.Ans) (a : Rho × Mat)
theorem within_G {α : Type} {x : Nilas.Point Bytes P.b} {k : x.Ans → Nilas.Code Bytes P.b α} (hx : Encodable set x)
    (hk : ∀ v, Within' (Encodable set) f (k v)) : Within' (Encodable set) f (Nilas.G x >>= k) := ⟨hx, hk _⟩
theorem within_offer {p L i s op} (hL : Encodable set (b := P.b) (.list L)) (hi : i < 256) :
    Within' (Encodable set) f (Nilas.offer P a p L i s op) :=
  within_G f hL fun _ => within_G f hi fun _ => within_pure _
theorem within_open {S ds salt sum τ} {r : Nilas.Run Bytes P.b} (hn : r.L.n ≤ 128) (h1 : τ.notBefore < 2 ^ 64)
    (h2 : τ.notAfter < 2 ^ 64) (hT : P.T < 256) : Within' (Encodable set) f (Nilas.open P S ds salt sum τ r) := by
  unfold Nilas.open
  refine within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => within_pure _) fun c2 =>
    within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => within_pure _) fun c4 => ?_
  rw [not_not] at c2 c4
  exact within_G f ⟨by have := c2.1.1; omega, by have := c2.1.1; have := c2.2; omega,
    fun j hj => by have := c2.1.2.2.1 j hj; omega, h1, h2, c4.2.2⟩ fun _ => within_G f True.intro fun _ => within_pure _
theorem within_finish {ops} {r : Nilas.Run Bytes P.b} (hS : ∀ o ∈ r.opened, ∀ j ∈ o.S, j < 256) :
    Within' (Encodable set) f (Nilas.finish P a ops r) := by
  unfold Nilas.finish
  split
  · next o e _ =>
    exact within_ite (fun _ => within_pure _) fun _ => within_bind (within_mapM _ _ fun x hx =>
      ⟨hS o e _ (List.of_mem_zip hx).1, True.intro⟩) fun got _ => within_ite (fun _ => within_pure _) fun _ => within_pure _
  · exact within_pure _
theorem within_commit {y op} {r : Nilas.Run Bytes P.b} (hi : r.i < 256) : Within' (Encodable set) f (Nilas.commit P a y op r) := by
  unfold Nilas.commit
  split
  · exact within_ite (fun _ => within_G f hi fun _ => within_pure _) fun _ => within_pure _
  · exact within_pure _
theorem take_length (m : ℕ) (h : m ≤ 256) (o : Out) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn]; omega
theorem hashed_key (k : PK) : Hashed k.encode := .inl (by
  rw [PK.encode_form, List.length_append, bitPack, List.length_ofFn, List.length_ofFn])
theorem hashed_message (o : Out) (ctx M : Bytes) : Hashed (take 64 o ++ Nilas.formatted ctx M) := .inr (by
  rw [List.getElem?_append_right (take_length 64 (by omega) o).le, take_length 64 (by omega) o]; rfl)
theorem within_reveal {n salt ds sum ctx M} {r : Nilas.Run Bytes P.b} :
    Within' (Encodable set) f (Nilas.reveal P a n salt ds sum ctx M r) := by
  unfold Nilas.reveal
  split
  · refine within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => within_pure _) fun _ =>
      within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => within_pure _) fun _ =>
      within_bind ⟨hashed_key _, hashed_message .., True.intro⟩ fun mu e => within_G f ?_ fun _ => within_pure _
    simp only [digest, eval_bind, eval_hashH, Option.bind_some, eval_pure, Option.some.injEq] at e
    show mu.length = 64
    rw [← e, take, List.length_take, List.length_ofFn]; rfl
  · exact within_pure _
theorem within_answer {n ops} {r : Nilas.Run Bytes P.b} (hS : ∀ o ∈ r.opened, ∀ j ∈ o.S, j < 256)
    (hm : ∀ e ∈ r.nonces n, ∀ β ∈ e.bound, β.mu.length = 64) : Within' (Encodable set) f (Nilas.answer P a n ops r) := by
  unfold Nilas.answer
  split
  · next o _ _ _ β e e' =>
    have := hm _ e' β rfl
    exact within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => within_pure _) fun _ =>
      within_bind (within_mapM _ _ fun x hx => ⟨hS o e _ (List.of_mem_zip hx).1, True.intro⟩) fun got _ =>
      within_ite (fun _ => within_pure _) fun _ => within_bind ⟨.inl (by
        rw [List.length_append, this, w1Encode_form, bitPack, List.length_ofFn]; omega),
        .inl ((take_length 48 (by omega) _).trans_le (by omega)), True.intro⟩ fun _ _ =>
      within_ite (fun _ => within_pure _) fun _ => within_pure _
  · exact within_pure _

variable {Y : Setting} (C : Calls Y) (g : Y.Table) (keys : List (Bytes × Kept))
/-- A step whose value on the crate's oracles is known has that value on the tables. -/
theorem on_tables {α : Type} {p : Nilas.Code Bytes Y.P.b α} {v : α}
    (hp : Within' (Encodable Y.set) (ans (C.O g a) Y.set Y.P.b) p) (h : eval (ans (C.O g a) Y.set Y.P.b) p = some v) :
    eval g p = some v := (eval_congr (C.tables g a) hp).symm.trans h
/-- The law of a program of the parties inside the model's game. -/
theorem fixed_lift {α : Type} (p : Nilas.Code Bytes Y.P.b α) :
    Common.fixed g ((Nilas.lift Y.P Y.I p).via (Nilas.signing Y.P Y.I keys)) = Common.fixed g p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
/-- A request to a run of an honest party, whose step has a known value. -/
theorem fixed_onRun {α : Type} {ℓ : ℕ} {m : Nilas.State Y.P Y.I} {z : Nilas.Run Bytes Y.P.b}
    {step : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b (Nilas.Result Bytes Y.P.b α)} {v}
    (hz : m.runs ℓ = some z) (hc : z.p ∉ m.corrupt) (h : eval g (step z) = some v) :
    Common.fixed g ((Nilas.onRun Y.P Y.I ℓ m step).via (Nilas.signing Y.P Y.I keys)) =
      PMF.pure (v.1, { m with runs := update m.runs ℓ (some v.2) }) := by
  simp only [Nilas.onRun, hz, if_neg hc]
  show Common.fixed g (Prog.via _ (Prog.bind _ _)) = _
  rw [via_bind, fixed_bind, fixed_lift, fixed_of_eval g _ _ h, PMF.pure_bind]; rfl
/-- The relation after one run has moved on all three sides. -/
theorem Rel.update {O : Oracles} {ps} {s : State} {t : NotesE} {m : Nilas.State Y.P Y.I} (r : Rel O ps s t m) (ℓ : ℕ)
    {x y z} (h : RunRel O ps x y z) : Rel O ps { s with runs := update s.runs ℓ (some x) }
      { t with runs := update t.runs ℓ (some y) } { m with runs := update m.runs ℓ (some z) } :=
  ⟨r.sound, r.keys, r.corrupt, r.noted, r.next, r.counted, r.log, (fun j => by
    by_cases e : j = ℓ
    · subst e; simp only [update_self]; exact h
    · simp only [update_of_ne e]; exact r.runs j), r.parties, r.coins⟩
theorem refusal_abortOf {k : Abort} {e : Nilas.Abort} (h : abortOf k = some e) : refusal e = k := by
  cases k <;> cases h <;> rfl
end Refine.Nilas.Code
