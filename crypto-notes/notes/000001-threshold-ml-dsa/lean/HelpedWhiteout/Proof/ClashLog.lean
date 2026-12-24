import HelpedWhiteout.Proof.Base
/-! # Each step adds at most one event, whose digest is an answer of the oracle -/
noncomputable section
namespace HelpedWhiteout.Plan.Clash
open Common Common.Hop Classical Finset Function
variable {G : Setting} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Paths with answers of a given kind -/
/-- Each result meets `P` on the paths whose answers meet `ok`. -/
def Along (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Along ok P (k b)
  | .ask x k => ∀ r, ok x r → Along ok P (k r)
section Paths
variable {ok : (x : Q) → R x → Prop} {P : α → Prop} {P' : β → Prop}
theorem along_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Along ok P p) (hf : ∀ a, P a → Along ok P' (f a)) :
    Along ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r h => ih r (hp r h)
theorem along_true (p : Prog Q R α) : Along ok (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact fun r _ => ih r
theorem along_any (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Along ok P' (f a)) : Along ok P' (p >>= f) :=
  along_bind (along_true p) fun a _ => hf a
theorem along_serve {ok' : (x : Q') → R' x → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Along ok' (fun r => ok x r.1) (h x s)) {p : Prog Q R α} (hp : Along ok P p) (s : σ) :
    Along ok' (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact along_bind (hh x s) fun r e => ih r.1 (hp r.1 e) r.2
theorem Along.leaves {p : Prog Q R α} (hp : Along (fun _ _ => True) P p) : Leaves P p := by
  induction p with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r trivial)
theorem Along.fixed {g : (x : Q) → R x} {p : Prog Q R α} (hp : Along (fun x r => g x = r) P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; cases (PMF.mem_support_pure_iff ..).1 hb; exact hp
  | draw q k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (hp b) a hb
  | ask x k ih => exact ih _ (hp _ rfl)
end Paths

/-! ## The events of a step -/
variable (ok : (z : Point G) → z.Ans → Prop) (tr : Bytes)
abbrev Entry (G : Setting) := Book.Event G.N Dig (Fin 128) (Bytes × Pad G.b) Bytes
/-- The digest of a dealt request and the `μ` of a bound one are answers at their points. -/
def Good : Entry G → Prop
  | .dealt _ b _ _ => ok (.order b.toOrder) b.rid
  | .bound _ _ msg rq => ∃ o, ok (.h (tr ++ msg)) o ∧ rq.rest.1 = take 64 o
  | _ => True
def Grows (s s' : Mem G) : Prop := ∃ l, s'.log = l ++ s.log ∧ l.length ≤ 1 ∧ ∀ e ∈ l, Good ok tr e
/-- The same for a move of the machine. -/
def Fair : Step G → Prop
  | .deal _ b _ _ => ok (.order b.toOrder) b.rid
  | .reveal _ msg rq => ∃ o, ok (.h (tr ++ msg)) o ∧ rq.rest.1 = take 64 o
  | _ => True
/-- The answers to the calls of the oracles meet `ok`. -/
def lift : (x : Hook G) → x.Ans → Prop | .ask z, r => ok z r | _, _ => True
variable {ok tr} {s : Mem G}
theorem Grows.refl : Grows ok tr s s := ⟨[], rfl, by simp, by simp⟩
theorem grows_one {s' : Mem G} (e : Entry G) (h : s'.log = e :: s.log) (g : Good ok tr e) : Grows ok tr s s' :=
  ⟨[e], h, le_rfl, by simpa using g⟩
theorem grows_write (p a l) {e : _ → Entry G} (g : ∀ sv, Good ok tr (e sv)) : Grows ok tr s (s.write Book.all p a l e) := by
  unfold Book.State.write; split_ifs
  exacts [grows_one _ rfl (g _), ⟨[], rfl, by simp, by simp⟩]
theorem grows_elim {γ : Type} (o : Option γ) {f : γ → Mem G} (h : ∀ a, Grows ok tr s (f a)) : Grows ok tr s (o.elim s f) := by
  cases o; exacts [.refl, h _]
theorem grows_next (x : Step G) (h : Fair ok tr x) : Grows ok tr s (next s x) := by
  cases x with
  | start p i => exact ⟨[], rfl, by simp, by simp⟩
  | restore i sv => exact grows_one _ rfl trivial
  | hello p x => exact grows_elim _ fun a => grows_one _ rfl trivial
  | deal p b keep cm =>
    refine grows_elim _ fun a => ?_
    dsimp only; split_ifs
    all_goals first | exact grows_write _ _ _ fun _ => h | exact grows_write _ _ _ fun _ => trivial | exact ⟨[], rfl, by simp, by simp⟩
  | admit p rid all =>
    refine grows_elim _ fun a => grows_elim _ fun u => ?_
    cases all; exacts [⟨[], rfl, by simp, by simp⟩, grows_one _ rfl trivial]
  | reveal p msg rq => exact grows_elim _ fun a => grows_elim _ fun u => grows_one _ rfl h
  | answer p rid k e =>
    refine grows_elim _ fun a => grows_elim _ fun u => grows_elim _ fun rq => ?_
    cases e; exacts [⟨[], rfl, by simp, by simp⟩, grows_one _ rfl trivial]
  | close p rid => exact grows_elim _ fun a => grows_elim _ fun u => grows_one _ rfl trivial
  | settle p t R => exact grows_elim _ fun a => grows_write _ _ _ fun _ => trivial
theorem along_elim {γ : Type} {ok : (x : Q) → R x → Prop} {P : α → Prop} (o : Option γ) {p : Prog Q R α} {f : γ → Prog Q R α}
    (hp : Along ok P p) (h : ∀ a, Along ok P (f a)) : Along ok P (o.elim p f) := by cases o; exacts [hp, h _]
theorem along_ite {ok : (x : Q) → R x → Prop} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α}
    (h : Along ok P p) (h' : Along ok P p') : Along ok P (if c then p else p') := by split_ifs <;> assumption
theorem along_within {p x f} (h : ∀ a, Along (lift ok) (fun r => Grows ok tr s r.2) (f a)) :
    Along (lift ok) (fun r => Grows ok tr s r.2) (within s p x f) := along_ite (along_elim _ Grows.refl h) Grows.refl
theorem along_step (x : Move G) : Along (lift ok) (fun r => Grows ok tr s r.2) (step tr s x) := by
  cases x with
  | ask x => exact fun _ _ => Grows.refl
  | peek => exact Grows.refl
  | start p i => show Grows ok tr s (ite ..); split_ifs; exacts [grows_next _ trivial, .refl]
  | restore i sv => show Grows ok tr s (ite ..); split_ifs; exacts [grows_next _ trivial, .refl]
  | hello p => exact fun x => along_within fun a => grows_next _ trivial
  | deal p r keep =>
    exact fun d hd => along_within fun a => along_ite (along_any _ fun _ => along_any _ fun _ => grows_next _ hd) (grows_next _ hd)
  | admit p rid all tag =>
    exact along_within fun a => along_elim _ Grows.refl fun u => along_any _ fun _ => along_ite (grows_next _ trivial) Grows.refl
  | reveal p msg rid k L sum =>
    exact fun o ho => along_within fun a => along_elim _ Grows.refl fun u => along_any _ fun _ => grows_next _ ⟨o, ho, rfl⟩
  | answer p rid k sd =>
    exact along_within fun a => along_elim _ Grows.refl fun u => along_elim _ Grows.refl fun rq => along_any _ fun _ => grows_next _ trivial
  | close p rid => exact along_within fun a => along_elim _ Grows.refl fun u => along_any _ fun _ => grows_next _ trivial
  | settle p t R tag => exact along_within fun a => along_any _ fun _ => along_ite (grows_next _ trivial) Grows.refl
theorem along_real (x : Hook G) (t : Secrets G) : Along ok (fun r => lift ok x r.1) (real x t) := by
  cases x with
  | ask z => exact fun _ h => h
  | _ => exact along_true _
theorem along_served (x : Move G) (t : Secrets G) : Along ok (fun r => Grows ok tr s r.1.2) ((step tr s x).serve real t) :=
  along_serve along_real (along_step x) t
end HelpedWhiteout.Plan.Clash
