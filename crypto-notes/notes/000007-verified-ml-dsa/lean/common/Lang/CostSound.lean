import Lang.Cost
/-! Cost bounds for the parts of a run, in any monad with a notion of cost: failure, lists, XOF reads, checks, values and loops. -/
namespace MlDsa.Lang
universe u
namespace Graded
variable {m : Type → Type u} [Monad m] (M : Graded m)

def opt : Graded (OptionT m) where
  G n x P := M.G n x.run fun o => ∀ v, o = some v → P v
  pure h := M.pure fun _ e => by cases e; exact h
  bind := fun {_ _ _ b _ _ _ _} hx hf => M.bind hx fun
    | none, _ => M.mono (M.pure (P := fun o => ∀ v, o = some v → _) nofun) (Nat.zero_le b) fun _ h => h
    | some v, h => hf v (h v rfl)
  mono h hab hP := M.mono h hab fun _ h v e => hP v (h v e)

theorem bind0 {α β : Type} {b : Nat} {x : m α} {f : α → m β} {P : α → Prop} {Q : β → Prop}
    (h : M.G 0 x P) (hf : ∀ v, P v → M.G b (f v) Q) : M.G b (x >>= f) Q := by
  have := M.bind h hf; rwa [Nat.zero_add] at this

theorem lift {α : Type} {n : Nat} {x : m α} {P : α → Prop} (h : M.G n x P) : M.opt.G n (OptionT.lift x) P :=
  M.bind (b := 0) h fun _ hv => M.pure fun _ e => by cases e; exact hv

theorem fail {α : Type} {P : α → Prop} : M.opt.G 0 (failure : OptionT m α) P :=
  M.pure (P := fun o => ∀ v, o = some v → P v) nofun

theorem mapM_loop {α β : Type} {c : Nat} {f : α → m β} {P : α → β → Prop} (h : ∀ a, M.G c (f a) (P a))
    (R : List α → List β → Prop) (hR : ∀ l k a b, R l k → P a b → R (l ++ [a]) (k ++ [b]))
    (l pre : List α) (acc : List β) (h0 : R pre acc.reverse) :
    M.G (l.length * c) (List.mapM.loop f l acc) (R (pre ++ l)) := by
  induction l generalizing pre acc with
  | nil => exact M.mono (M.pure (P := R (pre ++ [])) (by simpa using h0)) (Nat.zero_le _) fun _ h => h
  | cons a l ih =>
    have := M.bind (h a) fun b hb => ih (pre ++ [a]) (b :: acc) (by simpa using hR _ _ a b h0 hb)
    exact M.mono this (by simp [Nat.succ_mul, Nat.add_comm]) fun v hv => by simpa using hv

theorem mapM {α β : Type} {c : Nat} {f : α → m β} {P : α → β → Prop} (h : ∀ a, M.G c (f a) (P a))
    (R : List α → List β → Prop) (h0 : R [] []) (hR : ∀ l k a b, R l k → P a b → R (l ++ [a]) (k ++ [b])) (l : List α) :
    M.G (l.length * c) (l.mapM f) (R l) := M.mapM_loop h R hR l [] [] h0

theorem mapM0 {α β : Type} {f : α → m β} {P : α → β → Prop} (h : ∀ a, M.G 0 (f a) (P a)) (l : List α) :
    M.G 0 (l.mapM f) fun _ => True := M.mapM h (fun _ _ => True) trivial (fun _ _ _ _ _ _ => trivial) l

variable {ask : XQ → m Chunk} {emit : Ev → m Unit}

theorem xof (ha : ∀ q, M.G 1 (ask q) fun _ => True) (d : Dom) (x : Bytes) (k : Nat) :
    M.G ((k + 63) / 64) (xof ask d x k) fun _ => True := by
  have := M.bind (b := 0) (M.mapM (f := fun j => ask (d, x, j)) (P := fun _ _ => True) (fun _ => ha _) (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ => trivial) (List.range ((k + 63) / 64))) fun ys _ =>
    M.pure (a := (ys.flatMap Chunk.bytes).take k) (P := fun _ => True) trivial
  exact M.mono this (by simp) fun _ h => h

variable (he : ∀ e, M.G 0 (emit e) fun _ => True)
include he

theorem check (b : Bool) : M.opt.G 0 (check emit b) fun _ => b = true := by
  cases b
  · exact M.opt.bind0 (M.lift (he _)) fun _ _ => M.fail
  · exact M.opt.pure rfl

theorem value (s : St) (e : Expr) : M.opt.G 0 (value emit s e) fun v => e.eval s = some v := by
  refine M.opt.bind0 (M.lift (he _)) fun _ _ => ?_
  cases e.eval s
  · exact M.opt.bind0 (M.lift (he _)) fun _ _ => M.fail
  · exact M.opt.pure rfl

theorem shown (s : St) (e : Expr) : M.opt.G 0 (shown emit s e) fun v => e.eval s = some v :=
  M.opt.bind0 (M.value he s e) fun _ h => M.opt.bind0 (M.lift (he _)) fun _ _ => M.opt.pure h

omit he in
theorem loop {c : Nat} {I : St → Prop} {f : Nat → St → OptionT m St} (h : ∀ k s, I s → M.opt.G c (f k s) I)
    (n k : Nat) (s : St) (hs : I s) : M.opt.G (n * c) (loop f n k s) I := by
  induction n generalizing k s with
  | zero => exact M.opt.mono (M.opt.pure hs) (Nat.zero_le _) fun _ h => h
  | succ n ih =>
    exact M.opt.mono (M.opt.bind (h k s hs) fun t ht => ih (k + 1) t ht) (by simp [Nat.succ_mul, Nat.add_comm]) fun _ h => h

end Graded
end MlDsa.Lang
