import Lang.Cost
/-! The static cost bounds the cost of a run, in any monad with a notion of cost. -/
namespace Threshold.Lang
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

variable {ask : XQ → m Chunk} {emit : Ev Store → m Unit}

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

theorem region {Γ : Sizes} {s : St} (hs : Sized Γ s) (x : Slice) :
    M.opt.G 0 (region emit s x) fun r => ∀ n, x.bound Γ = some n → r.len ≤ n :=
  M.opt.bind0 (M.shown he _ _) fun off _ => M.opt.bind0 (M.shown he _ _) fun len hl => M.opt.bind0 (M.check he _) fun _ hc =>
    M.opt.pure fun n hn => by
      show len ≤ n
      unfold Slice.bound at hn
      split at hn
      · rename_i k hk; rw [hk] at hl; cases hl; cases hn; exact Nat.le_refl _
      · have := hs _ _ hn; have := of_decide_eq_true hc; omega

omit he in
theorem loop {c : Nat} {I : St → Prop} {f : Nat → St → OptionT m St} (h : ∀ k s, I s → M.opt.G c (f k s) I)
    (n k : Nat) (s : St) (hs : I s) : M.opt.G (n * c) (loop f n k s) I := by
  induction n generalizing k s with
  | zero => exact M.opt.mono (M.opt.pure hs) (Nat.zero_le _) fun _ h => h
  | succ n ih =>
    exact M.opt.mono (M.opt.bind (h k s hs) fun t ht => ih (k + 1) t ht) (by simp [Nat.succ_mul, Nat.add_comm]) fun _ h => h

theorem exec (ha : ∀ q, M.G 1 (ask q) fun _ => True) (c : Stmt) {Γ : Sizes} {s : St} (hs : Sized Γ s) {n : Nat}
    (hn : cost Γ c = some n) : M.opt.G n (exec ask emit c s) (Sized Γ) := by
  induction c generalizing Γ s n with
  | skip => cases hn; exact M.opt.pure hs
  | seq a b iha ihb =>
    simp only [cost, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    exact M.opt.bind (iha hs hx) fun t ht => ihb ht hy
  | set x e => cases hn; exact M.opt.bind0 (M.value he _ _) fun _ _ => M.opt.pure hs
  | put a i e =>
    cases hn
    exact M.opt.bind0 (M.shown he _ _) fun _ _ => M.opt.bind0 (M.value he _ _) fun _ _ =>
      M.opt.bind0 (M.check he _) fun _ _ => M.opt.pure (hs.change _ _ fun _ => by simp [wr])
  | ite c a b iha ihb =>
    simp only [cost, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    refine M.opt.bind0 (M.shown he _ _) fun v _ => ?_
    by_cases h : v = 0
    · simp only [h, if_true]; exact M.opt.mono (ihb hs hy) (Nat.le_max_right ..) fun _ h => h
    · simp only [h, if_false]; exact M.opt.mono (iha hs hx) (Nat.le_max_left ..) fun _ h => h
  | «for» i lo hi body ih =>
    simp only [cost, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, hn⟩ := hn
    refine M.opt.bind0 (M.shown he _ _) fun l hl => M.opt.bind0 (M.shown he _ _) fun h hh =>
      M.opt.mono (M.loop (I := Sized Γ) (fun k t ht => ih (s := t.set i k) ht hx) _ _ _ hs) ?_ fun _ h => h
    unfold times at hn
    split at hn
    · cases hn; exact Nat.le_refl _
    · split at hn
      · cases hn; cases hl; cases hh; exact Nat.le_refl _
      · cases hn; cases hh; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      · cases hn
  | call h body res x args arrs ih =>
    refine M.opt.bind0 (M.opt.mapM0 (M.value he s) _) fun vs _ => M.opt.bind0
      (M.opt.mapM (M.region he hs) (fun l k => Under (l.map (·.bound Γ)) (k.map s.read)) .nil ?_ arrs) fun rs hrs =>
      M.opt.bind0 (M.check he _) fun _ _ => M.opt.bind (b := 0) (ih (Sized.frame hrs h vs) (by rwa [cost] at hn)) fun t _ =>
      M.opt.bind0 (M.value he _ _) fun _ _ => M.opt.pure ?_
    · intro l k a b hR hb
      rw [List.map_append, List.map_append]
      refine hR.append (.cons (fun n hn => Nat.le_trans ?_ (hb n hn)) .nil)
      simp only [St.read, slice, Array.size_extract]; omega
    · cases x <;> exact hs.back _ _ _ _
  | xof d dst parts =>
    simp only [cost, Option.map_eq_some_iff] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    exact M.opt.bind0 (M.opt.mapM0 (M.region he hs) _) fun _ _ => M.opt.bind0 (M.region he hs _) fun r hr =>
      M.opt.bind0 (M.lift (he _)) fun _ _ => M.opt.mono (M.opt.bind (b := 0) (M.lift (M.xof ha _ _ _)) fun _ _ =>
        M.opt.pure (hs.write _ _)) (by have := hr k hk; omega) fun _ h => h
  | reveal x e =>
    cases hn; exact M.opt.bind0 (M.value he _ _) fun _ _ => M.opt.bind0 (M.lift (he _)) fun _ _ => M.opt.pure hs
  | reveals dst src =>
    cases hn
    exact M.opt.bind0 (M.region he hs _) fun _ _ => M.opt.bind0 (M.region he hs _) fun _ _ =>
      M.opt.bind0 (M.check he _) fun _ _ => M.opt.bind0 (M.lift (he _)) fun _ _ => M.opt.pure (hs.write _ _)
  | commit a b c =>
    cases hn
    exact M.opt.bind0 (M.region he hs _) fun _ _ => M.opt.bind0 (M.region he hs _) fun _ _ =>
      M.opt.bind0 (M.check he _) fun _ _ => M.opt.bind0 (M.lift (he _)) fun _ _ => M.opt.pure (hs.write _ _)
  | reply a b =>
    cases hn
    exact M.opt.bind0 (M.region he hs _) fun _ _ => M.opt.bind0 (M.region he hs _) fun _ _ =>
      M.opt.bind0 (M.lift (he _)) fun _ _ => M.opt.pure hs
  | stop => cases hn; exact M.fail

theorem run (ha : ∀ q, M.G 1 (ask q) fun _ => True) (p : Proc) (ins : List Bytes) {n : Nat} (hn : p.cost = some n) :
    M.G n (p.run ask emit ins) fun _ => True := by
  refine M.bind (b := 0) (M.opt.bind0 (M.check he _) fun _ hf => M.exec he ha _ (Sized.frame ?_ _ _) hn) fun _ _ => M.pure trivial
  simp only [Head.fits, Bool.and_eq_true, beq_iff_eq] at hf
  exact under_none (by simpa using hf.1.2)

end Graded
end Threshold.Lang
