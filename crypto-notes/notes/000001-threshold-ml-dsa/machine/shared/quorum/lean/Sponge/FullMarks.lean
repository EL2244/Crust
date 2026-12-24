import Sponge.FullMarksA
import Lang.Cost
/-! Over Keccak-f, the program in which ML-KEM asks oracles has the marks of the released program. -/
namespace Threshold.Lang
open Sponge (keccakF)
open Processor (Few)
open KCode.Ora (asks asking)

def short (b : Sizes) : Bool := b.all (·.isSome) && (b.map (·.getD 0)).sum < 168
def shaOk (Γ : Sizes) : List Expr → List Slice → Bool
  | [.lit r, .lit d], [o, a, b] => (o.bound Γ).any (· < 2 ^ 64) &&
    (r == 168 && d == 31 && short [a.bound Γ, b.bound Γ] || r == 136 && d == 31 || r == 136 && d == 6 || r == 72 && d == 6)
  | _, _ => false
def sound5 : Sizes → Stmt → Bool
  | Γ, .seq a b | Γ, .ite _ a b => sound5 Γ a && sound5 Γ b
  | Γ, .for _ _ _ b => sound5 Γ b
  | Γ, .call h b _ _ args arrs => if h.name = "kem_sha" then shaOk Γ args arrs else sound5 (h.sizes (arrs.map (·.bound Γ))) b
  | Γ, .xof d _ parts => d != .shake128 || short (parts.map (·.bound Γ))
  | _, _ => true
def Proc.sound5 (p : Proc) : Bool := p.head.name != "kem_sha" && Lang.sound5 (p.head.sizes (p.head.params.map fun _ => none)) p.body
/-- The released procedure in all calls named kem_sha. -/
def released : Stmt → Stmt
  | .seq x y => .seq (released x) (released y)
  | .ite c x y => .ite c (released x) (released y)
  | .for i lo hi x => .for i lo hi (released x)
  | .call h x res y args arrs => if h.name = "kem_sha" then .call KCode.kem_sha.head KCode.kem_sha.body KCode.kem_sha.res y args arrs
    else .call h (released x) res y args arrs
  | c => c
structure Proc.Sound5 (p : Proc) : Prop where
  check : p.sound5 = true
  same : released p.body = p.body

namespace Marks
def Both (t t' : Events) : Prop := noLeak t = noLeak t' ∧ Few t'
/-- x and y give the same value, which is in P, and the same marks. -/
def Rel {α : Type} (x y : Run α) (P : α → Prop) : Prop := ∀ t t', Both t t' →
  (x.run.run t).1 = (y.run.run t').1 ∧ Both (x.run.run t).2 (y.run.run t').2 ∧ ∀ a, (x.run.run t).1 = some a → P a
variable {α β : Type} {s : St} {Γ : Sizes}
theorem Rel.bind {x y : Run α} {f g : α → Run β} {R P} (h : Rel x y R) (hf : ∀ a, R a → Rel (f a) (g a) P) :
    Rel (x >>= f) (y >>= g) P := fun t t' j => by
  have k := h t t' j
  rw [bind_run, bind_run]
  rcases hx : x.run.run t with ⟨_ | a, u⟩ <;> rcases hy : y.run.run t' with ⟨_ | b, u'⟩ <;> rw [hx, hy] at k
  · exact ⟨rfl, k.2.1, nofun⟩
  · exact absurd (show none = some b from k.1) nofun
  · exact absurd (show some a = none from k.1) nofun
  · have e : a = b := Option.some.inj k.1
    subst e
    exact hf a (k.2.2 a rfl) u u' k.2.1
theorem Rel.pure {a : α} {P : α → Prop} (h : P a) : Rel (pure a) (pure a) P := fun _ _ j =>
  ⟨rfl, j, fun _ e => Option.some.inj (show some a = some _ from e) ▸ h⟩
theorem Rel.fail {P : α → Prop} : Rel failure failure P := fun _ _ j => ⟨rfl, j, fun _ e => absurd (show none = some _ from e) nofun⟩
theorem r_emit (e : Ev Store) (k : Few [e]) : Rel (OptionT.lift (keepAll e)) (OptionT.lift (keepAll e)) fun _ => True := fun t t' j =>
  ⟨rfl, show Both (t ++ [e]) (t' ++ [e]) from ⟨by rw [noLeak_append, noLeak_append, j.1], few_append j.2 k⟩, fun _ _ => trivial⟩
theorem r_check (b : Bool) : Rel (check keepAll b) (check keepAll b) fun _ => b = true := by
  cases b
  · exact (r_emit _ (few_one fun _ _ _ h => by cases h)).bind fun _ _ => .fail
  · exact .pure rfl
theorem r_value (s : St) (e : Expr) : Rel (value keepAll s e) (value keepAll s e) fun v => e.eval s = some v := by
  refine (r_emit _ (few_one fun _ _ _ h => by cases h)).bind fun _ _ => ?_
  cases e.eval s
  · exact (r_emit _ (few_one fun _ _ _ h => by cases h)).bind fun _ _ => .fail
  · exact .pure rfl
theorem r_shown (s : St) (e : Expr) : Rel (shown keepAll s e) (shown keepAll s e) fun v => e.eval s = some v :=
  (r_value s e).bind fun _ h => (r_emit _ (few_one fun _ _ _ h => by cases h)).bind fun _ _ => .pure h
theorem r_region (hs : Sized Γ s) (x : Slice) : Rel (region keepAll s x) (region keepAll s x)
    fun r => (s.read r).size = r.len ∧ ∀ n, x.bound Γ = some n → (s.read r).size ≤ n :=
  (r_shown _ _).bind fun off _ => (r_shown _ _).bind fun len hl => (r_check _).bind fun _ hc => .pure (by
    have c : off + len ≤ (s.arr x.a).size := of_decide_eq_true hc
    have e : (s.read ⟨x.a, off, len⟩).size = len := size_slice c
    refine ⟨e, fun n hn => ?_⟩
    rw [e]
    unfold Slice.bound at hn
    split at hn
    · rename_i k hk; rw [hk] at hl; cases hl; cases hn; exact Nat.le_refl _
    · have := hs x.a n hn; omega)
theorem r_regions (hs : Sized Γ s) : ∀ xs : List Slice, Rel (xs.mapM (region keepAll s)) (xs.mapM (region keepAll s))
    fun rs => Under (xs.map (·.bound Γ)) (rs.map s.read) ∧ ∀ r ∈ rs, (s.read r).size = r.len
  | [] => .pure ⟨.nil, nofun⟩
  | x :: xs => by
    rw [List.mapM_cons]
    exact (r_region hs x).bind fun r hr => (r_regions hs xs).bind fun rs hrs =>
      .pure ⟨.cons hr.2 hrs.1, List.forall_mem_cons.2 ⟨hr.1, hrs.2⟩⟩
theorem r_values : ∀ es : List Expr, Rel (es.mapM (value keepAll s)) (es.mapM (value keepAll s)) fun vs => es.map (·.eval s) = vs.map some
  | [] => .pure rfl
  | e :: es => by
    rw [List.mapM_cons]
    exact (r_value s e).bind fun v hv => (r_values es).bind fun vs hvs => .pure (by rw [List.map_cons, List.map_cons, hv, hvs])
theorem r_loop {f g : Nat → St → Run St} {I : St → Prop} (h : ∀ k s, I s → Rel (f k s) (g k s) I) :
    ∀ n k s, I s → Rel (loop f n k s) (loop g n k s) I
  | 0, _, _, hs => .pure hs
  | n + 1, k, s, hs => (h k s hs).bind fun t ht => r_loop h n (k + 1) t ht
theorem under_sum {b : Sizes} {l : List Vec} (h : Under b l) (k : b.all (·.isSome) = true) : (l.map (·.size)).sum ≤ (b.map (·.getD 0)).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons b _ _ _ hb _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at k
    obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 k.1
    have := hb n rfl
    have := ih k.2
    simp only [List.map_cons, List.sum_cons, Option.getD_some]; omega
theorem short_sum {b : Sizes} {l : List Vec} (h : Under b l) (k : short b = true) : (l.map (·.size)).sum < 168 := by
  rw [short, Bool.and_eq_true, decide_eq_true_eq] at k
  exact Nat.lt_of_le_of_lt (under_sum h k.1) k.2

theorem r_sha (hs : Sized Γ s) {x args arrs} (h : shaOk Γ args arrs = true) :
    Rel (exec (askO keccakOracle) keepAll (.call KCode.kem_sha.head KCode.kem_sha.body KCode.kem_sha.res x args arrs) s)
      (exec (askO (Sponge.Five.sponge keccakF)) keepAll (.call KCode.Ora.kem_sha.head KCode.Ora.kem_sha.body KCode.kem_sha.res x args arrs) s)
      (Sized Γ) := by
  unfold shaOk at h
  split at h
  case h_2 => cases h
  rename_i r d o a b
  refine (r_values _).bind fun vs hv => (r_regions hs _).bind fun rs hr => (r_check _).bind fun _ _ t t' j => ?_
  obtain rfl : vs = [r, d] := by
    match vs, hv with
    | [_, _], hv => cases hv; rfl
  obtain ⟨r0, r1, r2, rfl⟩ : ∃ r0 r1 r2, rs = [r0, r1, r2] := by
    match rs, hr.1 with
    | [r0, r1, r2], _ => exact ⟨_, _, _, rfl⟩
  obtain ⟨_ | ⟨u0, u⟩, -⟩ := hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨n, n1, n2⟩, h⟩ := h
  have p : Pairs r d ((s.read r1).size + (s.read r2).size) := by
    rcases h with ((h | h) | h) | h
    · exact .inl ⟨h.1.1, h.1.2, by simpa using short_sum u h.2⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  obtain ⟨v, w, e1, e2, e3⟩ := old_sha (O := keccakOracle) (s.read r0) _ _ p (Nat.lt_of_le_of_lt (u0 n n1) n2) t
  obtain ⟨v', w', f1, f2, f3, f4⟩ := new_sha (s.read r0) _ _ p t'
  have z : v.arr 0 = v'.arr 0 := Array.toList_inj.1 (e3.trans f4.symm)
  have e1' : (exec (askO keccakOracle) keepAll KCode.kem_sha.body
    (KCode.kem_sha.head.frame [r, d] (List.map s.read [r0, r1, r2]))).run.run t = _ := e1
  have f1' : (exec (askO (Sponge.Five.sponge keccakF)) keepAll KCode.Ora.kem_sha.body
    (KCode.Ora.kem_sha.head.frame [r, d] (List.map s.read [r0, r1, r2]))).run.run t' = _ := f1
  have k : ∀ (F : St → St) (_ : ∀ u, Sized Γ u → Sized Γ (F u)) (A B : Option St × Events),
      A = (some (F (s.write r0 (v.arr 0))), t ++ w ++ [.leak []]) → B = (some (F (s.write r0 (v'.arr 0))), t' ++ w' ++ [.leak []]) →
      A.1 = B.1 ∧ Both A.2 B.2 ∧ ∀ a, A.1 = some a → Sized Γ a := fun F hF A B hA hB => by
    subst hA hB
    refine ⟨by rw [z], ⟨by simp only [noLeak_append, e2, f2, j.1], few_append (few_append j.2 f3) (few_one fun _ _ _ h => by cases h)⟩,
      fun a ha => ?_⟩
    cases ha
    exact hF _ (hs.write _ _)
  cases x with
  | none => exact k id (fun _ h => h) _ _ ((bind_run _ _ t).trans (by rw [e1']; rfl)) ((bind_run _ _ t').trans (by rw [f1']; rfl))
  | some x =>
    exact k (·.set x 0) (fun _ h => h) _ _ ((bind_run _ _ t).trans (by rw [e1']; rfl)) ((bind_run _ _ t').trans (by rw [f1']; rfl))

theorem r_exec (c : Stmt) {Γ s} (hs : Sized Γ s) (h : sound5 Γ c = true) (e : released c = c) :
    Rel (exec (askO keccakOracle) keepAll c s) (exec (askO (Sponge.Five.sponge keccakF)) keepAll (asks c) s) (Sized Γ) := by
  have one : ∀ e : Ev Store, (∀ d l n, e ≠ .hash d l n) → Rel (OptionT.lift (keepAll e)) (OptionT.lift (keepAll e)) fun _ => True :=
    fun e k => r_emit e (few_one k)
  induction c generalizing Γ s with
  | skip => exact .pure hs
  | seq a b iha ihb =>
    rw [sound5, Bool.and_eq_true] at h
    rw [released] at e
    injection e with e1 e2
    exact (iha hs h.1 e1).bind fun t ht => ihb ht h.2 e2
  | set x e => exact (r_value _ _).bind fun _ _ => .pure hs
  | put a i e =>
    exact (r_shown _ _).bind fun _ _ => (r_value _ _).bind fun _ _ => (r_check _).bind fun _ _ => .pure (hs.change _ _ fun _ => by simp [wr])
  | ite c a b iha ihb =>
    rw [sound5, Bool.and_eq_true] at h
    rw [released] at e
    injection e with _ e1 e2
    refine (r_shown _ _).bind fun v _ => ?_
    by_cases k : v = 0
    · simp only [k, if_true]; exact ihb hs h.2 e2
    · simp only [k, if_false]; exact iha hs h.1 e1
  | «for» i lo hi body ih =>
    rw [sound5] at h
    rw [released] at e
    injection e with _ _ _ e1
    exact (r_shown _ _).bind fun l _ => (r_shown _ _).bind fun u _ => r_loop (fun k t ht => ih (s := t.set i k) ht h e1) _ _ _ hs
  | call g body res y args arrs ih =>
    rw [sound5] at h
    rw [released] at e
    rw [asks]
    by_cases n : g.name = "kem_sha"
    · rw [if_pos n] at h e ⊢
      injection e with e1 e2 e3
      subst e1 e2 e3
      exact r_sha hs h
    · rw [if_neg n] at h e ⊢
      injection e with _ e1
      refine (r_values _).bind fun vs _ => (r_regions hs _).bind fun rs hr => (r_check _).bind fun _ _ =>
        (ih (Sized.frame hr.1 g vs) h e1).bind fun t _ => (r_value _ _).bind fun _ _ => .pure ?_
      cases y <;> exact hs.back _ _ _ _
  | xof d dst parts =>
    refine (r_regions hs _).bind fun rs hr => (r_region hs _).bind fun r _ => ?_
    have l : (rs.map s.read).map (·.size) = rs.map (·.len) := by rw [List.map_map]; exact List.map_congr_left hr.2
    have k : d = .shake128 → (rs.map (·.len)).sum < 168 := fun z => by
      subst z
      exact l ▸ short_sum hr.1 (by simpa [sound5] using h)
    refine (r_emit _ fun l n m _ => ?_).bind fun _ _ => Rel.bind (R := fun _ => True) (fun t t' j => ?_) fun _ _ => .pure (hs.write _ _)
    · have m := List.mem_singleton.1 m
      injection m with m1 m2
      exact m2 ▸ k m1.symm
    · rw [lift_run, lift_run, xof_askO, xof_askO, stream_short fun z => ?_]
      · exact ⟨rfl, j, fun _ _ => trivial⟩
      · have := k z.1
        have e : (rs.flatMap fun r => (s.read r).toList).length = (rs.map (·.len)).sum := by
          rw [← l, List.length_flatMap, List.map_map]; rfl
        omega
  | reveal x e => exact (r_value _ _).bind fun _ _ => (one _ fun _ _ _ h => by cases h).bind fun _ _ => .pure hs
  | reveals dst src =>
    exact (r_region hs _).bind fun _ _ => (r_region hs _).bind fun _ _ => (r_check _).bind fun _ _ => (one _ fun _ _ _ h => by cases h).bind fun _ _ =>
      .pure (hs.write _ _)
  | commit a b c =>
    exact (r_region hs _).bind fun _ _ => (r_region hs _).bind fun _ _ => (r_check _).bind fun _ _ => (one _ fun _ _ _ h => by cases h).bind fun _ _ =>
      .pure (hs.write _ _)
  | reply a b => exact (r_region hs _).bind fun _ _ => (r_region hs _).bind fun _ _ => (one _ fun _ _ _ h => by cases h).bind fun _ _ => .pure hs
  | stop => exact .fail
end Marks

theorem asking_marks {p : Proc} (h : p.Sound5) (ins : List Bytes) : Few (trace (Sponge.Five.sponge keccakF) (asking p) ins) ∧
    marks (Sponge.Five.sponge keccakF) (asking p) ins = marks keccakOracle p ins := by
  have c := h.check
  rw [Proc.sound5, Bool.and_eq_true, bne_iff_ne] at c
  rw [asking, if_neg c.1]
  unfold marks
  cases f : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits _ p _ f, trace_of_not_fits _ { p with body := asks p.body } _ f]
    exact ⟨Marks.few_one (fun _ _ _ h => nomatch h), rfl⟩
  · rw [trace_of_fits _ p _ f, trace_of_fits _ { p with body := asks p.body } _ f]
    have l : (ins.map (·.toArray)).length = p.head.params.length := by
      simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.length_map] at f
      rw [List.length_map]; exact f.1.2
    have k := (Marks.r_exec p.body (Sized.frame (under_none l) p.head []) c.2 h.same [] [] ⟨rfl, Marks.few_nil⟩).2.1
    exact ⟨k.2, k.1.symm⟩
theorem asking_ok {p : Proc} (h : p.Sound5) {ins : List Bytes} (hn : Ev.fault ∉ trace keccakOracle p ins) :
    Ev.fault ∉ trace (Sponge.Five.sponge keccakF) (asking p) ins ∧ Few (trace (Sponge.Five.sponge keccakF) (asking p) ins) ∧
      marks (Sponge.Five.sponge keccakF) (asking p) ins = marks keccakOracle p ins := by
  obtain ⟨a, b⟩ := asking_marks h ins
  refine ⟨fun m => hn ?_, a, b⟩
  have : Ev.fault ∈ marks keccakOracle p ins := b ▸ List.mem_filter.2 ⟨m, rfl⟩
  exact (List.mem_filter.1 this).1
end Threshold.Lang
