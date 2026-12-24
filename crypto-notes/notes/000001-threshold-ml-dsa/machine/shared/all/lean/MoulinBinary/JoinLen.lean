import Lang.WfSound
import Lang.Cost
/-! Commits and replies are bytes, and no longer than the arrays of the entry. -/
namespace Threshold.Moulin.On
open Lang
variable {α β : Type} {P : Ev Store → Prop} {O : Oracle} {n : Nat → Nat}

/-- All events of x are in P, and its value is in Q. -/
def All (P : Ev Store → Prop) (x : Comp α) (Q : α → Prop) : Prop :=
  ∀ tr : Events, (∀ e ∈ tr, P e) → (∀ e ∈ (x.run.run tr).2, P e) ∧ ∀ a, (x.run.run tr).1 = some a → Q a
theorem All.pure {a : α} {Q : α → Prop} (h : Q a) : All P (pure a) Q := fun _ ht => ⟨ht, fun _ e => Option.some.inj e ▸ h⟩
theorem All.fail {Q : α → Prop} : All P failure Q := fun _ ht => ⟨ht, nofun⟩
theorem All.bind {x : Comp α} {f : α → Comp β} {R : α → Prop} {Q : β → Prop} (hx : All P x R) (hf : ∀ a, R a → All P (f a) Q) :
    All P (x >>= f) Q := fun tr ht => by
  have h := hx tr ht
  rw [comp_bind]
  rcases e : x.run.run tr with ⟨_ | a, t⟩ <;> rw [e] at h
  · exact ⟨h.1, nofun⟩
  · exact hf a (h.2 a rfl) t h.1
theorem All.emit {e : Ev Store} (he : P e) : All P (monadLift (keepAll e)) fun _ => True := fun tr ht =>
  ⟨fun x hx => (List.mem_append.1 (show x ∈ tr ++ [e] from hx)).elim (ht x) fun m => List.mem_singleton.1 m ▸ he, fun _ _ => trivial⟩
theorem All.mapM {f : α → Comp β} (h : ∀ a, All P (f a) fun _ => True) : ∀ l : List α, All P (l.mapM f) fun _ => True
  | [] => All.pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact (h a).bind fun _ _ => (All.mapM h l).bind fun _ _ => All.pure trivial
theorem All.xof {d : Dom} {x : Bytes} {k : Nat} : All P (OptionT.lift (xof (askO O) d x k)) fun _ => True := fun tr ht => by
  have e : (OptionT.lift (Threshold.xof (askO O) d x k) : Comp Bytes).run.run tr = (some (stream O d x k), tr) := by
    show (fun r : Bytes × Events => (some r.1, r.2)) ((Threshold.xof (askO O) d x k).run tr) = _
    rw [xof_askO]
  rw [e]
  exact ⟨ht, fun _ _ => trivial⟩
theorem All.loop {f : Nat → St → Comp St} {R : St → Prop} (hf : ∀ k s, R s → All P (f k s) R) :
    ∀ (m k : Nat) (s : St), R s → All P (loop f m k s) R
  | 0, _, _, hr => All.pure hr
  | m + 1, k, s, hr => (hf k s hr).bind fun t hr => All.loop hf m (k + 1) t hr

/-- n: the sizes of the arrays of the entry. -/
def Cut (n : Nat → Nat) : Ev Store → Prop
  | .commit s => s.1.length = n 0 ∧ s.2.length = n 1
  | .reply a b => (∃ j, a.length ≤ n j) ∧ ∃ j, j ≠ 3 ∧ j ≠ 4 ∧ b.length ≤ n j
  | _ => True
theorem All.check (b : Bool) : All (Cut n) (check keepAll b) fun _ => b = true := by
  cases b
  · exact (All.emit (e := .fault) trivial).bind fun _ _ => All.fail
  · exact All.pure rfl
theorem All.value (s : St) (e : Expr) : All (Cut n) (value keepAll s e) fun _ => True := by
  unfold Lang.value
  refine (All.emit (e := .leak _) trivial).bind fun _ _ => ?_
  cases e.eval s with
  | none => exact (All.emit (e := .fault) trivial).bind fun _ _ => All.fail
  | some v => exact All.pure trivial
theorem All.shown (s : St) (e : Expr) : All (Cut n) (shown keepAll s e) fun _ => True :=
  (All.value s e).bind fun _ _ => (All.emit (e := .leak _) trivial).bind fun _ _ => All.pure trivial
theorem All.region (s : St) (x : Slice) : All (Cut n) (region keepAll s x) fun r => r.a = x.a ∧ r.off + r.len ≤ (s.arr r.a).size :=
  (All.shown s _).bind fun _ _ => (All.shown s _).bind fun _ _ => (All.check _).bind fun _ hb => All.pure ⟨rfl, of_decide_eq_true hb⟩
theorem All.any {x : Comp α} {R : α → Prop} (h : All P x R) : All P x fun _ => True := fun tr ht => ⟨(h tr ht).1, fun _ _ => trivial⟩

/-- The secret part of a reply is no cut of msg or priv. -/
def told : Stmt → Bool
  | .seq a b | .ite _ a b => told a && told b
  | .for _ _ _ a => told a
  | .reply _ z => z.a != 3 && z.a != 4
  | _ => true
def Same (n : Nat → Nat) (s : St) : Prop := ∀ a, (s.arr a).size = n a
theorem Same.write {s : St} (h : Same n s) (r : Region) (b : Array Nat) : Same n (s.write r b) := fun a =>
  (size_arr_change s _ a _ fun _ => size_splice' ..).trans (h a)
theorem Same.back (t : St) (j : Nat) (ps : List Arr) (rs : List Region) {s : St} (h : Same n s) : Same n (back t j ps rs s) := by
  induction ps generalizing j rs s with
  | nil => exact h
  | cons p ps ih =>
    cases rs with
    | nil => exact h
    | cons r rs => refine ih _ _ ?_; split; exact h.write _ _; exact h
theorem Same.read {s : St} (h : Same n s) {r : Region} (hr : r.off + r.len ≤ (s.arr r.a).size) : (s.read r).toList.length ≤ n r.a := by
  have : (s.read r).size ≤ r.len := size_slice_le
  rw [Array.length_toList, ← h]; omega

theorem cut_exec (c : Stmt) : ∀ {h : Head} {top : Bool} {ix sc sc' : List Nat} (s : St), c.wf h top ix sc = .ok sc' →
    (top = true → told c = true) → (top = true → Same n s) →
    All (Cut n) (exec (askO O) keepAll c s) fun s' => top = true → Same n s' := by
  induction c with
  | skip => intro _ _ _ _ _ _ _ _ hs; exact All.pure hs
  | stop => intro _ _ _ _ _ _ _ _ _; exact All.fail
  | seq a b iha ihb =>
    intro _ _ _ _ _ s hc ht hs
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    exact (iha s h1 (fun e => (Bool.and_eq_true_iff.1 (ht e)).1) hs).bind fun t k => ihb t h2 (fun e => (Bool.and_eq_true_iff.1 (ht e)).2) k
  | set x e => intro _ _ _ _ _ s _ _ hs; exact (All.value s e).bind fun _ _ => All.pure hs
  | reveal x e =>
    intro _ _ _ _ _ s _ _ hs
    exact (All.value s e).bind fun _ _ => (All.emit (e := .reveal _) trivial).bind fun _ _ => All.pure hs
  | put a i e =>
    intro _ _ _ _ _ s _ _ hs
    exact (All.shown s i).bind fun _ _ => (All.value s e).bind fun _ _ => (All.check _).bind fun _ _ =>
      All.pure fun t b => (size_arr_change s a b _ fun _ => size_wr).trans (hs t b)
  | ite c a b iha ihb =>
    intro _ _ _ _ _ s hc ht hs
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨-, _, h2, _, h3, -⟩ := hc
    refine (All.shown s c).bind fun v _ => ?_
    split
    · exact ihb s h3 (fun e => (Bool.and_eq_true_iff.1 (ht e)).2) hs
    · exact iha s h2 (fun e => (Bool.and_eq_true_iff.1 (ht e)).1) hs
  | «for» i lo hi b ih =>
    intro _ _ _ _ _ s hc ht hs
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨-, -, -, _, h4, -⟩ := hc
    exact (All.shown s lo).bind fun _ _ => (All.shown s hi).bind fun _ _ => All.loop (fun k t e => ih (t.set i k) h4 ht e) _ _ s hs
  | call g body res x args arrs ih =>
    intro _ _ _ _ _ s hc _ hs
    simp only [Stmt.wf, bind_ok, exists_unit] at hc
    obtain ⟨-, _, h1, -⟩ := hc
    refine (All.mapM (All.value s) args).bind fun vs _ => (All.mapM (fun y => (All.region s y).any) arrs).bind fun rs _ =>
      (All.check _).bind fun _ _ => (ih _ h1 nofun nofun).bind fun t _ => (All.value t res).bind fun v _ => All.pure fun e => ?_
    cases x <;> exact Same.back t 0 g.params rs (hs e)
  | xof d dst parts =>
    intro _ _ _ _ _ s _ _ hs
    exact (All.mapM (fun y => (All.region s y).any) parts).bind fun _ _ => (All.region s dst).bind fun _ _ =>
      (All.emit (e := .hash ..) trivial).bind fun _ _ => All.xof.bind fun _ _ => All.pure fun e => (hs e).write _ _
  | reveals y z =>
    intro _ _ _ _ _ s _ _ hs
    exact (All.region s y).bind fun _ _ => (All.region s z).bind fun _ _ => (All.check _).bind fun _ _ =>
      (All.emit (e := .reveal _) trivial).bind fun _ _ => All.pure fun e => (hs e).write _ _
  | commit y z b =>
    intro _ _ _ _ _ s hc _ hs
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨-, -, -, ⟨⟨⟨e0, e1⟩, rfl⟩, -⟩, -⟩ := hc
    refine (All.region s y).bind fun r k => (All.region s z).bind fun r' _ => (All.check _).bind fun _ _ => ?_
    have w := (hs e0).write r (s.read r')
    show All _ (monadLift (keepAll _) >>= _) _
    exact (All.emit (e := .commit _) ⟨Array.length_toList.trans ((w _).trans (by rw [k.1, e1])), Array.length_toList.trans (w 1)⟩).bind fun _ _ =>
      All.pure fun _ => w
  | reply y z =>
    intro _ _ _ _ _ s hc ht hs
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    have t := ht hc.2.2.1
    simp only [told, Bool.and_eq_true, bne_iff_ne] at t
    exact (All.region s y).bind fun r k => (All.region s z).bind fun r' k' =>
      (All.emit (e := .reply ..) ⟨⟨_, (hs hc.2.2.1).read k.2⟩, r'.a, by rw [k'.1]; exact t.1, by rw [k'.1]; exact t.2,
        (hs hc.2.2.1).read k'.2⟩).bind fun _ _ => All.pure hs

variable {p : Lang.Proc} {ins : List Bytes}
theorem cut_trace (hw : ∃ sc, p.body.wf p.head true [] [] = .ok sc) (ht : told p.body = true) :
    ∀ e ∈ trace O p ins, Cut (fun j => (ins.map (·.length) ++ p.head.locals.map (·.size.getD 0)).getD j 0) e := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins hf]
    exact fun e he => List.mem_singleton.1 he ▸ trivial
  · obtain ⟨sc, hw⟩ := hw
    rw [trace_of_fits O p ins hf]
    refine (cut_exec p.body _ hw (fun _ => ht) (fun _ a => ?_) [] nofun).1
    have k : ∀ l : List (Array Nat), (l.toArray.getD a #[]).size = (l.map (·.size)).getD a 0 := fun l => by
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases l[a]? <;> rfl
    show ((List.toArray _).getD a #[]).size = List.getD _ a 0
    rw [k, List.map_append, List.map_map, List.map_map]
    simp only [Function.comp_def, List.size_toArray, size_zeros]
theorem words_trace (h1 : p.head.wf = .ok ()) (h2 : ∀ a ∈ p.head.params, a.w = .u8) (hw : ∃ sc, p.body.wf p.head true [] [] = .ok sc)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) : ∀ e ∈ trace O p ins, e.Words := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins hf]
    exact fun e he => List.mem_singleton.1 he ▸ trivial
  · obtain ⟨sc, h3⟩ := hw
    have ht : Typed p.head (p.head.frame [] (ins.map (·.toArray))) := by
      refine Typed.frame h1 (fun _ _ => lim_pos _) (by simpa [Function.comp_def] using hf) (fun j a ha => ?_) fun a ha => ?_
      · rw [h2 a (List.mem_of_getElem? ha), List.getD_eq_getElem?_getD, List.getElem?_map]
        cases e : ins[j]? with
        | none => exact Bnd.of_lt (by decide) fun _ hi => absurd hi (Nat.not_lt_zero _)
        | some b => exact Bnd.toArray (by decide) (hi b (List.mem_of_getElem? e)).2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact (hi b hb).1
    rw [trace_of_fits O p ins hf]
    exact (Stmt.both (O := O) [] (fun _ _ _ _ => rfl) p.body h3 ht (InScope.refl _) (InScope.refl _) [] nofun).2.1

end Threshold.Moulin.On
