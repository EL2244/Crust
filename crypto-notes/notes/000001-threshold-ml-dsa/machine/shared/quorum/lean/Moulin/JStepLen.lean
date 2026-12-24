import Moulin.Refines
import Lang.MachineFacts
/-! Commits keep the length of the secret store; reveals, replies, commits and faults pass between trace and marks. -/
namespace Threshold.Moulin
open Lang
variable {α β : Type} {n : Nat} {O : Oracle}

def Lens (n : Nat) (tr : Events) : Prop := ∀ s, Ev.commit s ∈ tr → s.2.length = n
def Keepz (n : Nat) (x : Full α) (P : α → Prop) : Prop :=
  ∀ tr, Lens n tr → Lens n (x.run tr).2 ∧ ∀ a, (x.run tr).1 = some a → P a
theorem Keepz.pure {a : α} {P : α → Prop} (h : P a) : Keepz n (pure a) P := fun _ ht => ⟨ht, fun _ e => Option.some.inj e ▸ h⟩
theorem Keepz.stop {P : α → Prop} : Keepz n (failure : Full α) P := fun _ ht => ⟨ht, fun _ e => nomatch e⟩
theorem Keepz.bind {x : Full α} {g : α → Full β} {P : α → Prop} {Q : β → Prop} (hx : Keepz n x P) (hg : ∀ a, P a → Keepz n (g a) Q) :
    Keepz n (x >>= g) Q := fun tr ht => by
  obtain ⟨h1, h2⟩ := hx tr ht
  rw [run_bind]
  rcases hr : x.run tr with ⟨_ | a, tr'⟩ <;> rw [hr] at h1 h2
  · exact ⟨h1, fun _ e => nomatch e⟩
  · exact hg a (h2 a rfl) tr' h1
theorem Keepz.emit (e : Ev Store) (he : ∀ s, e = .commit s → s.2.length = n) :
    Keepz n (monadLift (keepAll e) : Full Unit) fun _ => True := fun tr ht => by
  refine ⟨fun s hs => ?_, fun _ _ => trivial⟩
  rcases List.mem_append.1 (show Ev.commit s ∈ tr ++ [e] from hs) with h | h
  · exact ht s h
  · exact he s (List.mem_singleton.1 h).symm
theorem Keepz.fault {P : α → Prop} : Keepz n (do (keepAll .fault : StateM Events Unit); failure : Full α) P :=
  (Keepz.emit .fault nofun).bind fun _ _ => .stop
theorem Keepz.check (b : Bool) : Keepz n (check keepAll b) fun _ => True := by
  cases b
  · exact .fault
  · exact .pure trivial
theorem Keepz.value (s : St) (e : Expr) : Keepz n (value keepAll s e) fun _ => True := by
  unfold Lang.value
  refine (Keepz.emit _ fun _ h => by cases h).bind fun _ _ => ?_
  cases e.eval s
  · exact .fault
  · exact .pure trivial
theorem Keepz.shown (s : St) (e : Expr) : Keepz n (shown keepAll s e) fun _ => True :=
  (Keepz.value s e).bind fun _ _ => (Keepz.emit _ fun _ h => by cases h).bind fun _ _ => .pure trivial
theorem Keepz.region (s : St) (x : Slice) : Keepz n (region keepAll s x) fun _ => True :=
  (Keepz.shown s _).bind fun _ _ => (Keepz.shown s _).bind fun _ _ => (Keepz.check _).bind fun _ _ => .pure trivial
theorem Keepz.mapM {f : α → Full β} (h : ∀ a, Keepz n (f a) fun _ => True) : ∀ l : List α, Keepz n (l.mapM f) fun _ => True
  | [] => .pure trivial
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ _ => (Keepz.mapM h l).bind fun _ _ => .pure trivial
theorem Keepz.xof (d : Dom) (x : Bytes) (k : Nat) : Keepz n (OptionT.lift (xof (askO O) d x k) : Full Bytes) fun _ => True := fun tr ht => by
  refine ⟨?_, fun _ _ => trivial⟩
  show Lens n (((List.range ((k + 63) / 64)).mapM fun j => askO O (d, x, j)) tr).2
  rw [mapM_askO]; exact ht
/-- The arrays have the sizes of those of s. -/
def SameLen (s t : St) : Prop := ∀ a, (t.arr a).size = (s.arr a).size
theorem SameLen.write {s t : St} (h : SameLen s t) (r : Region) (b : Array Nat) : SameLen s (t.write r b) := fun a =>
  (size_arr_change t _ a _ fun _ => size_splice' ..).trans (h a)
theorem SameLen.back {s : St} (u : St) : ∀ (j : Nat) (ps : List Arr) (rs : List Region) {t : St}, SameLen s t → SameLen s (back u j ps rs t)
  | _, [], _, _, h => by simpa [Lang.back] using h
  | _, _ :: _, [], _, h => by simpa [Lang.back] using h
  | j, p :: ps, r :: rs, t, h => by
    rw [Lang.back]; refine SameLen.back u _ ps rs ?_
    split
    · exact h.write _ _
    · exact h
theorem Keepz.loop {s : St} {f : Nat → St → Full St} (h : ∀ k t, SameLen s t → Keepz n (f k t) (SameLen s)) :
    ∀ (m k : Nat) (t : St), SameLen s t → Keepz n (loop f m k t) (SameLen s)
  | 0, _, _, ht => .pure ht
  | m + 1, k, t, ht => (h k t ht).bind fun u hu => Keepz.loop h m (k + 1) u hu
theorem Keepz.exec (c : Stmt) : ∀ (top : Bool) (s t : St), noPatch top c = true → (top = true → (s.arr 1).size = n) → SameLen s t →
    Keepz n (exec (askO O) keepAll c t) (SameLen s) := by
  induction c with
  | skip => exact fun _ _ _ _ _ h => .pure h
  | stop => exact fun _ _ _ _ _ _ => .stop
  | seq a b iha ihb =>
    intro top s t hc hs h; simp only [noPatch, Bool.and_eq_true] at hc
    exact (iha top s t hc.1 hs h).bind fun u hu => ihb top s u hc.2 hs hu
  | set x e => exact fun _ _ _ _ _ h => (Keepz.value _ _).bind fun _ _ => .pure h
  | put a i e =>
    exact fun _ _ t _ _ h => (Keepz.shown _ _).bind fun _ _ => (Keepz.value _ _).bind fun _ _ => (Keepz.check _).bind fun _ _ =>
      .pure fun x => (size_arr_change t a x _ fun _ => by simp [wr]).trans (h x)
  | ite c a b iha ihb =>
    intro top s t hc hs h; simp only [noPatch, Bool.and_eq_true] at hc
    refine (Keepz.shown _ _).bind fun v _ => ?_
    split
    · exact ihb top s t hc.2 hs h
    · exact iha top s t hc.1 hs h
  | «for» i lo hi body ih =>
    intro top s t hc hs h; simp only [noPatch] at hc
    exact (Keepz.shown _ _).bind fun _ _ => (Keepz.shown _ _).bind fun _ _ =>
      Keepz.loop (fun k u hu => ih top s (u.set i k) hc hs hu) _ _ _ h
  | call hd body res x args arrs ih =>
    intro top s t hc hs h; simp only [noPatch] at hc
    refine (Keepz.mapM (Keepz.value t) _).bind fun _ _ => (Keepz.mapM (Keepz.region t) _).bind fun rs _ => (Keepz.check _).bind fun _ _ =>
      (ih false _ _ hc nofun fun _ => rfl).bind fun u _ => (Keepz.value _ _).bind fun _ _ => .pure ?_
    cases x <;> exact SameLen.back u 0 _ rs h
  | xof d dst parts =>
    exact fun _ _ t _ _ h => (Keepz.mapM (Keepz.region t) _).bind fun _ _ => (Keepz.region _ _).bind fun _ _ =>
      (Keepz.emit _ fun _ h => by cases h).bind fun _ _ => (Keepz.xof _ _ _).bind fun _ _ => .pure (h.write _ _)
  | reveal x e => exact fun _ _ _ _ _ h => (Keepz.value _ _).bind fun _ _ => (Keepz.emit _ fun _ h => by cases h).bind fun _ _ => .pure h
  | reveals dst src =>
    exact fun _ _ _ _ _ h => (Keepz.region _ _).bind fun _ _ => (Keepz.region _ _).bind fun _ _ => (Keepz.check _).bind fun _ _ =>
      (Keepz.emit _ fun _ h => by cases h).bind fun _ _ => .pure (h.write _ _)
  | commit dst src b =>
    intro top s t hc hs h
    have e : b = 1 ∧ top = true := by
      unfold noPatch at hc
      split at hc <;> simp_all
    refine (Keepz.region _ _).bind fun r _ => (Keepz.region _ _).bind fun r' _ => (Keepz.check _).bind fun _ _ =>
      (Keepz.emit _ fun z hz => ?_).bind fun _ _ => .pure (h.write _ _)
    cases hz
    rw [e.1]; exact (Array.length_toList.trans (h.write r _ 1)).trans (hs e.2)
  | reply a b =>
    exact fun _ _ _ _ _ h => (Keepz.region _ _).bind fun _ _ => (Keepz.region _ _).bind fun _ _ =>
      (Keepz.emit _ fun _ h => by cases h).bind fun _ _ => .pure h

theorem trace_lens {p : Lang.Proc} (hp : noPatch true p.body = true) (pub sec : Bytes) (l : List Bytes) :
    Lens sec.length (trace O p (pub :: sec :: l)) := by
  cases hf : p.head.fits 0 ((pub :: sec :: l).map (·.length))
  · rw [trace_of_not_fits O p _ hf]; exact fun _ h => nomatch List.mem_singleton.1 h
  · rw [trace_of_fits O p _ hf]
    exact (Keepz.exec p.body true _ _ hp (fun _ => by simp [Head.frame, St.arr]) (fun _ => rfl) [] fun _ h => nomatch h).1
theorem stored_mem {σ : Type} {l : List (Ev σ)} {s : σ} (h : stored l = some s) : Ev.commit s ∈ l := by
  obtain ⟨v, hv, e⟩ := List.mem_filterMap.1 (List.mem_of_getLast? h)
  cases v <;> cases e; exact hv
theorem stored_len {p : Lang.Proc} (hp : noPatch true p.body = true) (s : Store) (l : List Bytes) :
    ((stored (trace O p (s.1 :: s.2 :: l))).getD s).2.length = s.2.length := by
  cases h : stored (trace O p (s.1 :: s.2 :: l))
  · rfl
  · exact trace_lens hp _ _ _ _ (stored_mem h)

theorem filterMap_noLeak {γ : Type} (f : Ev Store → Option γ) (h : ∀ v, v.isLeak = true → f v = none) (t : Events) :
    (noLeak t).filterMap f = t.filterMap f := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    unfold noLeak at ih ⊢
    cases hv : v.isLeak
    · rw [List.filter_cons_of_pos (by simp [hv]), List.filterMap_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg (by simp [hv]), List.filterMap_cons, h v hv, ih]
theorem reveals_noLeak (t : Events) : reveals (noLeak t) = reveals t := filterMap_noLeak _ (fun v h => by cases v <;> first | rfl | cases h) t
theorem replies_noLeak (t : Events) : replies (noLeak t) = replies t := filterMap_noLeak _ (fun v h => by cases v <;> first | rfl | cases h) t
theorem stored_noLeak (t : Events) : stored (noLeak t) = stored t :=
  congrArg List.getLast? (filterMap_noLeak _ (fun v h => by cases v <;> first | rfl | cases h) t)
theorem orderly_noLeak {t : Events} (h : orderly (noLeak t)) : orderly t := by
  unfold orderly at h ⊢
  rwa [filterMap_noLeak _ (fun v h => by cases v <;> first | rfl | cases h) t] at h
theorem fault_noLeak {t : Events} (h : Ev.fault ∉ noLeak t) : Ev.fault ∉ t := fun m => h (List.mem_filter.2 ⟨m, rfl⟩)
theorem any_fault {t : Events} (h : Ev.fault ∉ t) : t.any (·.isFault) = false :=
  List.any_eq_false.2 fun v hv => by cases v <;> first | exact Bool.false_ne_true | exact absurd hv h
variable {code : Entry → Lang.Proc}
theorem replies_see (t : Events) : replies (t.map (see (codeMachine code))) = (replies t).map fun o => (o.1, []) := by
  induction t with
  | nil => rfl
  | cons v t ih => unfold replies at ih ⊢; cases v <;> simp [see, ih]
theorem stored_see (t : Events) (s : Store) : (stored (t.map (see (codeMachine code)))).getD s.1 = ((stored t).getD s).1 := by
  have : stored (t.map (see (codeMachine code))) = (stored t).map (·.1) := by
    unfold stored
    rw [← List.getLast?_map, List.filterMap_map, List.map_filterMap]
    congr 2; funext v; cases v <;> rfl
  rw [this]; cases stored t <;> rfl
end Threshold.Moulin
