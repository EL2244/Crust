import KeyMoves.Proof.BlameShows
import KeyMoves.Proof.Reads

/-! # Rules for code that is a course of acts -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {X α β ι : Type} {q q' : ℕ} {Pre : Stage T X → Prop} {c c' : Led T X α}

theorem Acted.of_serve (E : X → Environment T (α × X)) (calls : ∀ x, Law.Calls Act.opensCoin (E x) q)
    (e : ∀ z, Pre z → c z = (fun b => (b.1.1, b.1.2, b.2)) <$> (E z.1).serve (keyed (real D C)) z.2) : Acted D C q Pre c :=
  ⟨fun x _ => E x, fun x _ => calls x, fun z l h => ⟨by rw [e z h, serve_noting _ _ l, Functor.map_map], fun _ _ _ _ _ => trivial⟩⟩
theorem Acted.mono (h : Acted D C q (fun _ => True) c) (le : q ≤ q') : Acted D C q' Pre c :=
  Enacts.mono h le (fun _ _ => trivial) (fun _ _ _ h => h) fun _ _ _ h => h
theorem Acted.le (h : Acted D C q Pre c) (le : q ≤ q') : Acted D C q' Pre c := Enacts.mono h le (fun _ h => h) (fun _ _ _ h => h) fun _ _ _ h => h
theorem Acted.pure (a : α) : Acted D C q Pre (pure a) := Enacts.pure fun _ _ _ _ => trivial
theorem Acted.bindIf {f : α → Led T X β} {Mid : α → Stage T X → Prop} (h : Acted D C q Pre c) (pre : ∀ z a z', Pre z → Goes Any c z a z' → Mid a z')
    (hf : ∀ a, Acted D C q' (Mid a) (f a)) : Acted D C (q + q') Pre (c >>= f) :=
  Enacts.bind h pre fun a => (hf a).shows fun _ _ _ _ _ _ _ _ => trivial
theorem Acted.bind {f : α → Led T X β} (h : Acted D C q Pre c) (hf : ∀ a, Acted D C q' (fun _ => True) (f a)) : Acted D C (q + q') Pre (c >>= f) :=
  h.bindIf (fun _ _ _ _ _ => trivial) hf
theorem Acted.map (f : α → β) (h : Acted D C q Pre c) : Acted D C q Pre (f <$> c) := by
  rw [← bind_pure_comp]; exact h.bind (q' := 0) fun _ => .pure _
theorem Acted.memory {f : X → Led T X α} (h : ∀ x, Acted D C q (fun _ => True) (f x)) : Acted D C q Pre (memory >>= f) :=
  Enacts.memory fun x => (h x).mono le_rfl
theorem Acted.now {f : State T → Led T X α} (e : ∀ s, f s = f s.seen) (h : ∀ s, Acted D C q (fun _ => True) (f s)) : Acted D C q Pre (now >>= f) :=
  Enacts.now (fun z _ => congrFun (e _) z) fun s => (h s).mono le_rfl
theorem Acted.mapMIf {l : List ι} {c : ι → Led T X α} (h : ∀ i ∈ l, Acted D C q Pre (c i)) (keep : ∀ i ∈ l, ∀ z a z', Pre z → Goes Any (c i) z a z' → Pre z') :
    Acted D C (l.length * q) Pre (l.mapM c) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih =>
    rw [List.mapM_cons]
    exact ((h i (.head _)).bindIf (keep i (.head _)) fun _ => (ih (fun j hj => h j (.tail _ hj)) fun j hj => keep j (.tail _ hj)).bind (q' := 0)
      fun _ => .pure _).le (by simp only [List.length_cons]; nlinarith)
theorem Acted.mapM {l : List ι} {c : ι → Led T X α} (h : ∀ i, Acted D C q (fun _ => True) (c i)) : Acted D C (l.length * q) Pre (l.mapM c) :=
  (Acted.mapMIf (fun i _ => h i) fun _ _ _ _ _ _ _ => trivial).mono le_rfl
theorem Acted.doAct (x : Act T) : Acted D C x.opensCoin.toNat Pre (doAct D C x) :=
  .of_serve (fun m => (fun r => (r.map (·.1), m)) <$> call x) (fun _ => (Prog.Calls.call x).map.law) fun z _ => by
    rw [serve_map, serve_call, Functor.map_map]; rfl

theorem calls_map {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} (f : α → β) (h : Law.Calls o p q) : Law.Calls o (f <$> p) q := by
  induction p generalizing q with
  | ret => trivial
  | draw l g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_mono {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} (h : Law.Calls o p q) (le : q ≤ q') : Law.Calls o p q' := by
  induction p generalizing q q' with
  | ret => trivial
  | draw l g ih => exact fun b hb => ih b (h b hb) le
  | ask x g ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (Nat.sub_le_sub_right le _)⟩
/-- The environment with the acts outside `F` refused. -/
theorem calls_filter (F : Act T → Bool) {B : Environment T α} {o} (h : Law.Calls o B q) :
    Law.Calls o (B.via fun x => if F x then (call x : Environment T _) else Pure.pure none) q := by
  induction B generalizing q with
  | ret => trivial
  | draw l g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih =>
    rw [Prog.via]; split
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact calls_mono (ih _ (h.2 _)) (Nat.sub_le ..)
theorem Acted.gap {A : Cheats T X} {v good} (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {num r} : Acted D C q Pre (gap D C A v good num r) :=
  .of_serve (fun m => (fun y => ((), y)) <$> (A.acts m (r.flatMap fun y => y.2.getD [])).via fun x => if Free A v good num x then call x else Pure.pure none)
    (fun _ => calls_map _ (calls_filter _ (hA ..))) fun z _ => by
    rw [serve_map, serve_via, Functor.map_map, KeyMoves.gap]
    congr 2; funext x s; split
    exacts [(serve_call ..).symm, rfl]

/-- A position under a known key that an act may read. -/
def Open (D : Design T) (s : State T) (z : Pos T) : Prop := ∃ key w, z = (some key, D.H w) ∧ s.Knows D key ∧ (w matches .weights _) = false
def lookAt (D : Design T) (z : Pos T) : Environment T (Val T) :=
  if h : ∃ y : Key T × Word T, z = (some y.1, D.H y.2) ∧ (y.2 matches .weights _) = false then
    (fun r : Reply T => (r.bind (·.1.head?)).getD 0) <$> call (.look h.choose.1 h.choose.2) else Pure.pure 0
theorem serve_lookAt {z : Pos T} {s : State T × (ℕ → T.V)} (h : Open D s.1 z) : (lookAt D z).serve (keyed (real D C)) s = (·, s) <$> call z := by
  obtain ⟨key, w, e, kn, hw⟩ := h
  have ex : ∃ y : Key T × Word T, z = (some y.1, D.H y.2) ∧ (y.2 matches .weights _) = false := ⟨(key, w), e, hw⟩
  rw [lookAt, dif_pos ex]
  obtain ⟨e', hw'⟩ := ex.choose_spec
  generalize ex.choose = y at e' hw'
  obtain rfl : key = y.1 := Option.some.inj (congrArg Prod.fst (e.symm.trans e'))
  rw [serve_map, serve_call, e']
  simp only [keyed, real, host, step]
  rw [guard, if_pos ⟨kn, hw'⟩]; rfl
theorem serve_looks {p : Tab T α} {s : State T × (ℕ → T.V)} (h : Only (Open D s.1) p) : (p.via (lookAt D)).serve (keyed (real D C)) s = (·, s) <$> p := by
  induction p with
  | ret => rfl
  | draw l g ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z g ih =>
    rw [Prog.via, Prog.serve_bind, serve_lookAt h.1]
    exact congrArg _ (funext fun v => ih v (h.2 v))
theorem Acted.reading {c : Code T α} {d} (h : ∀ z, Pre z → Only (Open D z.2.1) c.run) : Acted D C 0 Pre (reading c d) :=
  .of_serve (fun m => (fun r => (r.getD d, m)) <$> c.run.via (lookAt D))
    (fun _ => (Prog.Calls.via (k := 0) (fun z => by unfold lookAt; split; exacts [(Prog.Calls.call_zero rfl _).map, trivial]) (.none _ 0)).map.law)
    fun z hz => by rw [serve_map, serve_looks (h z hz), Functor.map_map, Functor.map_map]; rfl
theorem Goes.reading {ok} {c : Code T α} {d} {z z' : Stage T X} {a} (e : Goes ok (reading c d) z a z') : z' = z := by
  obtain ⟨_, -, e⟩ := (leads_map ..).1 e; exact (congrArg Prod.snd e).symm

end KeyMoves
