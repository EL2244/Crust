import Lang.EraseLow
import Lang.EraseTree
/-! A real computation and a tree in step: the judgement and its rules. -/
namespace Threshold.Lang

/-- A view shows leakage, reveals and the public part of a commit, and anything of a reply but reveals and commits. -/
structure Keeps (f : Ev Store → Ev Bytes) : Prop where
  leak : ∀ l, f (.leak l) = .leak l
  hash : ∀ d l n, f (.hash d l n) = .hash d l n
  reveal : ∀ l, f (.reveal l) = .reveal l
  commit : ∀ s, f (.commit s) = .commit s.1
  reply : ∀ a b, (f (.reply a b)).isLeak = false

abbrev Full := OptionT (StateM Events)
variable (O : Oracle) (f : Ev Store → Ev Bytes) {α β γ δ : Type}

/-- What the tree y k shows on the marks of ev followed by l. -/
def GoesOn (y : K β) (ev : Events) (b : β) : Prop :=
  ∀ k l, ((y k).feedO O ((noLeak ev).map f ++ l)).1 = ev.map f ++ ((k b).feedO O l).1
def EndsAs (y : K β) (ev : Events) : Prop := ∀ k l, ((y k).feedO O ((noLeak ev).map f ++ l)).1 = ev.map f

/-- x adds events ev; y shows their view and gives a related result, or, without a fault, ends as x does. -/
def Sims (x : Full α) (y : K β) (Q : α → β → Prop) : Prop :=
  ∀ tr, ∃ ev, (x.run tr).2 = tr ++ ev ∧
    match (x.run tr).1 with
    | some a => ∃ b, Q a b ∧ GoesOn O f y ev b
    | none => Ev.fault ∉ ev → EndsAs O f y ev

variable {O f}
theorem Sims.pure {a : α} {b : β} {Q : α → β → Prop} (h : Q a b) : Sims O f (pure a) (pure b) Q :=
  fun tr => ⟨[], (List.append_nil tr).symm, b, h, fun _ _ => rfl⟩

theorem run_bind (x : Full α) (g : α → Full γ) (tr : Events) :
    (x >>= g).run tr = match x.run tr with | (some a, tr') => (g a).run tr' | (none, tr') => (none, tr') := by
  show (match (x.run tr).1 with | some a => g a | none => (Pure.pure none : StateM Events _)) (x.run tr).2 = _
  rcases x.run tr with ⟨_ | a, tr'⟩ <;> rfl

theorem noLeak_app (a b : Events) : noLeak (a ++ b) = noLeak a ++ noLeak b := List.filter_append ..

theorem Sims.bind {x : Full α} {y : K β} {Q : α → β → Prop} {g : α → Full γ} {h : β → K δ} {P : γ → δ → Prop}
    (hx : Sims O f x y Q) (hg : ∀ a b, Q a b → Sims O f (g a) (h b) P) : Sims O f (x >>= g) (y >>= h) P := by
  intro tr
  obtain ⟨ev, e1, h1⟩ := hx tr
  rw [run_bind]
  rcases hr : x.run tr with ⟨_ | a, tr'⟩
  · rw [hr] at e1 h1
    exact ⟨ev, e1, fun hn k l => h1 hn _ l⟩
  · rw [hr] at e1 h1
    simp only at e1 h1 ⊢
    obtain ⟨b, hb, ha⟩ := h1
    obtain ⟨ev', e2, h2⟩ := hg a b hb tr'
    refine ⟨ev ++ ev', by rw [e2, e1, List.append_assoc], ?_⟩
    rcases hr2 : (g a).run tr' with ⟨_ | c, tr''⟩
    · rw [hr2] at h2
      intro hf k l
      show ((y fun b => h b k).feedO O _).1 = _
      rw [noLeak_app, List.map_append, List.append_assoc, ha, h2 (fun m => hf (List.mem_append_right _ m)) k l,
        List.map_append]
    · rw [hr2] at h2
      obtain ⟨d, hd, h4⟩ := h2
      refine ⟨d, hd, fun k l => ?_⟩
      show ((y fun b => h b k).feedO O _).1 = _
      rw [noLeak_app, List.map_append, List.append_assoc, ha, h4 k l, List.map_append, List.append_assoc]

/-- A step of the real run alone. -/
theorem Sims.left {x : Full α} {Q : α → Prop} {g : α → Full γ} {h : K δ} {P : γ → δ → Prop}
    (hx : Sims O f x (Pure.pure ()) fun a _ => Q a) (hg : ∀ a, Q a → Sims O f (g a) h P) : Sims O f (x >>= g) h P :=
  Sims.bind (h := fun _ => h) hx fun a _ => hg a

theorem Sims.stop {Q : α → β → Prop} : Sims O f (failure : Full α) (fun _ => .done) Q :=
  fun tr => ⟨[], (List.append_nil tr).symm, fun _ _ _ => by simp⟩

theorem Sims.fault {y : K β} {Q : α → β → Prop} :
    Sims O f (do (keepAll .fault : StateM Events Unit); failure : Full α) y Q :=
  fun _ => ⟨[.fault], rfl, fun h => absurd (List.mem_singleton.mpr rfl) h⟩

theorem Sims.check (b : Bool) : Sims O f (check keepAll b) (Pure.pure ()) fun _ _ => b = true := by
  cases b
  · exact Sims.fault
  · exact Sims.pure rfl

theorem Sims.words (hf : Keeps f) (l : List Nat) :
    Sims O f (monadLift (keepAll (.leak l)) : Full Unit) (K.leak (.words l)) fun _ _ => True :=
  fun _ => ⟨[.leak l], rfl, (), trivial, fun k l' => by
    simp [noLeak, Ev.isLeak, K.leak, hf.leak, Leak.ev]⟩
theorem Sims.hash (hf : Keeps f) (d : Dom) (l : List Nat) (n : Nat) :
    Sims O f (monadLift (keepAll (.hash d l n)) : Full Unit) (K.leak (.hash d l n)) fun _ _ => True :=
  fun _ => ⟨[.hash d l n], rfl, (), trivial, fun k l' => by
    simp [noLeak, Ev.isLeak, K.leak, hf.hash, Leak.ev]⟩
theorem Sims.reveal (hf : Keeps f) (l : List Nat) :
    Sims O f (monadLift (keepAll (.reveal l)) : Full Unit) K.mark fun _ w => w = l :=
  fun _ => ⟨[.reveal l], rfl, l, rfl, fun k l' => by simp [noLeak, Ev.isLeak, K.mark, hf.reveal]⟩
theorem Sims.commit (hf : Keeps f) (s : Store) :
    Sims O f (monadLift (keepAll (.commit s)) : Full Unit) K.mark fun _ w => w = s.1 :=
  fun _ => ⟨[.commit s], rfl, s.1, rfl, fun k l' => by simp [noLeak, Ev.isLeak, K.mark, hf.commit]⟩
theorem Sims.reply (a b : Bytes) :
    Sims O f (monadLift (keepAll (.reply a b)) : Full Unit) K.mark fun _ _ => True := fun _ => by
  refine ⟨[.reply a b], rfl, ?_⟩
  cases h : f (.reply a b) <;>
    exact ⟨_, trivial, fun k l' => by simp only [noLeak, Ev.isLeak, K.mark, List.filter, Bool.not_false, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, feedO_mark_cons, h]; rfl⟩

theorem mapM_askO (d : Dom) (x : Bytes) (l : List Nat) (tr : Events) :
    (l.mapM fun j => askO O (d, x, j)) tr = (l.map fun j => O (d, x, j), tr) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mapM_cons]
    show (O (d, x, j) :: ((l.mapM fun j => askO O (d, x, j)) tr).1, ((l.mapM fun j => askO O (d, x, j)) tr).2) = _
    rw [ih]; rfl

instance : LawfulMonad K := LawfulMonad.mk' K (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem mapM_ask (d : Dom) (x : Bytes) (l : List Nat) (k : List Chunk → Sim) (t : Seen) :
    ((l.mapM fun j => K.ask (d, x, j)) k).feedO O t = (k (l.map fun j => O (d, x, j))).feedO O t := by
  induction l generalizing k with
  | nil => rfl
  | cons j l ih =>
    rw [List.mapM_cons]
    exact (feedO_ask (d, x, j) (fun y => (l.mapM fun j => K.ask (d, x, j)) fun ys => k (y :: ys)) t).trans (ih _)

theorem Sims.xof (d : Dom) (x x' : Bytes) (n : Nat) :
    Sims O f (OptionT.lift (xof (askO O) d x n)) (xof K.ask d x' n) fun y y' => x = x' → y = y' := by
  intro tr
  have e : (OptionT.lift (Threshold.xof (askO O) d x n) : Full Bytes).run tr =
      (some ((((List.range ((n + 63) / 64)).map fun j => O (d, x, j)).flatMap Chunk.bytes).take n), tr) := by
    show (some (((((List.range ((n + 63) / 64)).mapM fun j => askO O (d, x, j)) tr).1.flatMap Chunk.bytes).take n),
      (((List.range ((n + 63) / 64)).mapM fun j => askO O (d, x, j)) tr).2) = _
    rw [mapM_askO]
  rw [e]
  refine ⟨[], (List.append_nil tr).symm, (((List.range ((n + 63) / 64)).map fun j => O (d, x', j)).flatMap Chunk.bytes).take n,
    fun h => by rw [h], fun k l => ?_⟩
  exact congrArg Prod.fst (mapM_ask d x' _ (fun ys => k ((ys.flatMap Chunk.bytes).take n)) l)

end Threshold.Lang
