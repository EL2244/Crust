import Graupel.Adaptive.Whole.Proof.MirrorTidy
/-! # The rules on single attempts: what each request changes, for each code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Calm
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide
variable {Z σ : Type} {R : Z → Type} {E : Evaluator} (P : Setting E) (c : Wide.Code R E σ)

/-- The requests that make no batch and take no step of an attempt. -/
def Quiet : Wide.Call E → Prop | .bare .. | .unseal .. | .settle .. | .sync .. | .mark _ | .finish | .ora _ => True | _ => False
structure Frame (x : Wide.Call E) (m m' : Memory E) : Prop where
  slot : ∀ j z, (m'.slot j z).isSome → (m.slot j z).isSome ∨ ∃ t, x = .coin j z t
  fixed : ∀ j B a, (m'.tries j B a).fixed.isSome → (m.tries j B a).fixed.isSome ∨ x = .fix j B a
  marked : (∀ i, x ≠ .mark i) → m'.book.marked = m.book.marked
  falling : (∀ i, x ≠ .mark i) → x ≠ .finish → m'.falling = m.falling
  still : Quiet x → m'.slot = m.slot ∧ m'.bound = m.bound ∧ m'.tries = m.tries ∧ m'.next = m.next
variable {P c} {x : Wide.Call E} {m m' : Memory E}
theorem Frame.quiet (e1 : m'.slot = m.slot) (e2 : m'.bound = m.bound) (e3 : m'.tries = m.tries) (e4 : m'.next = m.next)
    (e5 : (∀ i, x ≠ .mark i) → m'.book.marked = m.book.marked) (e6 : (∀ i, x ≠ .mark i) → x ≠ .finish → m'.falling = m.falling) :
    Frame x m m' := ⟨fun _ _ h => .inl (e1 ▸ h), fun _ _ _ h => .inl (e3 ▸ h), e5, e6, fun _ => ⟨e1, e2, e3, e4⟩⟩
theorem Frame.same : Frame x m m := .quiet rfl rfl rfl rfl (fun _ => rfl) fun _ _ => rfl
theorem Frame.busy (n : ¬ Quiet x) (e1 : ∀ j z, (m'.slot j z).isSome → (m.slot j z).isSome ∨ ∃ t, x = .coin j z t)
    (e2 : ∀ j B a, (m'.tries j B a).fixed.isSome → (m.tries j B a).fixed.isSome ∨ x = .fix j B a)
    (e3 : m'.book.marked = m.book.marked) (e4 : m'.falling = m.falling) : Frame x m m' :=
  ⟨e1, e2, fun _ => e3, fun _ _ => e4, fun q => (n q).elim⟩
theorem slot_old {j s y y'} (e : m.slot j s = some y) (k z) (h : ((m.setSlot j s y').slot k z).isSome) : (m.slot k z).isSome := by
  rw [Memory.setSlot_slot] at h; split_ifs at h with q
  exacts [by rw [q.1, q.2, e]; rfl, h]
theorem put_old {j B a y} (e : y.fixed = (m.tries j B a).fixed) (k B' a') (h : ((m.put j B a y).tries k B' a').fixed.isSome) :
    (m.tries k B' a').fixed.isSome := by
  rw [Memory.put_tries] at h; split_ifs at h with q
  exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact e ▸ h, h]
theorem many_old {j B I f} (e : ∀ y : Try E, (f y).fixed = y.fixed) (k B' a') (h : ((m.many j B I f).tries k B' a').fixed.isSome) :
    (m.tries k B' a').fixed.isSome := by
  rw [Memory.many_tries] at h; split_ifs at h
  exacts [e _ ▸ h, h]
theorem any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
  leaves_bind (leaves_true _) fun a _ => h a
variable (P c)
theorem serve_frame (x : Wide.Call E) (m : Memory E) (s : σ) : Leaves (fun r => Frame x m r.2.1) (c.serve P x (m, s)) := by
  have same {ρ : Type} {x : Wide.Call E} (r : ρ) (s : σ) :
      Leaves (fun r : ρ × Memory E × σ => Frame x m r.2.1) (pure (r, m, s) : Prog Z R _) := Frame.same
  cases x with
  | ora z =>
    rcases z with z | ⟨k, x⟩
    · cases z <;> exact leaves_map _ fun _ => .same
    · simp only [Code.serve, Code.oracle]; split_ifs
      · rcases x with _ | _ | ⟨_, _, u, _⟩
        · exact leaves_map _ fun _ => .quiet rfl rfl rfl rfl (fun _ => rfl) fun _ _ => rfl
        · exact leaves_map _ fun _ => .same
        · cases u <;> exact leaves_map _ fun _ => .same
      · exact leaves_map _ fun _ => .same
  | coin j s t =>
    simp only [Code.serve]; split
    · split_ifs with g
      · refine leaves_map _ fun r => .busy id (fun k z h => ?_) (fun _ _ _ => .inl) rfl rfl
        have h : ((m.setSlot j s ⟨t, m.next, r.1, none, none⟩).slot k z).isSome := h
        rw [Memory.setSlot_slot] at h; split_ifs at h with q
        exacts [.inr ⟨t, by rw [q.1, q.2]⟩, .inl h]
      · exact same ..
    · exact same ..
  | reveal j s L =>
    simp only [Code.serve]; split
    · split
      · split_ifs with g
        exacts [any fun _ => any fun r => .busy id (fun k z h => .inl (slot_old ‹_› k z h)) (fun _ _ _ => .inl) rfl rfl, same ..]
      · exact same ..
    · exact same ..
  | toss j s o =>
    simp only [Code.serve]; split
    · split_ifs with g
      · refine any fun r => ?_
        split_ifs
        exacts [any fun _ => any fun _ => .busy id (fun k z h => .inl (slot_old ‹_› k z h)) (fun _ _ _ => .inl) rfl rfl, same ..]
      · exact same ..
    · exact same ..
  | bind j s =>
    show Frame _ m (Option.elim _ _ _)
    cases (m.slot j s).bind (·.B) with
    | none => exact .same
    | some B => simp only [Option.elim]; split_ifs; exacts [.busy id (fun _ _ => .inl) (fun _ _ _ => .inl) rfl rfl, .same]
  | fix j B a =>
    simp only [Code.serve]; split
    · split_ifs with g
      · refine leaves_map _ fun r => .busy id (fun _ _ => .inl) (fun k B' a' h => ?_) rfl rfl
        rw [Memory.put_tries] at h; split_ifs at h with q
        exacts [.inr (by obtain ⟨rfl, rfl, rfl⟩ := q; rfl), .inl h]
      · exact same ..
    · exact same ..
  | ask j B x I msg =>
    simp only [Code.serve]; split_ifs
    exacts [leaves_map _ fun μ => .busy id (fun _ _ => .inl) (fun k B' a h => .inl
      (many_old (f := fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }) (fun _ => rfl) k B' a h)) rfl rfl, same ..]
  | settle W a =>
    simp only [Code.serve]; split_ifs
    exacts [leaves_map _ fun _ => .quiet rfl rfl rfl rfl (fun _ => Book.all_marked ..) fun _ _ => rfl, same ..]
  | bare j s =>
    simp only [Code.serve]; split
    · split_ifs
      exacts [leaves_map _ fun r => .quiet rfl rfl rfl rfl (fun _ => rfl) fun _ _ => rfl, same ..]
    · exact same ..
  | «unseal» j B a =>
    simp only [Code.serve]; split
    · rename_i u h _ e
      by_cases g : ¬ m.opened h ∧ (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some j)
      · rw [if_pos g]
        refine any fun r => any fun _ => .quiet rfl rfl rfl rfl (fun _ => ?_) fun _ _ => rfl
        obtain ⟨v, -, q⟩ := m.reads_eq (P := P) j B a
        show (if j ∈ (m.settled B a).getD ∅ then m.book else m.reads P j B a).marked = _
        rw [q]; split_ifs <;> rfl
      · rw [if_neg g]; exact same ..
    · exact same ..
  | emit j W =>
    simp only [Code.serve]; split
    · split_ifs
      exacts [leaves_map _ fun _ => .busy id (fun _ _ => .inl) (fun k B' a h => .inl
        (many_old (f := fun y => { y with sent := true }) (fun _ => rfl) k B' a h)) rfl rfl, same ..]
    · exact same ..
  | steer j B a o =>
    simp only [Code.serve]; split
    · split_ifs with g
      · refine any fun t => ?_
        split_ifs
        · refine any fun r => ?_
          split_ifs
          exacts [leaves_map _ fun p => .busy id (fun _ _ => .inl) (fun k B' a' h => .inl (put_old (by rfl) k B' a' h :)) rfl rfl,
            .busy id (fun _ _ => .inl) (fun _ _ _ => .inl) rfl rfl]
        · exact same ..
      · exact same ..
    · exact same ..
  | tell j B a =>
    simp only [Code.serve]; split
    · split_ifs
      exacts [leaves_map _ fun _ => .busy id (fun _ _ => .inl) (fun k B' a' h => .inl
        (put_old (y := { m.tries j B a with told := true }) rfl k B' a' h)) (Book.send_marked ..) rfl, same ..]
    · exact same ..
  | close j B a v' =>
    simp only [Code.serve]; split
    · rename_i y l' e e'
      by_cases g : m.Free j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none
      · rw [if_pos g]
        have plain (f) : Frame (.close j B a v') m { m.put j B a { m.tries j B a with closed := some (v', l') } with
            book := (m.book.send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set (y.onLock P v' l') j
            freed := f } := .busy id (fun _ _ => .inl) (fun k B' a' h => .inl
          (put_old (y := { m.tries j B a with closed := some (v', l') }) rfl k B' a' h)) ((Book.send_marked ..).trans (Book.send_marked ..)) rfl
        refine leaves_map _ fun r => ?_
        dsimp only
        split_ifs
        · obtain ⟨f, -, q⟩ := note_eq c { m.put j B a { m.tries j B a with closed := some (v', l') } with
            book := (m.book.send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set (y.onLock P v' l') j } B a _ y.W.μ l'
          rw [q]; exact plain f
        · exact plain _
      · rw [if_neg g]; exact same ..
    · exact same ..
  | mark i =>
    simp only [Code.serve]; split_ifs
    exacts [leaves_map _ fun _ => .quiet rfl rfl rfl rfl (fun n => (n i rfl).elim) fun n => (n i rfl).elim, same ..]
  | sync j B a k =>
    simp only [Code.serve]; split
    · rename_i i x e _
      split
      · have plain (f) : Frame (.sync j B a k) m { m with book := m.book.drop Input.set x i, freed := f } :=
          .quiet rfl rfl rfl rfl (fun _ => rfl) fun _ _ => rfl
        refine leaves_map _ fun r => ?_
        dsimp only
        split
        · split_ifs
          · obtain ⟨f, -, q⟩ := note_eq c { m with book := m.book.drop Input.set _ i } B a _ _ _
            rw [q]; exact plain f
          · exact plain _
        · exact plain _
      · exact same ..
    · exact same ..
  | finish =>
    simp only [Code.serve]; split
    · split_ifs
      exacts [leaves_map _ fun _ => .quiet rfl rfl rfl rfl (fun _ => rfl) fun _ n => (n rfl).elim, same ..]
    · exact same ..

/-- What the requests of a corruption reach. -/
def Reached (m m' : Memory E) : Wide.Call E → Prop
  | .mark i => m.Free i ∧ #m.book.marked + 1 < P.n → m'.falling = some i ∧ m'.book.marked = insert i m.book.marked
  | .bare j z => m.falling = some j → ∀ y ∈ m.slot j z, ∀ h ∈ Wide.handle none y.no, m'.opened h
  | .unseal k B a => m.falling = some k → ∀ u ∈ m.at' k B a, m'.opened u.2.1
  | .sync j B a k => m'.book.seen = m.book.seen ∧ ∀ i ∈ m.falling, ∀ x ∈ m.input P j B a k, x ∈ m.book.seen →
      ((m.book.honest Input.set x).erase i).Nonempty → (k = .lock → ∀ z ∈ m.input P j B a .response, i ∉ m.book.honest Input.set z) →
      i ∉ m'.book.honest Input.set x
  | .finish => ∀ i ∈ m.falling, m.Bare i → (∀ x ∈ m.book.seen, i ∉ m.book.honest Input.set x) → m'.falling = none
  | _ => True
theorem serve_reached (x : Wide.Call E) (m : Memory E) (s : σ) : Leaves (fun r => Reached P m r.2.1 x) (c.serve P x (m, s)) := by
  cases x with
  | mark i =>
    simp only [Code.serve]; split_ifs with g
    exacts [leaves_map _ fun _ _ => ⟨rfl, rfl⟩, fun n => (g n).elim]
  | bare j z =>
    simp only [Code.serve]; split
    · rename_i y h e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨y, e1, h, e2, rfl, rfl⟩ := e
      split_ifs with f
      · exact leaves_map _ fun _ _ y' a h' b => by cases e1.symm.trans a; cases e2.symm.trans b; simp
      · exact fun c y' a h' b => by cases e1.symm.trans a; cases e2.symm.trans b; exact by_contra fun n => f ⟨c, n⟩
    · rename_i e
      exact fun _ y a h b => by simp [Option.mem_def.1 a, Option.mem_def.1 b] at e
  | «unseal» j B a =>
    simp only [Code.serve]; split
    · rename_i u h _ e
      by_cases g : ¬ m.opened h ∧ (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some j)
      · rw [if_pos g]; exact any fun _ => any fun _ _ v b => by cases e.symm.trans b; simp
      · rw [if_neg g]; exact fun f v b => by cases e.symm.trans b; exact by_contra fun n => g ⟨n, .inr f⟩
    · rename_i e
      exact fun _ v b => nomatch e.symm.trans b
  | sync j B a k =>
    simp only [Code.serve]; split
    · rename_i i x e e'
      split
      · have plain (f) : Reached P m { m with book := m.book.drop Input.set x i, freed := f } (.sync j B a k) :=
          ⟨rfl, fun i' u y v _ _ _ => by cases e.symm.trans u; cases e'.symm.trans v; simp [Book.honest, Book.drop_out]⟩
        refine leaves_map _ fun r => ?_
        dsimp only
        split
        · split_ifs
          · obtain ⟨f, -, q⟩ := note_eq c { m with book := m.book.drop Input.set _ i } B a _ _ _
            rw [q]; exact plain f
          · exact plain _
        · exact plain _
      · rename_i g
        exact ⟨rfl, fun i' u y v s n p q => by cases e.symm.trans u; cases e'.symm.trans v; exact g ⟨s, q, n, p⟩⟩
    · rename_i n
      exact ⟨rfl, fun i u y v => (n _ _ u v).elim⟩
  | finish =>
    simp only [Code.serve]; split
    · rename_i i e
      split_ifs with g
      exacts [leaves_map _ fun _ _ _ _ _ => rfl, fun i' u a b => by cases e.symm.trans u; exact (g ⟨a, b⟩).elim]
    · rename_i e
      exact fun i u => nomatch e.symm.trans u
  | _ => exact leaves_weak (leaves_true _) fun _ _ => trivial
end Graupel.Adaptive.Keygen.Back.Calm
