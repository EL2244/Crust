import NistP.Edge.Wp
/-!
# A rule for each form of code
-/
set_option linter.deprecated false
namespace NistP.Edge

def Jump.outlive (b : Nat) : Jump → Jump
  | .ret w => .ret (w.outlive b)
  | j => j

/-- The arguments of a call. -/
def Wps (P : Program) (X : Outside) (c : Code) (v : Array Val) (m : Mem) (Q : List Val → Array Val → Mem → Prop)
    (J : Jump → Array Val → Mem → Prop) : Prop :=
  Tot (fun n => evals (run P X n) n c) v m fun
    | .ok xs => Q xs
    | .error j => J j

variable {P : Program} {X : Outside} {v : Array Val} {m : Mem} {Q : Val → Array Val → Mem → Prop}
  {J : Jump → Array Val → Mem → Prop}

theorem Tot.ofWp {c : Code} {K : Except Jump Val → Array Val → Mem → Prop} {Q' : Val → Array Val → Mem → Prop}
    {J' : Jump → Array Val → Mem → Prop} (h : Wp P X c v m Q' J')
    (hk : ∀ r v m, Post Q' J' r v m → K r v m) : Tot (fun n => eval (run P X n) n c) v m K := Tot.mono h hk

namespace Wp

theorem mono {c : Code} {Q' : Val → Array Val → Mem → Prop} {J' : Jump → Array Val → Mem → Prop}
    (h : Wp P X c v m Q J) (hq : ∀ x v m, Q x v m → Q' x v m) (hj : ∀ j v m, J j v m → J' j v m) : Wp P X c v m Q' J' :=
  Tot.mono h fun r v m => by cases r <;> first | exact hq _ _ _ | exact hj _ _ _

theorem unset (h : Q .unset v m) : Wp P X .unset v m Q J := by unfold Wp; simp only [eval]; exact Tot.pure' _ h
theorem num {n : Nat} (h : Q (.int n) v m) : Wp P X (.num n) v m Q J := by unfold Wp; simp only [eval]; exact Tot.pure' _ h
theorem fn {f : String} (h : Q (.fn f) v m) : Wp P X (.fn f) v m Q J := by unfold Wp; simp only [eval]; exact Tot.pure' _ h
theorem brk (h : J .brk v m) : Wp P X .brk v m Q J := by unfold Wp; simp only [eval]; exact Tot.throw' _ h
theorem cont (h : J .cont v m) : Wp P X .cont v m Q J := by unfold Wp; simp only [eval]; exact Tot.throw' _ h

theorem glob {g : Nat} (h : Opt (m[g]?.map (·.cells.size)) fun k => Q (.ptr ⟨g, 0, k, 0⟩) v m) :
    Wp P X (.glob g) v m Q J := by
  unfold Wp; simp only [eval]
  exact Tot.bind' (Tot.look' (Tot.bind' (Tot.must' (by
    cases e : m[g]?.map (·.cells.size) with
    | none => rw [e] at h; exact h.elim
    | some k => rw [e] at h; exact Tot.pure' _ h))))

theorem get {x : Nat} (h : Opt (v[x]?.filter (· != .unset)) fun w => Q w v m) : Wp P X (.get x) v m Q J := by
  unfold Wp; simp only [eval]
  cases e : v[x]?.filter (· != .unset) with
  | none => rw [e] at h; exact h.elim
  | some w => rw [e] at h; exact Tot.act' (l := []) (fun _ => by simp [e]) h

theorem set {x : Nat} {e : Code} (h : Wp P X e v m (fun w v m => x < v.size ∧ Q w (v.setIfInBounds x w) m) J) :
    Wp P X (.set x e) v m Q J := by
  unfold Wp; simp only [eval]
  exact Tot.bind' (Tot.mono h fun r v m hr => by
    cases r with
    | error j => exact hr
    | ok w => exact Tot.bind' (Tot.assign' hr.1 (Tot.pure' _ hr.2)))

theorem bin {o : Op} {t : Ty} {a b : Code}
    (h : Wp P X a v m (Nat' fun a' v m => Wp P X b v m (Nat' fun b' v m =>
      Opt (o.eval t a' b') fun r => Q (.int r) v m) J) J) : Wp P X (.bin o t a b) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x =>
    cases x with
    | int a' =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
      cases r with
      | error j => exact hr
      | ok y =>
        cases y with
        | int b' =>
          refine Tot.bind' (Tot.must' (Tot.bind' (Tot.must' ?_)))
          cases e : o.eval t a' b' with
          | none => simp only [Post_ok, Nat'_int, e, Opt_none] at hr
          | some r => simp only [Post_ok, Nat'_int, e, Opt_some] at hr; exact Tot.bind' (Tot.see' (Tot.pure' _ hr))
        | _ => exact hr.elim
    | _ => exact hr.elim


end Wp

namespace Tot
variable {α : Type}

theorem fetch' {p : Ptr} {n al : Nat} {K : Except Jump (List Cell) → Array Val → Mem → Prop} (h1 : m.ok p n al = true)
    (h : K (.ok (m.read p n)) v m) : Tot (fun _ => fetch p n al) v m K :=
  bind' (need' h1 (bind' (see' (look' h))))

theorem put' {p : Ptr} {l : List Cell} {al : Nat} {K : Except Jump Unit → Array Val → Mem → Prop}
    (h1 : m.room p l.length al = true) (h2 : l.all (·.before (p.blk + 1)) = true) (h : K (.ok ()) v (m.write p l)) :
    Tot (fun _ => put p l al) v m K :=
  bind' (need' (c := fun m => m.room p l.length al && l.all (·.before (p.blk + 1))) (by simp [h1, h2])
    (bind' (see' (change' h))))

theorem ite_pos {c : Prop} [Decidable c] {x y : Nat → M α} {K : Except Jump α → Array Val → Mem → Prop} (hc : c)
    (h : Tot x v m K) : Tot (fun n => if c then x n else y n) v m K := by simp only [hc, ite_true]; exact h

theorem ite_neg' {c : Prop} [Decidable c] {x y : Nat → M α} {K : Except Jump α → Array Val → Mem → Prop} (hc : ¬c)
    (h : Tot y v m K) : Tot (fun n => if c then x n else y n) v m K := by simp only [hc, ite_false]; exact h

theorem cond_pos {c : Bool} {x y : Nat → M α} {K : Except Jump α → Array Val → Mem → Prop} (hc : c = true)
    (h : Tot x v m K) : Tot (fun n => if c then x n else y n) v m K := by simp only [hc, ite_true]; exact h

theorem cond_neg {c : Bool} {x y : Nat → M α} {K : Except Jump α → Array Val → Mem → Prop} (hc : c = false)
    (h : Tot y v m K) : Tot (fun n => if c then x n else y n) v m K := by simp only [hc, Bool.false_eq_true, ite_false]; exact h

end Tot

/-- The finishing steps of the proofs below. -/
syntax "wp_rest" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| wp_rest) => `(tactic| simp only [Post_ok, Post_error, Nat', Ptr', Fn', Opt, Val.place, Val.nat] at hr)

namespace Wp

theorem cast {s t : Ty} {a : Code} (h : Wp P X a v m (Nat' fun a' v m => Q (.int (t.pat (s.val a'))) v m) J) :
    Wp P X (.cast s t a) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | int a' => exact Tot.bind' (Tot.must' (Tot.pure' _ hr))
    | _ => wp_rest

theorem step {size : Int} {t : Ty} {p i : Code}
    (h : Wp P X p v m (Ptr' fun q v m => Wp P X i v m (Nat' fun k v m =>
      (q.lo : Int) ≤ q.off + size * t.val k ∧ q.off + size * t.val k ≤ q.hi ∧
        Q (.ptr { q with off := (q.off + size * t.val k).toNat }) v m) J) J) :
    Wp P X (.step size t p i) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr q =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
      cases r with
      | error j => exact hr
      | ok y => cases y with
        | int k => exact Tot.bind' (Tot.must' (Tot.ite_pos ⟨hr.1, hr.2.1⟩ (Tot.pure' _ hr.2.2)))
        | _ => wp_rest
    | _ => wp_rest

theorem narrow {p n : Code}
    (h : Wp P X p v m (Ptr' fun q v m => Wp P X n v m (Nat' fun k v m =>
      q.lo ≤ q.off ∧ q.off + k ≤ q.hi ∧ Q (.ptr { q with lo := q.off, hi := q.off + k }) v m) J) J) :
    Wp P X (.narrow p n) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr q =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
      cases r with
      | error j => exact hr
      | ok y => cases y with
        | int k => exact Tot.bind' (Tot.must' (Tot.ite_pos ⟨hr.1, hr.2.1⟩ (Tot.pure' _ hr.2.2)))
        | _ => wp_rest
    | _ => wp_rest

theorem span {p : Code} (h : Wp P X p v m (Ptr' fun q v m => Q (.int (q.hi - q.off)) v m) J) :
    Wp P X (.span p) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr q => exact Tot.bind' (Tot.must' (Tot.pure' _ hr))
    | _ => wp_rest

theorem toInt {p : Code}
    (h : Wp P X p v m (Ptr' fun q v m => Opt (m[q.blk]?.bind (·.addr)) fun a => Q (.int (a + q.off)) v m) J) :
    Wp P X (.toInt p) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr q =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.look' (Tot.bind' (Tot.must' ?_)))))
      simp only [Post_ok, Ptr'] at hr
      cases e : m[q.blk]?.bind (·.addr) with
      | none => rw [e] at hr; exact hr.elim
      | some a => rw [e] at hr; exact Tot.pure' _ hr
    | _ => wp_rest

theorem toPtr {a : Code}
    (h : Wp P X a v m (Nat' fun a' v m =>
      Opt (m.zipIdx.find? fun x => x.1.addr.any fun s => s ≤ a' && a' < s + x.1.cells.size) fun x =>
        Q (.ptr ⟨x.2, 0, x.1.cells.size, a' - x.1.addr.getD 0⟩) v m) J) : Wp P X (.toPtr a) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | int a' =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.look' (Tot.bind' (Tot.must' ?_)))))
      simp only [Post_ok, Nat'] at hr
      cases e : m.zipIdx.find? fun x => x.1.addr.any fun s => s ≤ a' && a' < s + x.1.cells.size with
      | none => rw [e] at hr; exact hr.elim
      | some a => rw [e] at hr; exact Tot.pure' _ hr
    | _ => wp_rest

theorem load {n : Nat} {p : Code}
    (h : Wp P X p v m (Ptr' fun q v m => m.ok q n n = true ∧ Opt (decode (m.read q n)) fun w => Q w v m) J) :
    Wp P X (.load n p) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr q =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.fetch' hr.1 (Tot.must' ?_))))
      have := hr.2
      cases e : decode (m.read q n) with
      | none => rw [e] at this; exact this.elim
      | some w => rw [e] at this; exact this
    | _ => wp_rest

theorem store {n : Nat} {p e : Code}
    (h : Wp P X p v m (Ptr' fun q v m => Wp P X e v m (fun w v m => Opt (encode n w) fun l =>
      m.room q l.length n = true ∧ l.all (·.before (q.blk + 1)) = true ∧ Q w v (m.write q l)) J) J) :
    Wp P X (.store n p e) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr q =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
      cases r with
      | error j => exact hr
      | ok w =>
        refine Tot.bind' (Tot.must' ?_)
        simp only [Post_ok] at hr
        cases e : encode n w with
        | none => rw [e] at hr; exact hr.elim
        | some l => rw [e] at hr; exact Tot.bind' (Tot.put' hr.1 hr.2.1 (Tot.pure' _ hr.2.2))
    | _ => wp_rest

theorem probe {n : Nat} {p : Code} (h : Wp P X p v m (Ptr' fun q v m => m.ok q n n = true ∧ Q .unset v m) J) :
    Wp P X (.probe n p) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr q => exact Tot.bind' (Tot.must' (Tot.bind' (Tot.fetch' hr.1 (Tot.pure' _ hr.2))))
    | _ => wp_rest

theorem copy {over : Bool} {d s n : Code}
    (h : Wp P X d v m (Ptr' fun d' v m => Wp P X s v m (Ptr' fun s' v m => Wp P X n v m (Nat' fun k v m =>
      (over || d'.apart k s' k) = true ∧ m.ok s' k 1 = true ∧ m.room d' k 1 = true ∧
        (m.read s' k).all (·.before (d'.blk + 1)) = true ∧ Q (.ptr d') v (m.write d' (m.read s' k))) J) J) J) :
    Wp P X (.copy over d s n) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr d' =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
      cases r with
      | error j => exact hr
      | ok y => cases y with
        | ptr s' =>
          refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
          cases r with
          | error j => exact hr
          | ok z => cases z with
            | int k =>
              have h5 := hr.2.2.2.2
              refine Tot.bind' (Tot.must' (Tot.cond_pos hr.1 (Tot.bind' (Tot.fetch' hr.2.1 (Tot.bind' ?_)))))
              exact Tot.put' (by simpa [Mem.read] using hr.2.2.1) hr.2.2.2.1 (Tot.pure' _ h5)
            | _ => wp_rest
        | _ => wp_rest
    | _ => wp_rest


theorem fill {d e n : Code}
    (h : Wp P X d v m (Ptr' fun d' v m => Wp P X e v m (Nat' fun x v m => Wp P X n v m (Nat' fun k v m =>
      m.room d' k 1 = true ∧ Q (.ptr d') v (m.write d' (.replicate k (.byte (UInt8.ofNat x))))) J) J) J) :
    Wp P X (.fill d e n) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr d' =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
      cases r with
      | error j => exact hr
      | ok y => cases y with
        | int x =>
          refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
          cases r with
          | error j => exact hr
          | ok z => cases z with
            | int k =>
              refine Tot.bind' (Tot.must' (Tot.bind' (Tot.put' (by simpa using hr.1) ?_ (Tot.pure' _ hr.2))))
              simp [Cell.before]
            | _ => wp_rest
        | _ => wp_rest
    | _ => wp_rest

theorem apart {p n q k : Code}
    (h : Wp P X p v m (Ptr' fun p' v m => Wp P X n v m (Nat' fun n' v m => Wp P X q v m (Ptr' fun q' v m =>
      Wp P X k v m (Nat' fun k' v m => p'.apart n' q' k' = true ∧ Q .unset v m) J) J) J) J) :
    Wp P X (.apart p n q k) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | ptr p' =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
      cases r with
      | error j => exact hr
      | ok y => cases y with
        | int n' =>
          refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
          cases r with
          | error j => exact hr
          | ok z => cases z with
            | ptr q' =>
              refine Tot.bind' (Tot.must' (Tot.bind' (Tot.mono hr fun r v m hr => ?_)))
              cases r with
              | error j => exact hr
              | ok z => cases z with
                | int k' => exact Tot.bind' (Tot.must' (Tot.cond_pos hr.1 (Tot.pure' _ hr.2)))
                | _ => wp_rest
            | _ => wp_rest
        | _ => wp_rest
    | _ => wp_rest

theorem alloca {n : Code}
    (h : Wp P X n v m (Nat' fun k v m => Q (.ptr ⟨m.size, 0, k, 0⟩) v (m.push ⟨.replicate k .unset, true, 16, none⟩)) J) :
    Wp P X (.alloca n) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | int k => exact Tot.bind' (Tot.must' (Tot.bind' (Tot.see' (Tot.birth' hr))))
    | _ => wp_rest

theorem scope {x : Nat} {n : Code} {al : Nat} {body : Code}
    (h : Wp P X n v m (Nat' fun k v m => x < v.size ∧
      Wp P X body (v.setIfInBounds x (.ptr ⟨m.size, 0, k, 0⟩)) (m.push ⟨.replicate k .unset, true, al, none⟩)
        (fun w v' m' => Q (w.outlive m.size) (v'.map (·.outlive m.size)) (m'.shrink m.size))
        (fun j v' m' => J (j.outlive m.size) (v'.map (·.outlive m.size)) (m'.shrink m.size))) J) :
    Wp P X (.scope x n al body) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok y => cases y with
    | int k =>
      refine Tot.bind' (Tot.must' (Tot.bind' (Tot.look' (Tot.bind' (Tot.see' (Tot.closing' ?_))))))
      refine Tot.bind' (Tot.birth' (Tot.bind' (Tot.assign' (by simpa using hr.1) (Tot.mono hr.2 fun r v m hr => ?_))))
      cases r with
      | ok w => exact hr
      | error j => cases j <;> exact hr
    | _ => wp_rest

theorem seq {a b : Code} (h : Wp P X a v m (fun _ v m => Wp P X b v m Q J) J) : Wp P X (.seq a b) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok _ => exact hr

theorem ite {c a b : Code}
    (h : Wp P X c v m (fun w v m => Opt w.truth fun t => if t then Wp P X a v m Q J else Wp P X b v m Q J) J) :
    Wp P X (.ite c a b) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok w =>
    refine Tot.bind' (Tot.must' ?_)
    simp only [Post_ok] at hr
    cases e : w.truth with
    | none => rw [e] at hr; exact hr.elim
    | some t =>
      rw [e] at hr
      cases t
      · exact Tot.bind' (Tot.see' (Tot.cond_neg rfl hr))
      · exact Tot.bind' (Tot.see' (Tot.cond_pos rfl hr))

theorem ret {e : Code} (h : Wp P X e v m (fun w v m => J (.ret w) v m) J) : Wp P X (.ret e) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok w => exact Tot.throw' _ hr

theorem call {f args : Code}
    (h : Wp P X f v m (Fn' fun g v m => Wps P X args v m (fun xs v m => Call P X g xs m fun r m' => Q r v m') J) J) :
    Wp P X (.call f args) v m Q J := by
  unfold Wp; simp only [eval]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok x => cases x with
    | fn g =>
      refine Tot.bind' (Tot.mono hr fun r v m hr => ?_)
      cases r with
      | error j => exact hr
      | ok xs =>
        obtain ⟨r, m', e, k⟩ := hr
        obtain ⟨n0, l, e⟩ := ran_bounded.1 e
        exact ⟨_, _, _, ⟨n0, l, fun n hn s => e n hn v s⟩, k⟩
    | _ => wp_rest

theorem nil {Q : List Val → Array Val → Mem → Prop} (h : Q [] v m) : Wps P X .nil v m Q J := by
  unfold Wps; simp only [evals]; exact Tot.pure' _ h

theorem arg {a r : Code} {Q : List Val → Array Val → Mem → Prop}
    (h : Wp P X a v m (fun w v m => w ≠ .unset ∧ Wps P X r v m (fun xs v m => Q (w :: xs) v m) J) J) :
    Wps P X (.arg a r) v m Q J := by
  unfold Wps; simp only [evals]
  refine Tot.bind' (Tot.mono h fun r v m hr => ?_)
  cases r with
  | error j => exact hr
  | ok w =>
    simp only [Post_ok] at hr
    refine Tot.ite_neg' hr.1 ?_
    exact Tot.bind' (Tot.mono hr.2 fun r v m hr => by cases r with
      | error j => exact hr
      | ok xs => exact Tot.pure' _ hr)


end Wp

theorem turns_succ (t : M Val) (j : Nat) : turns t (j + 1) = (do
    let go ← tryCatch (do let _ ← t; pure true) fun jj => if jj = .brk then pure false else throw jj
    if go then turns t j else pure .unset) := rfl

theorem Tot.turns' {α : Type} {x : Nat → M Val} (I : α → Array Val → Mem → Prop) (μ : α → Nat)
    {K : Except Jump Val → Array Val → Mem → Prop}
    (hs : ∀ a v m, I a v m → Tot x v m fun r v m => match r with
      | .ok _ => ∃ a', μ a' < μ a ∧ I a' v m
      | .error .brk => K (.ok .unset) v m
      | .error j => K (.error j) v m) :
    ∀ k a v m, μ a = k → I a v m →
      ∃ r v' m', (∃ n0 l, ∀ n, n0 ≤ n → ∀ j, n0 ≤ j → ∀ s, turns (x n) j ⟨v, m, s⟩ = some (r, ⟨v', m', l ++ s⟩)) ∧
        K r v' m' := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro a v m hk hi
    obtain ⟨r, v1, m1, ⟨n1, l1, e1⟩, hr⟩ := hs a v m hi
    cases r with
    | ok w =>
      obtain ⟨a', hlt, hi'⟩ := hr
      obtain ⟨r, v2, m2, ⟨n2, l2, e2⟩, hr⟩ := ih (μ a') (hk ▸ hlt) a' v1 m1 rfl hi'
      refine ⟨r, v2, m2, ⟨max n1 n2 + 1, l2 ++ l1, fun n hn j hj s => ?_⟩, hr⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [turns_succ, bind_run, tryCatch_run, bind_run, e1 n (by omega) s]
      dsimp only
      rw [pure_run]; dsimp only; rw [ite_cond_eq_true _ _ (eq_self true), e2 n (by omega) j (by omega), List.append_assoc]
    | error jj =>
      cases jj with
      | brk =>
        refine ⟨_, _, _, ⟨n1 + 1, l1, fun n hn j hj s => ?_⟩, hr⟩
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [turns_succ, bind_run, tryCatch_run, bind_run, e1 n (by omega) s]
        rfl
      | cont =>
        refine ⟨_, _, _, ⟨n1 + 1, l1, fun n hn j hj s => ?_⟩, hr⟩
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [turns_succ, bind_run, tryCatch_run, bind_run, e1 n (by omega) s]
        rfl
      | ret w =>
        refine ⟨_, _, _, ⟨n1 + 1, l1, fun n hn j hj s => ?_⟩, hr⟩
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [turns_succ, bind_run, tryCatch_run, bind_run, e1 n (by omega) s]
        rfl

/-- The end of a loop: `brk` ends it normally. -/
def Jump.leave (Q : Val → Array Val → Mem → Prop) (J : Jump → Array Val → Mem → Prop) : Jump → Array Val → Mem → Prop
  | .brk => Q .unset
  | j => J j

namespace Wp

/-- A loop by an invariant `I` on states and a measure `μ` that each turn lowers. -/
theorem loop {α : Type} {body next : Code} (I : α → Array Val → Mem → Prop) (μ : α → Nat) {a : α} (h0 : I a v m)
    (step : ∀ a v m, I a v m → Wp P X body v m
      (fun _ v m => Wp P X next v m (fun _ v m => ∃ a', μ a' < μ a ∧ I a' v m) (Jump.leave Q J))
      (fun j v m => match j with
        | .cont => Wp P X next v m (fun _ v m => ∃ a', μ a' < μ a ∧ I a' v m) (Jump.leave Q J)
        | j => Jump.leave Q J j v m)) :
    Wp P X (.loop body next) v m Q J := by
  unfold Wp; simp only [eval]
  obtain ⟨r, v', m', ⟨n0, l, e⟩, hr⟩ := Tot.turns' (x := fun n => do
      let _ ← catching (eval (run P X n) n body) (fun j => if j = .cont then some .unset else none)
      eval (run P X n) n next) I μ (K := Post Q J) (fun a v m hi => by
    refine Tot.bind' (Tot.tryCatch' (Tot.mono (step a v m hi) fun r v m hr => ?_))
    cases r with
    | ok w =>
      refine Tot.mono hr fun r v m hr => ?_
      cases r with
      | ok _ => exact hr
      | error j => cases j <;> exact hr
    | error j =>
      cases j with
      | cont =>
        refine Tot.pure' _ (Tot.mono hr fun r v m hr => ?_)
        cases r with
        | ok _ => exact hr
        | error j => cases j <;> exact hr
      | brk => exact Tot.throw' _ hr
      | ret w => exact Tot.throw' _ hr) (μ a) a v m rfl h0
  exact ⟨r, v', m', ⟨n0, l, fun n hn s => e n hn n hn s⟩, hr⟩


end Wp

namespace Call

/-- A call of a function of the program: its body from its parameters, the others unset. -/
theorem enter {f : String} {args : List Val} {F : Func} {K : Val → Mem → Prop} (hf : P.funcs.lookup f = some F)
    (hn : args.length = F.params) (hv : F.params ≤ F.vars)
    (h : Wp P X F.body (args.toArray ++ Array.replicate (F.vars - F.params) .unset) m
      (fun _ _ m' => K .unset (m'.shrink m.size))
      (fun j _ m' => match j with
        | .ret w => K (w.outlive m.size) (m'.shrink m.size)
        | _ => False)) :
    Call P X f args m K := by
  obtain ⟨r, v', m', ⟨n0, l, e⟩, hr⟩ := h
  cases r with
  | ok w =>
    refine ⟨.unset, m'.shrink m.size, ran_bounded.2 ⟨n0 + 1, l ++ [.call f []], fun n hn' w' s => ?_⟩, hr⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [run_some hf, if_pos ⟨hn, hv⟩]
    simp only [body, tryCatch_run, bind_run, e n (by omega)]
    simp [pure_run, Val.outlive, Val.before]
  | error j =>
    cases j with
    | ret w =>
      refine ⟨w.outlive m.size, m'.shrink m.size, ran_bounded.2 ⟨n0 + 1, l ++ [.call f []], fun n hn' w' s => ?_⟩, hr⟩
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [run_some hf, if_pos ⟨hn, hv⟩]
      simp only [body, tryCatch_run, bind_run, e n (by omega)]
      simp [pure_run]
    | _ => exact hr.elim

/-- A call of a function outside the program. -/
theorem outside {f : String} {args : List Val} {K : Val → Mem → Prop} {r : Val} {m' : Mem}
    (hf : P.funcs.lookup f = none) (hx : X f args m = some (r, m')) (h : K r m') : Call P X f args m K :=
  ⟨r, m', ran_bounded.2 ⟨1, [.call f args], fun n hn w s => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [run_none hf, hx]; rfl⟩, h⟩

theorem mono {f : String} {args : List Val} {K K' : Val → Mem → Prop} (h : Call P X f args m K)
    (hk : ∀ r m, K r m → K' r m) : Call P X f args m K' :=
  let ⟨r, m', e, k⟩ := h; ⟨r, m', e, hk _ _ k⟩

end Call

theorem Ran.runs {f : String} {args : List Val} {r : Val} {m' : Mem} (h : Ran P X f args m r m') :
    ∃ seen, Runs P X f args m r m' seen := h

theorem Runs.ran {f : String} {args : List Val} {r : Val} {m' : Mem} {seen : List Event}
    (h : Runs P X f args m r m' seen) : Ran P X f args m r m' := ⟨seen, h⟩

theorem ran_iff {f : String} {args : List Val} {r : Val} {m' : Mem} :
    Ran P X f args m r m' ↔ ∃ seen, Runs P X f args m r m' seen := .rfl

end NistP.Edge
