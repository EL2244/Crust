import Graupel.Proof.LastMessage.QuietSign
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.LastMessage.SignBox
import Graupel.Statement.OneMore.Tally
open Graupel.LastMessage Graupel.Proof.Two.Whole.Wide Graupel.Reductions
/-! # Graupel: below the layer counting, a packed list is longer than the number of locked attempts on its message -/
noncomputable section
namespace Graupel.Proof.Sign.Low
open Classical Finset Function Graupel.Proof.Games Common Graupel.LastMessage
open Graupel.OneMore (unpack counting finished)
open Graupel.Proof.Hops.Core (muOf)
variable (g : Bytes → Out) (pk : PK)

/-- Fewer names meet S at the μ of the output's message than the output's string holds signatures. -/
def Few (S : Bytes → Name → Prop) (o : Output) : Prop := ∀ f ∈ o, {τ | S (muOf g pk f.1) τ}.ncard < (unpack f.2.ct).length
variable {g pk}
theorem Few.mono {S S' : Bytes → Name → Prop} {o} (h : Few g pk S o) (u : ∀ mu τ, S' mu τ → S mu τ) : Few g pk S' o :=
  fun f hf => (Set.ncard_le_ncard (u _) (Set.toFinite _)).trans_lt (h f hf)

section
open Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Held (Rosters Ask)
variable {E : Two.Sign.Engine} {S : Setup E} (R : Rosters S) (N : Links S) {C : Caps}
theorem few_counting (X : Two.Up.Given S → Prog (Two.Whole.Wide.Call C S) Two.Whole.Wide.Call.Reply Output)
    (i : Two.Up.Given S) (e : (key i.1.rho i.1.T).encode = pk.encode) :
    Stays (exactCall g pk) (watching g pk) (fun o s => Few g pk (fun mu τ => τ ∈ finished R s mu) o) ((counting R C).run X i) begun := by
  refine Stays.run (ok := fun _ _ => True) (note := fun _ _ (u : Unit) => u) (P := fun _ _ => True) (m₀ := ()) (counting R C)
    (fun _ s n => s.1.encode = pk.encode ∧ s.2 = n) ⟨stays_true .., e, rfl⟩ (fun x _ s n j => ?_) fun o _ s n _ j => ?_
  · obtain ⟨e, rfl⟩ := j
    intro r _
    show Stays _ _ _ (_ <$> s.2.after s.1 x r) (s.2.next (muOf g pk) x r)
    obtain u | ⟨m, u, v⟩ := s.2.after_eq (muOf g pk) s.1 x r <;> rw [u]
    · exact ⟨trivial, e, rfl⟩
    · exact .bind (.bind ((stays_mu e m _).mono fun mu n w => ⟨trivial, e, by rw [w.1, w.2, v]⟩))
  · obtain ⟨e, rfl⟩ := j
    rcases o with _ | f
    · exact nofun
    refine .bind ((stays_mu e f.1 _).mono ?_)
    rintro _ _ ⟨rfl, rfl⟩ f' hf
    dsimp only at hf; split_ifs at hf with u
    · cases hf; exact u
    · cases hf
variable (g pk) in
/-- The attempt τ was opened on a message with this μ, and all honest signers sent their last message on it. -/
def ClosedOp (l : List (Two.Whole.Wide.Op C S)) (mu : Bytes) (τ : Name) : Prop := ∃ a W m, Op.opens a W m ∈ l ∧ τ = (W.rid N, a.i) ∧
  muOf g pk m = mu ∧ ∃ W' r ls, W'.rid N = W.rid N ∧ (∃ k, Sent l W' r ls a.i k) ∧ ∀ k ∈ W'.task.hon R, Sent l W' r ls a.i k
theorem few_control {B : Two.Up.Given S → Prog (Two.Whole.Wide.Call C S) Two.Whole.Wide.Call.Reply Output}
    (i : Up.Table E × (Party → S.Share))
    (h : Stays (exactCall g pk) (watching g pk) (fun o s => Few g pk (fun mu τ => τ ∈ finished R s mu) o) (B (i.1.toPublic, i.2)) begun)
    (e : i.1.pk.encode = pk.encode) :
    Stays (exactOp g pk) (listed _) (fun o l => Few g pk (ClosedOp g pk R N l) o.1) ((Reductions.control R N C Output).run B i) [] := by
  refine Stays.lift (Reductions.control R N C Output) (fun w s => s.1.pk.encode = pk.encode ∧ Tracks R N (muOf g pk) w s.2)
    (fun w _ => Noted N (muOf g pk) w) (c₀ := fun _ => False) ⟨h, ⟨e, tracks_start ..⟩, nofun⟩
    (fun x w s j => ⟨Made x s.2, .map (answer_step R N g pk (T := Up.Held.added s.1 (s.2.e.getD 0)) j.1 x s.2) fun r u =>
      ⟨u.1, ⟨j.1, tracks_next j.2 u.2⟩, fun z hz => ?_⟩⟩) fun o w s u j => ⟨_, rfl, fun l hl => u.mono ?_⟩
  · have up := next_grows (muOf g pk) w x r.1
    cases z
    case opens a W m =>
      obtain v | ⟨n, i, -, v⟩ := hz
      · exact ⟨up.1 v.1, v.2⟩
      obtain ⟨-, ai, t, z⟩ := j.2.wave n i a W (by rw [v]; rfl)
      exact ⟨up.1 (j.2.opened ▸ List.mem_map_of_mem (f := fun e => (e.1, waveOf N e.2)) t), ai ▸ z, j.2.marked n i a W m v⟩
    case close a W y o ls l' =>
      obtain v | ⟨n, i, rfl, v, z⟩ := hz
      · exact up.2 v
      obtain ⟨r, m'⟩ := r
      obtain ⟨-, -, no⟩ | ⟨-, -, -, -, -, -, -, some, -⟩ := u.2
      · exact (no _ _ _ _ _ v z).elim
      obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 some
      refine List.mem_append_left _ ?_
      rw [j.2.closes v, (j.2.wave n i a W (by rw [v]; rfl)).2.1]
      exact List.mem_singleton_self _
    all_goals trivial
  · rintro mu τ ⟨a, W, m, op, rfl, rfl, W', r, ls, rid, ⟨k, one⟩, all⟩
    have sent {k} (v : Sent l W' r ls a.i k) : (k, waveOf N W', r, ls, a.i) ∈ w.closed := by
      obtain ⟨a', o', l', mem, rfl, ai⟩ := v
      exact ai ▸ hl _ mem
    obtain ⟨p, q, t⟩ := hl _ op
    exact ⟨_, p, t, _, sent one, rid, rfl, q, fun k hk => sent (all k hk)⟩
variable (g pk) in
def ClosedSum (made : Up.Sums.Call → Prop) (mu : Bytes) (τ : Name) : Prop :=
  ∃ x m l', made (.moment x) ∧ x.m = some m ∧ made (.close x.τ l') ∧ τ = x.τ ∧ muOf g pk m = mu
theorem few_handed {B : Up.Table E × (Party → S.Share) → Prog (Two.Whole.Wide.Op C S) Op.Reply (Output × List (Party × Content S))}
    (i : Two.Up.Given S) (h : ∀ A a a', Stays (exactOp g pk) (listed _) (fun o l => Few g pk (ClosedOp g pk R N l) o.1)
      (B (⟨i.1, A, a, a'⟩, i.2)) []) :
    Stays (exactAsk g pk) (listed _) (fun o l => Few g pk (ClosedSum g pk fun x => ∃ r n, Ask.sum x r n ∈ l) o)
      ((toHanded R N C Output).run B i) [] := by
  have ora (z : Top) : Lowered (C := C) (g := g) (pk := pk) (Caused R N ([] : List (Two.Whole.Wide.Op C S))) (fun _ => True)
    (call (Sum.inl (Ask.sum (S := S) (.ora z) 0 0))) := .ask trivial
  refine Stays.lift (toHanded R N C Output) (fun l s => Signed l s.2) (fun l _ => Caused R N l) (c₀ := Caused R N [])
    ((ora _).then fun A => (ora _).then fun a => (ora _).then fun a' => ⟨h A a a', nofun, fun _ => id⟩)
    (fun x l s j => ⟨_, .map (does_imitating s.1 x j) fun r u => ⟨u.1, u.2, fun z hz => hz.elim (·.more x) id⟩⟩)
    fun o l s u j => ⟨_, rfl, fun l' hl => u.mono ?_⟩
  rintro mu τ ⟨x, m, v, ⟨_, _, p⟩, e, ⟨_, _, q⟩, rfl, rfl⟩
  obtain ⟨a, W, op, τ⟩ := hl _ p m e
  obtain ⟨W', r, ls, rid, one, all⟩ := hl _ q
  rw [τ] at rid one all
  exact ⟨a, W, m, op, τ, rfl, W', r, ls, rid.symm, one, all⟩
end

section
open Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
variable {E : Two.Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ)
theorem few_held {B : Two.Up.Given S → Prog (Held.Ask S) Held.Ask.Reply Output} (i : Public E)
    (h : ∀ y, Stays (exactAsk g pk) (listed _) (fun o l => Few g pk (ClosedSum g pk fun x => ∃ r n, Held.Ask.sum x r n ∈ l) o)
      (B (i, y)) []) :
    Stays (exactHeld g pk) (listed _) (fun o l => Few g pk (ClosedSum g pk fun x => ∃ r n, Held.Call.sum (S := S) x r n ∈ l) o)
      ((toHeld R Output).run B i) [] := by
  have ora (z : Top) : Does (sideOk (exactHeld g pk)) (onLeft (LastMessage.Relayed ([] : List (Held.Ask S)))) (fun _ => True)
    (Held.asked (.sum (.ora z) 0 0)) := .ask trivial
  refine Stays.lift (toHeld R Output) (fun _ _ => True) (fun l _ => LastMessage.Relayed l) (c₀ := LastMessage.Relayed [])
    ((ora _).then fun _ => (ora _).then fun _ => (ora _).then fun _ => (Does.sample _).then fun _ => ⟨h _, trivial, fun _ => id⟩)
    (fun x l s _ => ⟨LastMessage.Relayed (x :: l), .mono (P := fun r => exactAsk g pk x r.1) ?_ fun r u =>
      ⟨u, trivial, fun z hz => hz.elim (fun v => ?_) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl => u.mono fun _ _ ⟨x, m, v, ⟨_, _, p⟩, e, ⟨_, _, q⟩, w⟩ => ⟨x, m, v, hl _ p, e, hl _ q, w⟩⟩
  · cases x with
    | add e => exact .over (.ask (x := Sum.inl (Held.Call.add e)) trivial) fun _ => trivial
    | sum y r n =>
      have go : Does (sideOk (exactHeld g pk)) (onLeft (LastMessage.Relayed (Held.Ask.sum y r n :: l)))
          (fun r => exactSum g pk y r.1) ((·, s) <$> Held.asked (.sum y r (stored s.d r n))) :=
        .map (.call (x := Sum.inl (Held.Call.sum y r _)) (by cases y <;> first | trivial | exact ⟨_, _, List.mem_cons_self ..⟩))
          fun _ u => u
      cases y <;> try exact go
      exact .ite (fun _ => go) fun _ => .pure trivial
    | hand q => exact .ite (fun _ => .pure trivial) fun _ => .over (does_bare ..) fun _ => trivial
    | list p ρ =>
      refine .ite (fun _ => (does_bare ..).then ?_) fun _ => .pure trivial
      rintro ⟨_ | ⟨k, _, _⟩, _⟩
      · exact .pure trivial
      refine .over ?_ fun _ => trivial
      cases s.y k
      exacts [.over (.ask (x := Sum.inl (Held.Call.list ρ)) trivial) fun _ => trivial, .pure trivial]
  · rcases z with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ <;> first
      | trivial | exact let ⟨r, n, m⟩ := v; ⟨r, n, List.mem_cons_of_mem _ m⟩
variable (g pk) in
/-- The attempt τ had a moment on a message with this μ and a call of its lock. -/
def Locked (made : Use → Prop) (mu : Bytes) (τ : Name) : Prop :=
  ∃ x m y, made (.moment x) ∧ x.m = some m ∧ made (.lock y) ∧ y.τ = τ ∧ x.τ = τ ∧ muOf g pk m = mu
theorem few_sign {B : Public E → Prog (Held.Call S) Held.Call.Reply Output} (i : Public E)
    (h : Stays (exactHeld g pk) (listed _)
      (fun o l => Few g pk (ClosedSum g pk fun x => ∃ r n, Held.Call.sum (S := S) x r n ∈ l) o) (B i) []) :
    Stays (exactSign g pk) (listed _) (fun o l => Few g pk (Locked g pk fun u => .use u ∈ l) o) ((toSign R C H Output).run B i) [] := by
  let J (l : List (Held.Call S)) := Called fun x => ∃ r n, Held.Call.sum (S := S) x r n ∈ l
  have ora (l) (z : Top) : Does (sideOk (exactSign (E := E) g pk)) (onLeft (J l)) (exactTop g pk z) (below (.ora z)) :=
    .call (x := Sum.inl (Sign.Call.ora z)) trivial
  have any (z : Top) := (ora [] z).mono (P₁ := fun _ => True) fun _ _ => trivial
  refine Stays.lift (toSign R C H Output) (fun _ s => Named s.2.t) (fun l _ => J l) (c₀ := J [])
    ((any _).then fun _ => (any _).then fun _ => (any _).then fun _ => ⟨h, by rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩), fun _ => id⟩)
    (fun x l s n => ⟨J (x :: l), .map (P := fun r => exactHeld g pk x r.1 ∧ Named r.2.t) ?_ fun r u =>
      ⟨u.1, u.2, fun z hz => hz.elim (fun v => ?_) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl => u.mono ?_⟩
  · cases x with
    | add e => refine ⟨trivial, ?_⟩; unfold State.add; split_ifs <;> exact n
    | sum y r off =>
      have k (r' f) := does_calling (g := g) (pk := pk) (R.at r') (added s.1 s.2.e) f
        (made := fun x => ∃ m n, Held.Call.sum (S := S) x m n ∈ Held.Call.sum y r off :: l)
      have mem {y'} (e : y = y') : ∃ r' n, Held.Call.sum (S := S) y' r' n ∈ Held.Call.sum y r off :: l :=
        ⟨r, off, e ▸ List.mem_cons_self ..⟩
      exact .map (does_serve C (keeping (fun r f => calling (R.at r) (added s.1 s.2.e) f) r off) _ _ y n (ora _)
        (fun x => .over (.ask (x := Sum.inl (Sign.Call.more x)) trivial) fun _ => trivial)
        (fun x α e => .over ((k r off).1 x α (mem e)) fun _ => trivial)
        (fun h => (k h.y.2.1 h.y.2.2).2.1 ⟨h.x, h.α, h.name, h.c, h.y.1⟩)
        fun h l' e => (k h.y.2.1 h.y.2.2).2.2 ⟨h.x, h.α, h.name, h.c, h.y.1⟩ l' (mem e)) fun _ u => u
    | list ρ => exact .ite (fun _ => .over (.sample _) fun _ => ⟨trivial, n⟩) fun _ => ⟨trivial, n⟩
  · rcases z with _ | _ | _ | _ <;> try trivial
    · exact let ⟨x, ⟨r, n, m⟩, w⟩ := v; ⟨x, ⟨r, n, List.mem_cons_of_mem _ m⟩, w⟩
    · exact let ⟨x, r, n, m⟩ := v; ⟨x, r, n, List.mem_cons_of_mem _ m⟩
  · rintro mu τ ⟨x, m, y, p, e, q, rfl, τ, rfl⟩
    obtain ⟨x', a, b, d⟩ := hl _ p
    obtain ⟨v, w⟩ := hl _ q
    exact ⟨x', m, v, a, d ▸ e, b ▸ τ ▸ w, τ.symm.trans b, rfl⟩
attribute [local irreducible] Stays Layer.run
theorem few_caller (N : Two.Whole.Wide.Links S) (X) (j : Public E) (e : (key j.rho j.T).encode = pk.encode) :
    Stays (exactSign g pk) (listed _) (fun o l => Few g pk (Locked g pk fun u => .use u ∈ l) o)
      (caller R C H ((toHanded R N C Output).run ((Reductions.control R N C Output).run
        ((counting R C).run X))) j) [] := by
  have a (j : Two.Up.Given S) (e : (key j.1.rho j.1.T).encode = pk.encode) := few_counting (g := g) R X j e
  have b (j : Up.Table E × (Party → S.Share)) (e : j.1.pk.encode = pk.encode) :=
    few_control R N (B := (counting R C).run X) j (a _ e) e
  have c (j : Two.Up.Given S) (e : (key j.1.rho j.1.T).encode = pk.encode) :=
    few_handed R N (B := (Reductions.control R N C Output).run ((counting R C).run X)) j fun _ _ _ => b _ e
  exact few_sign R C H j (few_held R (B := (toHanded R N C Output).run
    ((Reductions.control R N C Output).run ((counting R C).run X))) j fun y => c (j, y) e)
end
end Graupel.Proof.Sign.Low
