import Graupel.Moves.Witness.LimitKem
/-! # The terms on IND-CCA for the raider after one move -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure)
open Graupel.Reshare.AfterKeygen (title)
open Graupel.Reshare.Control (Said capsulesIn)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α : Type}
  (s : Seat L) (slot : ℕ) (y : kem.CT × Key) (r : L.Place) (ek : Seat L → kem.EK)

/-! ## Calls to the stores -/
/-- The state says whether no machine has fallen, and how many coins of capsules may still be read. -/
def doors (E : Evaluator) : Rule (Door.Reply (L := L) (kem := kem)) (Bool × ℕ) := ⟨fun
    | .key d _ x => fun a => a.1 ∧ (sending (E := E) s y.1 r d).pre (.key x) a.2
    | .ask _ x => fun _ => sentIn x ≠ some y.1
    | .pick _ => fun a => a.1
    | _ => fun _ => True, fun
    | .key d _ x => fun a w a' => a'.1 = a.1 ∧ (sending (E := E) s y.1 r d).rel (.key x) a.2 w a'.2
    | .ask _ x => fun a w a' => a'.1 = a.1 ∧ coins y r ek x a.2 w a'.2
    | .fall d _ => fun a g a' => a' = (false, a.2) ∧ d ≠ s ∧ g.sent = fun _ _ => none
    | _ => fun a _ a' => a' = a⟩
variable {s slot y r ek}
variable (s slot y) in
/-- The means of the reduction, while it answers. -/
abbrev placing : Means L kem (Two (fun _ : kem.CT => Option Key) (Spot.Ans (L := L) (CT := kem.CT))) := { tables with
  wrap := fun v d ek u => if d = s ∧ v.toward s = slot then y else kem.encaps ek u
  unwrap := fun v d c => if d = s then (·.getD y.2) <$> call (Sum.inl c) else tables.unwrap v d c }
theorem walk_stores {x b m v} (good : Good s slot y ek b v) (pre : (doors s y r ek E).pre x (b, m)) (fall : ∀ share, x ≠ .fall s share)
    (opens : ∀ ek' ρ me k t, x = .key s ek' (.link ρ me k t y.1) → ((v.ring s).sent ρ k).isSome → slot < v.toward s) :
    Walk (ground y r ek) (stores F (placing s slot y) x v) m fun z =>
      ∃ a', (doors s y r ek E).rel x (b, m) z.1.1 a' ∧ z.2 = a'.2 ∧ Good s slot y ek a'.1 z.1.2 := by
  have hp (k x m) := walk_own y r ek (.inl k) x m
  rcases x with ⟨d, ek', x⟩ | ⟨k, x⟩ | ⟨d, _⟩ | _ | _
  · obtain ⟨rfl : b = true, pre⟩ := pre
    have store : Walk (needs s slot y r ek d ek') (store F d.2 x (v.ring d)) (v, m) fun z =>
        (sending (E := E) s y.1 r d).rel (.key x) m z.1.1 z.2.2 ∧ Good s slot y ek true (v.after z.2.1 d z.1.2 x) := by
      cases x
      case send => obtain ⟨pos, rfl⟩ := pre; exact (store_send good pos).mono fun _ a => And.intro ⟨a.2.1, a.1⟩ a.2.2
      case link => exact store_link good pre.1 pre.2 fun a b c => by subst a b; exact opens _ _ _ _ _ rfl c
      all_goals exact store_rest good (by exact id)
    refine Walk.map ((Walk.serve' (Sim := fun a v m => a = (v, m)) ?_ store rfl).mono ?_)
    · rintro (⟨u, k, x⟩ | _ | c) _ v m rfl pre
      · exact (walk_read (M := placing s slot y) hp (walk_secret y r ek) (ok := Mild y) v d u k x m (fun _ _ _ _ => trivial) pre).mono
          fun z a => ⟨(z.1.2, z.2), a, rfl⟩
      · exact ⟨_, ⟨rfl, rfl⟩, rfl⟩
      · exact Walk.map (walk_ite (fun _ => ⟨trivial, fun _ _ e => ⟨_, rfl, by rw [show _ = m from e]⟩⟩) fun _ => ⟨_, rfl, rfl⟩)
    · rintro z ⟨_, a, rfl⟩
      exact ⟨(true, z.2), ⟨rfl, a.1⟩, rfl, a.2⟩
  · exact (walk_asked (M := placing s slot y) hp (walk_secret y r ek) v k x m).mono fun z a =>
      ⟨(b, z.2), ⟨rfl, a.1⟩, rfl, a.2 ▸ good.ext ⟨[_], rfl, fun _ m => List.mem_singleton.1 m ▸ pre⟩⟩
  · refine ⟨_, ⟨rfl, fun e => fall _ (by rw [e]), good.start d⟩, rfl, fun k x m => good.miss k x ?_, ?_, ?_, nofun, nofun, nofun⟩
    all_goals cases e : v.origin d <;> simp only [e, Option.elim, Vault.note] at * <;> first | exact good.keys | exact good.start | simpa using m
  · exact ⟨_, rfl, rfl, good.more (l := []) rfl nofun rfl rfl rfl good.dest⟩
  · obtain rfl : b = true := pre
    exact ⟨_, rfl, rfl, good.miss, good.keys, good.start, good.none, fun _ d _ _ i => by simp [picked, good.start d] at i, good.placed⟩
theorem walk_toCca {β : Type} {p : Prog (Door L kem) Door.Reply β} {a P v} (h : Walk (doors s y r ek E) p a P) (good : Good s slot y ek a.1 v) :
    Walk (ground y r ek) (p.serve (toCca (α := Unit) F s slot).host (y, false, v)) a.2 fun z =>
      ∃ b v, z.1.2 = (y, b, v) ∧ ∀ k x, .asked k x ∈ v.log → sentIn x ≠ some y.1 := by
  have any {β : Type} (q : Prog (kem.CT ⊕ Spot L kem.CT) (Two _ Spot.Ans) β) (m) : Walk (ground y r ek) q m fun _ => True :=
    walk_keeps (I := fun _ => True) (fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) q trivial
  refine (Walk.serve (Sim := fun a t m => m = a.2 ∧ ∃ v, t = (y, false, v) ∧ Good s slot y ek a.1 v)
    (Safe := fun t _ => ∃ v, t = (y, true, v) ∧ ∀ k x, .asked k x ∈ v.log → sentIn x ≠ some y.1) ?_ ?_ h ⟨rfl, v, rfl, good⟩).mono
    fun z e => e.elim (fun e => ⟨_, e⟩) fun ⟨_, _, _, v, e, g⟩ => ⟨_, v, e, g.miss⟩
  · rintro x _ m ⟨v, rfl, miss⟩
    dsimp only [toCca]
    exact walk_ite (fun _ => Walk.map ((any ..).mono fun _ _ => ⟨v, rfl, miss⟩)) fun n => (n (Or.inl rfl)).elim
  rintro x ⟨b, m⟩ _ _ ⟨rfl, v, rfl, good⟩ pre
  dsimp only [toCca]
  refine walk_ite (fun _ => Walk.map ((any ..).mono fun _ _ => .inl ⟨v, rfl, good.miss⟩)) fun go => Walk.map ((walk_stores good pre
    (fun _ e => by subst e; exact go (.inr (.inl rfl))) fun _ _ _ _ _ e c => by subst e; exact by_contra fun n => go (.inr ⟨rfl, rfl, n, c⟩)).mono
    fun z ⟨a', u, e, g⟩ => ?_)
  dsimp only; split_ifs
  exacts [.inl ⟨v, rfl, good.miss⟩, .inr ⟨a', u, e, _, rfl, g⟩]

/-! ## The parties' steps, and their histories -/
abbrev upper (s y r ek) := (doors (L := L) (kem := kem) s y r ek E).beside Oracles.Ans
theorem walk_live {d handle ek' holds β} {p : Reshare.Steps E L kem.CT β} {n P l a} (odd : Classical.arbitrary kem.CT ≠ y.1)
    (h : Walk (sending s y.1 r d) p n P) (live : a.1 = true) (room : n ≤ a.2) :
    Walk (upper (E := E) s y r ek) (p.serve (serving F handle d ek' holds) l) a fun z => ∃ n', P (z.1.1, n') ∧ z.2.1 = true ∧ n' ≤ z.2.2 := by
  refine Walk.serve' (Sim := fun n _ (a : Bool × ℕ) => a.1 = true ∧ n ≤ a.2) ?_ h ⟨live, room⟩
  rintro (z | z | x) n l a ⟨live, room⟩ pre
  · exact ⟨trivial, fun _ _ e => ⟨n, rfl, e ▸ live, e ▸ room⟩⟩
  · exact ⟨n, rfl, live, room⟩
  refine Walk.map (walk_ite (fun _ => Walk.bind (P := fun z => z.2 = a) ?_ ?_) fun _ => ?_)
  · cases x <;> first | exact rfl | exact ⟨trivial, fun _ _ => id⟩
  · rintro ⟨_, _⟩ rfl
    cases x
    case send => exact ⟨⟨live, pre.1.trans_le room, pre.2⟩, fun _ _ e => ⟨_, ⟨rfl, e.2.2⟩, e.1.trans live, (Nat.sub_le_sub_right room 1).trans (Eq.ge e.2.1)⟩⟩
    all_goals exact ⟨⟨live, pre⟩, fun _ _ e => ⟨n, rfl, e.1.trans live, room.trans (Eq.ge e.2)⟩⟩
  · cases x
    case send => exact ⟨_, ⟨rfl, fun _ => odd⟩, live, (Nat.sub_le ..).trans room⟩
    all_goals exact ⟨n, rfl, live, room⟩
def Waits (y : kem.CT) (g : Ring kem) : Prop := ∀ ρ k, ∀ c ∈ g.sent ρ k, c.1 ≠ y
theorem walk_again {d β} {p : Reshare.Steps E L kem.CT β} {a P g i} (ne : d ≠ s) (h : Walk (sending s y.1 r d) p a.2 P) (clean : Waits y.1 g) :
    Walk (upper (E := E) s y r ek) ((p.serve (answers F ek i) g).via oracles) a fun z => P (z.1.1, z.2.2) ∧ Waits y.1 z.1.2 := by
  rw [via_serve]
  refine (Walk.serve' (Sim := fun n g a => a.2 = n ∧ Waits y.1 g) ?_ h ⟨rfl, clean⟩).mono fun z ⟨_, u, e, c⟩ => ⟨e ▸ u, c⟩
  rintro (z | z | x) _ g a ⟨rfl, clean⟩ pre
  · exact ⟨trivial, fun _ _ e => ⟨_, rfl, congrArg _ e, clean⟩⟩
  · exact ⟨_, rfl, rfl, clean⟩
  by_cases paired : Paired x
  swap
  · obtain ⟨only, same⟩ := store_plain (F := F) (i := i) (g := g) paired
    have : Walk (upper (E := E) s y r ek) (((store F i x g).via (meets ek g.dk)).via oracles) a fun z => z.2.2 = a.2 ∧ z.1.2.sent = g.sent := by
      rw [via_via]
      refine (Walk.via (u := ⟨fun x _ => _, fun _ _ _ _ => True⟩) (Sim := fun _ a' => a'.2 = a.2) ?_ (only.leaves same) rfl).mono fun z ⟨_, u, e⟩ => ⟨e, u.2⟩
      rintro _ _ a' e ⟨u, k, x, rfl, c⟩
      cases x <;> first | exact c.elim | exact ⟨nofun, fun _ _ v => ⟨(), trivial, v.2.trans e⟩⟩
    refine this.mono fun z u => ⟨_, ?_, rfl, fun ρ k => u.2 ▸ clean ρ k⟩
    cases x <;> first | exact (paired trivial).elim | exact u.1
  have put' {ρ k} {o : Option (kem.CT × Key)} (u : ∀ c ∈ o, c.1 ≠ y.1) (ρ' k') : ∀ c ∈ put g.sent ρ k o ρ' k', c.1 ≠ y.1 := by
    by_cases p : ρ' = ρ
    · subst p; by_cases q : k' = k
      · subst q; simpa [put] using u
      · simpa [put, q] using clean ρ' k'
    · simpa [put, p] using clean ρ' k'
  cases x
  all_goals first | exact False.elim paired | skip
  · rename_i ρ me fresh k t _
    obtain ⟨pos, rfl⟩ := pre
    obtain ⟨_, _, e⟩ := store_coins (F := F) i ρ me fresh k t (place r k) g
    unfold answers
    dsimp only
    rw [e]
    exact ⟨nofun, fun _ _ e => ⟨_, ⟨e.2.1, fun _ => e.2.2 pos⟩, rfl, put' fun _ c => Option.some.inj c ▸ e.2.2 pos⟩⟩
  · rename_i ρ me k t got
    unfold answers store
    dsimp only
    cases e : g.sent ρ k with
    | none => exact ⟨_, rfl, rfl, clean⟩
    | some c =>
      have both (a b : Number) : sentIn (.pair a b t (if me < k then c.1 else got) (if me < k then got else c.1)) ≠ some y.1 := fun i => by
        have := clean ρ k c e; have := pre.2 ne
        simp only [sentIn, Option.some.injEq] at i
        split_ifs at i <;> contradiction
      exact ⟨both _ _, fun _ _ u => ⟨both _ _, fun _ _ u' => ⟨_, u'.2.trans u.2, rfl, put' nofun⟩⟩⟩
theorem walk_history {d m} (ne : d ≠ s) (clean : Waits y.1 m.2) (l : Past L kem) (fine : ∀ e ∈ l, Fine s y.1 r d e.2.1 ∧ e.2.2.2 = ek) {n a}
    (room : n + 256 * l.length ≤ a.2) : Walk (upper (E := E) s y r ek) ((history F m l).via oracles) a fun z => n ≤ z.2.2 ∧ Waits y.1 z.1.1.2 := by
  induction l generalizing n with
  | nil => exact ⟨room, clean⟩
  | cons e l ih =>
    obtain ⟨u, v⟩ := fine e (.head _)
    unfold history
    rw [via_bind]
    refine (ih (n := n + 256) (fun e m => fine e (.tail _ m)) (by simp at room; omega)).bind fun z ⟨room, clean⟩ => ?_
    rw [via_map, v]
    exact Walk.map ((walk_again ne ((walk_sending u room).fed _) clean).mono fun _ w => ⟨w.1.1, w.2⟩)

/-! ## The moves of the raider -/
variable (F s y r) in
/-- The state adds the number of steps so far. -/
def pacing : Rule (Move.Reply (S := scheme F)) (Bool × ℕ × ℕ) := ⟨fun
    | .step i _ x => fun a => a.1 ∧ Fine s y.1 r i x ∧ 256 ≤ a.2.1
    | .corrupt _ => fun a => 256 * a.2.2 ≤ a.2.1
    | .oracle z => fun _ => z.isLeft
    | .ideal .. => fun _ => False, fun
    | .step .. => fun a o a' => a' = (true, a.2.1 - 256, a.2.2 + 1) ∧ Clean s y.1 r (o.map (·.1))
    | .corrupt _ => fun a _ a' => a' = (false, a.2.1 - 256 * a.2.2, a.2.2)
    | _ => fun a _ a' => a' = a⟩
theorem walk_playing {test} {p : Player F α} {a P} {g : Players F} {b} (odd : Classical.arbitrary kem.CT ≠ y.1) (h : Walk (pacing F s y r) p a P)
    (live : a.1 → b.1) (room : a.2.1 ≤ b.2) (roll : g.roll.1 = ek) (past : ∀ i, g.past i = []) :
    Walk (upper (E := E) s y r ek) (p.serve (playing F test) g) b fun _ => True := by
  refine (Walk.serve' (Sim := fun a (g : Players F) b => (a.1 → b.1) ∧ a.2.1 ≤ b.2 ∧ g.roll.1 = ek ∧ ∀ i, (g.past i).length ≤ a.2.2 ∧
    ∀ e ∈ g.past i, Fine s y.1 r i e.2.1 ∧ e.2.2.2 = ek) ?_ h ⟨live, room, roll, fun i => by simp [past i]⟩).mono fun _ _ => trivial
  rintro ((z | _) | ⟨i, run, x⟩ | i | _) ⟨c, n, t⟩ g b ⟨live, room, roll, past⟩ pre
  · exact ⟨trivial, fun _ _ e => ⟨_, rfl, e ▸ live, e ▸ room, roll, past⟩⟩
  · cases pre
  · obtain ⟨rfl, fine, many⟩ := pre
    refine walk_ite (fun _ => walk_sample fun string => Walk.bind (walk_live odd ((walk_sending (n := n - 256) (N := n) fine (Nat.sub_add_cancel many).le).fed _) (live rfl) room) ?_) fun _ =>
      ⟨_, ⟨rfl, fun _ _ => nofun⟩, live, (Nat.sub_le ..).trans room, roll, fun j => ⟨(past j).1.trans (Nat.le_succ _), (past j).2⟩⟩
    rintro z ⟨n', ⟨u, v⟩, w, w'⟩
    refine ⟨_, ⟨rfl, v⟩, fun _ => w, u.trans w', roll, fun j => ?_⟩
    by_cases e : j = i
    · subst e
      simp only [update_self]
      exact ⟨Nat.succ_le_succ (past j).1, fun _ m => (List.mem_cons.1 m).elim (· ▸ ⟨fine, roll⟩) ((past j).2 _)⟩
    · simp only [update_of_ne e]
      exact ⟨(past j).1.trans (Nat.le_succ _), (past j).2⟩
  · refine walk_ite (fun _ => ⟨trivial, ?_⟩) fun _ => ⟨_, rfl, nofun, (Nat.sub_le ..).trans room, roll, past⟩
    rintro ring _ ⟨rfl, ne, sent⟩
    refine Walk.map ((walk_history (n := n - 256 * t) ne (fun _ _ _ => by rw [sent]; exact nofun) _ (past i).2 ?_).mono fun z u => ⟨_, rfl, nofun, u.1, roll, past⟩)
    have : (g.past i).length ≤ t := (past i).1
    have : 256 * t ≤ n := pre
    dsimp only at room ⊢; omega
  · cases pre
attribute [local irreducible] round Walk in
theorem raider_paced {y' : Given L kem} {name P₀ P msg} : Walk (pacing F s y r) (moving F y' 0 name ⟨P₀, r, fun _ => ∅⟩ (fun _ => none) >>= fun v =>
    takes F (P.toList.map (r, ·)) v.2 >>= fun z => signWith F y' msg (∑ i ∈ P, lagrange P i • (z (r, i)).elim 0 (shareOf ·.1))) (true, 2 ^ 26, 0) fun _ => True := by
  let q : Request L := ⟨0, name, P₀, r⟩
  let I (k : ℕ) (a : Bool × ℕ × ℕ) := a.1 ∧ 256 * k + 58720256 ≤ a.2.1 ∧ a.2.2 + k ≤ 1792
  have go {x : Number → Input' L kem} {M : Number → Prop} [DecidablePred M] {n a} (fine : ∀ k, Fine s y.1 r (q.seat k) (x k)) (i : I (n + 256 * 1) a) :=
    walk_plain (u := pacing F s y r) (ek := y'.2) (q := q) (run := runTo r) (x := x) (P := M) (I := I) (G := Clean s y.1 r) (fun _ _ => nofun)
      (fun _ _ _ l i => ⟨i.1, by have := i.2.1; omega, by have := i.2.2; omega⟩) (fun k n a _ i => Walk.map (walk_call ⟨i.1, fine k, by have := i.2.1; omega⟩
        fun _ _ e => ⟨e.1 ▸ ⟨rfl, by have := i.2.1; dsimp only; omega, by have := i.2.2; dsimp only; omega⟩, e.2⟩)) i
  have msg' {d m} (h : ∀ u caps, m ≠ .greetings u caps) : Fine s y.1 r d (.inr (.inr m)) := .inr ⟨m, rfl, fun _ _ e => (h _ _ e).elim⟩
  refine Walk.bind (P := fun v => I 0 v.2) ?_ fun v i => Walk.bind (walk_takes (I := fun l a => a.2.2 ≤ 1792 ∧ 458752 * l.length ≤ a.2.1)
    (fun j l a i => walk_call (by have := i.1; have := i.2; rw [List.length_cons] at this; show _ ≤ _; omega) fun _ _ e => by
      subst e; have := i.1; have := i.2; rw [List.length_cons] at this; exact ⟨i.1, Nat.le_sub_of_add_le (by omega)⟩) _ _ ⟨by have := i.2.2; omega, by
        have := (card_le_univ P).trans_eq (Fintype.card_fin _); have := i.2.1; rw [List.length_map, length_toList]; omega⟩) fun _ _ =>
    (walk_signs (I := fun _ => True) (fun _ _ _ => walk_call rfl fun _ _ _ => trivial) _ _ _ trivial).mono fun _ _ => trivial
  unfold moving
  simp only [toList_empty, takes, pure_bind]
  refine (go (n := 1536) (fun _ => .inl ⟨_, _, _, rfl⟩) ⟨rfl, by decide, by decide⟩).bind ?_
  rintro ⟨⟨v, _⟩, _⟩ ⟨i, rfl, clean⟩
  refine (go (n := 1280) (fun me => .inr ⟨_, rfl, by rintro _ _ ⟨⟩ ne k; exact clean k me ne⟩) i).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  refine (go (n := 1024) (fun _ => msg' (by exact nofun)) i).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  refine (go (n := 768) (fun _ => msg' (by exact nofun)) i).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  refine (go (n := 512) (fun _ => msg' (by exact nofun)) i).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  refine (go (n := 256) (fun _ => msg' (by exact nofun)) i).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  exact (go (n := 0) (fun _ => msg' (by exact nofun)) i).bind fun _ i => walk_pure i.1

/-! ## The advantage -/
theorem right_dealing {Q : Type} {R : Q → Type} {β : Type} (p : Prog Oracle Oracle.Ans β) :
    Only (·.isRight) (p.via fun z => call (R := Two R Oracles.Ans) (Sum.inr (Sum.inl z))) := by
  refine only_via (fun _ => ?_) p
  exact only_call rfl
attribute [local irreducible] Walk moving takes signWith around wary in
theorem walk_caller {c d P₀ P msg} (odd : Classical.arbitrary kem.CT ≠ y.1) :
    Walk (doors s y r ek E) (caller F S (raider F S c d (calm P₀ r) P msg) ek) (true, 2 ^ 26) fun _ => True := by
  rw [raider_calm]
  unfold caller players
  refine walk_around (J := fun _ g a => g.roll.1 = ek ∧ a = (true, 2 ^ 26)) (Walk.map ((walk_right (right_dealing _)).mono fun _ e => ⟨rfl, e⟩))
    (fun _ _ _ _ m => (notMem_empty _ m).elim) ?_
  rintro _ g _ ⟨roll, rfl⟩
  refine Walk.map (walk_drawn fun b => Walk.map (walk_call rfl ?_))
  rintro _ _ rfl
  exact (walk_playing odd (Walk.wary (P := fun _ => True) raider_paced) id le_rfl roll fun _ => rfl).mono fun _ _ => ⟨trivial, walk_pure trivial⟩
theorem after_draws {Q Z β : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {r : (x : Q) → Prog Empty Nothing (R x)} {p : Closed β}
    {f : β → Prog (Q ⊕ Z) (Two R V) Bool} {P b} (h : Sure (fun e => e.elim) p P)
    (l : ∀ a, P a → fixed (fun _ => ()) ((aside ν (f a)).via r) true ≤ b) : fixed (fun _ => ()) ((aside ν (closed p >>= f)).via r) true ≤ b := by
  induction p with
  | ret a => exact l a h
  | draw d k ih => exact (mean_bind_apply ..).trans_le (mean_le _ fun a m => ih a (h a m))
  | ask e => exact e.elim
attribute [local irreducible] each in
theorem sure_rings : Sure (fun e => e.elim) (rings L kem) fun k =>
    (∀ s, ∃ dk, (k.1 s, dk) ∈ kem.keygen.support) ∧ ∀ s, (k.2 s).sent = fun _ _ => none := by
  have one : Sure (V := Nothing) (fun e => e.elim) (sample kem.keygen) (· ∈ kem.keygen.support) := fun _ m => m
  unfold rings
  exact (Graupel.Control.sure_each fun _ : L.Place => Graupel.Control.sure_each fun _ : Party => one).bind fun k m _ _ K _ =>
    ⟨fun s => ⟨_, m s.1 s.2⟩, fun _ => rfl⟩
theorem spread_mean {γ : ℝ} (h : kem.Spread γ) {k} (m : k ∈ kem.keygen.support) (c) :
    mean (unif Key) (fun u => ind ((kem.encaps k.1 u).1 = c)) ≤ .ofReal γ :=
  (ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal
    ((@odds_sample _ (unif Key) (fun u => (kem.encaps k.1 u).1 = c) fun _ => propDecidable _).ge.trans (h k m c)))
attribute [local irreducible] caller raider rings in
theorem accepts_le {γ : ℝ} (spread : kem.Spread γ) {c d P₀ P msg k} (m : k ∈ kem.keygen.support) (odd : Classical.arbitrary kem.CT ≠ y.1)
    (dec : kem.CT → Prog Empty Nothing (Option Key)) :
    fixed (fun _ => ()) (((toCca F s slot).run (caller F S (raider F S c d (calm P₀ r) P msg)) (k.1, y)).via dec) true ≤ (2 ^ 26 : ℕ) * .ofReal γ := by
  unfold Layer.run
  refine (congrArg (fun p => fixed _ ((aside _ p).via dec) true) (Tamper.bm ..)).trans_le (after_draws sure_rings fun z ⟨keys, sent⟩ => ?_)
  refine rare (mark := coinSpot) (W := badSpot y r (update z.1 s k.1)) ?_ dec (Walk.bind (walk_toCca (walk_caller odd)
    ⟨nofun, rfl, sent, fun _ => rfl, fun _ d _ _ i => by simp [Vault.first, sent d] at i, fun _ => nofun⟩) ?_)
  · rintro (_ | _ | _ | _ | ⟨h, x⟩ | _) c
    all_goals first | exact False.elim c | skip
    cases x
    all_goals first | exact False.elim c | skip
    rename_i j _
    by_cases e : place r j = s
    · simp only [badSpot, e, update_self]; exact spread_mean spread m y.1
    · obtain ⟨_, m⟩ := keys (place r j)
      simp only [badSpot, update_of_ne e]; exact spread_mean spread m y.1
  · rintro ⟨⟨_, _⟩, _⟩ ⟨b, v, rfl, miss⟩
    exact decide_eq_false fun ⟨_, x, a, e⟩ => miss _ x a e
theorem fixed_draw {d : PMF α} {f : α → Prog Empty Nothing Bool} {b} (h : ∀ w, fixed (fun _ => ()) (f w) true ≤ b) :
    fixed (fun _ => ()) (sample d >>= f) true ≤ b := (mean_bind_apply ..).trans_le (mean_le _ fun w _ => h w)
theorem cca_le {γ : ℝ} (pos : 0 ≤ γ) (spread : kem.Spread γ) {D : kem.EK × kem.CT × Key → Prog kem.CT (fun _ => Option Key) Bool}
    (h : ∀ k ∈ kem.keygen.support, ∀ y : kem.CT × Key, Classical.arbitrary kem.CT ≠ y.1 → ∀ dec : kem.CT → Prog Empty Nothing (Option Key),
      fixed (fun _ => ()) ((D (k.1, y)).via dec) true ≤ (2 ^ 26 : ℕ) * .ofReal γ) : |kem.cca D| ≤ 2 ^ 27 * γ := by
  have one (b : Bool) : fixed (fun _ => ()) (do
        let k ← sample kem.keygen; let y := kem.encaps k.1 (← sample (unif Key)); let u ← sample (unif Key)
        (D (k.1, y.1, if b then y.2 else u)).via fun c => pure (if c = y.1 then none else some (kem.decaps k.2 c)) : Prog Empty Nothing Bool) true ≤
      .ofReal (2 ^ 27 * γ) := by
    refine (mean_bind_apply ..).trans_le (mean_le _ fun k m => (mean_bind_apply ..).trans_le ((mean_mono
      (g' := fun u => ind ((kem.encaps k.1 u).1 = Classical.arbitrary _) + (2 ^ 26 : ℕ) * .ofReal γ) _ fun u _ => ?_).trans ?_))
    · by_cases e : (kem.encaps k.1 u).1 = Classical.arbitrary _
      · rw [ind_pos e]; exact (PMF.coe_le_one ..).trans le_self_add
      · refine le_trans ?_ le_add_self
        generalize unif Key = d
        exact fixed_draw (d := d) fun w => h k m ((kem.encaps k.1 u).1, if b then (kem.encaps k.1 u).2 else w) (Ne.symm e) _
    · rw [mean_add_const, ENNReal.ofReal_mul (by positivity)]
      refine (add_le_add_left (spread_mean spread m _) _).trans ?_
      rw [← one_add_mul, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; gcongr; norm_num
  have a := ENNReal.toReal_le_of_le_ofReal (by positivity) (one true)
  have b := ENNReal.toReal_le_of_le_ofReal (by positivity) (one false)
  exact abs_le.2 ⟨(neg_le_neg b).trans (le_sub_iff_add_le.2 ((neg_add_cancel _).trans_le ENNReal.toReal_nonneg)),
    (sub_le_self _ ENNReal.toReal_nonneg).trans a⟩
attribute [local irreducible] caller raider toCca in
theorem sealed : Sealed := fun _ _ _ _ _ _ _ _ _ _ _ _ pos spread _ _ => cca_le pos spread fun _ m _ => accepts_le spread m
end Graupel.Reshare.Moves.Control.Paths
