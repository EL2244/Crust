import RimeCapped.Witness.Any.Steps
/-! # Code of the caller that only reads oracles -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α β : Type} {D : Draws G} {O : Ora D}

/-- The caller's code p surely gives v and leaves the holders as they are. -/
structure Reads (O : Ora D) (p : Lead D α) (v : α) : Prop where
  eq : ∀ a key s r, Can O.rel (p.serve (answer D a key) s) r → r = (v, s)
namespace Reads
theorem pure (a : α) : Reads O (pure a) a := ⟨fun _ _ _ _ c => c⟩
theorem hash (y) : Reads O (hash D y) (O.H y) := ⟨fun a key s r c => by
  obtain ⟨_, d, rfl⟩ := can_map.1 (serve_call (answer D a key) (.hash y) s ▸ c); rw [(can_hash.1 d).1]⟩
theorem ask (z) : Reads O (ask D z) (O.C z) := ⟨fun a key s r c => by
  obtain ⟨_, d, rfl⟩ := can_map.1 (serve_call (answer D a key) (.ask z) s ▸ c); rw [(can_ask.1 d).1]⟩
theorem bind {p : Lead D α} {f : α → Lead D β} {a b} (k : Reads O p a) (k' : Reads O (f a) b) : Reads O (p >>= f) b := ⟨fun x key s r c => by
  obtain ⟨u, c, c'⟩ := can_bind.1 (serve_seq (answer D x key) p f s ▸ c)
  cases k.eq _ _ _ _ c
  exact k'.eq _ _ _ _ c'⟩
theorem map {p : Lead D α} {a} (k : Reads O p a) (f : α → β) : Reads O (f <$> p) (f a) := k.bind (f := fun a => Pure.pure (f a)) (pure _)
theorem congr {p : Lead D α} {a b} (k : Reads O p a) (e : a = b) : Reads O p b := e ▸ k
theorem each {n} {f : Fin n → Lead D α} {v} (k : ∀ i, Reads O (f i) (v i)) : Reads O (each n f) v := by
  induction n with
  | zero => exact (pure _).congr (Subsingleton.elim _ _)
  | succ n ih => exact (k 0).bind ((ih fun i => k i.succ).bind ((pure _).congr (Fin.cons_self_tail v)))
theorem need (o : Option α) : Reads O (need (M := Lead D) o).run o := pure o
theorem opure (a : α) : Reads O (Pure.pure a : OptionT (Lead D) α).run (some a) := pure _
theorem lift {p : Lead D α} {a} (k : Reads O p a) : Reads O (liftM p : OptionT (Lead D) α).run (some a) :=
  k.bind (f := fun a => Pure.pure (some a)) (pure _)
theorem obind {p : OptionT (Lead D) α} {f : α → OptionT (Lead D) β} {o} {u : α → Option β} (k : Reads O p.run o)
    (k' : ∀ a, Reads O (f a).run (u a)) : Reads O (p >>= f).run (o.bind u) := k.bind (by cases o; exacts [pure _, k' _])
theorem lbind {p : Lead D α} {f : α → OptionT (Lead D) β} {a o} (k : Reads O p a) (k' : Reads O (f a).run o) :
    Reads O (liftM p >>= f).run o := k.lift.bind k'
theorem oeach [Inhabited α] {n} {f : Fin n → OptionT (Lead D) α} {v} (k : ∀ i, Reads O (f i).run (v i)) :
    Reads O (Common.each n f).run (every v) := by
  induction n with
  | zero => exact (opure _).congr (every_eq_some.2 (Subsingleton.elim _ _)).symm
  | succ n ih =>
    refine (obind (p := f 0) (u := fun a => (every fun i => v i.succ).bind fun w => some (Fin.cons a w : Fin (n + 1) → α)) (k 0) fun a =>
      obind (p := Common.each n fun i => f i.succ) (ih fun i => k i.succ) fun _ => opure _).congr ?_
    rcases e : v 0 with _ | a
    · exact (every_eq_none.2 ⟨0, e⟩).symm
    rcases e' : every (fun i => v i.succ) with _ | w
    · obtain ⟨i, e'⟩ := every_eq_none.1 e'; exact (every_eq_none.2 ⟨_, e'⟩).symm
    · exact (every_eq_some.2 (funext (Fin.cases e (congrFun (every_eq_some.1 e'))))).symm
theorem digest (k msg) : Reads O (digest (Wit.hash D) k msg) (O.mu k msg) := (hash _).bind ((hash _).bind (pure _))
theorem challengeOf (mu w) : Reads O (challengeOf (Wit.hash D) mu w) (O.ct mu w, O.ch mu w) := (hash _).bind ((hash _).bind (pure _))
end Reads
namespace Ora
variable (O) (P : Plan G) (r : Asked G) (j : Fin G.ρ.K)
def placed : Option (Fin G.ρ.J → Option (Places G.ρ.m)) :=
  (every fun n => (O.C (.low P.gid (P.S.at n) (r.sds n))).2).bind fun lows =>
    some (places P.a.2 (low (r.sums j) - ∑ n, lows n j) (O.C (.order (O.C (.view P.gid P.S r.list r.sums)) r.sds j)))
def aimed : Option (Fin G.ρ.J × Vec 6 (ZMod 16)) :=
  (r.es j).bind fun e => (O.placed P r j).bind fun f => (f e).bind fun I => (r.live j).bind fun S' =>
    (every fun n => (O.C (.low P.gid (P.S.at n) (r.sds n))).2).bind fun lows =>
      (every fun n => (O.C (.high P.gid (P.S.at n) (r.sds' n))).2).bind fun pads =>
        some (e, Row.highs P.a.2 e I (r.sums j - ∑ n, pad (lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2))
end Ora
theorem Reads.placed (P r j) : Reads O (placed D P r j).run (O.placed P r j) :=
  .obind (.oeach fun _ => (Reads.ask _).lbind (.need _)) fun _ => (Reads.ask _).lbind ((Reads.ask _).lbind (.opure _))
theorem Reads.aimed (P r j) : Reads O (aimed D P r j).run (O.aimed P r j) :=
  .obind (.need _) fun _ => .obind (.placed _ _ _) fun _ => .obind (.need _) fun _ => .obind (.need _) fun _ =>
    .obind (.oeach fun _ => (Reads.ask _).lbind (.need _)) fun _ => .obind (.oeach fun _ => (Reads.ask _).lbind (.need _)) fun _ => .opure _
/-- The code of a corrupt party reads the answers with tags and masks at 0, and leaves the holders as they are. -/
theorem can_byCode {a key} {p : Code D α} {s r} (c : Can O.rel ((byCode D p).serve (answer D a key) s) r) : Can O.crew.rel p r.1 ∧ r.2 = s := by
  induction p with
  | ret b => cases c; exact ⟨rfl, rfl⟩
  | draw μ k ih => obtain ⟨v, m, c⟩ := c; exact ⟨⟨v, m, (ih v c).1⟩, (ih v c).2⟩
  | ask z k ih =>
    rw [byCode, Prog.via, ← Prog.bind_eq, serve_seq] at c
    obtain ⟨u, d, c⟩ := can_bind.1 c
    rcases z with y | z | _ | _ | _
    · cases (Reads.hash y).eq _ _ _ _ d; exact ⟨⟨_, ⟨rfl, trivial⟩, (ih _ c).1⟩, (ih _ c).2⟩
    · cases (Reads.ask z).eq _ _ _ _ d; exact ⟨⟨_, ⟨rfl, trivial⟩, (ih _ c).1⟩, (ih _ c).2⟩
    · obtain ⟨v, -, rfl⟩ := can_map.1 (show Can O.rel ((·, s) <$> sample (unif Dig)) u from d); exact ⟨⟨v, ⟨trivial, trivial⟩, (ih _ c).1⟩, (ih _ c).2⟩
    all_goals cases (show u = (0, s) from d); exact ⟨⟨0, ⟨rfl, trivial⟩, (ih _ c).1⟩, (ih _ c).2⟩

/-! ## The key -/
/-- The state after the key and the identifier. -/
abbrev keyed (t : Vec 6 Fq) (gid : Dig) : State G := ⟨some t, some gid, [], fun _ => .empty, [], []⟩
theorem can_dealt {a : Rho × Mat} {key : Key G} {rest gid} {f : Vec 6 Fq → Lead D α} {r}
    (c : Can O.rel ((dealt D rest gid >>= f).serve (answer D a key) start) r) : let t := image a.2 (nearest (key.piece G.C)) + rest
    Can O.rel ((f t).serve (answer D a key) (keyed t gid)) r := by
  simpa only [dealt, bind_assoc, serve_seq, serve_call, answer, pure_bind, Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_some,
    Option.isSome_some, and_self, if_true] using c
end RimeCapped.Any.Wit
