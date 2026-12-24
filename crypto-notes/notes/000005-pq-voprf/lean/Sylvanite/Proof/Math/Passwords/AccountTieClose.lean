import Sylvanite.Proof.Math.Passwords.AccountTieBegin
/-! The answer of the service, on both sides. -/
namespace Sylvanite.Pw.Account
open Final Harden Web
open Sylvanite.Comp hiding pure

variable {K St SK τ α : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} {shape : Bytes → Option Shape}
  {U : List Two} {j : ℕ} {z₀ z : Both K St}

def Rear.told (s : Rear K St) (j : ℕ) (a : Except Err Unit) : Except Err Unit :=
  if j ∈ s.hushed ∧ a = .error .denied then .ok () else a

def Rear.shut (s : Rear K St) (j : ℕ) (v : Back K St) : Rear K St := { s with
  back := v
  got := if j ∉ s.hushed ∧ s.back.opened.length < v.opened.length then (j, s.back.opened.length) :: s.got else s.got }

def Table.after (t : Table) (f : Option Filed) (a : Except Err Unit) : Table :=
  if a.isOk then { t with stored := t.stored ++ f.toList } else t

theorem closes_on (hd : z.s.drawn) (resp) {n} (hn : n = 1 ∨ n = 2) (f) :
    Lay.on (SK := SK) shape false (closes j resp n f) z = (fun o => (((after n z.l.1 (z.s.told j o.1)).1,
      (after n z.l.1 (z.s.told j o.1)).2, z.l.2.after f (z.s.told j o.1)), z.s.shut j o.2)) <$>
      Back.step shape false (.finish j resp) z.s.back := by
  obtain ⟨_, ⟨⟨_, _, _, _, _, fs, _⟩, t⟩, s⟩ := z
  refine (sim_bind ..).trans ?_
  erw [sim_map, sim_ask]
  simp only [Rear.step, mild, more, More.fix, Rear.draw, show s.drawn = true from hd, if_true, pure_bind, Rear.act,
    bind_map_left, Functor.map_map]
  rw [map_eq_pure_bind]
  refine bind_congr fun o => ?_
  rw [Rear.told, Rear.shut, show s.drawn = true from hd]
  generalize (if j ∈ s.hushed ∧ o.1 = .error .denied then .ok () else o.1 : Except Err Unit) = a
  rcases a with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> rcases hn with rfl | rfl <;>
    rcases fs with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

theorem Inv.closed (hz : Inv (some j) U z₀ z) {f : List Bool} {v : Back K St} {xs fs}
    (keys : v.shop.keys = z.s.back.shop.keys ∧ v.decoy = z.s.back.decoy)
    (jobs : v.shop.jobs = z.s.back.shop.jobs.set j none ∧ v.jobs = z.s.back.jobs)
    (live : ∃ y, z.s.back.shop.jobs[j]? = some (some y))
    (op : z.s.back.shop.opened <+: v.shop.opened ∧ z.s.back.opened <+: v.opened ∧ v.opened.length = v.shop.opened.length)
    (log : z.s.back.shop.log ⊆ v.shop.log) (unknown : v.unknown = z.s.back.unknown) (stored : v.stored = z.s.back.stored ++ xs)
    (new : List.Forall₂ (fun (f : Filed) (r : Bytes × Sides) => f.secret.length = 32 ∧ r.2.2.2 = [1] ∧
      (∃ R, Record.read.all r.1 = .ok R ∧ R.kref = f.kref ∧ R.stretch = f.stretch) ∧
      ∃ tag, (⟨r.1, tag, r.2.1.1, r.2.2.1, f.secret⟩ : Harden.Entry) ∈ v.shop.log) fs xs) :
    Inv (some j) U z₀ ⟨{ z.d with faults := f }, ({ z.l.1 with faults := f }, { z.l.2 with stored := z.l.2.stored ++ fs }),
      z.s.shut j v⟩ := by
  have g := hz.global
  obtain ⟨_, live⟩ := live
  refine ⟨(congrArg (fun d : Desk => { d with faults := f }) hz.desk :), ⟨keys.1 ▸ g.keys, ?_, ?_, keys.2 ▸ g.drawn, jobs.2 ▸ g.hushed, op.2.2, fun p x => ?_⟩,
    ⟨keys.1.trans hz.grows.keys, keys.2.trans hz.grows.decoy, hz.grows.stored.trans ⟨_, stored.symm⟩, jobs.2 ▸ hz.grows.jobs,
      fun n x y w => ?_, hz.grows.hushed, hz.grows.opened.1.trans op.1, hz.grows.opened.2.1.trans op.2.1, fun n i x => ?_⟩, unknown ▸ hz.unknown, hz.table, hz.stored.trans (List.prefix_append ..)⟩
  · dsimp only [Rear.shut]; rw [jobs.1, jobs.2, List.length_set]; exact g.calls
  · dsimp only [Rear.shut]; rw [stored]
    exact List.rel_append (g.stored.imp fun _ _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.imp fun _ y => log y⟩) new
  · dsimp only [Rear.shut] at x ⊢
    rw [jobs.1]
    by_cases e : j = p.1
    · rw [← e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 live).1]
    · rw [List.getElem?_set_ne e]
      split at x
      exacts [g.got p ((List.mem_cons.1 x).resolve_left fun y => e (y ▸ rfl)), g.got p x]
  · dsimp only [Rear.shut]; rw [jobs.1, List.getElem?_set_ne (by rintro rfl; exact x rfl)]; exact hz.grows.live n x y w
  · have x := hz.grows.opened.2.2 n i x
    dsimp only [Rear.shut]
    split
    · have : n ≠ j := by
        rintro rfl
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 x
        cases live.symm.trans (g.got (n, i) (by simp [e]))
      rwa [List.lookup_cons, beq_eq_false_iff_ne.2 this]
    · exact x

theorem after_desk (hd : z.desk) (n) {β} (r : Except Err α) (r' : Except Err β) (e : Limit.bad r' = Limit.bad r) :
    ∃ f, (after n z.d r).2 = { z.d with faults := f } ∧ (after n z.l.1 r').2 = { z.l.1 with faults := f } ∧
      ((after n z.d r).1 = .error none ∧ (after n z.l.1 r').1 = .error none ∨
        (after n z.d r).1 = r.mapError some ∧ (after n z.l.1 r').1 = r'.mapError some) := by
  have e' : z.l.1.faults = z.d.faults := by rw [hd]
  unfold after
  rw [e, e']
  split
  · exact ⟨z.d.faults, rfl, by rw [← e'], .inr ⟨rfl, rfl⟩⟩
  · refine ⟨_, rfl, rfl, ?_⟩
    split
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

/-- What a step leaves of the store's part. -/
def Both.Same (z₀ z : Both K St) : Prop := z₀.Kept z ∧ z.d.swap = z₀.d.swap ∧ z.d.get = z₀.d.get

/-- The results of a check: alike, or a hushed refusal. -/
def Checked (s : Rear K St) (j : ℕ) (P : Opened → Rear K St → Prop) : Except Why Opened → Except Why Unit → Rear K St → Prop
  | .ok o, .ok _, s' => P o s'
  | .error e, .error e', _ => e = e'
  | .error e, .ok _, _ => e = some .denied ∧ j ∈ s.hushed
  | _, _, _ => False

/-- What a check that passed returns and leaves in the game. -/
def Passed (s : Rear K St) (j : ℕ) (p : Waiting St) (pw : Bytes) (rc : Option Bytes) (st mv : Bool) (v : Sides) (o : Opened)
    (s' : Rear K St) : Prop :=
  o.account = p.account ∧ (⟨rc.getD [], p.tag, p.account, pw, o.secret⟩ : Harden.Entry) ∈ s'.back.shop.log ∧
    o.handle = p.record.handle ∧ (j ∉ s.hushed → mv = true → st = true → ∃ i, s'.got.lookup j = some i ∧
      s'.back.shop.opened[i]? = some (o, pw) ∧ s'.back.opened[i]? = some v)

variable (hs : Still h) (hz : Inv (some j) U z₀ z) (hk : z₀.Same z)
include hs hz hk

theorem checked_J {p pw rc st v mv} (e₁ : z.s.back.shop.jobs[j]? = some (some ⟨p, pw, .inr (rc, st)⟩))
    (e₂ : z.s.back.jobs[j]? = some (v, false)) (hp : Web.Fits p) (resp) :
    Jg h shape false z (party (verified p mv resp)) (closes j resp 1 none) fun a a' z' => Inv (some j) U z₀ z' ∧ z₀.Same z' ∧
      z'.s.back.stored = z.s.back.stored ∧ Checked z.s j (Passed z.s j p pw rc st mv v) a a' z'.s := by
  obtain ⟨x, -⟩ := verified_last (K := K) (SK := SK) hs hp mv resp z.d
  obtain ⟨-, y⟩ := verified_last (K := K) (SK := SK) hs hp st resp z.d
  have m : verified (K := K) (SK := SK) p mv resp =
      (fun o => { o with stale := if mv = st then o.stale else if mv then some p.x else none }) <$> verified p st resp := by
    simp only [verified, map_bind, map_pure]; cases mv <;> cases st <;> rfl
  rw [m, ExceptT.run_map, Functor.map_map] at x
  rw [Jg, closes_on hz.global.drawn.1 resp (.inl rfl), m]
  simp only [Back.step, Shop.step, e₁, e₂, Option.join_some, Functor.map_map]
  refine Cp.left x (Cp.same y fun r c _ => ?_)
  rcases r with e | o
  · have I f : Inv (some j) U z₀ _ := hz.closed (f := f) (xs := []) (fs := [])
      (v := { z.s.back with
        shop.jobs := z.s.back.shop.jobs.set j none
        shop.denied := if e = .denied then (rc, p.tag, p.account, pw) :: z.s.back.shop.denied else z.s.back.shop.denied })
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨_, e₁⟩ ⟨List.prefix_rfl, List.prefix_rfl, hz.global.opens⟩ (List.Subset.refl _) rfl (by simp) .nil
    simp only [List.append_nil] at I
    have t : z.l.2.after none (z.s.told j (.error e)) = z.l.2 := by simp [Table.after]
    obtain ⟨f, a₁, a₂, a₃⟩ := after_desk hz.desk 1 (.error e : Except Err Opened) (z.s.told j (.error e)) (by
      unfold Rear.told; split
      · rename_i k; cases k.2; rfl
      · cases e <;> rfl)
    dsimp only [Except.map] at a₁ a₂ a₃ t ⊢
    rw [a₁, a₂, t]
    refine ⟨I f, hk, rfl, ?_⟩
    rcases a₃ with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> rw [b₁, b₂]
    · rfl
    · unfold Rear.told; split
      · rename_i k; cases k.2; exact ⟨rfl, k.1⟩
      · rfl
  · have I f : Inv (some j) U z₀ _ := hz.closed (f := f) (xs := []) (fs := [])
      (v := { z.s.back with
        shop.jobs := z.s.back.shop.jobs.set j none
        shop.opened := z.s.back.shop.opened ++ [(o, pw)], opened := z.s.back.opened ++ [v]
        shop.log := ⟨rc.getD [], p.tag, p.account, pw, o.secret⟩ :: z.s.back.shop.log })
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨_, e₁⟩ ⟨List.prefix_append .., List.prefix_append .., by simp [hz.global.opens]⟩ (List.subset_cons_self ..) rfl (by simp) .nil
    simp only [List.append_nil] at I
    have u : z.s.told j (.ok ()) = .ok () := by simp [Rear.told]
    have t : z.l.2.after none (.ok ()) = z.l.2 := by simp [Table.after]
    obtain ⟨f, a₁, a₂, a₃⟩ := after_desk hz.desk 1 (.ok { o with stale := if mv = st then o.stale else if mv then some p.x else none } : Except Err Opened) (.ok ()) rfl
    dsimp only [Except.map] at a₁ a₂ a₃ ⊢
    rw [u, a₁, a₂, t]
    refine ⟨I f, hk, rfl, ?_⟩
    rcases a₃ with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> rw [b₁, b₂]
    · rfl
    · refine ⟨((c.resolve_left nofun) _ rfl).1, List.mem_cons_self, ((c.resolve_left nofun) _ rfl).2.1, ?_⟩
      rintro n rfl rfl
      exact ⟨z.s.back.opened.length, by simp [Rear.shut, n], by simp [Rear.shut, hz.global.opens], by simp [Rear.shut]⟩

theorem stored_J {p a pw} {r : Filed} (e₁ : z.s.back.shop.jobs[j]? = some (some ⟨p, pw, .inl r.secret⟩))
    (e₂ : z.s.back.jobs[j]? = some (((p.account, a), (pw, [1])), true)) (hp : Web.Fits p) (l : r.secret.length = 32)
    (k : p.record.kref = r.kref ∧ p.record.stretch = r.stretch) (resp) :
    J h shape false z (party (enrolled p r.secret resp)) (closes j resp 2 (some r)) (fun x _ z' => Inv (some j) U z₀ z' ∧
      z₀.Same z' ∧ z'.s.back.stored = z.s.back.stored ++ [(x, (p.account, a), (pw, [1]))] ∧
      z'.l.2.stored = z.l.2.stored ++ [r]) fun _ z' => Inv (some j) U z₀ z' ∧ z₀.Same z' := by
  obtain ⟨x, y⟩ := enrolled_last (K := K) (SK := SK) hs hp l resp z.d
  rw [J, Jg, closes_on hz.global.drawn.1 resp (.inr rfl)]
  simp only [Back.step, Shop.step, e₁, e₂, Option.join_some, Functor.map_map]
  refine Cp.left x (Cp.same y fun w c _ => ?_)
  rcases c with rfl | ⟨x, R, rfl, c⟩
  · have I f : Inv (some j) U z₀ _ := hz.closed (f := f) (xs := []) (fs := [])
      (v := { z.s.back with shop.jobs := z.s.back.shop.jobs.set j none })
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨_, e₁⟩ ⟨List.prefix_rfl, List.prefix_rfl, hz.global.opens⟩ (List.Subset.refl _) rfl (by simp) .nil
    have u : z.s.told j (.error .badServer) = .error .badServer := by simp [Rear.told]
    obtain ⟨f, a₁, a₂, -⟩ := after_desk hz.desk 2 (.error .badServer : Except Err Bytes) (.error .badServer : Except Err Unit) rfl
    simp only [List.append_nil] at I
    dsimp only [Except.map]
    rw [u, a₁, a₂]
    exact ⟨rfl, I f, hk⟩
  · have I f : Inv (some j) U z₀ _ := hz.closed (f := f) (xs := [(x, (p.account, a), (pw, [1]))]) (fs := [r])
      (v := { z.s.back with
        shop.jobs := z.s.back.shop.jobs.set j none
        stored := z.s.back.stored ++ [(x, (p.account, a), (pw, [1]))]
        shop.log := ⟨x, p.tag, p.account, pw, r.secret⟩ :: z.s.back.shop.log })
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨_, e₁⟩ ⟨List.prefix_rfl, List.prefix_rfl, hz.global.opens⟩ (List.subset_cons_self ..) rfl rfl
      (.cons ⟨l, rfl, ⟨R, c.1, c.2.1.trans k.1, c.2.2.trans k.2⟩, p.tag, by simp⟩ .nil)
    have u : z.s.told j (.ok ()) = .ok () := by simp [Rear.told]
    obtain ⟨f, a₁, a₂, a₃⟩ := after_desk hz.desk 2 (.ok x : Except Err Bytes) (.ok ()) rfl
    dsimp only [Except.map] at a₁ a₂ a₃ ⊢
    rw [u, a₁, a₂]
    rcases a₃ with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> rw [b₁, b₂]
    exacts [⟨rfl, I f, hk⟩, ⟨I f, hk, rfl, rfl⟩]

omit hs hz hk

theorem Inv.calm {j} {z' : Both K St} (hz : Inv j U z₀ z) (c : z.Calm z') : Inv j U z₀ z' := by
  obtain ⟨c₁, c₂, c₃, -⟩ := c
  exact ⟨c₁, by rw [c₂, c₃]; exact hz.global, c₂ ▸ hz.grows, c₂ ▸ hz.unknown, c₃ ▸ hz.table, c₃ ▸ hz.stored⟩

theorem Both.Same.calm {z' : Both K St} (hk : z₀.Same z) (c : z.Calm z') : z₀.Same z' :=
  ⟨⟨c.2.2.2.1.trans hk.1.1, by rw [c.2.2.1]; exact hk.1.2.1, c.2.2.2.2.1.trans hk.1.2.2⟩, c.2.2.2.2.2.2.trans hk.2.1,
    c.2.2.2.2.2.1.trans hk.2.2⟩

variable {name : Bytes} {read : Ref → Option Bytes} {g : ℕ}

theorem Ends.error {job w e} (hk : z₀.Kept z) : Ends name read g job w z₀ (.error e) (.error e) z :=
  ⟨rfl, ⟨nofun, nofun⟩, nofun, .inl hk⟩

theorem swap_J {j p f old x a pw rn} {free : Prop} [Decidable free] (hz : Inv (some j) U z₀ z) (hk : z₀.Same z)
    (hr : read f.pw = some pw) (hf : free ↔ z₀.d.records name = old)
    (e₁ : z.s.back.stored = z₀.s.back.stored ++ [(x, (name, a), (pw, [1]))]) (e₂ : z.l.2.stored = z₀.l.2.stored ++ [f]) :
    Jg h shape false z (swap name old x >>= fun _ => pure (.done f.secret)) (do
      if z.l.1.swap = .fails then throw none
      if ¬free then throw (some .conflict)
      MonadStateOf.set ({ z.l.1 with stored := true },
        { z.l.2 with cur := Function.update z.l.2.cur g (some (z.l.2.stored.length - 1)) })
      if z.l.1.swap ≠ .works then throw none
      pure Move.done) fun a a' z => Inv (some j) U z₀ z ∧
        Ends name read g (.set p f.secret old, f.pw, .seen, 0) (.set j f rn) z₀ a a' z := by
  have w : z.l.1.swap = z.d.swap := by rw [hz.desk]
  have c : z.d.records name ≠ old ↔ ¬free := by rw [hk.1.1, hf]
  have n : z.l.2.stored.length - 1 = z₀.s.back.stored.length := by rw [hz.global.stored.length_eq, e₁]; simp
  let z' : Both K St := ⟨{ z.d with records := Function.update z.d.records name (some x), stored := true },
    ({ z.l.1 with stored := true }, { z.l.2 with cur := Function.update z.l.2.cur g (some (z.l.2.stored.length - 1)) }), z.s⟩
  have I : Inv (some j) U z₀ z' :=
    ⟨(congrArg (fun d : Desk => { d with stored := true }) hz.desk :), { hz.global with }, hz.grows, hz.unknown, hz.table, hz.stored⟩
  have E {r r'} (s : Next.seen (St := St) .seen r = Move.seen .seen r') (t : (∀ m j, r ≠ .ok (.send m j)) ∧ ∀ m j, r' ≠ .ok (.send m j))
      (u : ∀ n, r ≠ .ok (.passed n)) (u' : ∀ n mv k, r' ≠ .ok (.passed n mv k)) :
      Ends name read g (.set p f.secret old, f.pw, .seen, 0) (.set j f rn) z₀ r r' z' :=
    ⟨s, t, fun n y => (u n y).elim, .inr ⟨u, u', j, f, rn, x, a, pw, rfl, hr, rfl, by rw [← hk.1.1],
      by rw [← hk.1.2.1, ← n], e₁, e₂⟩⟩
  unfold Jg
  have l (o) (e : (swap name old x : Act K St SK Unit) z.d = pure o) :
      (swap name old x >>= fun _ => pure (.done f.secret) : Act K St SK (Next St)).run z.d =
        pure (o.1.map fun _ => .done f.secret, o.2) := by
    rw [ExceptT.run_bind]
    show StateT.bind (swap name old x : Act K St SK Unit) _ z.d = _
    rw [StateT.bind, e]
    rcases o with ⟨_ | _, _⟩ <;> rfl
  rw [l _ rfl]
  by_cases f₁ : z.d.swap = .fails
  · simp only [if_pos f₁, if_pos (w.trans f₁)]; exact Cp.pure fun _ => ⟨hz, .error hk.1⟩
  simp only [if_neg f₁, if_neg (w ▸ f₁ : ¬ z.l.1.swap = .fails)]
  by_cases f₂ : ¬free
  · simp only [if_pos f₂, if_pos (c.2 f₂)]; exact Cp.pure fun _ => ⟨hz, .error hk.1⟩
  simp only [if_neg f₂, if_neg (mt c.1 f₂)]
  by_cases k : z.d.swap = .works
  · simp only [if_pos k, if_neg (not_not.2 (w.trans k) : ¬ z.l.1.swap ≠ .works)]
    exact Cp.pure fun _ => ⟨I, E rfl ⟨nofun, nofun⟩ nofun nofun⟩
  · simp only [if_neg k, if_pos (w ▸ k : z.l.1.swap ≠ .works)]
    exact Cp.pure fun _ => ⟨I, E rfl ⟨nofun, nofun⟩ nofun nofun⟩

theorem resume_J (hs : Still h) {l : Shown} {job wait r} (hz : Inv (some wait.j) U z₀ z₀) (hj : Waits name read z₀.s job wait)
    (hf : ∀ p k old, job.1 = .set p k old → ((l.notes.record.map (·.1) = if old.isSome then l.notes.bases.lookup g else none) ↔ z₀.d.records name = old))
    (hc : ∀ p y new mv, job.1 = .check p (some y) new mv → (l.notes.record.map (·.1) = some job.2.2.2 ↔ z₀.d.records name = some y)) :
    Jg h shape false z₀ (resume r job.1) (resumeL l g r wait)
      fun a a' z => Inv (some wait.j) U z₀ z ∧ Ends name read g job wait z₀ a a' z := by
  let P (z : Both K St) := Inv (some wait.j) U z₀ z ∧ z₀.Same z ∧ z.s = z₀.s ∧ z.l.2 = z₀.l.2
  have hP z z' (x : P z) (c : z.Calm z') : P z' := ⟨x.1.calm c, x.2.1.calm c, c.2.1.trans x.2.2.1, c.2.2.1.trans x.2.2.2⟩
  have H : J h shape false z₀ (heard r) (onDesk (heard r)) (fun a a' z => a = a' ∧ P z) fun _ => P :=
    have p₀ : P z₀ := ⟨hz, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    ((Ledgy.heard r).J hz.desk).mono (fun _ _ _ _ c => ⟨c.1, hP _ _ p₀ c.2⟩) fun _ _ _ c => hP _ _ p₀ c
  cases hj with
  | @set p pw j a f old e₁ e₂ pa hp _ l k₁ k₂ hr =>
    subst pa
    refine H.next ?_ fun _ _ _ x => ⟨x.1, .error x.2.1.1⟩
    rintro resp _ z - ⟨rfl, hz⟩
    refine J.next (Q := fun x _ z' => Inv (some j) U z₀ z' ∧ z₀.Same z' ∧
        z'.s.back.stored = z₀.s.back.stored ++ [(x, (p.account, a), (pw, [1]))] ∧ z'.l.2.stored = z₀.l.2.stored ++ [f])
      (E := fun _ z' => Inv (some j) U z₀ z' ∧ z₀.Same z') (guarded_J hP ?_ (fun _ _ x => ⟨rfl, x.1, x.2.1⟩) (fun _ x => x.1.desk) ?_
        (fun z x => by
          have := stored_J (shape := shape) hs x.1 x.2.1 (x.2.2.1 ▸ e₁) (x.2.2.1 ▸ e₂) hp l ⟨k₁, k₂⟩ resp
          rwa [x.2.2.1, x.2.2.2] at this) hz)
      (fun x _ z' _ y => Jg.get (swap_J y.1 y.2.1 hr (hf _ _ _ rfl) y.2.2.1 y.2.2.2)) fun _ _ _ x => ⟨x.1, .error x.2.1⟩
    · rintro (_ | _) (_ | _) _ _ x c
      exacts [⟨x.1, x.2.1.calm c, x.2.2.calm c⟩, x, x,
        ⟨x.1.calm c, x.2.1.calm c, c.2.1 ▸ x.2.2.1, c.2.2.1 ▸ x.2.2.2⟩]
    · rintro (_ | _) (_ | _) _ x
      exacts [⟨x.2.1.desk, by rw [x.1]; simp⟩, x.elim, x.elim, ⟨x.1.desk, by simp⟩]
  | @check p pw rc st j v i new passes mv r' door u e₁ e₂ pa hp has hrc hush hpass hn hm =>
    refine H.next ?_ fun _ _ _ x => ⟨x.1, .error x.2.1.1⟩
    rintro resp _ z - ⟨rfl, hz⟩
    refine Jg.bind (guarded_J (Φ := fun a a' z' => Inv (some j) U z₀ z' ∧ z₀.Same z' ∧
        z'.s.back.stored = z₀.s.back.stored ∧ Checked z₀.s j (Passed z₀.s j p pw rc st mv v) a a' z'.s) hP
      (fun _ _ _ _ x c => ⟨x.1.calm c, x.2.1.calm c, c.2.1 ▸ x.2.2.1, c.2.1 ▸ x.2.2.2⟩)
      (fun _ _ x => ⟨x.1, x.2.1, by rw [x.2.2.1], rfl⟩) (fun _ x => x.1.desk) ?_
      (fun z x => by
        have := checked_J (shape := shape) (mv := mv) hs x.1 x.2.1 (x.2.2.1 ▸ e₁) (x.2.2.1 ▸ e₂) hp resp
        rwa [x.2.2.1] at this) hz) ?_
    · rintro (_ | _) (_ | _) _ ⟨x, -, -, y⟩ <;> refine ⟨x.desk, ?_⟩
      exacts [by rw [show _ = _ from y]; simp, by rw [y.1]; simp, y.elim, by simp]
    rintro (e | o) (e' | _) z n ⟨I, k, st', y⟩
    · cases (y : e = e'); exact Cp.pure fun _ => ⟨I, .error k.1⟩
    · obtain ⟨rfl, y⟩ := y
      cases hush y
      rcases i with _ | i
      · exact Cp.pure fun _ => ⟨I, .error k.1⟩
      · refine Jg.get ?_
        dsimp only
        split
        · exact Cp.pure fun _ => ⟨I, rfl, ⟨nofun, nofun⟩, nofun, .inl k.1⟩
        split
        · exact Cp.pure fun _ => ⟨I, rfl, ⟨nofun, nofun⟩, nofun, .inl k.1⟩
        refine Cp.pure fun _ => ⟨I, ?_, ⟨nofun, ?_⟩, nofun, .inl k.1⟩ <;> cases passes
        exacts [rfl, rfl, nofun, nofun]
    · exact y.elim
    rcases i with _ | i
    · exact Cp.pure fun _ => ⟨I, .error k.1⟩
    have lt := has i rfl
    have rc' : z₀.s.record (some i) = some z₀.s.back.stored[i].1 := by simp [Rear.record, lt]
    obtain ⟨t, ht, l', one, ⟨R, rd, -⟩, tag, old⟩ : ∃ t : Filed, z.l.2.stored[i]? = some t ∧ _ := by
      have := rel_get I.global.stored i
      rw [st', List.getElem?_eq_getElem lt] at this
      generalize z.l.2.stored[i]? = v at this
      cases this with | some v => exact ⟨_, rfl, v⟩
    have both : pw = z₀.s.back.stored[i].2.2.1 ∧ o.secret = t.secret := by
      by_contra c
      have g := y.2.1
      rw [hrc nofun, rc'] at g
      have lg : ¬ _ := fun x => n (by
        simp only [Rear.bad, binding, rogue, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
        exact .inl ⟨_, g, .inr ⟨_, old, rfl, x⟩⟩)
      exact lg fun e => c (Harden.Entry.mk.inj e).2.2.2
    have same := both.2
    have gt : z.l.1.get = z.d.get := by rw [I.desk]
    have hc := hc _ _ _ _ (congrArg (Job.check p · new mv) rc')
    rw [← k.1.1, ← pa] at hc
    refine Jg.get ?_
    simp only [rc', ht, Option.map_some, Option.getD_some, ← same, gt]
    refine look ?_
    cases g : z.d.get
    rotate_left
    · exact Cp.pure fun _ => ⟨I, .error k.1⟩
    · have : (z.d.records p.account).map (fun _ => ([] : Bytes)) ≠ some z₀.s.back.stored[i].1 := fun e => by
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
        rw [← e] at rd; cases rd
      simp only [if_pos this]
      exact Cp.pure fun _ => ⟨I, .error k.1⟩
    by_cases c : z.d.records p.account = some z₀.s.back.stored[i].1
    swap
    · simp only [ne_eq, c, mt hc.1 c, not_false_eq_true, if_true, or_true, reduceCtorEq, if_false]
      exact Cp.pure fun _ => ⟨I, .error k.1⟩
    simp only [ne_eq, c, hc.2 c, not_true, if_false, or_false, reduceCtorEq]
    refine Cp.pure fun _ => ⟨I, ?_, ⟨?_, ?_⟩, fun m e q => ?_, .inl k.1⟩
    · by_cases q : door = .quiet
      · subst q; cases new <;> cases passes <;> rfl
      · rw [hpass q]; cases new <;> rfl
    · cases new <;> nofun
    · cases passes <;> nofun
    · rw [hpass q]
      rcases new with _ | new <;> cases e
      refine ⟨by cases mv <;> rfl, y.1.trans pa, hn _ rfl, same ▸ l', fun x => ?_, _, _, _, _, _, _, _, rfl, rc'⟩
      obtain rfl : mv = true := by cases mv; exacts [(nomatch x), rfl]
      obtain ⟨s₁, rfl, _, a, e, w, s₂, rfl, s₃⟩ := hm i rfl q rfl new rfl
      obtain ⟨i', g₁, g₂, g₃⟩ := y.2.2.2 (fun x => q (hush x)) rfl s₁
      rw [List.getElem?_eq_getElem lt, Option.some.injEq] at s₂
      rw [s₂] at both one
      obtain rfl : w = [1] := (s₃ ▸ both.1 : w = e.2).trans one
      exact ⟨i', o.handle, a, rfl, y.2.2.1 ▸ hp.2.1, g₁, g₂, g₃⟩

end Sylvanite.Pw.Account
