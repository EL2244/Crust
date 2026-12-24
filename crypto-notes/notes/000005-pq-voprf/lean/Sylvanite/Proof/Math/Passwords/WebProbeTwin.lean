import Sylvanite.Proof.Math.Passwords.WebProbeAnswer
import Sylvanite.Proof.Math.Passwords.HardenOblStep
/-! A step of the game beside a step on cells. -/
namespace Sylvanite.Pw.Probe
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK τ : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} (shape : Bytes → Option Shape) {b : Bool} {k : Block}

def Mate (b : Bool) (w : Watch) (j j' : Account.Job St) : Prop := account j ∈ w.used ∧
  (w.asked (account j) = none ∧ j = j' ∨ w.asked (account j) ≠ none ∧ ∃ p env rc new mv,
    j = .check (Waiting.under p env) rc new mv ∧ j' = .check p none none false ∧ (b → rc = none))

structure Twin (b : Bool) (k : Block) (w : Watch) (s : Box K St) (w' : Watch) (s' : Box K St) (t : Bytes → Option Block) : Prop where
  used : w'.used = w.used
  asked : w'.asked = w.asked
  keys : s'.keys = s.keys
  decoy : s.decoy = first 32 k ∧ s'.decoy = blanks
  free : ∀ a, w.asked a = none → s.records a = s'.records a ∧ t a = none
  held : ∀ a κ, w.asked a = some κ → a ∈ w.used ∧ κ.length < 256 ∧ s'.records a = none ∧ if b then s.records a = none ∧ t a = none else
    ∃ x c env r, t a = some x ∧ s.records a = some r ∧ Record.read.all r = .ok ⟨κ, first 32 x, c, env⟩
  fresh : ∀ a ∉ w.used, s'.records a = none
  jobs : List.Forall₂ (Option.Rel (Mate b w)) s.jobs s'.jobs
  renewals : s'.renewals = s.renewals ∧ ∀ n, some n ∈ s.renewals → n.account ∈ w.used ∧ w.asked n.account = none

variable {w w' : Watch} {s s' : Box K St} {t : Bytes → Option Block}

theorem Twin.more (T : Twin b k w s w' s' t) (l : List Bytes) (x : Bool) :
    Twin b k { w with used := l ++ w.used, passed := x } s { w' with used := l ++ w'.used } s' t :=
  have m {a} : a ∈ w.used → a ∈ l ++ w.used := List.mem_append_right _
  { T with
    used := by rw [T.used]
    held := fun a κ e => ⟨m (T.held a κ e).1, (T.held a κ e).2⟩
    fresh := fun a e => T.fresh a fun x => e (m x)
    jobs := T.jobs.imp fun _ _ x => by rcases x with ⟨x⟩ | _; exacts [.some ⟨m x.1, x.2⟩, .none]
    renewals := ⟨T.renewals.1, fun n e => ⟨m (T.renewals.2 n e).1, (T.renewals.2 n e).2⟩⟩ }

theorem Twin.put (T : Twin b k w s w' s' t) {a} (u : a ∈ w.used) (e : w.asked a = none) (v) :
    Twin b k w { s with records := Function.update s.records a v } w' { s' with records := Function.update s'.records a v } t :=
  { T with
    free := fun x y => ⟨by by_cases z : x = a <;> simp [z, (T.free x y).1], (T.free x y).2⟩
    held := fun x κ y => by
      have z : x ≠ a := by rintro rfl; simp [e] at y
      simpa only [Function.update_of_ne z] using T.held x κ y
    fresh := fun x y => (Function.update_of_ne (by rintro rfl; exact y u) ..).trans (T.fresh x y) }

theorem Twin.sent (T : Twin b k w s w' s' t) {j j'} (m : Mate b w j j') :
    Twin b k w { s with jobs := s.jobs ++ [some j] } w' { s' with jobs := s'.jobs ++ [some j'] } t :=
  { T with jobs := List.rel_append T.jobs (.cons (.some m) .nil) }

theorem web_form (c : Cfg) (keys : List (Key K)) : ∃ (o : Option (Web K)) (z : Err), (∀ d, d.length = 32 →
    (Cfg.web { c with decoy := d } keys : Party K St SK _).run = pure (o.elim (.error z) fun w => .ok { w with decoy := d })) ∧
    ∀ w ∈ o, keys[c.key]? = some w.key ∧ w.older = c.older.filterMap (keys[·]?) ∧ w.stretch.ok := by
  by_cases x : c.stretch.ok
  · cases e : keys[c.key]? with
    | none => exact ⟨none, .unknownKey, fun d y => by simp [Cfg.web, check, need, x, y, e], nofun⟩
    | some κ => exact ⟨some ⟨c.tenant, κ, c.older.filterMap (keys[·]?), c.stretch, []⟩, .malformed,
        fun d y => by simp [Cfg.web, check, need, x, y, e], by rintro _ ⟨⟩; exact ⟨rfl, rfl, x⟩⟩
  · exact ⟨none, .malformed, fun d y => by simp [Cfg.web, check, x], nofun⟩

/-- Equal answers and related states. -/
abbrev Pair (b : Bool) (k : Block) (w w' : Watch) (t : Bytes → Option Block) (o o' : (Out × Box K St) × τ) : Prop := o.1.1 = o'.1.1 ∧ Twin b k w o.1.2 w' o'.1.2 t ∧ o.2 = o'.2

theorem run_pair (T : Twin b k w s w' s' t) (c d) {p p' : Web K → Act K St SK (Account.Next St)} {Φ u}
    {G : Hon K St SK (Out × Box K St) → Hon K St SK (Out × Box K St)} (g : G (pure (none, s')) = pure (none, s'))
    (n : Φ ((none, s), u) ((none, s'), u))
    (x : ∀ v : Web K, s.keys[c.key]? = some v.key → v.older = c.older.filterMap (s.keys[·]?) → v.stretch.ok →
      Lift Φ 0 ((s.after <$> (p { v with decoy := first 32 k }).run { d with records := s.records, written := [], stored := false }).run h u)
        ((G (s'.after <$> (p' { v with decoy := blanks }).run { d with records := s'.records, written := [], stored := false })).run h u)) :
    Lift Φ 0 ((s.run c d p).run h u) ((G (s'.run c d p')).run h u) := by
  obtain ⟨o, _, e, f⟩ := web_form (St := St) (SK := SK) c s.keys
  rw [Box.run, Box.run, T.keys, T.decoy.1, T.decoy.2, e _ (first_length (by decide) _), e _ (by simp [blanks]), pure_bind, pure_bind]
  cases o with
  | none => simp only [Option.elim, g]; exact .pure n
  | some v => exact x v (f v rfl).1 (f v rfl).2.1 (f v rfl).2.2

/-- A step for a name that is not in question. -/
theorem free_pair (T : Twin b k w s w' s' t) {a} (u : a ∈ w.used) (e : w.asked a = none) {p : Act K St SK (Account.Next St)}
    (l : Local a p) (n : Ends p (Ends.Under a)) (d : Desk) (v) :
    Lift (Pair b k w w' t) 0 ((s.after <$> p.run { d with records := s.records }).run h v)
      ((s'.after <$> p.run { d with records := s'.records }).run h v) := by
  rw [l { d with records := s'.records } s.records (T.free a e).1, show p.run { d with records := s'.records } = _ from
    l { d with records := s'.records } s'.records rfl]
  simp only [Functor.map_map, run_map]
  refine Lift.of_map _ _ _ fun o ho => ?_
  have m := (n.run _).run h v o ho
  have P := T.put u e (o.1.2.records a)
  simp only [Function.update_self]
  rcases o with ⟨⟨_ | j | r | _, _⟩, _⟩
  · exact ⟨rfl, P, rfl⟩
  · have := m _ rfl
    exact ⟨rfl, P.sent ⟨this ▸ u, .inl ⟨this ▸ e, rfl⟩⟩, rfl⟩
  · have := m _ rfl
    refine ⟨rfl, { P with renewals := ⟨congrArg (· ++ _) T.renewals.1, fun n y => ?_⟩ }, rfl⟩
    rcases List.mem_append.1 y with y | y
    · exact T.renewals.2 n y
    · cases List.mem_singleton.1 y; exact ⟨this ▸ u, this ▸ e⟩
  · exact ⟨rfl, P, rfl⟩

theorem against_under (v : Web K) (a pw) (r : Record) (c env) : ∃ z, (against (St := St) (SK := SK) shape v a pw
    { r with stretch := c, envelope := env }) = (fun o => (o.1, Waiting.under o.2.1 (c, env), z)) <$> against shape v a pw r :=
  ⟨_, by simp only [against, start, map_bind, bind_assoc, pure_bind, map_pure]; rfl⟩

theorem yields_at (v : Web K) (x a pw r) : Yields (verifyAt (St := St) (SK := SK) shape v x a pw r) (·.2.1.account = a) :=
  (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => (Yields.start ..).bind fun _ y => .pure' y.1

theorem long_key (hs : Still h) {v : Web K} (l : ¬ v.key.1.length < 256) (x a pw u) :
    (verifyAt shape v x a pw none).run.run h u = .pure (.error .malformed, u) := by
  obtain ⟨y, e⟩ := hs.block (frame "input" [pw])
  have : (verifyAt (St := St) (SK := SK) shape v x a pw none).run = .query (.block (frame "input" [pw])) fun y =>
    (start shape v a (first num(digestBytes) y) (v.blank x) 1 >>= fun o => pure (o.1, o.2, decide ((v.blank x).kref ≠ v.key.1 ∨
      (v.blank x).stretch ≠ v.stretch))).run := rfl
  rw [this, run_query, e, PMF.pure_bind]
  have p : put8 v.key.1 = .error .malformed := if_neg l
  have g : (∃ z, tag "harden" v.tenant x = .ok z) ∨ tag "harden" v.tenant x = .error .malformed := by
    unfold tag put8; split_ifs <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl
  have n : (v.key :: v.older).lookup v.key.1 = some v.key.2 := by simp [List.lookup]
  rcases g with ⟨_, g⟩ | g <;> simp only [start, Web.blank, n, g, p] <;> rfl

theorem try_pair (hs : Still h) {f : Bytes → Block} (hf : ∀ s u, h (.block s) u = .pure (f s, u)) (T : Twin b k w s w' s' t) {c d v a}
    (hv : (Event.visit v).tries = some a) (n : a ∈ w.used)
    (l : ∀ κ ∈ w.asked a, d.get ≠ .odd ∧ (s.ref c.key = some κ ∨ κ ∉ c.older.filterMap s.ref)) (u) :
    Lift (Pair b k w w' t) 0 ((serve shape c d (.visit v) s).run h u)
      ((serveAt shape a ((t a).getD (f (frame "decoy handle" [first 32 k, a]))) c d (.visit v) s').run h u) := by
  refine run_pair (G := (·.subst (forced a _))) T c d rfl ⟨rfl, T, rfl⟩ fun v' k₁ k₂ k₃ => ?_
  obtain ⟨e, lg, x, pw, new, F⟩ := try_form (K := K) (St := St) (SK := SK) shape { d with written := [], stored := false } hv
  rw [F _ s.records, F _ s'.records]
  have bad (e) : Lift (Pair b k w w' t) 0 (PMF.pure (s.after (.error e,
      { d with records := s.records, ledger := lg, written := x, stored := false }), u)) (PMF.pure (s'.after (.error e,
      { d with records := s'.records, ledger := lg, written := x, stored := false }), u)) := .pure ⟨rfl, T, rfl⟩
  have good {y' F F' r r'} (g : Bytes × Waiting St × Bool → Bytes × Waiting St × Bool)
      (e : verifyAt (SK := SK) shape v' (first 32 (f (frame "decoy handle" [first 32 k, a]))) a pw r = g <$> verifyAt shape v' (first 32 y') a pw r')
      (m : ∀ o, o.2.1.account = a → (g o).1 = o.1 ∧
        Mate b w (.check (g o).2.1 (F (g o).2.2).1 (F (g o).2.2).2.1 (F (g o).2.2).2.2) (.check o.2.1 (F' o.2.2).1 (F' o.2.2).2.1 (F' o.2.2).2.2)) :
      Lift (Pair b k w w' t) 0 ((s.after <$> (fun o => (sends F o,
        { d with records := s.records, ledger := lg, written := x, stored := false })) <$>
          (verify shape { v' with decoy := first 32 k } a pw r).run).run h u)
        (((s'.after <$> (fun o => (sends F' o, { d with records := s'.records, ledger := lg, written := x, stored := false })) <$>
          (verify shape { v' with decoy := blanks } a pw r').run).subst (forced a y')).run h u) := by
    rw [subst_map, subst_map, verify_over _ _ rfl, run_map, run_map, verify_run _ _ (hf _), run_map, run_map]
    erw [e, ExceptT.run_map, run_map]
    simp only [PMF.map_comp]
    refine Lift.of_map _ _ _ ?_
    rintro ⟨_ | o, _⟩ ho
    · exact ⟨rfl, T, rfl⟩
    have := m o ((yields_at shape v' _ a pw r').run.run h u _ ho _ rfl)
    exact ⟨congrArg (fun m => some (Except.ok (Seen.send m), _)) this.1, T.sent this.2, rfl⟩
  rcases e with e | _
  · exact bad e
  cases z : w.asked a with
  | none =>
    have q : found a d.get s'.records = found a d.get s.records := by simp only [found, (T.free a z).1]
    simp only [(T.free a z).2, Option.getD_none, q]
    show Lift _ _ (Comp.run h (_ <$> match found a d.get s.records >>= chosen v' pw new with | .error e => _ | .ok y => _) u)
      (Comp.run h (Comp.subst _ (_ <$> match found a d.get s.records >>= chosen v' pw new with | .error e => _ | .ok y => _)) u)
    cases found a d.get s.records >>= chosen v' pw new
    · exact bad _
    · exact good id (id_map _).symm fun o e => ⟨rfl, by subst e; exact n, .inl ⟨by subst e; exact z, rfl⟩⟩
  | some κ =>
    obtain ⟨-, -, r', H⟩ := T.held a κ z
    obtain ⟨g, lets⟩ := l κ z
    have mate {p : Waiting St} {env rc new mv} (e : p.account = a) (q : b → rc = none) :
        Mate b w (.check (Waiting.under p env) rc new mv) (.check p none none false) :=
      ⟨by subst e; exact n, .inr ⟨by simp [account, Waiting.under, e, z], _, _, _, _, _, rfl, rfl, q⟩⟩
    obtain ⟨_, _, _, _ | _ | _, _⟩ := d
    case fails => exact bad _
    case odd => exact absurd rfl g
    cases b
    swap
    · simp only [found, r', H.1, H.2]
      exact good id (id_map _).symm fun o e => ⟨rfl, mate (env := (_, _)) e fun _ => rfl⟩
    obtain ⟨y, c', env, r, t₁, r₁, r₂⟩ := H
    simp only [found, r', t₁, r₁, Bind.bind, Except.bind, chosen, r₂, Option.getD_some]
    split_ifs with live
    · have : κ = v'.key.1 := by
        rcases lets with q | q
        · simpa [Box.ref, k₁] using q.symm
        · by_contra ne
          obtain ⟨key, q'⟩ := Option.isSome_iff_exists.1 live
          rw [List.lookup_cons, beq_false_of_ne ne, k₂] at q'
          obtain ⟨i, i₁, i₂⟩ := List.mem_filterMap.1 (show (κ, key) ∈ _ by
            obtain ⟨_, _, z, _⟩ := List.lookup_eq_some_iff.1 q'; rw [z]; simp)
          exact q (List.mem_filterMap.2 ⟨i, i₁, by simp [Box.ref, i₂]⟩)
      subst this
      obtain ⟨z', e⟩ := against_under (St := St) (SK := SK) shape v' a pw (v'.blank (first 32 y)) c' env
      exact good (fun o => (o.1, Waiting.under o.2.1 (c', env), z'))
        (by simp only [verifyAt, Option.elim, r₂]; exact (pure_bind ..).trans (e.trans (congrArg _ (pure_bind ..).symm)))
        fun o e => ⟨rfl, mate e nofun⟩
    · cases q : Record.bytes (v'.blank (first 32 y)) with
      | ok r₃ =>
        have := Obl.record_round q (first_length (by decide) _) k₃ (by simp [Web.blank])
        erw [q]
        exact good id (by simp only [verifyAt, Option.elim, this, id_map]; rfl) fun o e =>
          ⟨rfl, mate (env := (_, _)) e fun _ => rfl⟩
      | error e =>
        have : ¬ v'.key.1.length < 256 ∧ e = .malformed := by
          unfold Record.bytes put8 at q
          split_ifs at q with j <;> cases q
          exact ⟨j, rfl⟩
        erw [q]
        dsimp only [Except.mapError, Except.map]
        rw [subst_map, subst_map, verify_over _ _ rfl, run_map, run_map, run_map]
        erw [long_key shape hs this.1, PMF.pure_map, PMF.pure_map, PMF.pure_map, this.2]
        exact bad _

end Sylvanite.Pw.Probe
