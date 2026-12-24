import Sylvanite.Witness.PwAccountProbe
/-! The answers in the game of Spec/Passwords/WebProbe: a web server that does not read the answer for a name without a record
shows it without a pass, and on the web server of the specification a pass shows it. -/
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Recover Probe
variable {M : Model Bytes H}
set_option maxRecDepth 8000

/-- A check without a record is denied before the answer is read. -/
def hasty : Resume := fun _ x j => match j with
  | .check _ none .. => fail .denied
  | j => resume x j

/-- `probe` with `Z` for `resume`. -/
def probeOn {K St SK} (Z : Resume) (b : Bool) : ∀ q : Seeded, Watch × Box K St → Hon K St SK (q.Ans × Watch × Box K St)
  | .step c d (.answer j r), (w, s) => if !w.lets s c d (.answer j r) then pure (none, w, s) else
    (fun o => (o.1, { w with passed := w.passed || ours w s (.answer j r) && o.1.any (opens ·.1) }, o.2)) <$>
      s.jobs[j]?.join.elim (pure (none, s)) fun job => Box.run { s with jobs := s.jobs.set j none } c d (Z · r job)
  | q, s => probe shape b q s

theorem probeOn_same {K St SK} (b) : probeOn (K := K) (St := St) (SK := SK) plain b = probe shape b := by
  funext q ⟨w, s⟩
  rcases q with ⟨c, d, _ | _ | _ | _ | _⟩ | _ <;> rfl

def refused (o : Probe.Out) : Bool := o matches some (.error (some .denied), _)

/-- A key is loaded, the name `[0]` is seeded and tried, and `r` is the answer. The result says whether the check was denied and
whether the game counts a pass. -/
noncomputable def answers (f : Bytes → Block) (Z : Resume) (b : Bool) (d h e : Bytes) (r : Except Why Bytes) :=
  (fun o => (o.1.1, o.1.2.1.passed)) <$> ((do
    _ ← Comp.ask (R := Probe.Op.Ans) (.step (cfg 0) desk (.load [] [1]) : Seeded)
    Comp.ask (R := Probe.Op.Ans) (.seed (cfg 0) [0] (h, e) : Seeded)
    _ ← Comp.ask (R := Probe.Op.Ans) tries
    refused <$> Comp.ask (R := Probe.Op.Ans) (.step (cfg 0) desk (.answer 0 r) : Seeded)).sim (probeOn Z b)
      ({}, { decoy := d })).sim (low (M := M) f) ⟨0, 0, 0, []⟩

variable {f : Bytes → Block} {Z : Resume} {b : Bool} {d h e : Bytes} (l : d.length = 32) (lh : h.length = 32)
  (le : e.length = num(64 + digestBytes))
include l

theorem web_one : ({ cfg 0 with decoy := d }.web [([1], 0)] : Party ℕ ℕ ℕ _).run = pure (.ok (web d [1])) := by
  have : costs.ok = true := by decide
  simp [Cfg.web, cfg, l, this, check, need, web]

include lh le

/-- The record, and the call that waits. -/
def kept' (b : Bool) (h e : Bytes) : Option Bytes := if b then none else some (recOf [1] h e)
def acct (b : Bool) (h e : Bytes) : Acct ℕ := { name := [0], record := kept' b h e }
noncomputable def waiting (f : Bytes → Block) (b : Bool) (d h e : Bytes) : Job ℕ :=
  .check (if b then waits f [0] [1] (dec f d [0]) (List.replicate num(64 + digestBytes) 0) else waits f [0] [1] h e) (kept' b h e) none (!b)

omit l in
theorem found {g : Bytes → Option Bytes} (r : g [0] = some (recOf [1] h e)) :
    Always (P f) (fun o => o.2.records = g ∧ ∃ m, o.1 = .ok (.send m (waiting f false d h e)))
      ((test shape (web d [1]) [0] [] none).run { desk with records := g, ledger := [some 0, some 0], written := [0] }) := by
  have rd := read_rec (kref := [1]) (by decide) lh le
  unfold test
  change Always _ _ ((match g [0] with | some b => _ | _ => _ : Act ℕ ℕ ℕ _).run _)
  rw [r]
  simp only [rd]
  refine (party_ok f (Φ := fun o => o.2 = (waits f [0] [1] h e, false)) ?_ rfl).bind ?_
  · exact .step ((base f).hash ..) (.step (.lift rd) (.step ((base f).hash ..)
      (.step (start_msg d _ _ (κ := [1]) (by decide) (r := ⟨[1], h, costs, e⟩) rfl lh) (.pure rfl))))
  · rintro _ ⟨⟨_, _⟩, rfl, rfl⟩
    exact .pure _ ⟨rfl, _, rfl⟩

/-- The watch after the seed, and the web server with these calls waiting. -/
def watch : Watch := { used := [[0]], asked := Function.update (fun _ => none) [0] (some [1]) }
def box (b : Bool) (d h e : Bytes) (jobs : List (Option (Job ℕ))) : Box ℕ ℕ := ⟨d, [([1], 0)], (on (acct b h e)).records, jobs, []⟩

omit l in
theorem seeds : probe shape b (.seed (cfg 0) [0] (h, e)) ({}, ⟨d, [([1], 0)], fun _ => none, [], []⟩) =
    (pure ((), watch, box b d h e []) : Hon ℕ ℕ ℕ _) := by
  have t : h.take 32 = h := List.take_of_length_le lh.le
  have u : (e ++ List.replicate num(64 + digestBytes) 0).take num(64 + digestBytes) = e := List.take_left' le
  have seeded : (if b then (fun _ => none) else Function.update (fun _ => none) [0] (some (recOf [1] h e))) = (on (acct b h e)).records := by
    funext x; cases b <;> by_cases x = [0] <;> simp [on, acct, kept', Function.update_apply, *]
  rw [box, ← seeded]
  conv_rhs => rw [← t, ← u]
  cases b <;> rfl

theorem posted : Always (P f) (fun o => (∃ m x, o.1 = some (.ok (.send m), x)) ∧
      o.2 = ({ watch with used := [[0], [0]] }, box b d h e [some (waiting f b d h e)]))
    (probe shape b tries (watch, box b d h e [])) := by
  simp only [tries, probe, box]
  rw [if_neg (by simp [Watch.lets, Probe.Event.name, Event.tries, Box.ref, cfg, desk, ours, watch])]
  simp only [Probe.serve, Box.run, web_one l, pure_bind, Functor.map_map]
  refine Always.bind (Φ := fun o => o.2.records = (on (acct b h e)).records ∧ ∃ m, o.1 = .ok (.send m (waiting f b d h e))) ?_ ?_
  · change Always _ _ ((test shape (web d [1]) [0] [] none).run { on (acct b h e) with ledger := [some 0, some 0], written := [0] })
    cases b
    · exact found lh le rfl
    · refine (party_ok f (Φ := fun o => o.2.1 = waits f [0] [1] (dec f d [0]) (List.replicate num(64 + digestBytes) 0)) ?_ rfl).bind ?_
      · exact .step ((base f).hash ..) (.step (.pure rfl) (.step ((base f).hash ..)
          (.step (start_msg d _ _ (κ := [1]) (by decide) (r := (web d [1]).blank _) rfl (length_hashF _ (by decide) ..)) (.pure rfl))))
      · rintro _ ⟨⟨_, _, _⟩, rfl, rfl⟩
        exact .pure _ ⟨rfl, _, rfl⟩
  · rintro ⟨_, ⟨_, _, _, _, _, _, _, _, _⟩⟩ ⟨rfl, m, rfl⟩
    exact .pure _ ⟨⟨_, _, rfl⟩, rfl⟩

/-- What the last step of the waiting call shows: a denial, and a pass. -/
abbrev Ends (f : Bytes → Block) (Z : Resume) (b : Bool) (d h e : Bytes) (r : Except Why Bytes) (Φ : Bool × Bool → Prop) :=
  Always (P f) (fun o => Φ (o.1 matches .error (some .denied), o.1.isOk || o.1 matches .error (some .conflict)))
    ((Z (web d [1]) r (waiting f b d h e)).run (on (acct b h e)))

omit lh le in
theorem heard {r} {Φ : Bool × Bool → Prop} (run : Ends f Z b d h e r Φ) :
    Always (P f) (fun o => Φ (refused o.1, o.2.1.passed)) (probeOn Z b (.step (cfg 0) desk (.answer 0 r))
      ({ watch with used := [[0], [0]] }, box b d h e [some (waiting f b d h e)])) := by
  simp only [probeOn, box]
  erw [if_neg (by simp [Watch.lets, Probe.Event.name, desk])]
  simp only [List.getElem?_cons_zero, Option.join_some, Option.elim, Box.run, web_one l, pure_bind, Functor.map_map]
  refine run.bind ?_
  rintro ⟨y | _ | _ | _, _⟩ x
  · rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> cases b <;> exact .pure _ x
  all_goals cases b <;> exact .pure _ x

theorem answered {r} {Φ : Bool × Bool → Prop} (run : Ends f Z b d h e r Φ) : (answers (M := M) f Z b d h e r).All Φ := by
  refine .map (lowered f (Φ := fun o : Bool × Watch × Box ℕ ℕ => Φ (o.1, o.2.1.passed)) ?_ _)
  simp only [Comp.sim_bind, Comp.sim_ask, Comp.sim_map]
  refine Always.bind (Φ := (·.2 = ({}, ⟨d, [([1], 0)], fun _ => none, [], []⟩))) (.query _ _ (by rintro _ rfl; exact .pure _ rfl)) ?_
  rintro ⟨_, _⟩ rfl
  change Always _ _ (probe shape b (.seed (cfg 0) [0] (h, e)) ({}, ⟨d, [([1], 0)], fun _ => none, [], []⟩) >>= _)
  rw [seeds lh le, pure_bind]
  refine (posted l lh le).bind ?_
  rintro ⟨_, _⟩ ⟨-, rfl⟩
  exact (heard l run).bind fun _ x => .pure _ x

/-- The answer is not read: the service asks to wait, and only a name with a record waits. No check passes. -/
theorem hasty_loses (b) : (answers (M := M) f hasty b d h e (.error (some (.limited 1)))).All (· = (b, false)) :=
  answered l lh le (by cases b <;> exact .pure _ rfl)

omit l lh le in
/-- A check is denied if there is no record, or if the envelope does not open under the password tried. -/
theorem denied (no : b = false → discloseF f (rwF f (fun _ _ _ => []) costs [1] (tagOf h) (inp f) []) [str "harden", [0]] e =
    .error .denied) : Ends f plain b d h e (.ok []) (· = (true, false)) := by
  have step {y v} : Always (P f) (fun r => r = .error .denied ∨ (∃ o, r = .ok o) ∧
      discloseF f (rwF f (fun _ _ _ => []) costs [1] (tagOf y) (inp f) []) [str "harden", [0]] v ≠ .error .denied)
      (verified (waits f [0] [1] y v) (!b) [] : Party ℕ ℕ ℕ _).run := by
    refine Always.bind (Ok.step agreed ((base f).rw ..)) ?_
    rintro _ ⟨_, rfl, rfl⟩
    refine Always.bind ((base f).disclose ..) ?_
    rintro _ rfl
    change Always _ _ (ExceptT.bindCont _ (discloseF f (rwF f (fun _ _ _ => []) costs [1] (tagOf y) (inp f) []) [str "harden", [0]] v))
    unfold discloseF
    split
    exacts [.pure _ (Or.inr ⟨⟨_, rfl⟩, nofun⟩), .pure _ (Or.inl rfl)]
  have last {y v} {Ψ : Prop} (this : Always (P f) (fun r => r = .error .denied ∨ (∃ o, r = .ok o) ∧ Ψ)
      (verified (waits f [0] [1] y v) (!b) [] : Party ℕ ℕ ℕ _).run) :
      Always (P f) (fun o => o.1 = .error (some .denied) ∨ (∃ a, o.1 = .ok a) ∧ Ψ)
        (guarded (verified (waits f [0] [1] y v) (!b) []) (on (acct b h e))) := by
    change Always _ _ ((_ <$> party _ { on (acct b h e) with ledger := [some 0, some 0], written := [1] }) >>= _)
    rw [bind_map_left]
    refine Always.bind (Always.bind (calm f this) (Ψ := fun o => ∃ r, (r = .error (some .denied) ∨ (∃ a, r = .ok a) ∧ Ψ) ∧
      o = (r, { on (acct b h e) with ledger := [some 0, some 0], written := [1] })) ?_) ?_
    · rintro _ ⟨_, rfl, rfl | ⟨⟨a, rfl⟩, z⟩⟩
      exacts [.pure _ ⟨_, .inl rfl, rfl⟩, .pure _ ⟨_, .inr ⟨⟨a, rfl⟩, z⟩, rfl⟩]
    · rintro _ ⟨_, rfl | ⟨⟨a, rfl⟩, z⟩, rfl⟩
      exacts [.pure _ (.inl rfl), .pure _ (.inr ⟨⟨a, rfl⟩, z⟩)]
  cases b <;> change Always _ _ (guarded (verified _ _ []) (on (acct _ h e)) >>= _) <;> refine (last step).bind ?_
  · rintro ⟨_, _⟩ (rfl | ⟨_, z⟩)
    exacts [.pure _ rfl, absurd (no rfl) z]
  · rintro ⟨_, _⟩ (rfl | ⟨⟨a, rfl⟩, -⟩) <;> exact .pure _ rfl

omit le in
/-- On the web server of the specification the right password passes exactly if the name has a record, so the bound of the
game needs its term for the chance of a pass. -/
theorem pass_shows {k v : Bytes} (lk : k.length = 32) (lv : v.length = 32) (b) :
    (answers (M := M) f plain b d h (env f [0] [1] h k v) (.ok [])).All (· = (b, !b)) := by
  refine answered l lh (length_env lk lv) ?_
  cases b
  · exact (ends (x := acct false h _) (new := none) true lk lv).mono fun _ e => by rw [e.trans (if_pos rfl)]; rfl
  · exact denied nofun

/-! ### Changes, and records under a retired key -/

/-- A change under a name without a record is denied at once. -/
def curt : Begin := fun w a => match a with
  | .change n .. => do if (← lookup n).isSome then begin shape w a else fail .denied
  | a => begin shape w a

/-- A record under a retired key is denied at once. -/
def blunt : Begin := fun w a => match a with
  | .check n _ => do if (← lookup n).all (usable w) then begin shape w a else fail .denied
  | a => begin shape w a

/-- Two keys are loaded, `[0]` is seeded under the first, and `v` is called under key `k` alone. The result says whether it was denied. -/
noncomputable def visits (f : Bytes → Block) (B : Begin) (b : Bool) (d h e : Bytes) (k : ℕ) (v : Web.Ask) :=
  (fun o => o.1.1) <$> ((do
    _ ← Comp.ask (R := Probe.Op.Ans) (.step (cfg 0) desk (.load [] [1]) : Seeded)
    _ ← Comp.ask (R := Probe.Op.Ans) (.step (cfg 0) desk (.load [] [2]) : Seeded)
    Comp.ask (R := Probe.Op.Ans) (.seed (cfg 0) [0] (h, e) : Seeded)
    refused <$> Comp.ask (R := Probe.Op.Ans) (.step (cfg k) desk (.visit v) : Seeded)).sim (probeWith B b)
      ({}, { decoy := d })).sim (low (M := M) f) ⟨0, 0, 0, []⟩

theorem visited {B : Begin} {k v} {x : Bool} (hk : k ∈ [0, 1]) (hv : (Probe.Event.visit v).tries = some [0])
    (run : Always (P f) (fun o => (o.1 matches .error (some .denied)) = x) ((B (web d [.ofNat 8 (k + 1)]) v).run (on (acct b h e)))) :
    (visits (M := M) f B b d h e k v).All (· = x) := by
  have t : h.take 32 = h := List.take_of_length_le lh.le
  have u : (e ++ List.replicate num(64 + digestBytes) 0).take num(64 + digestBytes) = e := List.take_left' le
  refine .map (lowered f (Φ := fun o : Bool × Watch × Box ℕ ℕ => o.1 = x) ?_ _)
  have seeded : (if b then (fun _ => none) else Function.update (fun _ => none) [0] (some (recOf [1] h e))) = (on (acct b h e)).records := by
    funext x; cases b <;> by_cases x = [0] <;> simp [on, acct, kept', Function.update_apply, *]
  simp only [Comp.sim_bind, Comp.sim_ask, Comp.sim_map]
  refine Always.bind (Φ := (·.2 = ({}, ⟨d, [([1], 0)], fun _ => none, [], []⟩))) (.query _ _ (by rintro _ rfl; exact .pure _ rfl)) ?_
  rintro ⟨_, _⟩ rfl
  refine Always.bind (Φ := (·.2 = ({}, ⟨d, keys, fun _ => none, [], []⟩))) (.query _ _ (by rintro _ rfl; exact .pure _ rfl)) ?_
  rintro ⟨_, _⟩ rfl
  change Always _ _ (probe shape b (.seed (cfg 0) [0] (h, e)) ({}, ⟨d, keys, fun _ => none, [], []⟩) >>= _)
  have : probe shape b (.seed (cfg 0) [0] (h, e)) ({}, ⟨d, keys, fun _ => none, [], []⟩) = (pure ((),
      { used := [[0]], asked := Function.update (fun _ => none) [0] (some [1]) }, ⟨d, keys, (on (acct b h e)).records, [], []⟩) : Hon ℕ ℕ ℕ _) := by
    rw [← seeded]
    conv_rhs => rw [← t, ← u]
    cases b <;> rfl
  rw [this, pure_bind]
  have n : (Probe.Event.visit v).name = some [0] := by cases v <;> first | exact hv | cases hv
  simp only [probeWith]
  rw [if_neg (by simp [Watch.lets, n, hv, Box.ref, cfg, desk, ours])]
  simp only [Box.run, web_eq l k hk, pure_bind, Functor.map_map]
  refine run.bind ?_
  rintro ⟨y | _ | _ | _, _⟩ z
  · rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact .pure _ z
  all_goals exact .pure _ z

/-- No decoy for changes. -/
theorem curt_loses (b) : (visits (M := M) f curt b d h e 0 (.change [0] [] [])).All (· = b) := by
  refine visited l lh le (by simp) rfl ?_
  cases b
  · exact (changes (x := acct false h e) (by simp [acct]) (by decide) lh le rfl).mono (by rintro ⟨_, _⟩ ⟨_, _, rfl, -⟩; rfl)
  · exact .pure _ rfl

/-- No message for a retired record. -/
theorem blunt_loses (b) : (visits (M := M) f blunt b d h e 1 (.check [0] [])).All (· = !b) := by
  refine visited l lh le (by simp) rfl ?_
  cases b
  · change Always _ _ ((if (some (recOf [1] h e)).all (usable (web d [2])) then _ else _ : Act ℕ ℕ ℕ _).run _)
    rw [if_neg (by rw [Option.all_some, unusable lh le]; nofun)]
    exact .pure _ rfl
  · refine (sends (R := fun _ _ => True) (e := { on (acct true h e) with ledger := [some 0, some 0], written := [0] })
      (closed_ok d [0] [] (k := [2]) (by decide)) rfl fun _ _ => ⟨_, _, rfl, trivial⟩).mono ?_
    rintro ⟨_, _⟩ ⟨_, _, rfl, -⟩; rfl

omit l lh le
theorem pw_probe_wins : type_of% @hasty_loses ∧ type_of% @pass_shows ∧ type_of% @curt_loses ∧ type_of% @blunt_loses ∧ type_of% @probeOn_same :=
  ⟨@hasty_loses, @pass_shows, @curt_loses, @blunt_loses, @probeOn_same⟩

end Sylvanite.Pw.Account.Wit
