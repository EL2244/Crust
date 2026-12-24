import Sylvanite.Witness.PwAccountLinks
import Sylvanite.Spec.Passwords.WebProbe
/-! Two weakened web servers show whether a name has a record, in the game of Spec/Passwords/WebProbe on the toy OPRF.
The adversary reads neither the decoy secret nor the record's handle and envelope. -/
open ENNReal
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Recover Probe
variable {M : Model Bytes H}

/-- No decoy: a name without a record is denied at once. -/
def bare : Begin := fun w a => match a with
  | .check n _ => do if (← lookup n).isSome then begin shape w a else fail .denied
  | a => begin shape w a

/-- A name without a record gets a new handle at each check, as with a new decoy secret for each run. -/
def fickle : Begin := fun w a => match a with
  | .check n pw => do
    if (← lookup n).isSome then begin shape w a else
    (fun o => .send o.1 (.check o.2 none none false)) <$> party do
      let r := w.blank (← rand 32)
      start shape w n (← input pw) r 1
  | a => begin shape w a

abbrev Seeded := Probe.Op (Bytes × Bytes)

/-- `probe` with `B` for `begin`. -/
def probeWith {K St SK} (B : Begin) (b : Bool) : ∀ q : Seeded, Watch × Box K St → Hon K St SK (q.Ans × Watch × Box K St)
  | .step c d (.visit v), (w, s) => if !w.lets s c d (.visit v) then pure (none, w, s) else
    (fun o => (o.1, { w with used := (Probe.Event.visit v).name.toList ++ w.used }, o.2)) <$> s.run c d (B · v)
  | q, s => probe shape b q s

theorem probeWith_same {K St SK} (b) : probeWith (K := K) (St := St) (SK := SK) shipped b = probe shape b := by
  funext q ⟨w, s⟩
  rcases q with ⟨c, d, _ | _ | _ | _ | _⟩ | _ <;> simp [probeWith, probe, Probe.serve, shipped, Probe.ours]

def tries : Seeded := .step (cfg 0) desk (.visit (.check [0] []))
def shown (o : Probe.Out) : Option Bytes := match o with | some (.ok (.send m), _) => some (m.take 32) | _ => none

/-- A key is loaded, the name `[0]` is seeded, and `rest` follows. -/
noncomputable def sounds (f : Bytes → Block) (B : Begin) (b : Bool) (d h e : Bytes) (rest : Comp Seeded Probe.Op.Ans Bool) :=
  Prod.fst <$> (Prod.fst <$> (do
    _ ← Comp.ask (R := Probe.Op.Ans) (.step (cfg 0) desk (.load [] [1]) : Seeded)
    Comp.ask (R := Probe.Op.Ans) (.seed (cfg 0) [0] (h, e) : Seeded)
    rest).sim (probeWith B b) ({}, { decoy := d })).sim (low (M := M) f) ⟨0, 0, 0, []⟩

def once : Comp Seeded Probe.Op.Ans Bool := (fun o => (shown o).isNone) <$> Comp.ask (R := Probe.Op.Ans) tries
def twice : Comp Seeded Probe.Op.Ans Bool := do
  let o ← Comp.ask (R := Probe.Op.Ans) tries
  let o' ← Comp.ask (R := Probe.Op.Ans) tries
  pure (shown o ≠ shown o')

variable {f : Bytes → Block} {B : Begin} {b : Bool} {d h e : Bytes}

def held (b : Bool) (h e : Bytes) : Option Bytes := if b then none else some (recOf [1] h ((e ++ List.replicate num(64 + digestBytes) 0).take num(64 + digestBytes)))
def Set' (b : Bool) (d h e : Bytes) (s : Watch × Box ℕ ℕ) : Prop :=
  s.1.asked [0] = some [1] ∧ s.2.decoy = d ∧ s.2.keys = [([1], 0)] ∧ s.2.records [0] = held b h e

theorem opening {rest} (lh : h.length = 32) : ∃ s, Set' b d h e s ∧ sounds (M := M) f B b d h e rest =
    Prod.fst <$> (Prod.fst <$> rest.sim (probeWith B b) s).sim (low (M := M) f) ⟨0, 0, 0, []⟩ := by
  have t : h.take 32 = h := List.take_of_length_le lh.le
  let g : Bytes → Option Bytes := if b then fun _ => none else
    Function.update (fun _ => none) [0] (some (recOf [1] h ((e ++ List.replicate num(64 + digestBytes) 0).take num(64 + digestBytes))))
  refine ⟨({ used := [[0]], asked := Function.update (fun _ => none) [0] (some [1]) }, ⟨d, [([1], 0)], g, [], []⟩),
    ⟨rfl, rfl, rfl, by cases b <;> rfl⟩, ?_⟩
  simp only [g]
  conv_rhs => rw [← t]
  cases b <;> rfl

/-- One try, for `Always` and for `Rare`. -/
theorem try_run {W : ∀ {α}, (α → Prop) → Hon ℕ ℕ ℕ α → Prop}
    (bind : ∀ {α β Φ} {Ψ : β → Prop} {c : Hon ℕ ℕ ℕ α} {k}, W Φ c → (∀ a, Φ a → Always (P f) Ψ (k a)) → W Ψ (c >>= k))
    (l : d.length = 32) {s} (i : Set' b d h e s) {R : Option Bytes → Prop}
    (run : ∀ x : Acct ℕ, x.name = [0] → x.record = held b h e → ∀ g, g [0] = x.record → W (fun r => r.2.records = g ∧
      ((∃ m j, r.1 = .ok (.send m j) ∧ R (some (m.take 32))) ∨ ∃ y, r.1 = .error y ∧ R none))
      ((B (web d [1]) (.check [0] [])).run { desk with records := g })) :
    W (fun o => R (shown o.1) ∧ Set' b d h e o.2) (probeWith B b tries s) := by
  obtain ⟨w, ⟨d', ks, g, _, _⟩⟩ := s
  obtain ⟨a, (e₁ : d' = d), (e₂ : ks = _), (r : g [0] = _)⟩ := i
  subst d' ks
  have k : ({ cfg 0 with decoy := d }.web [([1], 0)] : Party ℕ ℕ ℕ _).run = pure (.ok (web d [1])) := by
    have : costs.ok = true := by decide
    simp [Cfg.web, cfg, l, this, check, need, web]
  simp only [tries, probeWith]
  rw [if_neg (by simp [Watch.lets, Probe.Event.name, Event.tries, Box.ref, cfg, desk])]
  simp only [Box.run, k, pure_bind, Functor.map_map]
  refine bind (run { name := [0], record := held b h e } rfl rfl g r) ?_
  rintro ⟨_, _⟩ ⟨(u : Desk.records _ = g), ⟨m, j, ⟨⟩, y⟩ | ⟨_, ⟨⟩, y⟩⟩ <;> exact .pure _ ⟨y, a, rfl, rfl, u ▸ r⟩

theorem known {g : Bytes → Option Bytes} {v : Bytes} (lh : h.length = 32) (lv : v.length = num(64 + digestBytes)) (r : g [0] = some (recOf [1] h v))
    {R : Option Bytes → Prop} (y : R (some h)) : Always (P f) (fun r => r.2.records = g ∧
      ((∃ m j, r.1 = .ok (.send m j) ∧ R (some (m.take 32))) ∨ ∃ y, r.1 = .error y ∧ R none))
      ((begin shape (web d [1]) (.check [0] [])).run { desk with records := g }) := by
  have rd := read_rec (kref := [1]) (by decide) lh lv
  change Always _ _ ((test shape (web d [1]) [0] [] none).run
    { desk with records := g, ledger := [some 0, some 0], written := [0] })
  unfold test
  change Always _ _ ((match g [0] with | some b => _ | _ => _ : Act ℕ ℕ ℕ _).run _)
  rw [r]
  simp only [rd]
  refine (party_ok f (Φ := fun o => o.1.take 32 = h) ?_ rfl).bind ?_
  · exact .step ((base f).hash ..) (.step (.lift rd) (.step ((base f).hash ..)
      (.step (start_msg d _ _ (κ := [1]) (by decide) (r := ⟨[1], h, costs, v⟩) rfl lh) (.pure (front_msg lh)))))
  · rintro _ ⟨_, rfl, z⟩
    exact .pure _ ⟨rfl, .inl ⟨_, _, rfl, z ▸ y⟩⟩

private theorem lv : ((e ++ List.replicate num(64 + digestBytes) 0).take num(64 + digestBytes)).length = num(64 + digestBytes) := by simp

variable (l : d.length = 32) (lh : h.length = 32)
include l lh

/-- **No decoy.** -/
theorem bare_loses (b) : (sounds (M := M) f bare b d h e once).All (· = b) := by
  obtain ⟨s, i, z⟩ := opening (M := M) (f := f) (B := bare) (b := b) (d := d) (e := e) (rest := once) lh
  rw [z]
  refine .map (lowered f (Φ := (· = b)) ?_ _)
  erw [once, Comp.sim_map, Comp.sim_ask, Functor.map_map]
  refine (try_run (W := fun Φ => Always (P f) Φ) (R := fun o => o.isNone = b) Always.bind l i fun x _ r g u => ?_).bind
    fun _ y => .pure _ y.1
  change Always _ _ ((if (g [0]).isSome then _ else _ : Act ℕ ℕ ℕ _).run _)
  cases b
  · rw [if_pos (by rw [u, r]; rfl)]; exact known (R := fun o => o.isNone = false) lh lv (u.trans r) rfl
  · rw [if_neg (by rw [u, r]; nofun)]; exact .pure _ ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩

omit l lh in
private theorem drew {g : Bytes → Option Bytes} {W : ∀ {α}, (α → Prop) → Hon ℕ ℕ ℕ α → Prop} {T : Bytes → Prop}
    (bind : ∀ {α β Φ} {Ψ : β → Prop} {c : Hon ℕ ℕ ℕ α} {k}, W Φ c → (∀ a, Φ a → Always (P f) Ψ (k a)) → W Ψ (c >>= k))
    (calm : ∀ {α} {Φ : α → Prop} {p}, W Φ p → W (fun o => ∃ a, o = (some a, []) ∧ Φ a) (faulty p []))
    (coin : W (fun r => ∃ a : Bytes, r = .ok a ∧ a.length = 32 ∧ T a) (rand 32 : Party ℕ ℕ ℕ _).run) (u : g [0] = none) :
    W (fun r => r.2.records = g ∧ ((∃ m j, r.1 = .ok (.send m j) ∧ ∃ y ∈ some (m.take 32), T y) ∨ ∃ y, r.1 = .error y ∧ ∃ y ∈ none, T y))
      ((fickle (web d [1]) (.check [0] [])).run { desk with records := g }) := by
  change W _ ((if (g [0]).isSome then _ else _ : Act ℕ ℕ ℕ _).run _)
  rw [if_neg (by rw [u]; nofun)]
  refine bind (bind (Ψ := fun o => o.2.records = g ∧ ∃ a, o.1 = .ok a ∧ T (a.1.take 32)) (calm (bind
    (Ψ := fun r => ∃ a : Bytes × Waiting ℕ, r = .ok a ∧ T (a.1.take 32)) coin ?_)) ?_) ?_
  · rintro _ ⟨a, rfl, la, t⟩
    exact Ok.step ((base f).hash ..) ((start_msg d _ _ (κ := [1]) (by decide) (r := (web d [1]).blank a) rfl la).mono
      (by rintro _ rfl; exact (front_msg la).symm ▸ t))
  · rintro _ ⟨_, rfl, a, rfl, t⟩
    exact .pure _ ⟨rfl, a, rfl, t⟩
  · rintro ⟨_, _⟩ ⟨v, a, rfl, t⟩
    exact .pure _ ⟨v, .inl ⟨_, _, rfl, _, rfl, t⟩⟩

/-- **A new decoy for each run.** -/
theorem fickle_loses (b) : Mostly (1 / 2 ^ 256) (· = b) (sounds (M := M) f fickle b d h e twice) := by
  obtain ⟨s, i, z⟩ := opening (M := M) (f := f) (B := fickle) (b := b) (d := d) (e := e) (rest := twice) lh
  rw [z]
  simp only [twice, Comp.sim_bind, Comp.sim_ask, map_bind]
  cases b
  · have one {s} (i : Set' false d h e s) := try_run (f := f) (B := fickle) (W := fun Φ => Always (P f) Φ) (R := (· = some h))
      Always.bind l i fun x _ r g u => by
        change Always _ _ ((if (g [0]).isSome then _ else _ : Act ℕ ℕ ℕ _).run _)
        rw [if_pos (by rw [u, r]; rfl)]; exact known (R := (· = some h)) lh lv (u.trans r) rfl
    refine fun σ g t => (Mostly.of_all (Φ := (· = false)) ?_ σ g t).trans zero_le
    refine (lowered f (one i) _).bind fun o x => (lowered f (one x.2) _).bind fun o' y => ?_
    exact .pure _ (decide_eq_false fun n => n (x.1.trans y.1.symm))
  · refine zero_add (1 / 2 ^ 256 : ℝ≥0∞) ▸ Mostly.bind (.of_all (lowered f (try_run (W := fun Φ => Always (P f) Φ)
      (R := fun o => ∃ y ∈ o, True) Always.bind l i fun x _ r g u => drew (W := fun Φ => Always (P f) Φ) Always.bind (calm f)
        (.query _ _ fun a la => .pure _ ⟨a, rfl, la, trivial⟩) (u.trans r)) _)) fun o ⟨⟨y, hy, _⟩, i'⟩ => ?_
    refine add_zero (1 / 2 ^ 256 : ℝ≥0∞) ▸ Mostly.bind ((try_run (W := fun Φ => Rare f y Φ)
      (R := fun o => ∃ z ∈ o, z ≠ y) Rare.bind l i' fun x _ r g u => drew (W := fun Φ => Rare f y Φ) Rare.bind Rare.calm
        (.now fun a la n => .pure _ ⟨a, rfl, la, n⟩) (u.trans r)).lowered _) fun o' ⟨⟨z, hz, n⟩, _⟩ => .of_all ?_
    exact .pure _ (decide_eq_true fun q => n (Option.some.inj (hz.symm.trans (q.symm.trans hy))))

omit l lh
/-- All weakened machines lose, and the copies of the steps are those of the specification. On the unweakened machine a
stale record leaves a move, which shows the old handle, and a check on a changed record ends in a conflict. -/
theorem pw_account_wins : type_of% @life_loses ∧ type_of% @handle_loses ∧ type_of% @mark_loses ∧ type_of% @key_loses ∧
    type_of% @retired_loses ∧ type_of% @retry_loses ∧ type_of% @bare_loses ∧ type_of% @fickle_loses ∧
    type_of% @some_hash ∧ type_of% @weak_shipped ∧ type_of% @probeWith_same ∧
    type_of% @move_links ∧ type_of% @moves ∧ type_of% @rereads :=
  ⟨@life_loses, @handle_loses, @mark_loses, @key_loses, @retired_loses, @retry_loses, @bare_loses, @fickle_loses,
    @some_hash, @weak_shipped, @probeWith_same, @move_links, @moves, @rereads⟩

end Sylvanite.Pw.Account.Wit
