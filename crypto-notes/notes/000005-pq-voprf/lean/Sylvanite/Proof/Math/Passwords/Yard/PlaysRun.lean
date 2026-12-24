import Sylvanite.Proof.Math.Passwords.Yard.PlaysRel
/-! What the parties return, the frame of a step, and calls that take a number. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

/-! ### Facts -/
namespace Says
theorem any (p : Party K St SK α) : SpP {} (fun _ => True) p 0 :=
  ⟨((SP.of_cost (Cost.zero p.run)).mono_weight (v := Price.of {}) (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl)).mono
    fun x _ => by cases x <;> trivial⟩
theorem hash {n} (hn : n ≤ 136) (l fs) : SpP {} (·.length = n) (hash n l fs : Party K St SK _) 0 :=
  (any _).map (fun _ _ => by simp [first, Hash.bytes, Fips202.bytesOfLane]; omega) le_rfl
theorem mask (l fs) {d : Bytes} (h : d.length = 32) : SpP {} (·.length = 32) (mask l fs d : Party K St SK _) 0 :=
  (SpP.mapM (m := 0) _ fun _ _ => hash le_rfl ..).bind (fun o x => .pure' (by
    obtain ⟨x, y⟩ := x
    rw [h] at x
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 x
    simp [xor, h, y b (.head _)])) (by simp)

variable {w : Web K} (hw : w.tenant = tenant ∧ w.stretch.ok)
theorem start (a x r n) : SpP {} (fun o => o.2.account = a ∧ o.2.record = r ∧ o.2.states.length = n ∧
    r.kref.length < 256 ∧ tag "harden" w.tenant r.handle = .ok o.2.tag ∧ r.handle <+: o.1) (start (St := St) (SK := SK) shape w a x r n) 0 :=
  (any _).zb fun _ _ => (SpP.lift _).zb fun _ t => (SpP.lift _).zb fun _ e =>
    (SpP.mapM (m := 0) _ fun _ _ => any _).bind (fun _ l =>
      .pure' ⟨rfl, rfl, by simpa using l.1, by by_contra n; simp [put8, n] at e, t, by simp [List.append_assoc]⟩) (by simp)
theorem enrolment (k) : SpP {} (· ≠ 0) (enrolment (K := K) (St := St) (SK := SK) shape k) 0 :=
  (any _).zb fun _ _ => .pure' (by split <;> simp)

/-- A call that sets a password. -/
def Sets (tenant : Bytes) (w : Web K) (a : Bytes) (p : Waiting St) : Prop :=
  Fit tenant p ∧ p.account = a ∧ p.record.kref = w.key.1 ∧ p.record.stretch = w.stretch

include hw
theorem sets {a r n} {p : Waiting St} (hr : r.length = 32) (hn : n ≠ 0) (y : p.account = a ∧ p.record = w.blank r ∧
    p.states.length = n ∧ (w.blank r).kref.length < 256 ∧ tag "harden" w.tenant (w.blank r).handle = .ok p.tag) :
    Sets tenant w a p := by
  obtain ⟨a, b, c, d, e⟩ := y
  refine ⟨⟨⟨fun e => hn (by rw [← c, e]; rfl), ?_, ?_, ?_⟩, ?_, ?_⟩, a, ?_, ?_⟩ <;> rw [b]
  exacts [hr, d, hw.2, hw.1 ▸ e, List.length_replicate, rfl, rfl]
theorem enrol (a pw keep) : SpP {} (fun o => Sets tenant w a o.2.1 ∧ o.1.take 32 = o.2.1.record.handle ∧ keep.elim (o.2.2.length = 32) (o.2.2 = ·))
    (enrol (St := St) (SK := SK) shape w a pw keep) 0 :=
  SpP.zb (P := fun k => keep.elim (k.length = 32) (k = ·)) (by cases keep; exacts [SpP.rand _, .pure' rfl]) fun _ k =>
    (SpP.rand _).zb fun _ r => (enrolment _).zb fun _ n => (any _).zb fun _ _ => (start ..).zb fun _ y =>
      .pure' ⟨sets hw r n ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩, by
        obtain ⟨_, e⟩ := y.2.2.2.2.2; rw [y.2.1, ← e]; exact List.take_left' r, k⟩
theorem rekey (o : Opened) (ho : o.handle.length = 32) : SpP {} (fun x => Sets tenant w o.account x.2.1 ∧
    x.1.take 32 = x.2.1.record.handle ∧ x.2.2 = o.secret) (rekey (St := St) (SK := SK) shape w o) 0 :=
  (enrolment _).zb fun _ n => (any _).zb fun _ _ => (start ..).zb fun _ y =>
    .pure' ⟨sets hw ho n ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩, by
      obtain ⟨_, e⟩ := y.2.2.2.2.2; rw [y.2.1, ← e]; exact List.take_left' ho, rfl⟩
theorem verify (a pw r) : SpP {} (fun o => Fit tenant o.2.1 ∧ o.2.1.account = a ∧
    r.elim (o.2.1.record.kref = w.key.1 ∧ o.2.1.record.stretch = w.stretch) (Record.read.all · = .ok o.2.1.record) ∧
    o.2.2 = decide (o.2.1.record.kref ≠ w.key.1 ∨ o.2.1.record.stretch ≠ w.stretch))
    (verify (St := St) (SK := SK) shape w a pw r) 0 := by
  refine (hash (by decide) ..).zb fun h e => SpP.zb (P := fun R : Record => R.handle.length = 32 ∧ R.stretch.ok ∧
    R.envelope.length = num(64 + digestBytes) ∧ r.elim (R.kref = w.key.1 ∧ R.stretch = w.stretch) (Record.read.all · = .ok R)) ?_
    fun R x => (any _).zb fun _ _ => (start ..).zb fun o y => .pure' ?_
  · cases r
    · exact .pure' ⟨e, hw.2, List.length_replicate, rfl, rfl⟩
    · exact (SpP.lift _).mono fun R x => let ⟨a, b, c, _⟩ := Record.read_eq_ok.1 x; ⟨a, b, c, x⟩
  · obtain ⟨a, b, c, d, e, -⟩ := y
    subst b
    exact ⟨⟨⟨fun e => absurd (e ▸ c) (by simp), x.1, d, x.2.1⟩, hw.1 ▸ e, x.2.2.1⟩, a, x.2.2.2, rfl⟩
omit hw
theorem verified {p : Waiting St} (h : Fit tenant p) (st r) : SpP {} (fun o => o.secret.length = 32 ∧
    o.account = p.account ∧ o.handle = p.record.handle ∧ o.stale = if st then some p.x else none) (verified (K := K) (SK := SK) p st r) 0 :=
  (any _).zb fun _ _ => SpP.zb (P := (·.length = 32)) ((any _).zb fun _ _ => (any _).zb fun _ _ => (any _).zb fun _ _ =>
    mask _ _ (by simp [h.2.2])) fun _ e => .pure' ⟨e, rfl, rfl, rfl⟩
end Says

theorem web_cases (c : Cfg) (keys : List (Key K)) : (∃ e, ∀ {St SK}, (c.web keys : Party K St SK _).run = pure (.error e)) ∨
    ∃ w, (∀ {St SK}, (c.web keys : Party K St SK _) = pure w) ∧ w.tenant = c.tenant ∧ w.stretch = c.stretch ∧ w.stretch.ok := by
  unfold Cfg.web check
  split
  · rename_i h
    cases keys[c.key]?
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl, rfl, rfl, (of_decide_eq_true h).1⟩
  · exact .inl ⟨_, rfl⟩

variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}

/-- The settings give `w`, for the keys of the raid. -/
structure Gave (tenant : Bytes) (c : Cfg) (keys : List (Key K)) (w : Web K) : Prop where
  web : ∀ {St SK}, (c.web keys : Party K St SK _) = pure w
  named : c.tenant = tenant
  ok : w.tenant = tenant ∧ w.stretch.ok

/-- The raid after the first step of a call. -/
def began (u : Raid.Site K St SK) (tenant : Bytes) : Except Err (Bytes × Waiting St × Raid.Kind) → Raid.Site K St SK
  | .error _ => { u with jobs := u.jobs ++ [none] }
  | .ok (m, p, kind) => { u with
    jobs := u.jobs ++ [some ⟨tenant, m, p, kind⟩]
    mine := (((readMsg.all m).toOption.map (·.2.2)).getD []).map (p.record.kref, p.tag, ·) ++ u.mine
    exposed := if kind matches .named (some _) _ then (p.record.kref, p.tag) :: u.exposed else u.exposed }

omit [Raid.Channel] in
theorem begin_eq {u : Raid.Site K St SK} {c w} (g : Gave tenant c u.keys w) (f) :
    u.begin c f = (fun r => (r.map (·.1), began u tenant r)) <$> (f w).run := by
  unfold Raid.Site.begin
  rw [g.web, pure_bind, map_eq_pure_bind, g.named]
  refine bind_congr ?_
  rintro (_ | ⟨_, _, _⟩) <;> rfl

omit [Raid.Channel] in
theorem began_core {w : Ways K St} {u : Raid.Site K St SK} (h : Core tenant w u) (r) :
    Core tenant { w with calls := w.calls + 1 } (began u tenant r) ∧ Later none u (began u tenant r) := by
  have l {x} (n : ℕ) (_ : some n ≠ none) (y) (e : y ∈ u.jobs[n]?) : (u.jobs ++ x)[n]? = some y := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  rcases r with _ | ⟨_, _, _⟩ <;>
    exact ⟨{ h with calls := by simp [began, h.calls] }, List.prefix_rfl, l, fun _ => rfl, List.prefix_rfl⟩

theorem V.opens {z : Trio K St SK} {q : Loud} {h : q.Ans = Except Err Bytes} {p : Party K St SK γ} {P} (hp : SpP {} P p 0)
    (msg : γ → Bytes) (post : Except Err γ → Hall K St SK)
    (e : Hall.step shape rates true q z.t = (fun r => (_root_.cast h.symm (r.map msg), post r)) <$> p.run) :
    let l := (z.l.1, { z.l.2 with calls := z.l.2.calls + 1 })
    V shape rates @win z (plain p) (Way.opens q h)
      (fun a a' z' => P a ∧ a' = (msg a, z.l.2.calls) ∧ z' = ⟨z.d, l, post (.ok a)⟩)
      fun _ z' => ∃ x, z' = ⟨z.d, l, post (.error x)⟩ := by
  have c {A B : Type} (h : A = B) (x : B) : (h ▸ _root_.cast h.symm x : B) = x := by subst h; rfl
  have r : (Way.opens q h : Way K St SK _).run z.l = (fun o => (((h ▸ o.1 : Except Err Bytes).mapError some).map (·, z.l.2.calls),
      z.l.1, { z.l.2 with calls := z.l.2.calls + 1 })) <$> Acts.game q := by
    show (_ <$> Acts.game q) >>= _ = _
    rw [bind_map_left, map_eq_pure_bind]
    refine bind_congr fun o => ?_
    show (_ <$> ExceptT.mk (Pure.pure ((h ▸ o.1 : Except Err Bytes).mapError some)) : Way K St SK _).run _ = _
    generalize (h ▸ o.1 : Except Err Bytes) = y
    cases y <;> rfl
  intro l
  rw [V, r]
  refine Over.mapL (Over.mapR (Over.game ?_))
  rw [show (hall shape rates true @win).step q z.t = _ from e]
  have := (Pad.self hp.run).map (f := id) (f' := fun r => (_root_.cast h.symm (r.map msg), post r))
    (Ψ := fun a o => okP P a ∧ o = (_root_.cast h.symm (a.map msg), post a)) (by rintro _ _ ⟨rfl, y⟩; exact ⟨y, rfl⟩)
  rw [id_map] at this
  refine this.mono ?_
  rintro (x | a) _ ⟨y, rfl⟩ n <;> simp only [c]
  exacts [⟨rfl, x, rfl⟩, ⟨y, rfl, rfl⟩]

omit [Raid.Channel] in
theorem luck_frames : Frames (fun _ => True) (luckA : Act K St SK _) := ⟨fun _ _ => .pure ⟨rfl, rfl, fun _ _ => trivial, rfl⟩⟩

theorem V.luck {z : Trio K St SK} (hd : z.desk) :
    V shape rates @win z luckA Way.luck (fun _ _ => z.Calm) fun _ => z.Calm :=
  (luck_frames.own hd).mono (fun _ _ _ x => x.2.2) fun _ _ x => x

end Sylvanite.Pw.Yard
