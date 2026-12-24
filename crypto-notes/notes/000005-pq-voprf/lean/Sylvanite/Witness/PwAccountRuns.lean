import Sylvanite.Witness.PwAccountKit
import Sylvanite.Witness.Passwords.Harden
/-! Three weakened machines, and their runs on the toy OPRF. -/
namespace Sylvanite.Pw.Account.Wit
open Final Harden Web Recover

/-- One handle for life: a record gets the handle of its name. -/
def life : Begin := fun w a => match a with
  | .enrol a pw => do
    ready
    if (← lookup a).isSome then fail .conflict else
    (fun o => .send o.1.1 (.set o.1.2 o.2 none)) <$> party do
      let k ← rand 32
      let r := w.blank (← hash 32 "decoy handle" [w.decoy, a])
      pure (← start shape w a (← input pw) r (← enrolment shape r.kref), k)
  | a => begin shape w a

/-- A record under a retired key is checked like none. -/
def retired : Begin := fun w a => match a with
  | .check a pw => do
    ready
    let r := (← lookup a).filter (usable w)
    (fun o => .send o.1 (.check o.2.1 r none false)) <$> party (verify shape w a pw r)
  | a => begin shape w a

/-- After an error of the service the check is sent again without the record. -/
def retry : Resume := fun w x j => match x, j with
  | .error _, .check p .. => (fun o => .send o.1 (.check o.2 none none false)) <$> party do
    start shape w p.account p.x (w.blank (← hash 32 "decoy handle" [w.decoy, p.account])) 1
  | x, j => resume x j

variable {f : Bytes → Block} {d : Bytes} {x : Acct ℕ}

theorem sends {α} {p : Party ℕ ℕ ℕ α} {Φ} (h : Ok (P f) p Φ) {g : α → Next ℕ} {R} {e : Desk} (e₁ : e.faults = [])
    (k : ∀ a, Φ a → ∃ m j, g a = .send m j ∧ R (m.take 32) j) :
    Always (P f) (Sends R) ((g <$> party p : Act ℕ ℕ ℕ _).run e) := by
  refine (party_ok f h e₁).bind ?_
  rintro _ ⟨a, rfl, y⟩
  obtain ⟨m, j, z, w⟩ := k a y
  exact .pure _ ⟨m, j, congrArg _ z, w⟩

theorem looked (e : x.record = none) : (on x).records x.name = none := by simp [on, e]

theorem check_none (n : x.name.length < 2 ^ 20) (e : x.record = none) : Always (P f) (Sends (fun h _ => h = dec f d x.name))
    ((begin shape (web d [1]) (.check x.name [])).run (on x)) := by
  have : ¬ 2 ^ 20 ≤ x.name.length := by omega
  simp only [begin, List.any, this, test]
  change Always _ _ ((test shape (web d [1]) x.name [] none).run { on x with ledger := [some 0, some 0], written := [0] })
  unfold test
  change Always _ _ ((match (on x).records x.name with | some b => _ | _ => _ : Act ℕ ℕ ℕ _).run _)
  rw [looked e]
  exact sends (closed_ok d _ _ (by decide)) rfl fun _ y => ⟨_, _, rfl, y⟩

theorem retired_check {k} (hk : k.length < 256) (e : ((on x).records x.name).filter (usable (web d k)) = none) :
    Always (P f) (Sends (fun h _ => h = dec f d x.name)) ((retired (web d k) (.check x.name [])).run (on x)) := by
  change Always _ _ ((_ <$> party (verify shape (web d k) x.name [] (((on x).records x.name).filter (usable (web d k)))) :
    Act ℕ ℕ ℕ _).run { on x with ledger := [some 0, some 0], written := [0] })
  rw [e]
  exact sends (closed_ok d _ _ hk) rfl fun _ y => ⟨_, _, rfl, y⟩

theorem life_enrol (e : x.record = none) : Always (P f) (Sends (fun h _ => h = dec f d x.name))
    ((life (web d [1]) (.enrol x.name [])).run (on x)) := by
  change Always _ _ ((if ((on x).records x.name).isSome then _ else _ : Act ℕ ℕ ℕ _).run
    { on x with ledger := [some 0, some 0], written := [0] })
  rw [looked e]
  refine sends (Φ := fun o => o.1.1.take 32 = dec f d x.name) ?_ rfl fun _ y => ⟨_, _, rfl, y⟩
  refine ((base f).rand' 32).bind fun _ _ => .step ((base f).hash ..) (.step ((base f).hash ..) (.step (a := 1)
    (.step (.need rfl) (.pure rfl)) ?_))
  exact (start_ok f d _ _ (k := [1]) (by decide) (r := (web d [1]).blank _) rfl (length_hashF _ (by decide) ..)).bind fun _ y => .pure y.1

/-- An enrolment that waits. -/
def Setting (n : Bytes) (j : Job ℕ) : Prop := ∃ (h y k : Bytes), h.length = 32 ∧ k.length = 32 ∧
  j = .set ⟨n, y, tagOf h, ⟨[1], h, costs, List.replicate num(64 + digestBytes) 0⟩, [(0, 0)]⟩ k none

theorem enrol_none (n : x.name.length < 2 ^ 20) (e : x.record = none) : Always (P f) (Sends (fun _ => Setting x.name))
    ((begin shape (web d [1]) (.enrol x.name [])).run (on x)) := by
  have : ¬ 2 ^ 20 ≤ x.name.length := by omega
  simp only [begin, List.any, this]
  change Always _ _ ((if ((on x).records x.name).isSome then _ else _ : Act ℕ ℕ ℕ _).run
    { on x with ledger := [some 0, some 0], written := [0] })
  rw [looked e]
  refine sends (Φ := fun o => Setting x.name (.set o.2.1 o.2.2 none)) ?_ rfl fun _ y => ⟨_, _, rfl, y⟩
  refine ((base f).rand' 32).bind fun k lk => ((base f).rand' 32).bind fun h lh => .step (a := 1)
    (.step (.need rfl) (.pure rfl)) (.step ((base f).hash ..) ?_)
  exact (start_ok f d _ _ (k := [1]) (by decide) (r := (web d [1]).blank h) rfl lh).bind fun _ y => .pure ⟨h, _, k, lh, lk, by rw [y.2]; rfl⟩

theorem guarded_ok {α} {p : Party ℕ ℕ ℕ α} {Φ} (h : Ok (P f) p Φ) : Always (P f)
    (fun o => ∃ a, o = (.ok a, { on x with ledger := [], written := [1, 0] }) ∧ Φ a) (guarded p (on x)) := by
  change Always _ _ ((_ <$> party p { on x with ledger := [some 0, some 0], written := [1] }) >>= _)
  rw [bind_map_left]
  refine (party_ok f h rfl).bind ?_
  rintro _ ⟨a, rfl, y⟩
  exact .pure _ ⟨a, rfl, y⟩

theorem stores {j} (s : Setting x.name j) (e : x.record = none) : Always (P f) (Kept x) ((resume (.ok []) j).run (on x)) := by
  obtain ⟨h, y, k, lh, lk, rfl⟩ := s
  have : Ok (P f) (enrolled ⟨x.name, y, tagOf h, ⟨[1], h, costs, List.replicate num(64 + digestBytes) 0⟩, [(0, 0)]⟩ k [])
      fun r => ∃ e : Bytes, e.length = num(64 + digestBytes) ∧ r = recOf [1] h e := by
    refine .step (.step (a := []) ?_ ((base f).rw ..)) (((base f).enclose _ _ lk).bind ?_)
    · refine .step (a := ([[]], [])) ?_ (.step (.need rfl) (.step (.check (by simp)) (.pure rfl)))
      refine .step (.check rfl) ((Ok.call _).bind fun z hz => ?_)
      cases (hz : z = _)
      exact .step (.need rfl) (.step (.pure rfl) (.pure rfl))
    · rintro _ ⟨n, ln, rfl⟩
      exact (Ok.lift rfl).mono (by rintro _ rfl; exact ⟨_, length_env lk ln, rfl⟩)
  change Always _ _ (guarded (enrolled _ k []) (on x) >>= _)
  refine (guarded_ok this).bind ?_
  · rintro _ ⟨_, rfl, v, le, rfl⟩
    have : (swap x.name none (recOf [1] h v) : Act ℕ ℕ ℕ _) { on x with ledger := [], written := [1, 0] } = pure (.ok (),
        { on x with ledger := [], written := [1, 0], stored := true
                    records := Function.update (on x).records x.name (some (recOf [1] h v)) }) := by
      simp [swap, on, desk, e]
    have e (p : Act ℕ ℕ ℕ Unit) (q : Act ℕ ℕ ℕ (Next ℕ)) (d d') (h : p d = pure (.ok (), d')) : (p >>= fun _ => q) d = q d' := by
      show p d >>= _ = _
      rw [h]; rfl
    show Always _ _ ((swap x.name none (recOf [1] h v) >>= fun _ => pure (Next.done k) : Act ℕ ℕ ℕ (Next ℕ))
      { on x with ledger := [], written := [1, 0] })
    rw [e _ _ _ _ this]
    exact .pure _ ⟨k, h, v, lh, le, rfl, rfl, Function.update_self ..⟩

theorem check_kept {h e : Bytes} (n : x.name.length < 2 ^ 20) (lh : h.length = 32) (le : e.length = num(64 + digestBytes))
    (r : x.record = some (recOf [1] h e)) : Always (P f) (Sends (fun _ j => ∃ p a b c, j = .check p a b c ∧ p.account = x.name))
    ((begin shape (web d [1]) (.check x.name [])).run (on x)) := by
  have : ¬ 2 ^ 20 ≤ x.name.length := by omega
  have rd := read_rec (kref := [1]) (by decide) lh le
  simp only [begin, List.any, this, test]
  change Always _ _ ((test shape (web d [1]) x.name [] none).run { on x with ledger := [some 0, some 0], written := [0] })
  unfold test
  change Always _ _ ((match (on x).records x.name with | some b => _ | _ => _ : Act ℕ ℕ ℕ _).run _)
  rw [show (on x).records x.name = some (recOf [1] h e) by simp [on, r]]
  simp only [rd]
  refine sends (Φ := fun o => o.2.1.account = x.name) ?_ rfl fun _ y => ⟨_, _, rfl, _, _, _, _, rfl, y⟩
  refine .step ((base f).hash ..) (.step (.lift rd) (.step ((base f).hash ..) ?_))
  exact (start_ok f d _ _ (k := [1]) (by decide) (r := ⟨[1], h, costs, e⟩) rfl lh).bind fun _ y => .pure (by rw [y.2])

theorem retry_error {p a b c y} (e : p.account = x.name) : Always (P f) (Sends (fun h _ => h = dec f d x.name))
    ((retry (web d [1]) (.error y) (.check p a b c)).run (on x)) := by
  refine sends (Φ := fun o => o.1.take 32 = dec f d x.name) ?_ rfl fun _ y => ⟨_, _, rfl, y⟩
  rw [e]
  exact .step ((base f).hash ..) ((start_ok f d _ _ (k := [1]) (by decide) (r := (web d [1]).blank _) rfl
    (length_hashF _ (by decide) ..)).mono fun _ y => y.1)

theorem unusable {h e : Bytes} (lh : h.length = 32) (le : e.length = num(64 + digestBytes)) : usable (web d [2]) (recOf [1] h e) = false := by
  rw [usable, read_rec (kref := [1]) (by decide) lh le]; rfl

end Sylvanite.Pw.Account.Wit
