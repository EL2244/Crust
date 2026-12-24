import Sylvanite.Witness.PwAccountOdds
import Sylvanite.Witness.PwAccountWins
/-! Runs up to a check that leaves a password to set. -/
open ENNReal
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Ind Recover
variable {M : Model Bytes H} {f : Bytes → Block} {d : Bytes} {x : Acct ℕ}

def inp (f : Bytes → Block) : Bytes := hashF f num(digestBytes) "input" [[]]
def waits (f : Bytes → Block) (n κ h e : Bytes) : Waiting ℕ := ⟨n, inp f, tagOf h, ⟨κ, h, costs, e⟩, [(0, 0)]⟩
def setting (f : Bytes → Block) (n κ h k : Bytes) (old : Option Bytes) : Job ℕ := .set (waits f n κ h (List.replicate num(64 + digestBytes) 0)) k old
noncomputable def env (f : Bytes → Block) (n κ h k v : Bytes) : Bytes :=
  encloseF f (rwF f (fun _ _ _ => []) costs κ (tagOf h) (inp f) []) [str "harden", n] k v

theorem start_msg (d a y) {κ : Bytes} (hk : κ.length < 256) {r : Record} (e : r.kref = κ) (h : r.handle.length = 32) :
    Ok (P f) (start shape (web d κ) a y r 1) (· = (msgOf κ r.handle [], ⟨a, y, tagOf r.handle, r, [(0, 0)]⟩)) := by
  refine .step (.need (a := 0) (by simp [web, e])) (.step (.lift (tag_of h))
    (.step (.lift (put8_eq_ok.2 ⟨e ▸ hk, rfl⟩)) ?_))
  simp only [List.replicate, List.mapM_cons, List.mapM_nil]
  refine .step (a := [(put32 [], 0, 0)]) (.step (a := (put32 [], 0, 0)) ?_ (.step (.pure rfl) (.pure rfl)))
    (.pure (by simp [msgOf, e]))
  refine .step (.need rfl) ((Ok.call _).bind fun r x => ?_)
  cases (x : r = _)
  exact .step (.need rfl) (.pure rfl)

/-- What follows the two coins of an enrolment. -/
theorem enrol_rest {κ h : Bytes} (n k : Bytes) (hk : κ.length < 256) (lh : h.length = 32) : Ok (P f) (do
      let r := (web d κ).blank h
      let c ← enrolment shape r.kref
      let (m, p) ← start shape (web d κ) n (← input []) r c
      pure (m, p, k)) (· = (msgOf κ h [], waits f n κ h (List.replicate num(64 + digestBytes) 0), k)) :=
  .step (a := 1) (.step (.need rfl) (.pure rfl)) (.step ((base f).hash ..)
    (.step (start_msg d _ _ hk (r := (web d κ).blank h) rfl lh) (.pure rfl)))

theorem agreed : Ok (P f) (agree [(0, 0)] []) (· = []) := by
  refine .step (a := ([[]], [])) ?_ (.step (.need rfl) (.step (.check (by simp)) (.pure rfl)))
  refine .step (.check rfl) ((Ok.call _).bind fun z hz => ?_)
  cases (hz : z = _)
  exact .step (.need rfl) (.step (.pure rfl) (.pure rfl))

theorem stores' {κ h k : Bytes} (hk : κ.length < 256) (lk : k.length = 32) (e : x.record = none) :
    Always (P f) (fun r => ∃ v : Bytes, v.length = 32 ∧ r.1 = .ok (.done k) ∧ r.2.stored = true ∧
      r.2.records x.name = some (recOf κ h (env f x.name κ h k v))) ((resume (.ok []) (setting f x.name κ h k none)).run (on x)) := by
  have : Ok (P f) (Harden.enrolled (waits f x.name κ h (List.replicate num(64 + digestBytes) 0)) k [])
      fun r => ∃ v : Bytes, v.length = 32 ∧ r = recOf κ h (env f x.name κ h k v) := by
    refine .step (.step agreed ((base f).rw ..)) (((base f).enclose _ _ lk).bind ?_)
    rintro _ ⟨n, ln, rfl⟩
    refine (Ok.lift (a := recOf κ h _) ?_).mono (by rintro _ rfl; exact ⟨_, ln, rfl⟩)
    simp only [Record.bytes, waits, put8_eq_ok.2 ⟨hk, rfl⟩]; rfl
  change Always _ _ (guarded (Harden.enrolled _ k []) (on x) >>= _)
  refine (guarded_ok this).bind ?_
  rintro _ ⟨_, rfl, v, le, rfl⟩
  generalize hw : recOf κ h (env f x.name κ h k v) = w
  have : (swap x.name none w : Act ℕ ℕ ℕ _) { on x with ledger := [], written := [1, 0] } = pure (.ok (),
      { on x with ledger := [], written := [1, 0], stored := true, records := Function.update (on x).records x.name (some w) }) := by
    simp [swap, on, desk, e]
  have e (p : Act ℕ ℕ ℕ Unit) (q : Act ℕ ℕ ℕ (Next ℕ)) (d d') (h : p d = pure (.ok (), d')) : (p >>= fun _ => q) d = q d' := by
    show p d >>= _ = _
    rw [h]; rfl
  show Always _ _ ((swap x.name none w >>= fun _ => pure (Next.done k) : Act ℕ ℕ ℕ (Next ℕ))
    { on x with ledger := [], written := [1, 0] })
  rw [e _ _ _ _ this]
  exact .pure _ ⟨v, le, rfl, rfl, (Function.update_self ..).trans (congrArg some hw.symm)⟩

theorem changes {κ h e : Bytes} (n : x.name.length < 2 ^ 20) (hk : κ.length < 256) (lh : h.length = 32) (le : e.length = num(64 + digestBytes))
    (r : x.record = some (recOf κ h e)) :
    Always (P f) (Sends fun _ j => j = .check (waits f x.name κ h e) (some (recOf κ h e)) (some []) false)
      ((begin shape (web d κ) (.change x.name [] [])).run (on x)) := by
  have : ¬ 2 ^ 20 ≤ x.name.length := by omega
  have rd := read_rec hk lh le
  simp only [begin, List.any, this, test]
  change Always _ _ ((test shape (web d κ) x.name [] (some [])).run { on x with ledger := [some 0, some 0], written := [0] })
  unfold test
  change Always _ _ ((match (on x).records x.name with | some b => _ | _ => _ : Act ℕ ℕ ℕ _).run _)
  rw [show (on x).records x.name = some (recOf κ h e) by simp [on, r]]
  simp only [rd]
  rw [if_pos (by simp [web])]
  refine sends (Φ := fun o => o.2.1 = waits f x.name κ h e) ?_ rfl fun _ y => ⟨_, _, rfl, by rw [y]; rfl⟩
  exact .step ((base f).hash ..) (.step (.lift rd) (.step ((base f).hash ..)
    (.step (start_msg d _ _ hk (r := ⟨κ, h, costs, e⟩) rfl lh) (.pure rfl))))

theorem ends {κ h k v w : Bytes} {new} (mv) (lk : k.length = 32) (lv : v.length = 32) :
    Always (P f) (·.1 = if x.record = some w then .ok (new.elim (.done k) fun pw =>
        .passed ⟨x.name, pw, if mv then some h else none, if mv then some (inp f) else none, k, w⟩) else .error (some .conflict))
      ((resume (.ok []) (.check (waits f x.name κ h (env f x.name κ h k v)) (some w) new mv)).run (on x)) := by
  have : Ok (P f) (verified (waits f x.name κ h (env f x.name κ h k v)) mv [])
      (· = ⟨k, x.name, h, if mv then some (inp f) else none⟩) :=
    .step (.step agreed ((base f).rw ..)) (.step (a := k) (((base f).disclose ..).mono fun _ e =>
      ⟨k, e.trans (discloseF_encloseF _ _ _ lk lv), rfl⟩) (.pure rfl))
  change Always _ _ (guarded (verified _ mv []) (on x) >>= _)
  refine (guarded_ok this).bind ?_
  rintro _ ⟨_, rfl, rfl⟩
  change Always _ _ ((if (on x).records x.name ≠ some w then _ else _ : Act ℕ ℕ ℕ _).run _)
  rw [show (on x).records x.name = x.record by simp [on]]
  by_cases e : x.record = some w
  · rw [if_neg (not_not.2 e), if_pos e]; exact .pure _ rfl
  · rw [if_pos e, if_neg e]; exact .pure _ rfl

theorem passes {κ h k v w : Bytes} (lk : k.length = 32) (lv : v.length = 32) (r : x.record = some w) :
    Always (P f) (·.1 = .ok (.passed ⟨x.name, [], none, none, k, w⟩))
      ((resume (.ok []) (.check (waits f x.name κ h (env f x.name κ h k v)) (some w) (some []) false)).run (on x)) :=
  (ends false lk lv).mono fun _ e => e.trans (if_pos r)

/-- A check that finds its record stale leaves a move under the record's handle. -/
theorem moves {κ h k v w : Bytes} (lk : k.length = 32) (lv : v.length = 32) (r : x.record = some w) :
    Always (P f) (·.1 = .ok (.passed ⟨x.name, [], some h, some (inp f), k, w⟩))
      ((resume (.ok []) (.check (waits f x.name κ h (env f x.name κ h k v)) (some w) (some []) true)).run (on x)) :=
  (ends true lk lv).mono fun _ e => e.trans (if_pos r)

/-- The right password on a record that is no longer stored. -/
theorem rereads {κ h k v w : Bytes} {new mv} (lk : k.length = 32) (lv : v.length = 32) (r : x.record ≠ some w) :
    Always (P f) (·.1 = .error (some .conflict))
      ((resume (.ok []) (.check (waits f x.name κ h (env f x.name κ h k v)) (some w) new mv)).run (on x)) :=
  (ends mv lk lv).mono fun _ e => e.trans (if_neg r)

/-! ### Steps -/

structure At (x : Acct ℕ) (n : Bytes) (log : List (ℕ × Entry)) (r : Option Bytes) (w : Option Renewal) (g : ℕ)
    (js : List (Option (Job ℕ × Ref × Door × ℕ))) : Prop where
  name : x.name = n
  book : x.book = ⟨[], log⟩
  record : x.record = r
  renewal : x.renewal = w
  jobs : x.jobs g = js

def era₂ (p g : ℕ) : List (ℕ × Entry) := [(g, .offer pw), (g, .era), (p, .named)]
def era₃ (p g : ℕ) : List (ℕ × Entry) := (g + 1, .store g) :: era₂ p g
def era₄ (p g q : ℕ) : List (ℕ × Entry) := (q, .offer pw) :: era₃ p g
def era₅ (p g q : ℕ) : List (ℕ × Entry) := (q + 1, .pass (g + 1) pw false) :: era₄ p g q
def whole (o : Out) : Bytes := match o with | some (.ok (.send m), _) => m | _ => []
def Says (R : Bytes → Job ℕ → Prop) (r : Except Why (Next ℕ) × Desk) : Prop := ∃ m j, r.1 = .ok (.send m j) ∧ R m j

variable [N : Renews] {B : Begin} {Z : Resume} (l : d.length = 32) {n : Bytes} {R : Bytes → Job ℕ → Prop} {p g q k : ℕ}
  (hk : k ∈ [0, 1])

theorem named_at {h : Shared ℕ} (g) (h₁ : n ∉ h.names) (h₂ : n.length < 2 ^ 20) : Always (P f)
    (fun o => At o.2.1 n [(h.count, .named)] none none g [] ∧ ∃ d : Bytes, (h.decoy.elim (d.length = 32) (· = d)) ∧
      o.2.2 = { h with decoy := some d, names := n :: h.names, count := h.count + 1 })
    (stepWith shape B Z (cfg 0, desk, h.count, .named n) {} h) := by
  have e : ¬(n ∈ h.names ∨ 2 ^ 20 ≤ n.length) := by simp [h₁]; omega
  refine Always.bind (Φ := fun d : Bytes => h.decoy.elim (d.length = 32) (· = d)) ?_ fun d x => ?_
  · cases h.decoy
    exacts [.query _ _ fun r x => .pure _ x, .pure _ rfl]
  · simp only [e, lt_irrefl, if_false]
    exact .pure _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, d, x, rfl⟩

include l hk

/-- For `Always` and for `Rare`. -/
theorem enrol_at {W : ∀ {α}, (α → Prop) → Hon ℕ ℕ ℕ α → Prop}
    (bind : ∀ {α β Φ} {Ψ : β → Prop} {c : Hon ℕ ℕ ℕ α} {k}, W Φ c → (∀ a, Φ a → Always (P f) Ψ (k a)) → W Ψ (c >>= k))
    (i : At x n [(p, .named)] none none g [])
    (run : W (Says R) ((B (web d [.ofNat 8 (k + 1)]) (.enrol x.name [])).run (on x))) :
    W (fun o => ∃ j, R (whole o.1) j ∧ At o.2.1 n (era₂ p g) none none g [some (j, pw, .seen, 0)] ∧ o.2.2 = sh d (g + 1))
      (stepWith shape B Z (cfg k, desk, g, .enrol pw) x (sh d g)) := by
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, j⟩ := i
  simp only [stepWith, sh, pw, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l k hk]
  refine bind run ?_
  rintro ⟨_, _⟩ ⟨m, y, ⟨⟩, z⟩
  exact .pure _ ⟨y, z, ⟨rfl, rfl, rfl, rfl, (Function.update_self ..).trans (congrArg (· ++ _) j)⟩, rfl⟩

theorem store_at {j key} {V : Option Bytes → Prop} (i : At x n (era₂ p g) none none g [some (j, pw, .seen, 0)])
    (run : Always (P f) (fun r => r.1 = .ok (.done key) ∧ r.2.stored = true ∧ V (r.2.records x.name))
      ((Z (web d [.ofNat 8 (k + 1)]) (.ok []) j).run (on x))) :
    Always (P f) (fun o => ∃ r, V r ∧ At o.2.1 n (era₃ p g) r none g [none] ∧ o.2.2 = sh d (g + 2))
      (stepWith shape B Z (cfg k, desk, g + 1, .answer g 0 (.ok [])) x (sh d (g + 1))) := by
  obtain ⟨_, _, _, _, js⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, (j : js g = _)⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l k hk, j]
  refine run.bind ?_
  rintro ⟨_, u⟩ ⟨⟨⟩, (z : u.stored = true), y⟩
  refine .pure _ ⟨_, y, ?_, rfl⟩
  simp only [z, if_true]
  exact ⟨rfl, rfl, rfl, rfl, Function.update_self g _ js⟩

theorem change_at {r j} (i : At x n (era₃ p g) r none g [none])
    (run : Always (P f) (Sends fun _ y => y = j) ((B (web d [.ofNat 8 (k + 1)]) (.change x.name [] [])).run (on x))) :
    Always (P f) (fun o => At o.2.1 n (era₄ p g q) r none g [none, some (j, pw, .moves, g + 1)] ∧ o.2.2 = sh d (q + 1))
      (stepWith shape B Z (cfg k, desk, q, .change pw pw) x (sh d q)) := by
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, j⟩ := i
  simp only [stepWith, sh, pw, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l k hk]
  refine run.bind ?_
  rintro ⟨_, _⟩ ⟨m, y, ⟨⟩, rfl⟩
  exact .pure _ ⟨⟨rfl, rfl, rfl, rfl, (Function.update_self ..).trans (congrArg (· ++ _) j)⟩, rfl⟩

theorem pass_at {r j w} (hw : Renewal.handle w = none) (i : At x n (era₄ p g q) r none g [none, some (j, pw, .moves, g + 1)])
    (run : Always (P f) (·.1 = .ok (.passed w)) ((Z (web d [.ofNat 8 (k + 1)]) (.ok []) j).run (on x))) :
    Always (P f) (fun o => At o.2.1 n (era₅ p g q) r (some w) g [none, none] ∧ o.2.2 = sh d (q + 2))
      (stepWith shape B Z (cfg k, desk, q + 1, .answer g 1 (.ok [])) x (sh d (q + 1))) := by
  obtain ⟨_, _, _, _, js⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, (j : js g = _)⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l k hk, j]
  refine run.bind ?_
  rintro ⟨_, u⟩ ⟨⟩
  exact .pure _ ⟨⟨rfl, by simp only [hw]; rfl, rfl, rfl, Function.update_self g _ js⟩, rfl⟩

/-- Both keys are live, `[1]` first. -/
def both : Cfg := ⟨[], 0, [1], costs, []⟩
def web₂ (d : Bytes) : Web ℕ := ⟨[], ([1], 0), [([2], 0)], costs, d⟩

omit l hk N in
/-- A move shows the handle of the old record. -/
theorem move_links {n pw h y k old : Bytes} (lh : h.length = 32) : Always (P f) (Sends fun h' _ => h' = h)
    ((renew shape (web d [1]) ⟨n, pw, some h, some y, k, old⟩).run (on x)) := by
  refine sends (e := { on x with ledger := [some 0, some 0], written := [0] }) (Φ := fun o => o.1.take 32 = h) ?_ rfl
    fun _ z => ⟨_, _, rfl, z⟩
  refine .step (a := 1) (.step (.need rfl) (.pure rfl)) (.step (.need rfl) ?_)
  exact (start_ok f d _ _ (k := [1]) (by decide) (r := (web d [1]).blank h) rfl lh).bind fun _ z => .pure z.1

omit hk in
theorem renew_at {r w js s} (i : At x n (era₅ p g q) r (some w) g js)
    (run : Always (P f) (Says R) ((N.run shape (web₂ d) w).run (on x))) :
    Always (P f) (fun o => ∃ j, R (whole o.1) j) (stepWith shape B Z (both, desk, s, .renew) x (sh d s)) := by
  have e : ({ both with decoy := d }.web keys : Party ℕ ℕ ℕ _).run = pure (.ok (web₂ d)) := by
    have : costs.ok = true := by decide
    simp [Cfg.web, both, l, this, keys, check, need, web₂]
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, e]
  refine run.bind ?_
  rintro ⟨_, _⟩ ⟨m, y, ⟨⟩, z⟩
  exact .pure _ ⟨y, z⟩

end Sylvanite.Pw.Account.Wit
