import Sylvanite.Proof.Math.Passwords.WebTieDesk
import Sylvanite.Proof.Math.Passwords.HardenOblStep
/-! The last steps under faults: what they return follows from the steps without faults. -/
namespace Sylvanite.Pw.Web
open Final Harden
open Sylvanite.Comp hiding pure

variable {K St SK τ α β : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)}

/-- Whether one of the next `n` calls fails, and what is left of the list. -/
def lucky : ℕ → List Bool → Bool × List Bool
  | 0, f => (false, f)
  | n + 1, f => if f.headD false then (true, f.tail) else lucky n f.tail

/-- Only hashes and `n` calls of the generator or of Argon2id, and a result with `P`. -/
inductive Takes (P : α → Prop) : ℕ → Hon K St SK α → Prop
  | pure {a} : P a → Takes P 0 (.pure a)
  | block {n s k} : (∀ r, Takes P n (k r)) → Takes P n (.query (.block s) k)
  | rand {n m k} : (∀ r : Bytes, r.length = m → Takes P n (k r)) → Takes P (n + 1) (.query (.rand m) k)
  | hard {n c s y k} : (∀ r, Takes P n (k r)) → Takes P (n + 1) (.query (.hard c s y) k)

namespace Takes
variable {P : α → Prop} {Q : β → Prop} {n m} {c : Hon K St SK α}
theorem bind {k : α → Hon K St SK β} (x : Takes P n c) (y : ∀ a, P a → Takes Q m (k a)) : Takes Q (m + n) (c >>= k) := by
  induction x with
  | pure p => exact y _ p
  | block _ ih => exact .block ih
  | rand _ ih => exact .rand ih
  | hard _ ih => exact .hard ih

theorem sure (hs : Still h) (x : Takes P n c) (t) : ∀ o ∈ (c.run h t).support, P o.1 ∧ o.2 = t := by
  induction x with
  | pure p => intro o ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨p, rfl⟩
  | @block _ s _ _ ih => obtain ⟨y, e⟩ := hs.block s; rw [run_query, e, PMF.pure_bind]; exact ih _
  | @hard _ c s y _ _ ih => obtain ⟨y, e⟩ := hs.hard c s y; rw [run_query, e, PMF.pure_bind]; exact ih _
  | rand _ ih =>
    rw [run_query, hs.rand, PMF.bind_map]
    intro o ho
    obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih r (mem_bytes.1 hr) o ho

theorem faulty (hs : Still h) (x : Takes P n c) (f t) : (Web.faulty c f).run h t =
    (c.run h t).map fun o => ((if (lucky n f).1 then none else some o.1, (lucky n f).2), o.2) := by
  have stop {n} {c : Hon K St SK α} (x : Takes P n c) (v : Option α × List Bool) :
      PMF.pure (v, t) = (c.run h t).map fun o => (v, o.2) := by
    rw [← PMF.map_const (c.run h t)]
    exact bind_congr_support _ fun o ho => by simp [(x.sure hs t o ho).2]
  induction x generalizing f with
  | pure p => simp [Web.faulty, lucky, Comp.run, PMF.pure_map, Pure.pure]
  | @block _ s _ _ ih =>
    obtain ⟨y, e⟩ := hs.block s
    simp only [Web.faulty, run_query, e, PMF.pure_bind, ih]
  | @hard _ c s y _ x ih =>
    simp only [Web.faulty, lucky]
    split
    · exact stop (.hard x) _
    · obtain ⟨y, e⟩ := hs.hard c s y
      simp only [run_query, e, PMF.pure_bind, ih]
  | rand x ih =>
    simp only [Web.faulty, lucky]
    split
    · exact stop (.rand x) _
    · simp only [run_query, hs.rand, PMF.bind_map, PMF.map_bind]
      exact bind_congr_support _ fun r hr => ih r (mem_bytes.1 hr) _

/-- Rules for parties; `Ok` says that the party succeeds. -/
abbrev Ok (P : α → Prop) (r : Except Err α) : Prop := ∃ a, r = .ok a ∧ P a
variable {Q' : Except Err β → Prop}
theorem ebind {p : Party K St SK α} {k : α → Party K St SK β} (x : Takes (Ok P) n p.run)
    (y : ∀ a, P a → Takes Q' m (k a).run) : Takes Q' (m + n) (p >>= k).run :=
  x.bind (by rintro _ ⟨a, rfl, p⟩; exact y a p)
theorem hash {n} (hn : n ≤ 136) (l f) : Takes (Ok (·.length = n)) 0 (hash (K := K) (St := St) (SK := SK) n l f).run :=
  .block fun _ => .pure ⟨_, rfl, first_length hn _⟩
theorem mask (l f) {d : Bytes} (hd : d.length = 32) : Takes (Ok (·.length = 32)) 0 (mask (K := K) (St := St) (SK := SK) l f d).run := by
  unfold Pw.mask
  rw [hd]
  exact .block fun _ => .pure ⟨_, rfl, by simp [xor_length, hd, first_length]⟩
theorem hashes (l) (g : ℕ → List Bytes) (x : List ℕ) :
    Takes (Ok fun _ => True) 0 (x.mapM fun i => Pw.hash (K := K) (St := St) (SK := SK) 136 l (g i)).run := by
  induction x with
  | nil => exact .pure ⟨_, rfl, trivial⟩
  | cons a x ih =>
    rw [List.mapM_cons]
    exact ebind (m := 0) (hash le_rfl ..) fun _ _ => ebind (m := 0) ih fun _ _ => .pure ⟨_, rfl, trivial⟩
theorem rw (c k t x y) : Takes (Ok fun _ => True) 1 (rw (K := K) (St := St) (SK := SK) c k t x y).run :=
  .block fun _ => .hard fun _ => .block fun _ => .pure ⟨_, rfl, trivial⟩
end Takes

def lucks : Call K St SK → ℕ
  | .rand _ | .hard .. => 1
  | _ => 0

/-- No call of the generator or of Argon2id. -/
theorem faulty_then (c : Hon K St SK α) (k : α → Hon K St SK β) (f)
    (q : c.Cost lucks 0) : faulty (c >>= k) f = c >>= fun a => faulty (k a) f := by
  generalize e : 0 = z at q
  induction q with
  | pure => rfl
  | sample p k m _ ih => exact congrArg (Comp.sample p) (funext fun b => ih b e)
  | query q k m _ ih =>
    cases q
    case rand | hard => simp only [lucks] at e; omega
    all_goals exact congrArg (Comp.query _) (funext fun r => ih r (by simp only [lucks] at e; omega))

theorem finalize_quiet (ps : List (Pending St)) (b) :
    (finalize (K := K) (SK := SK) ps b).run.Cost lucks 0 ∧
    Sure h (finalize ps b).run fun r => r = .error .badServer ∨ ∃ o, r = .ok o ∧ o.1.length = ps.length := by
  induction ps generalizing b with
  | nil => exact ⟨.pure .., .pure (.inr ⟨_, rfl, rfl⟩)⟩
  | cons p ps ih =>
    unfold finalize check
    split
    · refine ⟨Cost.query' (n := 0) ?_ le_rfl, (Sure.triv (Comp.ask (R := Call.Ans) _)).bind ?_⟩
      · rintro (_ | y)
        · exact .pure ..
        · refine Cost.bind (c := (finalize ps _).run) (n := 0) (m := 0) (ih _).1 ?_
          rintro (_ | _) <;> exact .pure ..
      · rintro (_ | y) -
        · exact .pure (.inl rfl)
        · refine (ih _).2.bind ?_
          rintro _ (rfl | ⟨o, rfl, e⟩)
          exacts [.pure (.inl rfl), .pure (.inr ⟨_, rfl, congrArg (· + 1) e⟩)]
    · exact ⟨.pure .., .pure (.inl rfl)⟩

theorem agree_quiet {ps : List (Pending St)} (hp : ps ≠ []) (b) :
    (agree (K := K) (SK := SK) ps b).run.Cost lucks 0 ∧
    Sure h (agree ps b).run fun r => r = .error .badServer ∨ ∃ y, r = .ok y := by
  refine ⟨Cost.bind (n := 0) (m := 0) (finalize_quiet (h := h) ps b).1 ?_, (finalize_quiet ps b).2.bind ?_⟩
  · rintro (_ | ⟨_ | ⟨y, ys⟩, r⟩)
    · exact .pure ..
    · exact .pure ..
    · show Cost _ (check _ _ >>= _ : Party K St SK _).run _
      unfold check; split <;> exact .pure ..
  · rintro _ (rfl | ⟨⟨_ | ⟨y, ys⟩, r⟩, rfl, e⟩)
    · exact .pure (.inl rfl)
    · exact absurd (List.length_eq_zero_iff.1 e.symm) hp
    · show Sure h (check _ _ >>= _ : Party K St SK _).run _
      unfold check; split
      exacts [.pure (.inr ⟨_, rfl⟩), .pure (.inl rfl)]

/-- What the machine makes of the result `r` of a last step with `n` calls that may fail. -/
def after (n : ℕ) (d : Desk) (r : Except Err α) : Except Why α × Desk :=
  if Limit.bad r then (r.mapError some, d) else
    (if (lucky n d.faults).1 then .error none else r.mapError some, { d with faults := (lucky n d.faults).2 })

theorem party_last (hs : Still h) {ps : List (Pending St)} (hp : ps ≠ []) (b) {k : Bytes → Party K St SK α} {P : Except Err α → Prop} {n}
    (x : ∀ y, Takes (fun r => r ≠ .error .badServer ∧ P r) n (k y).run) (d : Desk) :
    (∀ t, ((party (agree ps b >>= k)).run d).run h t = (after n d <$> (agree ps b >>= k).run).run h t) ∧
    Sure h (agree ps b >>= k).run fun r => r = .error .badServer ∨ P r := by
  obtain ⟨q, s⟩ := agree_quiet (h := h) hp b
  refine ⟨fun t => ?_, s.bind ?_⟩
  · show Comp.run h (_ <$> faulty ((agree ps b).run >>= _) _) t = Comp.run h (_ <$> ((agree ps b).run >>= _)) t
    rw [faulty_then _ _ _ q, map_bind, map_bind, run_bind, run_bind]
    refine bind_congr_support _ fun o ho => ?_
    rcases s t o ho with e | ⟨y, e⟩ <;> rw [e]
    · rfl
    · rw [run_map, run_map]
      refine (congrArg _ ((x y).faulty hs ..)).trans ((PMF.map_comp ..).trans ?_)
      refine bind_congr_support _ fun u hu => congrArg PMF.pure ?_
      have := ((x y).sure hs _ u hu).1.1
      have : Limit.bad u.1 = false := by
        unfold Limit.bad; split
        · rename_i e; exact absurd e this
        · rfl
      simp only [after, this, Function.comp, Bool.false_eq_true, if_false]
      split <;> rfl
  · rintro _ (rfl | ⟨y, rfl⟩)
    · exact .pure (.inl rfl)
    · exact fun t o ho => .inr ((x y).sure hs t o ho).1.2

theorem verified_last (hs : Still h) {p : Waiting St} (hp : Fits p) (stale b) (d : Desk) :
    (∀ t, ((party (verified (K := K) (SK := SK) p stale b)).run d).run h t = (after 1 d <$> (verified p stale b).run).run h t) ∧
    Sure h (verified p stale b).run fun r => r = .error .badServer ∨
      ∀ o, r = .ok o → o.account = p.account ∧ o.handle = p.record.handle ∧ o.stale.isSome = stale := by
  unfold verified Waiting.rw
  simp only [bind_assoc]
  refine party_last hs hp.1 b (fun y => Takes.ebind (m := 0) (.rw ..) fun k _ => ?_) d
  unfold disclose check
  simp only [bind_assoc]
  split
  swap; · exact .pure ⟨nofun, nofun⟩
  rw [pure_bind]
  refine Takes.ebind (m := 0) (.hash (by decide) ..) fun _ _ => ?_
  split
  · simp only [Pw.mask, bind_assoc]
    refine Takes.ebind (m := 0) (.hashes ..) fun _ _ => .pure ⟨nofun, ?_⟩
    rintro _ ⟨⟩; cases stale <;> exact ⟨rfl, rfl, rfl⟩
  · exact .pure ⟨nofun, nofun⟩

theorem enrolled_last (hs : Still h) {p : Waiting St} (hp : Fits p) {s : Bytes} (l : s.length = 32) (b) (d : Desk) :
    (∀ t, ((party (enrolled (K := K) (SK := SK) p s b)).run d).run h t = (after 2 d <$> (enrolled p s b).run).run h t) ∧
    Sure h (enrolled p s b).run fun r => r = .error .badServer ∨
      ∃ x R, r = .ok x ∧ Record.read.all x = .ok R ∧ R.kref = p.record.kref ∧ R.stretch = p.record.stretch := by
  unfold enrolled Waiting.rw enclose
  simp only [bind_assoc]
  refine party_last hs hp.1 b (fun y => Takes.ebind (m := 1) (.rw ..) fun k _ => .rand fun n hn => ?_) d
  refine Takes.ebind (m := 0) (.mask _ _ l) fun c hc => Takes.ebind (m := 0) (.hash (by decide) ..) fun g hg => ?_
  have e : ∃ x, Record.bytes { p.record with envelope := n ++ c ++ g } = .ok x := by
    simp [Record.bytes, put8, hp.2.2.1, Bind.bind, Except.bind, Pure.pure, Except.pure]
  obtain ⟨x, e⟩ := e
  have := Obl.record_round e hp.2.1 hp.2.2.2 (by simp [hn, hc, hg])
  simp only [pure_bind]
  rw [e]
  exact .pure ⟨nofun, x, _, rfl, this, rfl, rfl⟩

end Sylvanite.Pw.Web
