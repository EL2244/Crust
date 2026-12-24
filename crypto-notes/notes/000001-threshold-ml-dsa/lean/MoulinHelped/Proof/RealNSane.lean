import MoulinHelped.Proof.Approvals.CoreEarly
import MoulinHelped.Proof.RealNSettle
noncomputable section
namespace MoulinHelped.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core
open MoulinHelped.Approvals (honest)
variable {G : Setup}

theorem rid_task {d d' : Transcript G} {I} (h : d.sid = some I) (e : d.sid = d'.sid) : d.task = d'.task := by
  rw [h] at e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨_, -, u⟩ := Option.map_eq_some_iff.1 e.symm
  exact (congrArg (·.1) u).symm
def Spent (w : World G) (b : OnlineRun G) : Prop :=
  ∃ I ∈ b.transcript.sid, ∃ e a, I.2.1 b.party = some (.inl e) ∧ w.runs[e]? = some a ∧ a.wait = none
def Plain (d : Transcript G) : Prop := ∀ r ∈ d.past, r.request.1 = []
def Shorts (s : State G) : Prop :=
  ∀ y ∈ s.fast.waits, (∀ r l, Storeless (y.2 r l)) ∧ ∃ b, s.runs[y.1]? = some b ∧ b.wait = none ∧ b.transcript.task.attempts ≠ 0
structure Sane (z : GameState G) : Prop where
  early : ∀ a ∈ z.1.runs, EarlyOk a ∧ a.transcript.task.Ok ∧ a.party ∈ honest a.transcript.task
  own : ∀ (e : ℕ) a, z.1.runs[e]? = some a → ∀ I ∈ a.transcript.sid, I.2.1 a.party = some (.inl e)
  late : ∀ b ∈ z.2.runs, Waits z.2.tags b ∧ b.transcript.task.Ok ∧ b.party ∈ honest b.transcript.task ∧ Spent z.1 b
  one : ∀ (e e' : ℕ) b b', z.2.runs[e]? = some b → z.2.runs[e']? = some b' → b.party = b'.party → b.transcript.sid = b'.transcript.sid →
    b.transcript.task.attempts = 0 → e = e'
  tags : ∀ τ ∈ z.2.tags, ∃ b ∈ z.2.runs, b.party = τ.1 ∧ b.transcript.sid = τ.2.1.sid ∧ τ.2.1.past.length ≤ b.transcript.past.length
  uniq : ∀ τ ∈ z.2.tags, ∀ τ' ∈ z.2.tags, τ.1 = τ'.1 → τ.2.1.sid = τ'.2.1.sid → τ.2.1.task.attempts = 0 →
    τ.2.1.past.length = τ'.2.1.past.length → τ = τ'
  const : ∀ τ ∈ z.2.tags, τ.2.1.past.length + 1 = lastAt τ.2.1.task → ∀ i i', τ.2.2 i = τ.2.2 i'
  plain : (∀ a ∈ z.1.runs, Plain a.transcript) ∧ ∀ b ∈ z.2.runs, b.transcript.task.attempts = 0 → Plain b.transcript
  side : Shorts z.2
theorem sane_init : Sane (.init : GameState G) := ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, ⟨nofun, nofun⟩, nofun⟩
variable {w w' : World G} {s s' : State G}
theorem Sane.late' (i : Sane (w, s)) {c : ℕ} {a' : OnlineRun G}
    (get : ∀ (e : ℕ) b, s'.runs[e]? = some b → e ≠ c ∧ s.runs[e]? = some b ∨ e = c ∧ b = a') (here : a' ∈ s'.runs)
    (keep : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, b'.party = b.party ∧ b'.transcript.sid = b.transcript.sid ∧ b.transcript.past.length ≤ b'.transcript.past.length)
    (fine : Waits s'.tags a' ∧ a'.transcript.task.Ok ∧ a'.party ∈ honest a'.transcript.task ∧ Spent w a')
    (one : ∀ (e : ℕ) b, e ≠ c → s.runs[e]? = some b → b.party = a'.party → b.transcript.sid = a'.transcript.sid → a'.transcript.task.attempts ≠ 0)
    (tags : Tagged s.tags a'.party a'.transcript s'.tags) (fresh : s'.tags = s.tags ∨ ∀ τ ∈ s.tags, τ.1 = a'.party → τ.2.1.sid = a'.transcript.sid →
      a'.transcript.task.attempts = 0 → τ.2.1.past.length < a'.transcript.past.length) (pl : a'.transcript.task.attempts = 0 → Plain a'.transcript) (sd : Shorts s') :
    Sane (w, s') := by
  obtain ⟨I, hI, -⟩ := fine.2.2.2
  have old (τ) (m : τ ∈ s.tags) : ∃ b ∈ s'.runs, b.party = τ.1 ∧ b.transcript.sid = τ.2.1.sid ∧ τ.2.1.past.length ≤ b.transcript.past.length := by
    obtain ⟨b, mb, e₁, e₂, e₃⟩ := i.tags τ m
    obtain ⟨b', mb', f₁, f₂, f₃⟩ := keep b mb
    exact ⟨b', mb', f₁.trans e₁, f₂.trans e₂, e₃.trans f₃⟩
  refine ⟨i.early, i.own, fun b m => ?_, fun e e' b b' m m' u v n => ?_, fun τ m => ?_, ?_, fun τ m => ?_,
    ⟨i.plain.1, fun b m => ?_⟩, sd⟩
  · obtain ⟨e, m⟩ := List.mem_iff_getElem?.1 m
    rcases get e b m with ⟨-, m⟩ | ⟨-, rfl⟩
    exacts [(i.late b (List.mem_of_getElem? m)).imp_left (·.mono tags.sub), fine]
  · rcases get e b m with ⟨n₁, m⟩ | ⟨rfl, rfl⟩ <;> rcases get e' b' m' with ⟨n₂, m'⟩ | ⟨e₂, e₃⟩
    · exact i.one e e' b b' m m' u v n
    · subst e₃; exact (one e b n₁ m u v (rid_task hI v.symm ▸ n)).elim
    · exact (one e' b' n₂ m' u.symm v.symm n).elim
    · exact e₂.symm
  · rcases tags with e | ⟨x, e, -⟩ <;> rw [show s'.tags = _ from e] at m
    · exact old τ m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨a', here, rfl, rfl, le_rfl⟩, old τ m]
  · rcases fresh with e | fresh
    · rw [show s'.tags = _ from e]; exact i.uniq
    rcases tags with e | ⟨x, e, -⟩ <;> rw [show s'.tags = _ from e]
    · exact i.uniq
    intro τ m τ' m' u v n l
    rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
    · rfl
    · exact absurd l (fresh τ' m' u.symm v.symm n).ne'
    · exact absurd l (fresh τ m u v (rid_task hI v.symm ▸ n)).ne
    · exact i.uniq τ m τ' m' u v n l
  · rcases tags with e | ⟨x, e, u⟩ <;> rw [show s'.tags = _ from e] at m
    · exact i.const τ m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [u, i.const τ m]
  · obtain ⟨e, m⟩ := List.mem_iff_getElem?.1 m
    rcases get e b m with ⟨-, m⟩ | ⟨-, rfl⟩
    exacts [i.plain.2 b (List.mem_of_getElem? m), pl]
theorem Sane.set (i : Sane (w, s)) {e : ℕ} {a a' : OnlineRun G} (h : s.runs[e]? = some a) (r : s'.runs = s.runs.set e a')
    (e₁ : a'.party = a.party) (e₂ : a'.transcript.sid = a.transcript.sid) (l : a.transcript.past.length ≤ a'.transcript.past.length) (wt : Waits s'.tags a')
    (tags : Tagged s.tags a'.party a'.transcript s'.tags) (fresh : s'.tags = s.tags ∨ a.transcript.past.length < a'.transcript.past.length)
    (pl : Plain a.transcript → Plain a'.transcript) (wn : a.wait = none → a'.wait = none) (sd : ∀ y ∈ s'.fast.waits, y ∈ s.fast.waits ∨
      y.1 = e ∧ (∀ r l, Storeless (y.2 r l)) ∧ a.wait = none ∧ a.transcript.task.attempts ≠ 0) : Sane (w, s') := by
  have lt := (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨-, ok, hon, I, hI, u⟩ := i.late a (List.mem_of_getElem? h)
  have et : a'.transcript.task = a.transcript.task := (rid_task hI e₂.symm).symm
  have here : a' ∈ s'.runs := r ▸ List.mem_set lt _
  refine i.late' (c := e) (fun n b m => ?_) here (fun b m => ?_) ⟨wt, et ▸ ok, et ▸ e₁ ▸ hon, I, e₂ ▸ hI, e₁ ▸ u⟩
    (fun n b c m v v' z => c (i.one n e b a m h (v.trans e₁) (v'.trans e₂) (rid_task hI (v'.trans e₂).symm ▸ et ▸ z))) tags
    (fresh.imp_right fun f τ m v v' z => ?_) (fun z => pl (i.plain.2 a (List.mem_of_getElem? h) (et ▸ z))) fun y m => ?_
  · rw [r, List.getElem?_set] at m
    split_ifs at m with c
    exacts [.inr ⟨c.symm, (Option.some.inj m).symm⟩, .inl ⟨fun v => c v.symm, m⟩]
  · obtain ⟨n, m⟩ := List.mem_iff_getElem?.1 m
    by_cases c : e = n
    · subst c; cases h.symm.trans m; exact ⟨a', here, e₁, e₂, l⟩
    · exact ⟨b, r ▸ List.mem_of_getElem? (i := n) (by rw [List.getElem?_set_ne c, m]), rfl, rfl, le_rfl⟩
  · obtain ⟨b, mb, f₁, f₂, f₃⟩ := i.tags τ m
    obtain ⟨n, mb⟩ := List.mem_iff_getElem?.1 mb
    obtain rfl := i.one e n a b h mb ((f₁.trans (v.trans e₁)).symm) ((f₂.trans (v'.trans e₂)).symm) (et ▸ z)
    cases h.symm.trans mb
    exact f₃.trans_lt f
  · have at' : s'.runs[e]? = some a' := by rw [r, List.getElem?_set_self lt]
    rcases sd y m with m | ⟨c, v, x, z⟩
    swap; · exact ⟨v, a', c ▸ at', wn x, et ▸ z⟩
    obtain ⟨v, b, mb, x, z⟩ := i.side y m
    by_cases c : e = y.1
    · cases h.symm.trans (c ▸ mb); exact ⟨v, a', c ▸ at', wn x, et ▸ z⟩
    · exact ⟨v, b, by rw [r, List.getElem?_set_ne c]; exact mb, x, z⟩
theorem Sane.add (i : Sane (w, s)) {j d} (u : Enters s j d s') (ok : d.task.Ok) (hon : j ∈ honest d.task)
    (spent : ∃ I ∈ d.sid, ∃ e a, I.2.1 j = some (.inl e) ∧ w.runs[e]? = some a ∧ a.wait = none)
    (new : d.task.attempts = 0 → ∀ b ∈ s.runs, b.party = j → b.transcript.sid ≠ d.sid) (pl : d.task.attempts = 0 → Plain d) : Sane (w, s') := by
  obtain ⟨a', r, rfl, rfl, wt⟩ := u.runs
  refine i.late' (c := s.runs.length) (fun n b m => ?_) (r ▸ by simp) (fun b m => ⟨b, r ▸ List.mem_append_left _ m, rfl, rfl, le_rfl⟩)
    ⟨wt, ok, hon, spent⟩ (fun n b _ m v v' z => new z b (List.mem_of_getElem? m) v v') u.tags (.inr fun τ m v v' z => ?_) pl
    fun y m => ?_
  · rw [r, List.getElem?_append] at m
    split_ifs at m with c
    · exact .inl ⟨c.ne, m⟩
    · obtain ⟨v, m⟩ := List.getElem?_eq_some_iff.1 m
      simp at v m; exact .inr ⟨by omega, m.symm⟩
  · obtain ⟨b, mb, f₁, f₂, -⟩ := i.tags τ m
    exact (new z b mb (f₁.trans v) (f₂.trans v')).elim
  · obtain ⟨v, b, mb, x⟩ := i.side y (u.side ▸ m)
    exact ⟨v, b, by rw [r, List.getElem?_append_left (List.getElem?_eq_some_iff.1 mb).1]; exact mb, x⟩
theorem Sane.early' (i : Sane (w, s)) {e : ℕ} {a a' : PrepRun G} (h : w.runs[e]? = some a) (r : w'.runs = w.runs.set e a')
    (e₁ : a'.party = a.party) (e₂ : a'.transcript.task = a.transcript.task) (ok : EarlyOk a') (wt : a.wait = none → a'.wait = none)
    (own : ∀ I ∈ a'.transcript.sid, I.2.1 a'.party = some (.inl e)) (pl : Plain a.transcript → Plain a'.transcript) : Sane (w', s) := by
  have lt := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨fun b m => ?_, fun n b m => ?_, fun b m => ?_, i.one, i.tags, i.uniq, i.const, ⟨fun b m =>
    (List.mem_or_eq_of_mem_set (r ▸ m)).elim (i.plain.1 b) fun c => c ▸ pl (i.plain.1 a (List.mem_of_getElem? h)), i.plain.2⟩, i.side⟩
  · rcases List.mem_or_eq_of_mem_set (r ▸ m) with m | rfl
    exacts [i.early b m, ⟨ok, e₂ ▸ e₁ ▸ (i.early a (List.mem_of_getElem? h)).2⟩]
  · rw [show w'.runs = _ from r, List.getElem?_set] at m
    split_ifs at m with c
    exacts [by cases m; exact c ▸ own, i.own n b m]
  · obtain ⟨u₁, u₂, u₃, I, hI, n, x, v₁, v₂, v₃⟩ := i.late b m
    refine ⟨u₁, u₂, u₃, I, hI, n, ?_⟩
    by_cases c : e = n
    · subst c; cases h.symm.trans v₂; exact ⟨a', v₁, by rw [show w'.runs = _ from r, List.getElem?_set_self lt], wt v₃⟩
    · exact ⟨x, v₁, by rw [show w'.runs = _ from r, List.getElem?_set_ne c]; exact v₂, v₃⟩
theorem Sane.begin (i : Sane (w, s)) {a : PrepRun G} (r : w'.runs = w.runs ++ [a]) (ok : EarlyOk a ∧ a.transcript.task.Ok ∧ a.party ∈ honest a.transcript.task)
    (n : a.transcript.past = []) : Sane (w', s) := by
  refine ⟨fun b m => ?_, fun e b m => ?_, fun b m => ?_, i.one, i.tags, i.uniq, i.const, ⟨fun b m =>
    (List.mem_append.1 (r ▸ m)).elim (i.plain.1 b) fun c => List.mem_singleton.1 c ▸ by simp [Plain, n], i.plain.2⟩, i.side⟩
  · rcases List.mem_append.1 (r ▸ m) with m | m
    exacts [i.early b m, List.mem_singleton.1 m ▸ ok]
  · rw [show w'.runs = _ from r, List.getElem?_append] at m
    split_ifs at m with c
    · exact i.own e b m
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? m)
      simp [Transcript.sid, n]
  · obtain ⟨u₁, u₂, u₃, I, hI, n, x, v₁, v₂, v₃⟩ := i.late b m
    exact ⟨u₁, u₂, u₃, I, hI, n, x, v₁,
      by rw [show w'.runs = _ from r, List.getElem?_append_left (List.getElem?_eq_some_iff.1 v₂).1]; exact v₂, v₃⟩
end MoulinHelped.ByteMove.Tie
