import Bridge.Proof.Local
/-! The relation between a state of the common game, the record of the reduction and a world of Moulin/Game. -/
noncomputable section
namespace Bridge
open Threshold Threshold.Moulin Skel Function Classical
open Common.Threshold (Command Note Log Config Event)
variable {Ξ σ : Type} {m₀ : Machine XQ σ} {m : Ξ → Machine XQ σ} {W : Moulin.Num → Com} {verify : Bytes → Bytes → Bytes → Orc (Option Bool)}

section
variable {w : Log (scheme m₀ m W verify)} {i j : Id} {run n : ℕ} {x : Input Ξ} {a : Ans} {l : List (Note (Names Ξ))}
theorem corrupt_add : (w.add (.step i run x a l)).Corrupt j ↔ w.Corrupt j := by simp [Log.add, Log.Corrupt]
theorem started_add {c} : (w.add (.step i run x a l)).Started j n c ↔ (j = i ∧ n = run ∧ x = .inl c) ∨ w.Started j n c := by
  simp only [Log.add, Log.Started, List.mem_cons, exists_or, Event.step.injEq]
  exact or_congr_left ⟨fun ⟨_, _, h⟩ => ⟨h.1, h.2.1, h.2.2.1.symm⟩, fun h => ⟨a, l, h.1, h.2.1, h.2.2.symm, rfl, rfl⟩⟩
theorem noted_add {y} : (w.add (.step i run x a l)).Noted j n y ↔ (j = i ∧ n = run ∧ y ∈ l) ∨ w.Noted j n y := by
  simp only [Log.add, Log.Noted, List.mem_cons, or_and_right, exists_or, Event.step.injEq]
  exact or_congr_left ⟨fun ⟨_, _, _, h, k⟩ => ⟨h.1, h.2.1, h.2.2.2.2 ▸ k⟩, fun h => ⟨x, a, l, ⟨h.1, h.2.1, rfl, rfl, rfl⟩, h.2.2⟩⟩
end

def Reports (m₀ : Machine XQ σ) (p : Proc σ) (k : Octets) : Prop := p.task.e = .keygen ∧ (m₀.view p.store).take (P.pkLen + 1) = 5 :: k.nat
theorem mem_notes {o : Option (Proc σ)} {y : Note (Names Ξ)} (h : y ∈ notes (o.map fun p => (p.task.e, m₀.view p.store))) :
    ∃ p k, o = some p ∧ y = .key k ∧ Reports m₀ p k := by
  cases o with
  | none => cases h
  | some p =>
    by_cases e : p.task.e = .keygen
    · simp only [Option.map_some, e, notes] at h
      split at h
      · rename_i k; exact ⟨p, _, rfl, List.mem_singleton.1 h, e, k.choose_spec⟩
      · cases h
    · simp only [Option.map_some] at h
      generalize p.task.e = z at *
      cases z <;> first | exact absurd rfl e | cases h

structure Good (g : Config (scheme m₀ m W verify)) (t : Track m₀ m W verify) (w : World σ) : Prop where
  log : t.log = g.log
  bad : ∀ i, g.log.Corrupt i ↔ i.2 ∈ (W i.1).bad
  keys : g.shared.keys = w.ek
  keys' : t.keys = w.ek
  secret : ∀ i, (g.state i).secret = w.secret i
  files : ∀ i, (g.state i).files = w.files.filter (·.1 = i)
  written : ∀ p n, (p, n) ∈ g.shared.written ↔ ∃ s, (p, n, s) ∈ w.files
  count : t.count = w.procs.length
  shown : ∀ i h, (t.procs i h).map (·.2) = ((g.state i).procs h).map fun p => (p.task.e, m₀.view p.store)
  place : ∀ i h x, t.procs i h = some x → w.procs[x.1]? = (g.state i).procs h
  who : ∀ i h p, (g.state i).procs h = some p → p.who = i ∧ ∃ c, g.log.Started i h c
  apart : ∀ i h x j h' y, t.procs i h = some x → t.procs j h' = some y → x.1 = y.1 → i = j ∧ h = h'
  once : ∀ i n c c', g.log.Started i n c → g.log.Started i n c' → c = c'
  noted : ∀ i n k, g.log.Noted i n (.key k) → (∃ p, (g.state i).procs n = some p ∧ Reports m₀ p k) ∨ ∃ r, g.log.Started i n (.sign r)
  coins : ∀ p ∈ w.procs, ∃ n c o, g.log.Started p.who n c ∧ coins (move (.inl c)).1 = some o ∧ p.task.coins = o.nat
  fresh : (w.procs.map fun p => (p.who, p.task.coins)).Nodup
  said : ∀ p ∈ w.procs, p.said <+: p.calls
  begun : ∀ y ∈ w.begun, y.1.2 ∈ y.2.1 → (g.state y.1).misnamed ∨ ∃ n r, g.log.Started y.1 n (.sign r) ∧
    r.share = ⟨r.share.key, com (plain W) y.1.1⟩ ∧ Octets.nat r.share.key = y.2.2.1 ∧ Octets.nat r.msg = y.2.2.2

/-- The state of the common game after party i answered x with a, on its world u. -/
def after (g : Config (scheme m₀ m W verify)) (i : Id) (run : ℕ) (x : Input Ξ) (a : Ans) (u : World σ) : Config (scheme m₀ m W verify) :=
  ⟨g.log.add (.step i run x a (notes (u.procs.getLast?.map fun p => (p.task.e, m₀.view p.store)))),
    update g.state i ⟨u.secret i, u.files.filter (·.1 = i), update (g.state i).procs (handle run (move x).1) u.procs.getLast?,
      (g.state i).misnamed ∨ ∃ r, x = .inl (.sign r) ∧ ∃ y ∈ u.begun, y.2.2.1 ≠ Octets.nat r.share.key⟩,
    ⟨update g.shared.keys i (u.ek i), ((u.files.filter (·.1 = i)).map (·.2.1)).map (i, ·) ++ g.shared.written⟩⟩

variable {g : Config (scheme m₀ m W verify)} {t : Track m₀ m W verify} {w : World σ} {i : Id} {run : ℕ} {x : Input Ξ}

theorem fits_own {V} (h : Fits V i run x) : Own i (move x).1 := by
  unfold Fits at h; split at h <;> simp only [move, Own] <;> try first | exact h.1 | trivial
  rename_i c _; cases c <;> first | exact h | (rename_i e _ _ _ _ _; cases e <;> exact h.elim) | skip
  rename_i e _ _ _ _ _; cases e <;> first | exact h | exact h.elim
/-- A move that is no call comes with a command; a call comes as a message of its run, or as begin with a command to sign. -/
theorem fits_call {V} (h : Fits V i run x) : (¬ isCall (move x).1 ∧ (∃ c, x = .inl c) ∧ handle run (move x).1 = run) ∨
    (∃ n e a b, (move x).1 = .call n e a b ∧ handle run (move x).1 = n ∧ (n = run ∧ e ≠ .begin ∧ ¬ x.isLeft ∨
      ∃ r, x = .inl (.sign r) ∧ r.share.com = com V i.1 ∧ r.msg = b)) := by
  unfold Fits at h; split at h
  iterate 3 exact .inl ⟨id, ⟨_, rfl⟩, rfl⟩
  · exact .inr ⟨_, _, _, _, rfl, rfl, .inr ⟨_, rfl, h⟩⟩
  · rename_i c _; cases c <;> first | exact h.elim | exact .inl ⟨id, ⟨_, rfl⟩, rfl⟩
  · exact .inr ⟨_, _, _, _, rfl, rfl, .inl ⟨h.1, h.2, by simp⟩⟩
  · exact h.elim

theorem Good.near (h : Good g t w) (f : Fits (plain W) i run x) (new : x.isLeft → ∀ c, ¬ g.log.Started i run c) :
    Near W i (move x).1 (((t.procs i (handle run (move x).1)).map (·.1)).getD t.count)
      ((g.state i).world i g.shared (handle run (move x).1)) w := by
  refine ⟨h.keys, h.secret i, fun e d inp => ?_, fun _ => ?_, fun k => ?_, rfl⟩
  · have c (d) : ((g.state i).world i g.shared (handle run (move x).1)).comDescr (plain W) d = w.comDescr W d := by
      simp only [World.comDescr, Party.world, h.keys]; rfl
    have a : ((((g.state i).world i g.shared (handle run (move x).1)).files.filter fun x => x.2.1.take 64 = inp.take 64).find? (·.1 = i)) =
        (w.files.filter fun x => x.2.1.take 64 = inp.take 64).find? (·.1 = i) := by
      simp only [Party.world, h.files, List.filter_append, List.find?_append, List.find?_filter]
      rw [List.find?_eq_none (l := List.map _ _) |>.2 (by simp; aesop), Option.or_none]
      congr 1; funext y; by_cases y.1 = i <;> simp [*]
    have b : (((g.state i).world i g.shared (handle run (move x).1)).files.filter fun x => x.2.1.take 64 = inp.take 64) = [] ↔
        (w.files.filter fun x => x.2.1.take 64 = inp.take 64) = [] := by
      simp only [Party.world, h.files, List.filter_eq_nil_iff, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq]
      refine ⟨fun k ⟨p, n, s⟩ y => ?_, fun k y => ?_⟩
      · by_cases e : p = i
        · exact k _ (.inl ⟨y, e⟩)
        · exact k (p, n, []) (.inr ⟨(p, n), ⟨(h.written p n).2 ⟨s, y⟩, by simpa using e⟩, rfl⟩)
      · rintro (⟨y, -⟩ | ⟨⟨p, n⟩, ⟨y, -⟩, rfl⟩)
        · exact k _ y
        · obtain ⟨s, y⟩ := (h.written p n).1 y; exact k (p, n, s) y
    simp only [World.input, a, b, c]
  · have s := h.shown i (handle run (move x).1)
    cases e : t.procs i (handle run (move x).1) with
    | none =>
      rw [e] at s
      have : (g.state i).procs (handle run (move x).1) = none := by simpa using s.symm
      simp [Party.world, this, h.count]
    | some y =>
      have := h.place i _ y e
      simp only [Option.map_some, Option.getD_some, this, Party.world, true_and]
      exact fun p k => (h.who i _ p k).1
  · rcases fits_call f with ⟨-, ⟨c, rfl⟩, e⟩ | ⟨n, e, a, b, k', -⟩
    · rw [e]
      cases e : (g.state i).procs run with
      | none => simp [Party.world, e]
      | some p => obtain ⟨c, k⟩ := (h.who i run p e).2; exact absurd k (new rfl c)
    · rw [k'] at k; exact absurd trivial k

end Bridge
