import Graupel.Moves.Quantum.Proof.KeyLinkBase
/-! # What a call changes in the capsules and the pair keys of the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Link
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : Val L kem} {v : Vault L kem} {l : List (Mark L kem.CT)}
  {x : Door L kem} {s : Seat L} {ek : Seat L → kem.EK} {h : Label L kem.CT} {κ : Key}

/-! ## Marks -/
theorem two {P} {e e' : Mark L kem.CT} (c : ¬ Ever l P) (m : e ∈ l) (m' : e' ∈ l) (o : ∀ t, e' ∈ t → P t e) (o' : ∀ t, e ∈ t → P t e') : e = e' := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [ever_cons, not_or] at c
    rcases List.mem_cons.1 m with p | m <;> rcases List.mem_cons.1 m' with p' | m'
    exacts [p.trans p'.symm, absurd (p ▸ o l m') c.1, absurd (p' ▸ o' l m) c.1, ih c.2 m m']
theorem bad_twice {c k a b} {t : List (Mark L kem.CT)} (o : (∃ k' a' b', .event (.wrapped c k' a' b' true) ∈ t) ∨ .opened b c ∈ t) :
    Steady.Bad t (.event (.wrapped c k a b true)) (decide (4 < 3)) := by
  refine ⟨fun z => z.2, .inr (.inl (.inr (.inl ?_)))⟩
  rcases o with ⟨k', a', b', o⟩ | o
  exacts [⟨c, k, a, b, k', a', b', rfl, .inl o⟩, ⟨c, k, a, b, k, a, b, rfl, .inr o⟩]
/-- A capsule is made once for honest machines. -/
theorem one_wrap (c : ¬ Spoilt 4 l) {ct k k' a a' b b'} (m : .event (.wrapped ct k a b true) ∈ l) (m' : .event (.wrapped ct k' a' b' true) ∈ l) :
    a = a' := by
  cases two c m m' (fun _ i => bad_twice (.inl ⟨_, _, _, i⟩)) fun _ i => bad_twice (.inl ⟨_, _, _, i⟩); rfl
theorem even (c : ¬ Spoilt 4 l) : .odd ∉ l := fun m =>
  let ⟨p, t, e⟩ := List.append_of_mem m; c ⟨_, t, ⟨p, e.symm⟩, fun z => z.2, .inl (.inl rfl)⟩
theorem Spoilt.suffix {i} {t : List (Mark L kem.CT)} (c : ¬ Spoilt i l) (m : t <:+ l) : ¬ Spoilt i t := fun ⟨e, t', j, p⟩ => c ⟨e, t', j.trans m, p⟩
theorem got_some {c k a} (m : .wrapped c k a s true ∈ v.log) : ∃ h, v.label s (.got c) = some h :=
  Option.ne_none_iff_exists'.1 fun z => by simpa using List.findSome?_eq_none_iff.1 z _ m
/-- Only the forming of a pair key reads an input on both capsules under a hidden name. -/
theorem news_pair {p q tid lo hi} (m : .used h κ (.pair p q tid lo hi) true ∈ news F g x v) : ∃ s ek r me k tid' got y,
    x = .key s ek (.link r me k tid' got) ∧ (v.ring s).sent r k = some y ∧ v.Hidden h ∧
    (v.label s (.sent r k y.1) = some h ∧ .pair p q tid lo hi = half me k tid' y.1 got me k ∨
      v.label s (.got got) = some h ∧ .pair p q tid lo hi = half me k tid' y.1 got k me) := by
  rcases x with ⟨s, ek, c⟩ | _ | ⟨s, _⟩ | _ | _
  · rw [news_key] at m
    rcases List.mem_append.1 m with m | m
    · cases c <;> simp [closing] at m
    obtain ⟨ρ, i, m⟩ := List.mem_flatMap.1 m
    rcases mem_marks m with ⟨e, -⟩ | ⟨h', j, ⟨e, o, -⟩ | ⟨e, -⟩⟩
    · cases e
    swap; · simp at e
    obtain ⟨rfl, -, e, -⟩ := Event.used.inj e
    rcases c with _ | _ | _ | ⟨r, me, k, tid', got⟩ | _ | _ | _ | _ <;> simp only [reads] at i
    case link =>
      cases z : (v.ring s).sent r k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at i
      rcases i with rfl | rfl
      exacts [⟨_, _, _, _, _, _, _, _, rfl, z, o, .inr ⟨j, e⟩⟩, ⟨_, _, _, _, _, _, _, _, rfl, z, o, .inl ⟨j, e⟩⟩]
    case keep =>
      rcases List.mem_cons.1 i with rfl | i
      · cases e
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 i; cases e
    all_goals obtain rfl := List.mem_singleton.1 i; cases e
  · cases List.mem_singleton.1 m
  · simp only [news] at m; cases z : v.origin s <;> simp [z] at m
  all_goals cases m
theorem news_wrapped {c a b t} (m : .wrapped c κ a b t ∈ news F g x v) : ∃ ek r me fresh k tid, x = .key a ek (.send r me fresh k tid b) ∧
    c = (capsule g v a ek me fresh k tid b).1 ∧ t = decide (b ∉ v.fallen) := by
  rcases x with ⟨s, ek, y⟩ | _ | ⟨s, _⟩ | _ | _
  · rw [news_key] at m
    rcases List.mem_append.1 m with m | m
    · cases y <;> simp only [closing, List.mem_singleton, List.not_mem_nil] at m <;> cases m
      exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
    · obtain ⟨ρ, -, m⟩ := List.mem_flatMap.1 m
      rcases mem_marks m with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> cases e
  · cases List.mem_singleton.1 m
  · simp only [news] at m; cases z : v.origin s <;> simp [z] at m
  all_goals cases m
theorem added_aimed {a r me k tid d} (m : .aimed a r me k tid d ∈ added F g x (v, l)) : ∃ ek fresh, x = .key a ek (.send r me fresh k tid d) := by
  simp only [added, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at m
  rcases m with m | m
  · rcases mem_noted F m with ⟨_, _, -, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, -, _, ⟨⟩⟩ | z; exact z.1.elim
  · obtain ⟨_, _, _, rfl, z | ⟨_, _, _, _, _, _, rfl, z⟩⟩ := mem_warned m <;> cases z
    exact ⟨_, _, rfl⟩
theorem warned_suffix : warned l v x ++ l <:+ added F g x (v, l) ++ l := by
  rw [added, List.append_assoc]; exact List.suffix_append ..

/-! ## The fields of the stores -/
/-- The places of capsules and pair keys stay, but the one that P marks. -/
def Stays (P : Seat L → ℕ → Number → Prop) (v v' : Vault L kem) : Prop := ∀ a r k, ¬ P a r k → (v'.ring a).sent r k = (v.ring a).sent r k ∧
  (v'.ring a).made r k = (v.ring a).made r k ∧ v'.dest a r k = v.dest a r k ∧ v'.link a r k = v.link a r k
theorem still (a : ∀ s ek r me fresh k tid d, x ≠ .key s ek (.send r me fresh k tid d))
    (b : ∀ s ek r me k tid got, x = .key s ek (.link r me k tid got) → (v.ring s).sent r k = none) (c : ∀ keys, x = .pick keys → v.ring = v.start) :
    Stays (fun _ _ _ => False) v (turn F g x v).2 := by
  intro a' r k _
  rcases x with ⟨s, ek, y⟩ | _ | _ | _ | keys <;> try exact ⟨rfl, rfl, rfl, rfl⟩
  swap; · rw [c keys rfl]; exact ⟨rfl, rfl, rfl, rfl⟩
  have ring (z : (ringed F g v s ek y).sent = (v.ring s).sent ∧ (ringed F g v s ek y).made = (v.ring s).made) :
      ((turn F g (.key s ek y) v).2.ring a').sent r k = (v.ring a').sent r k ∧ ((turn F g (.key s ek y) v).2.ring a').made r k = (v.ring a').made r k := by
    rw [(turn_key ..).2.2.2.2]
    by_cases e : a' = s
    · subst e; rw [update_self, z.1, z.2]; exact ⟨rfl, rfl⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl⟩
  rcases y with _ | _ | _ | ⟨r', me, k', tid, got⟩ | _ | _ | _ | _
  case send => exact absurd rfl (a _ _ _ _ _ _ _ _)
  case link =>
    have z := b _ _ _ _ _ _ _ rfl
    refine and_assoc.1 ⟨ring (by simp only [ringed, z]; exact ⟨rfl, rfl⟩), ?_⟩
    simp only [turn, Vault.after, z]; exact ⟨rfl, rfl⟩
  all_goals exact and_assoc.1 ⟨ring ⟨rfl, rfl⟩, rfl, rfl⟩
theorem sending {r me fresh k tid d} : let v' := (turn F g (.key s ek (.send r me fresh k tid d)) v).2
    Stays (fun a r' k' => (a, r', k') = (s, r, k)) v v' ∧ (v'.ring s).sent r k = some (capsule g v s ek me fresh k tid d) ∧
    (v'.ring s).made r k = (v.ring s).made r k ∧ v'.dest s r k = (if d ∈ v.fallen then none else some d) ∧ v'.link s r k = v.link s r k := by
  refine ⟨fun a r' k' n => ?_, ?_⟩
  · by_cases e : a = s
    · subst e
      have n : (r', k') ≠ (r, k) := fun z => n (congrArg (a, ·) z)
      simp only [turn, Vault.after, update_self, ringed, Rare.put_ne n]; exact ⟨trivial, trivial, trivial, rfl⟩
    · simp only [turn, Vault.after, update_of_ne e]; exact ⟨rfl, rfl, trivial, rfl⟩
  · simp only [turn, Vault.after, update_self, ringed, Reshare.put]; exact ⟨trivial, trivial, trivial, rfl⟩
theorem linking {r me k tid got y} (z : (v.ring s).sent r k = some y) : let v' := (turn F g (.key s ek (.link r me k tid got)) v).2
    Stays (fun a r' k' => (a, r', k') = (s, r, k)) v v' ∧ (v'.ring s).sent r k = none ∧
    (v'.ring s).made r k = xor (peek g v s (.sent r k y.1) y.2 (half me k tid y.1 got me k))
      (peek g v s (.got got) (opened .own v s r me k tid got y) (half me k tid y.1 got k me)) ∧
    v'.link s r k = (v.dest s r k).elim (v.link s r k) (fun d => some (if me < k then .link tid y.1 got s d else .link tid got y.1 d s)) ∧
    .opened s got ∈ added F g (.key s ek (.link r me k tid got)) (v, l) ∧
    v'.log = marks v s (.got got) (opened .own v s r me k tid got y) (half me k tid y.1 got k me) ++
      marks v s (.sent r k y.1) y.2 (half me k tid y.1 got me k) ++ v.log := by
  intro v'
  have ring : v'.ring = _ := (turn_key F g v s ek (.link r me k tid got)).2.2.2.2
  refine ⟨fun a r' k' n => ?_, ?_, ?_, ?_, by simp [added, noted, z], (turn_log ..).trans (by simp only [news, logged, z]; rfl)⟩
  · by_cases e : a = s
    · subst e
      have n : (r', k') ≠ (r, k) := fun z => n (congrArg (a, ·) z)
      rw [ring, update_self]
      simp only [v', turn, Vault.after, ringed, z, Option.elim, Rare.put_ne n, true_and]
      split; exacts [⟨rfl, by simp only [update_self, Rare.put_ne n]⟩, ⟨rfl, rfl⟩]
    · rw [ring, update_of_ne e]
      simp only [v', turn, Vault.after, true_and]
      split; exacts [⟨rfl, by simp only [update_of_ne e]⟩, ⟨rfl, rfl⟩]
  · rw [ring, update_self]; simp only [ringed, z, Option.elim, Reshare.put, update_self]
  · rw [ring, update_self]; simp only [ringed, z, Option.elim, Reshare.put, update_self]
  · simp only [v', turn, Vault.after, z]
    cases v.dest s r k
    · rfl
    · simp only [Option.bind_some, Option.map_some, update_self, Reshare.put, Option.elim]
end Graupel.Reshare.Moves.Named.Link
