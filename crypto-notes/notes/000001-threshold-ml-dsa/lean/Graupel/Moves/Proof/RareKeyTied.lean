import Graupel.Moves.Proof.RareKeyGhost
/-! # The notes along a run -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (g : Table L kem) {κ : Pairs L kem} {Q M : ℕ} {ρ : Room L}
  {s : St L kem} {γ : Ghost L kem} {x : Door L kem} {v : Vault L kem} {h : Label L kem.CT} {z : Aim L kem}

theorem Tied.start (κ : Pairs L kem) (f q m n) : Tied (128 * m) (.first L q m n) (start κ f, []) (Cells.first, []) := by
  have held (a : Seat L) (j : Party) (o : a.1 = 0) : Names (kem := kem) (.inl (.inr (min a.2 j, max a.2 j)))
      (if j = a.2 then .coin a none else .pair a.1 none (min a.2 j) (max a.2 j)) := by
    obtain ⟨_, i⟩ := a
    cases o
    by_cases e : j = i
    · simp [Names, e]
    · have : min i j ≠ max i j := fun u => e (by rcases le_total i j with p | p <;> simp_all)
      simp [Names, e, this]
  refine ⟨rfl, fun a u z m => ?_, fun _ _ _ _ n => absurd rfl n, fun _ a u h i _ n p => ?_, fun _ _ i => by simp at i, nofun,
    fun _ _ _ _ _ _ _ _ i => by simp at i, by simp [Room.first]⟩
  · rcases u with _ | j | _ | _ | _ <;> simp only [Cells.first] at m
    · cases List.mem_singleton.1 m; exact .inr ⟨_, rfl, rfl⟩
    · split at m
      · cases List.mem_singleton.1 m; exact .inr ⟨_, rfl, held a j ‹_›⟩
      · exact .inl ⟨j, rfl, ‹_›⟩
    all_goals cases m
  · rcases u with _ | j | _ | _ | _ <;> try cases i
    · exact ⟨_, rfl, nofun⟩
    · exact ⟨_, by simp only [Cells.first]; rw [if_pos (not_not.1 (p j rfl))]; rfl, fun _ _ _ _ _ _ _ _ u => by cases u⟩

namespace Tie
theorem suffix_split {α : Type} {a : α} {t P W : List α} (i : a :: t <:+ P ++ W) : a :: t <:+ W ∨ a ∈ P ∧ W <:+ t ∧ ∀ b ∈ t, b ∈ P ∨ b ∈ W := by
  induction P with
  | nil => exact .inl i
  | cons b P ih =>
    rcases List.suffix_cons_iff.1 i with e | i
    · cases e; exact .inr ⟨List.mem_cons_self, List.suffix_append .., fun _ m => (List.mem_append.1 m).imp_left (List.mem_cons_of_mem _)⟩
    · exact (ih i).imp_right fun o => ⟨List.mem_cons_of_mem _ o.1, o.2.1, fun _ m => (o.2.2 _ m).imp_left (List.mem_cons_of_mem _)⟩
theorem unsealed (a : Names z h) : ¬ Sealed h := by
  unfold Names at a
  split at a
  · subst a; exact id
  · subst a; split <;> exact id
  · obtain ⟨_, rfl⟩ := a; exact id
  · subst a; split <;> exact id
  · rw [a.1]; exact id
  · exact a.elim
theorem sealed {a u} (i : v.label a u = some h) (n : ¬ Sealed h) : u = .hk ∨ (∃ j, u = .held j) ∨ ∃ r k, u = .made r k := by
  rcases u with _ | _ | _ | _ | _
  · exact .inl rfl
  · exact .inr (.inl ⟨_, rfl⟩)
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 i; exact absurd trivial n
  · obtain ⟨_, _, rfl, -⟩ := got_spec i; exact absurd trivial n
  · exact .inr (.inr ⟨_, _, rfl⟩)
theorem mem_part {a u y h'} (m : z ∈ part v a u y h') : ∃ h, h' = some h ∧ Names z h := of_decide_eq_true (List.mem_filter.1 m).2
theorem part_eq {a u y h'} (i : v.label a u = some h) (o : v.Hidden h) (n : Names (.inr (place v.Inner h y).1) h') :
    part v a u y (some h') = [.inr (place v.Inner h y).1] := by simp [part, i, o, Option.filter, n]
theorem held_hidden {a j} (i : v.label a (.held j) = some h) (o : v.Hidden h) : a ∉ v.fallen ∧ (a.1, j) ∉ v.fallen := by
  simp only [Vault.label, Option.some.injEq] at i
  subst i
  split at o
  · rename_i e; exact ⟨o.1, e ▸ o.1⟩
  · rcases le_total a.2 j with p | p <;> simp only [Vault.Hidden, Label.ends, min_eq_left, max_eq_right, min_eq_right, max_eq_left, p] at o
    exacts [o, o.symm]
theorem aimed_mono {l l' : List (Mark L kem.CT)} (a : Aimed l z) (i : ∀ s r me k tid d, .aimed s r me k tid d ∈ l → .aimed s r me k tid d ∈ l') :
    Aimed l' z := fun c b b' m n tid lo hi e => (a c b b' m n tid lo hi e).imp fun _ => i _ _ _ _ _ _
theorem turn_origin (a) : (turn F g .own x v).2.origin a = v.origin a ∨ ∃ ek r rid h share N, x = .key a ek (.keep r rid h share N) := by
  rcases x with ⟨c, _, y⟩ | _ | _ | _ | _ <;> try exact .inl rfl
  cases y <;> simp only [turn, Vault.after] <;> try exact .inl rfl
  · split <;> exact .inl rfl
  · by_cases e : a = c
    · subst e; exact .inr ⟨_, _, _, _, _, _, rfl⟩
    · exact .inl (update_of_ne e ..)
theorem turn_link (a r k) : (turn F g .own x v).2.link a r k = v.link a r k ∨ ∃ ek me tid got y, x = .key a ek (.link r me k tid got) ∧
    (v.ring a).sent r k = some y := by
  rcases x with ⟨c, ek, y⟩ | _ | _ | _ | _ <;> try exact .inl rfl
  rcases y with _ | _ | _ | ⟨r', me, k', tid, got⟩ | _ | _ | _ | _ <;> simp only [turn, Vault.after] <;> try exact .inl rfl
  split
  swap; · exact .inl rfl
  rename_i o
  obtain ⟨y, o, -⟩ := Option.bind_eq_some_iff.1 o
  by_cases e : a = c
  swap; · exact .inl (by simp only [update_of_ne e])
  subst e
  by_cases e : (r, k) = (r', k')
  · cases e; exact .inr ⟨_, _, _, _, y, rfl, o⟩
  · exact .inl (by simp only [update_self, put_ne e])
/-- The values at a place stay, with its name, or the call writes this place. -/
theorem after_cases (c : Cells L kem) (a u) (v') (e : v' = (turn F g .own x v).2) :
    c.after v v' x a u = c a u ∧ (∀ j, u = .held j → v'.origin a = v.origin a) ∧ (∀ r k, u = .made r k → v'.link a r k = v.link a r k) ∨
    (∃ ek r me k tid got y, x = .key a ek (.link r me k tid got) ∧ u = .made r k ∧ (v.ring a).sent r k = some y ∧ c.after v v' x a u =
      part v a (.sent r k y.1) (half me k tid y.1 got me k) (v'.link a r k) ++ part v a (.got got) (half me k tid y.1 got k me) (v'.link a r k)) ∨
    (∃ ek r rid handle share N j, x = .key a ek (.keep r rid handle share N) ∧ u = .held j ∧ c.after v v' x a u =
      if j = a.2 then part v a .hk (.coinKey 0 0) (v'.label a (.held j))
      else part v a (.made r (newNo j)) (.stored rid (min a.2 j) (max a.2 j)) (v'.label a (.held j))) ∨
    ∃ j, u = .held j ∧ ¬ (a ∈ v.fallen ↔ (a.1, j) ∈ v.fallen) ∧ c.after v v' x a u = [] := by
  subst e
  have o (n : ∀ ek r rid h share N j, x = .key a ek (.keep r rid h share N) → u ≠ .held j) (j) (e : u = .held j) :
      (turn F g .own x v).2.origin a = v.origin a := (turn_origin F g a).resolve_right fun ⟨_, _, _, _, _, _, z⟩ => n _ _ _ _ _ _ _ z e
  have l (n : ∀ ek r me k tid got y, x = .key a ek (.link r me k tid got) → (v.ring a).sent r k = some y → u ≠ .made r k) (r k)
      (e : u = .made r k) : (turn F g .own x v).2.link a r k = v.link a r k :=
    (turn_link F g a r k).resolve_right fun ⟨_, _, _, _, _, z, z'⟩ => n _ _ _ _ _ _ _ z z' e
  rcases x with ⟨b, ek, y⟩ | _ | _ | _ | _ <;> try exact .inl ⟨rfl, o nofun, l nofun⟩
  · rcases y with _ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | ⟨r, rid, handle, share, N⟩ <;> try exact .inl ⟨rfl, o nofun, l nofun⟩
    · rcases z : (v.ring b).sent r k with _ | y
      · exact .inl ⟨by simp only [Cells.after, z, Option.elim], o nofun, l fun _ _ _ _ _ _ _ p q => by cases p; cases z.symm.trans q⟩
      by_cases e : a = b ∧ u = .made r k
      · obtain ⟨rfl, rfl⟩ := e
        exact .inr (.inl ⟨_, _, _, _, _, _, y, rfl, rfl, z, by simp only [Cells.after, z, Option.elim, update_self]⟩)
      refine .inl ⟨?_, o nofun, l fun _ _ _ _ _ _ _ p _ q => by cases p; exact e ⟨rfl, q⟩⟩
      simp only [Cells.after, z, Option.elim]
      by_cases e' : a = b
      · subst e'; rw [update_self, update_of_ne fun p => e ⟨rfl, p⟩]
      · rw [update_of_ne e']
    · by_cases e : a = b
      swap; · exact .inl ⟨by simp only [Cells.after, update_of_ne e], o fun _ _ _ _ _ _ _ p => by cases p; exact absurd rfl e, l nofun⟩
      subst e
      rcases u with _ | j | _ | _ | _
      case held => exact .inr (.inr (.inl ⟨_, _, _, _, _, _, j, rfl, rfl, by simp only [Cells.after, update_self]⟩))
      all_goals exact .inl ⟨by simp only [Cells.after, update_self], nofun, l nofun⟩
  · rcases u with _ | j | _ | _ | _ <;> try exact .inl ⟨rfl, o nofun, l nofun⟩
    by_cases e : a.1 = 0 ∧ ¬ (a ∈ v.fallen ↔ (0, j) ∈ v.fallen)
    · exact .inr (.inr (.inr ⟨j, rfl, e.1 ▸ e.2, if_pos e⟩))
    · exact .inl ⟨if_neg e, o nofun, l nofun⟩
theorem label_same {v' : Vault L kem} {a u} (n : u = .hk ∨ (∃ j, u = .held j) ∨ ∃ r k, u = .made r k)
    (o : ∀ j, u = .held j → v'.origin a = v.origin a) (l : ∀ r k, u = .made r k → v'.link a r k = v.link a r k) :
    v'.label a u = v.label a u := by
  rcases n with rfl | ⟨j, rfl⟩ | ⟨r, k, rfl⟩
  exacts [rfl, by simp only [Vault.label, o j rfl], l r k rfl]
theorem even {b ek y} (o : .odd ∉ warned s.2 s.1 (.key b ek y)) : ¬ Odd s.2 s.1 b y := fun p => o (by simp [warned, p])
/-- A new read under a hidden key whose name is of this class. -/
theorem used_news {k y} (m : .used h k y true ∈ news F g .own x v) : (∃ a, h = .hk a ∧ Coined y) ∨ ∃ b ek c r, x = .key b ek c ∧
    r ∈ reads F g .own v b c ∧ v.label b r.1 = some h ∧ v.Hidden h ∧ y = r.2.2 := by
  rcases x with ⟨b, ek, c⟩ | _ | ⟨b, _⟩ | _ | _
  · rw [news_key] at m
    rcases List.mem_append.1 m with m | m
    · cases c <;> simp [closing] at m
    obtain ⟨r, i, m⟩ := List.mem_flatMap.1 m
    rcases mem_marks m with ⟨e, -⟩ | ⟨h', j, ⟨e, p, -⟩ | ⟨e, -⟩⟩ <;> cases e
    exact .inr ⟨b, ek, c, r, rfl, i, j, p, rfl⟩
  · cases List.mem_singleton.1 m
  · simp only [news] at m
    cases z : v.origin b <;> simp only [z, Option.elim, List.mem_singleton, List.not_mem_nil] at m
    cases m; exact .inl ⟨_, rfl, trivial⟩
  all_goals cases m
theorem read_place {l b c r} (m : r ∈ reads F g .own v b c) (i : v.label b r.1 = some h) (n : ¬ Sealed h) (p : ¬ Odd l v b c) :
    placeOf b c r.2.2 = r.1 ∧ ∀ j, r.1 = .held j → ¬ v.Stray b j := by
  have coin {me j} (e : coinAt (kem := kem) b me = .held j) : me.val < 128 ∧ j = b.2 := by
    unfold coinAt at e; split at e <;> cases e; exact ⟨‹_›, rfl⟩
  rcases c with _ | _ | _ | ⟨r', me, k, tid, got⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [reads] at m
  case link =>
    cases z : (v.ring b).sent r' k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> rcases sealed i n with e | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
  case keep =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨rfl, nofun⟩
    obtain ⟨j, q, rfl⟩ := List.mem_map.1 m
    have q : j ≠ b.2 := by simpa using q
    refine ⟨?_, nofun⟩
    rcases le_total b.2 j with e | e <;> simp [placeOf, readAt, e, q]
  case draw => cases List.mem_singleton.1 m; exact ⟨rfl, fun j e q => p ⟨(coin e).1, (coin e).2 ▸ q⟩⟩
  case send => cases List.mem_singleton.1 m; exact ⟨rfl, fun j e q => p (.inl ⟨(coin e).1, (coin e).2 ▸ q⟩)⟩
  all_goals cases List.mem_singleton.1 m; exact ⟨rfl, fun j e => by cases e <;> exact p⟩
theorem event_added {e} (m : .event e ∈ added F g x s) : e ∈ news F g .own x s.1 := events_added F g (x := x) (s := s) ▸ mem_events.2 m
theorem coin_news (a : Sane κ Q ρ s) {b o k y} (m : .used (.coin b (some o)) k y true ∈ news F g .own x s.1) :
    (s.1.origin b).map (·.1) = some o := by
  rcases used_news F g m with ⟨_, e, -⟩ | ⟨c, _, _, r, -, -, i, -⟩
  · cases e
  rcases sealed i id with e | ⟨j, e⟩ | ⟨_, _, e⟩ <;> rw [e] at i
  · cases i
  · simp only [Vault.label, Option.some.injEq] at i
    split at i
    · obtain ⟨rfl, e⟩ := Label.coin.inj i; exact e
    · cases i
  · obtain ⟨_, _, _, _, e | e⟩ := a.link _ _ _ _ i <;> cases e
theorem claims_added : (added F g x s).countP (fun e => (claim e).isSome) ≤ if x.asks then 0 else 128 := by
  have a (l : List (Mark L kem.CT)) : l.countP (fun e => (claim e).isSome) = (events l).countP fun e => (claim (.event e)).isSome := by
    induction l with
    | nil => rfl
    | cons e l ih => cases e <;> simp [events, List.countP_cons, claim] at ih ⊢ <;> exact ih
  rw [a, events_added]
  rcases x with ⟨b, ek, y⟩ | _ | _ | _ | _
  · have p (r : Read kem) : (marks s.1 b r.1 r.2.1 r.2.2).countP (fun e => (claim (.event e)).isSome) ≤ 1 := by
      unfold marks; (repeat' split) <;> first | exact Nat.zero_le _ | exact List.countP_le_length
    have q (l : List (Read kem)) : (l.flatMap fun r => marks s.1 b r.1 r.2.1 r.2.2).countP (fun e => (claim (.event e)).isSome) ≤ l.length := by
      induction l with
      | nil => rfl
      | cons r l ih => rw [List.flatMap_cons, List.countP_append, List.length_cons]; have := p r; omega
    have c : (closing g .own s.1 b ek y).countP (fun e => (claim (.event e)).isSome) = 0 := by cases y <;> rfl
    rw [news_key, List.countP_append, c, zero_add]
    exact (q _).trans (reads_length ..)
  · exact le_rfl
  · refine List.countP_le_length.trans ?_
    simp only [news]; cases s.1.origin _ <;> simp [Door.asks]
  all_goals exact Nat.zero_le _
end Tie
open Tie
theorem Tied.step (a : Sane κ Q ρ s) (b : Tied M ρ s γ) {x : Door L kem} (o : ρ.Lets x) :
    Tied M (ρ.next x) (track F noting g x (s, γ)).2.1 (track F noting g x (s, γ)).2.2 := by
  rw [track_noting]
  have up {e} (m : e ∈ s.2) : e ∈ added F g x s ++ s.2 := List.mem_append_right _ m
  have wa {e} (m : e ∈ warned s.2 s.1 x) : e ∈ added F g x s ++ s.2 := List.mem_append_left _ (List.mem_append_right _ m)
  refine ⟨?_, fun c u z m => ?_, fun n c r k i => ?_, fun n c u h i p q t => ?_, fun e t i n y j => ?_, fun n c d k y m => ?_,
    fun t c d d' k k' y y' i n m => ?_, ?_⟩ <;> dsimp only [Rare.step] at *
  · simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', List.filter_append, b.marks]
  · rcases after_cases F g (x := x) (v := s.1) γ.1 c u _ rfl with ⟨e, p, q⟩ | ⟨_, _, _, _, _, _, _, -, rfl, -, e⟩ | ⟨_, _, _, _, _, _, j, -, rfl, e⟩ | ⟨_, -, -, e⟩ <;>
      rw [e] at m
    · refine (b.named c u z m).imp (fun ⟨j, e, i⟩ => ⟨j, e, by rwa [Vault.Stray, p j e]⟩) fun ⟨h, i, n⟩ => ⟨h, ?_, n⟩
      rw [label_same (sealed i (unsealed n)) p q, i]
    · exact .inr ((List.mem_append.1 m).elim mem_part mem_part)
    · split at m <;> exact .inr (mem_part m)
    · cases m
  · rcases turn_link F g (x := x) (v := s.1) c r k with e | ⟨_, _, _, _, y, rfl, e⟩
    swap
    · obtain ⟨me, tid, d, j, -⟩ := a.sent _ _ _ _ e
      exact ⟨by simp [(turn_key ..).2.2.2.2, ringed, e, put], me, tid, d, up j⟩
    obtain ⟨p, me, tid, d, j⟩ := b.once (fun m => n (up m)) c r k (e ▸ i)
    refine ⟨?_, me, tid, d, up j⟩
    rcases x with ⟨c', ek, y⟩ | _ | _ | _ | _ <;> try exact p
    swap; · exact congrFun₂ (a.first c).2.2.1 r k
    rw [(turn_key ..).2.2.2.2]
    by_cases e : c = c'
    swap; · rwa [update_of_ne e]
    subst e
    rw [update_self]
    rcases y with _ | _ | ⟨r', me', _, k', tid', d'⟩ | ⟨r', _, k', _, _⟩ | _ | _ | _ | _ <;> try exact p
    · refine (put_ne fun e => even (fun m => n (wa m)) ?_).trans p
      cases e; exact .inr (.inr (.inr ⟨_, _, _, _, _, _, j, .inl rfl⟩))
    · simp only [ringed]
      cases (s.1.ring c).sent r' k'; · exact p
      by_cases e : (r, k) = (r', k')
      · cases e; simp [put]
      · exact (put_ne e).trans p
  · have hid {h} (p : (turn F g .own x s.1).2.Hidden h) : s.1.Hidden h :=
      p.imp (mt fun m => (turn_fallen ..).2 (.inl m)) (mt fun m => (turn_fallen ..).2 (.inl m))
    have n' : .odd ∉ s.2 := fun m => n (up m)
    rcases after_cases F g (x := x) (v := s.1) γ.1 c u _ rfl with ⟨e, p', q'⟩ | ⟨ek, r, me, k, tid, got, y, rfl, rfl, z, e⟩ |
      ⟨ek, r, rid, handle, share, N, j, rfl, rfl, e⟩ | ⟨j, rfl, z, -⟩
    · rw [e]
      rw [label_same (sealed i q) p' q'] at i
      exact (b.head n' c u h i (hid p) q fun j e => by have := t j e; rwa [Vault.Stray, p' j e] at this).imp
        fun z w => ⟨w.1, aimed_mono w.2 fun _ _ _ _ _ _ => up⟩
    · obtain ⟨me', tid', d, j, w⟩ := a.sent _ _ _ _ z
      have od := even (fun m => n (wa m))
      simp only [Odd, z, Option.isSome_some, true_and, not_forall, not_not] at od
      obtain ⟨d', j'⟩ := od
      obtain rfl : d' = d := by
        rcases (a.seated (List.suffix_refl _) n' j j').2.2 with e | e; exacts [by cases e; rfl, absurd rfl e.1]
      change (turn ..).2.link c r k = _ at i
      rcases w with ⟨w, -⟩ | ⟨w, -⟩
      swap
      · have : s.1.link c r k = some h := by simpa only [turn, Vault.after, z, w, Option.bind_some, Option.map_none, more] using i
        cases (b.once n' c r k (by simp [this])).1.symm.trans z
      have e' : h = if me < k then .link tid y.1 got c d' else .link tid got y.1 d' c := by
        simp only [turn, Vault.after, z, w, Option.bind_some, Option.map_some, update_self, put, Option.some.injEq] at i
        exact i.symm
      have sh : s.1.Hidden (.capsule y.1 c d') := by
        have := hid p
        rw [e'] at this
        split at this; exacts [this, this.symm]
      rw [e, i, part_eq (h := .capsule y.1 c d') (by simp [Vault.label, w]) sh (by rw [e']; by_cases u : me < k <;> simp [half, place, Names, u])]
      exact ⟨_, rfl, fun _ _ _ _ _ _ _ _ u => by cases u; exact ⟨r, up j'⟩⟩
    · have or : (turn F g .own (.key c ek (.keep r rid handle share N)) s.1).2.origin c = some (rid, handle, N) := update_self ..
      have hh := held_hidden i p
      simp only [(turn_key ..).2.2.1] at hh
      rw [e, i]
      simp only [Vault.label, or, Option.map_some, Option.some.injEq] at i
      split
      · rw [if_pos ‹_›] at i
        rw [part_eq (h := .hk c) (a := c) (u := .hk) (y := .coinKey 0 0) rfl ⟨hh.1, hh.1⟩ (Exists.intro rid i.symm)]
        exact ⟨_, rfl, nofun⟩
      rename_i ne
      rw [if_neg ne] at i
      have od := even (fun m => n (wa m))
      have lt : j.val < N := by have := t j rfl; rw [Vault.Stray, or] at this; exact not_le.1 this
      simp only [Odd, not_exists, not_and, not_forall] at od
      obtain ⟨h', w, w'⟩ := od j lt ne hh.2
      have en : h'.ends = (c, c.1, j) ∨ h'.ends = ((c.1, j), c) := by by_contra u; exact absurd (not_or.1 u).2 (by simpa using w' (not_or.1 u).1)
      have sh : s.1.Hidden h' := by rcases en with u | u <;> rw [Vault.Hidden, u]; exacts [hh, hh.symm]
      have nm : Names (.inr (place s.1.Inner h' (.stored rid (min c.2 j) (max c.2 j))).1) h := by
        have pe : h.ends = (c, c.1, j) ∨ h.ends = ((c.1, j), c) := by
          subst i; rcases le_total c.2 j with u | u <;> simp [Label.ends, u]
        obtain ⟨_, _, _, a', b', rfl⟩ : ∃ t lo hi a' b', h' = .link t lo hi a' b' := by
          obtain ⟨_, _, _, _, e | e⟩ := a.link _ _ _ _ w <;> exact ⟨_, _, _, _, _, e⟩
        rcases en with u | u <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj u
        exacts [⟨i.symm, pe⟩, ⟨i.symm, pe.symm⟩]
      rw [part_eq (u := .made r (newNo j)) w sh nm]
      refine ⟨_, rfl, fun _ _ _ _ _ _ _ _ u => ?_⟩
      obtain ⟨_, _, _, _, rfl | rfl⟩ := a.link _ _ _ _ w <;> cases u
    · have hh := held_hidden i p
      exact absurd (iff_of_false (mt (fun m => (turn_fallen ..).2 (.inl m)) hh.1) (mt (fun m => (turn_fallen ..).2 (.inl m)) hh.2)) z
  · obtain ⟨j, u, w⟩ := claim_some.1 j
    rw [added, List.filter_append, List.map_append, List.append_assoc] at i
    rcases suffix_split i with i | ⟨m, i₁, -⟩
    · rcases suffix_split i with i | ⟨m, -⟩
      · exact b.notes e t i n y (claim_some.2 ⟨j, u, w⟩)
      · obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
        obtain ⟨_, _, _, -, z | ⟨_, _, _, _, _, _, -, z⟩⟩ := mem_warned (List.mem_filter.1 m').1 <;> cases j.symm.trans z
    obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
    dsimp only at j; subst j
    have sub {e} (m : e ∈ warned s.2 s.1 x ++ s.2) (z : e ≠ .zero) : e ∈ t.map (·.1) := by
      refine (i₁.map (·.1)).subset ?_
      simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', b.marks, ← List.filter_append]
      exact List.mem_filter.2 ⟨m, decide_eq_true z⟩
    rcases used_news F g (event_added F g (List.mem_append_left _ (List.mem_filter.1 m').1)) with ⟨_, -, z⟩ | ⟨c, ek, y', r, rfl, q, i', p, z⟩
    · exact absurd z w
    obtain ⟨pl, st⟩ := read_place F g q i' u (even fun m => n (sub (List.mem_append_left _ m) nofun))
    simp only [tagged, z, pl]
    refine ⟨fun z m => ?_, (b.head (fun m => n (sub (List.mem_append_right _ m) nofun)) c r.1 _ i' p u st).imp
      fun z w => ⟨w.1, aimed_mono w.2 fun _ _ _ _ _ _ m => sub (List.mem_append_right _ m) nofun⟩⟩
    rcases b.named c r.1 z m with ⟨j, e, w⟩ | ⟨h, e, w⟩
    · exact absurd w (st j e)
    · cases i'.symm.trans e; exact w
  · have z : (s.1.origin c).map (·.1) = some d := by
      rw [turn_log] at m
      exact (List.mem_append.1 m).elim (coin_news F g a) (b.coin (n.suffix (List.suffix_append ..)) c d k y)
    rcases turn_origin F g (x := x) (v := s.1) c with e | ⟨_, _, _, _, _, _, rfl⟩
    · rw [e, z]
    obtain ⟨w, z, -⟩ := Option.map_eq_some_iff.1 z
    obtain ⟨r, j⟩ := a.origin c w z
    exact absurd (.inr (.inr ⟨.hk c, _, _, .inl ⟨rfl, rfl, rfl⟩, by
      (iterate 5 right); exact .inl ⟨c, _, _, _, _, _, rfl, List.mem_append_right _ j⟩⟩)) (Still.head n)
  · rcases suffix_split i with i | ⟨p, q, w⟩
    · exact b.coins t c d d' k k' y y' i n m
    refine Option.some.inj ((coin_news F g a (event_added F g p)).symm.trans ?_)
    exact (w _ m).elim (fun m => coin_news F g a (event_added F g m)) fun m => b.coin (n.suffix q) c d' k' y' (a.mem.1 m)
  · have p := claims_added F g (x := x) (s := s)
    have q := (List.filter_sublist (l := added F g x s) (p := (· ≠ .zero))).countP_le (p := fun e => (claim e).isSome)
    have := b.claims; have := o.2.2.1
    rw [List.countP_append, List.countP_map]
    simp only [Room.next, Function.comp_def]
    cases z : x.asks <;> simp only [z, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] at * <;> omega
end Graupel.Reshare.Moves.Rare
