import Graupel.Moves.Proof.RareKeyCall
/-! # One step in two runs that differ by one hidden value -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {z : Aim L kem} {δ : Key} {g g' : Table L kem} {c : Cells L kem}
  {v v' : Vault L kem} {s : Seat L} {l l' : List (Mark L kem.CT)} {κ : Pairs L kem} {Q M : ℕ} {ρ : Room L} {ek : Seat L → kem.EK}
  {N N' : List (Note L kem)}

theorem kin_same {n : List (Mark L kem.CT)} (T : Mark L kem.CT → List (Aim L kem)) (o : ∀ h k x, .event (.used h k x true) ∉ n) :
    List.Forall₂ (Kin z δ) (n.map fun e => (e, T e)) (n.map fun e => (e, T e)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun e m => .same _ _ fun h k x p => o h k x (p ▸ m)
theorem kin_flat {α : Type} {f f' : α → List (Event L kem.CT)} (T : Event L kem.CT → Note L kem) (n : List α)
    (o : ∀ a ∈ n, List.Forall₂ (Kin z δ) ((f a).map T) ((f' a).map T)) : List.Forall₂ (Kin z δ) ((n.flatMap f).map T) ((n.flatMap f').map T) := by
  induction n with
  | nil => exact .nil
  | cons a n ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append]
    exact List.rel_append (o a List.mem_cons_self) (ih fun b m => o b (List.mem_cons_of_mem _ m))
namespace Scene
variable {y : KeyCall L kem.CT} (r : Scene z δ c v v' g g' l s y) (a : Sane κ Q ρ (v, l))
include r
theorem fields : let w := (turn F g .own (.key s ek y) v).2; let w' := (turn F g' .own (.key s ek y) v').2
    w'.dest = w.dest ∧ w'.link = w.link ∧ w'.origin = w.origin := by
  cases y <;> simp only [turn, Vault.after, more, Vault.note, r.dest, r.link, r.origin, r.fallen, r.sent, and_self]
  split <;> simp only [r.dest, r.link, r.origin, and_self]
theorem cells : c.after v' (turn F g' .own (.key s ek y) v').2 (.key s ek y) = c.after v (turn F g .own (.key s ek y) v).2 (.key s ek y) := by
  cases y <;> simp only [Cells.after, r.sent, r.part, r.fields.2.1, Vault.label, r.fields.2.2]
theorem news : List.Forall₂ (Kin z δ) ((news F g .own (.key s ek y) v).map fun e => (.event e, tagged c (.key s ek y) (.event e)))
    ((news F g' .own (.key s ek y) v').map fun e => (.event e, tagged c (.key s ek y) (.event e))) := by
  have one (u x) (n : ∀ j, u = .held j → ¬ v.Stray s j) (e : placeOf s y x = u) : List.Forall₂ (Kin z δ)
      ((trace v s u x).map fun e => (.event e, tagged c (.key s ek y) (.event e))) ((trace v' s u x).map fun e => (.event e, tagged c (.key s ek y) (.event e))) :=
    r.marks (r.key s u) n _ (fun _ _ => e ▸ .rfl) fun _ _ _ => rfl
  rcases y with _ | _ | _ | ⟨n, me, k, tid, got⟩ | _ | _ | _ | ⟨n, rid, handle, share, N⟩ <;> simp only [Rare.news, logged, List.nil_append]
  · exact one _ _ (fun _ e => by cases e; exact r.plain) rfl
  · exact one _ _ (r.coin r.plain) rfl
  · rw [r.capsule, r.fallen]; exact .cons (.same _ _ nofun) (one _ _ (r.coin fun p => r.plain (.inl p)) rfl)
  · rw [r.sent]
    rcases (v.ring s).sent n k with _ | y; · exact .nil
    have i : z ∉ c s (.got got) := r.sealed (fun h i => by obtain ⟨_, _, rfl, -⟩ := got_spec i; trivial) nofun
    have j : z ∉ c s (.sent n k y.1) := r.sealed (fun h i => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 i; trivial) nofun
    simp only [Option.elim, List.map_append]
    refine List.rel_append (r.marks ?_ (fun _ e => by cases e) _ (fun _ _ => .rfl) fun _ _ _ => rfl)
      (r.marks ?_ (fun _ e => by cases e) _ (fun _ _ => iff_of_false i j) fun _ _ _ => rfl)
    · rw [shift, if_neg i, xor_zero]; exact congrArg (kem.decaps · got) (r.dk s)
    · rw [shift, if_neg j, xor_zero]
  · exact one _ _ (fun _ e => by cases e) rfl
  · exact one _ _ (r.ref fun _ e => by subst e; exact r.plain) rfl
  · exact one _ _ (r.ref fun _ e => by subst e; exact r.plain) rfl
  · have p {w : Vault L kem} (o : s ∉ w.fallen) (a b) : trace w s .hk (.coinKey a b) = [] := by simp [trace, marks, Vault.label, Vault.Hidden, Label.ends, o]
    rw [p r.honest, p (r.fallen ▸ r.honest)]
    simp only [List.nil_append, List.cons_append, List.map_cons, stored]
    refine .cons (.recorded ..) (kin_flat _ _ fun j _ => ?_)
    split; · exact .nil
    refine one _ _ (fun _ e => by cases e) ?_
    rcases le_total s.2 j with o | o <;> simp [placeOf, o, *]
include a
theorem ring (u) : keyAt (ringed F g' .own v' s ek y) u = xor (keyAt (ringed F g .own v s ek y) u)
    (shift z δ (c.after v (turn F g .own (.key s ek y) v).2 (.key s ek y) s u)) := by
  rcases y with _ | _ | _ | ⟨n, me, k, tid, got⟩ | _ | _ | _ | ⟨n, rid, handle, share, N⟩ <;> try exact r.key s u
  · simp only [ringed, Cells.after, r.sent]
    rcases e : (v.ring s).sent n k with _ | y; · exact r.key s u
    simp only [Option.elim, update_self]
    by_cases o : u = .made n k
    · subst o; simp only [update_self, keyAt, put]; exact r.halves a e
    · rw [update_of_ne o]
      have := r.key s u
      rcases u with _ | _ | _ | _ | ⟨n', k'⟩ <;> try exact this
      simp only [keyAt, put_ne (show (n', k') ≠ (n, k) from fun p => o (by cases p; rfl))]; exact r.key s (.made n' k')
  · simp only [ringed, Cells.after, update_self]
    have := r.key s u
    rcases u with _ | j | _ | _ | _ <;> try exact this
    have e : (turn F g .own (.key s ek (.keep n rid handle share N)) v).2.label s (.held j) =
        some (if j = s.2 then .coin s (some rid) else .pair s.1 (some rid) (min s.2 j) (max s.2 j)) := by simp [turn, Vault.after, Vault.label]
    by_cases o : j = s.2
    · subst o
      simp only [keyAt, update_self, e, if_true, Rare.look]
      rw [peek_coin r.honest, peek_coin (r.fallen ▸ r.honest), ← peek_coin (g := g) r.honest 0 0 0,
        ← peek_coin (g := g') (r.fallen ▸ r.honest : s ∉ v'.fallen) 0 0 0]
      exact r.moved r.toAgree (h := .hk s) rfl ⟨r.honest, r.honest⟩ (x := .coinKey 0 0) id _ (fun _ => rfl) fun o => ⟨_, rfl, o ▸ ⟨_, rfl⟩⟩
    · simp only [keyAt, update_of_ne o, e, o, if_false]; exact r.pairs a o
theorem low : Low z δ (c.after v (turn F g .own (.key s ek y) v).2 (.key s ek y)) (turn F g .own (.key s ek y) v).2
    (turn F g' .own (.key s ek y) v').2 := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := turn_key F g .own v s ek y
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := turn_key F g' .own v' s ek y
  refine ⟨q₁ ▸ p₁ ▸ r.keys, q₃ ▸ p₃ ▸ r.fallen, r.fields.1, r.fields.2.1, r.fields.2.2, q₄ ▸ p₄ ▸ r.marked, fun b => ?_, fun b => ?_,
    fun b u => ?_, q₂ ▸ p₂ ▸ r.start⟩ <;> rw [p₅, q₅] <;> by_cases o : b = s
  · subst o; rw [update_self, update_self, (ringed_keys ..).1, (ringed_keys ..).1, r.dk]
  · rw [update_of_ne o, update_of_ne o, r.dk]
  · subst o; rw [update_self, update_self]
    cases y <;> simp only [ringed, r.sent]
    · rw [r.capsule]
    · cases (v.ring b).sent _ _ <;> simp only [Option.elim, r.sent]
  · rw [update_of_ne o, update_of_ne o, r.sent]
  · subst o; rw [update_self, update_self]; exact r.ring a u
  · rw [update_of_ne o, update_of_ne o, r.key]
    cases y <;> simp only [Cells.after, update_of_ne o]
    cases (v.ring s).sent _ _ <;> simp only [Option.elim, update_of_ne o]
end Scene

/-- The states of both runs with their notes. -/
structure Near (z : Aim L kem) (δ : Key) (t t' : St L kem × Ghost L kem) : Prop where
  low : Low z δ t.2.1 t.1.1 t'.1.1
  cells : t'.2.1 = t.2.1
  notes : List.Forall₂ (Kin z δ) t.2.2 t'.2.2
theorem events_filter : events (l.filter (· ≠ .zero)) = events l := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simpa [events, List.filter_cons, List.filterMap_cons] using ih
theorem Near.level {c'} (r : Near z δ ((v, l), c, N) ((v', l'), c', N')) (a : Sane κ Q ρ (v, l)) (a' : Sane κ Q ρ (v', l'))
    (b : Tied M ρ (v, l) (c, N)) (b' : Tied M ρ (v', l') (c', N')) (w : Live l z) : Level z δ c v v' := ⟨r.low, by
    have := kin_events r.notes
    rwa [b.marks, b'.marks, events_filter, events_filter, a.log, a'.log] at this,
  fun h n => a.hidden.2 (w.shut n), mt (a.fell _).2 w.left, mt (a.fell _).2 w.right, fun s u => b.named s u z⟩
theorem Near.step {c'} (r : Near z δ ((v, l), c, N) ((v', l'), c', N')) (a : Sane κ Q ρ (v, l)) (a' : Sane κ Q ρ (v', l'))
    (b : Tied M ρ (v, l) (c, N)) (b' : Tied M ρ (v', l') (c', N')) (e : Agree z δ g g') {x : Door L kem} (o : ρ.Lets x)
    (w : Live (added F g x (v, l) ++ l) z) : (turn F g .own x v).1 = (turn F g' .own x v').1 ∧
      Near z δ (track F noting g x ((v, l), c, N)).2 (track F noting g' x ((v', l'), c', N')).2 := by
  obtain rfl : c' = c := r.cells
  have w₀ : Live l z := w.mono fun _ m _ => List.mem_append_right _ m
  have lv := r.level a a' b b' w₀
  have split (g v l) : ((added F g x (v, l)).filter (· ≠ .zero)).map (fun e => (e, tagged c' x e)) =
      ((noted F v (turn F g .own x v).2 x (turn F g .own x v).1).filter (· ≠ .zero)).map (fun e => (e, tagged c' x e)) ++
      (news F g .own x v).map (fun e => (.event e, tagged c' x (.event e))) ++ ((warned l v x).filter (· ≠ .zero)).map fun e => (e, tagged c' x e) := by
    simp [added, List.filter_map, Function.comp_def]
  rw [track_noting, track_noting, split, split]
  rcases x with ⟨s, ek, y⟩ | ⟨k, x⟩ | ⟨s, share⟩ | ⟨rid, i⟩ | keys
  · have sc : Scene z δ c' v v' g g' l s y := ⟨lv, e, w₀.named, mt (a.fallen s).1 o.1, w₀.even,
      fun p => w.even (by simp [added, warned, p]), w₀.fits⟩
    have am {s n me k tid d} : .aimed s n me k tid d ∈ l' ↔ .aimed s n me k tid d ∈ l :=
      ⟨fun m => (List.mem_filter.1 (b.marks ▸ kin_mem r.notes (b'.marks ▸ List.mem_filter.2 ⟨m, by simp⟩) (by simp))).1,
        fun m => (List.mem_filter.1 (b'.marks ▸ kin_mem' r.notes (b.marks ▸ List.mem_filter.2 ⟨m, by simp⟩) (by simp))).1⟩
    have od : Odd l' v' s y ↔ Odd l v s y := by
      rcases y with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [Odd, lv.stray, am, lv.sent, lv.fallen, lv.link]
    refine ⟨sc.said.symm, sc.low a, sc.cells, List.rel_append (List.rel_append (List.rel_append ?_ sc.news) ?_) r.notes⟩
    · have sd := sc.said (ek := ek)
      rcases y with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;> simp only [turn, sd]
      case keep =>
        simp only [noted, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true, List.map_cons]
        refine .cons (.kept ..) ?_
        split <;> split <;> simp
      case test => cases said g .own v s ek _ <;> simp only [noted, lv.shut'] <;> exact kin_same _ (by simp)
      all_goals simp only [noted, lv.shut', lv.sent]; exact kin_same _ (by simp)
    · simp only [warned, od]
      refine kin_same _ fun h k x m => ?_
      obtain ⟨_, _, _, -, p | ⟨_, _, _, _, _, _, -, p⟩⟩ := mem_warned (x := .key s ek y) (List.mem_filter.1 m).1 <;> cases p
  · refine ⟨by simp only [turn, lv.shown, lv.ask w₀.named e], { r.low with }, rfl, .cons (.same _ _ nofun) r.notes⟩
  · have n : s ≠ (ends z).1 ∧ s ≠ (ends z).2 := ⟨fun p => w.left (p ▸ List.mem_cons_self), fun p => w.right (p ▸ List.mem_cons_self)⟩
    have far {u h} (i : v.label s u = some h) (j : h.ends.1 = s ∨ h.ends.2 = s) (p : Names z h) : False := by
      rcases p.ends with q | q <;> rw [q] at j <;> rcases j with j | j; exacts [n.1 j.symm, n.2 j.symm, n.2 j.symm, n.1 j.symm]
    have key (u) (i : ∀ j, u = .held j → ¬ v.Stray s j) (j : ∀ h, v.label s u = some h → h.ends.1 = s ∨ h.ends.2 = s) :
        keyAt (v'.ring s) u = keyAt (v.ring s) u := by
      rw [lv.key, shift, if_neg, xor_zero]
      exact fun m => (lv.named s u m).elim (fun ⟨j, e, p⟩ => i j e p) fun ⟨h, e, p⟩ => far e (j h e) p
    have nw : news F g' .own (.fall s share) v' = news F g .own (.fall s share) v := by
      simp only [news, lv.origin]
      rcases q : v.origin s with _ | q'; · rfl
      simp only [Option.elim, record]
      rw [show (v'.ring s).hk = (v.ring s).hk from key .hk (fun _ e => by cases e) fun _ e => by cases e; exact .inl rfl]
      congr 7; funext j
      split; swap; · rfl
      split; · rfl
      refine congrArg _ (key (.held j) (fun _ e => by cases e; simpa [Vault.Stray, q]) fun h e => ?_)
      simp only [Vault.label, *, if_false, Option.some.injEq] at e; subst e
      rcases le_total s.2 j with o | o <;> simp [Label.ends, o]
    refine ⟨(lv.start s n.1 n.2).symm, { r.low with fallen := congrArg (insert s) lv.fallen }, rfl,
      List.rel_append (List.rel_append (List.rel_append (kin_same _ (by simp [noted])) ?_) .nil) r.notes⟩
    rw [nw, news]
    cases v.origin s; · exact .nil
    refine .cons ?_ .nil
    have := Kin.claim (z := z) (δ := δ) (.hk s) (v.ring s).hk
    simp only [shift] at this
    simpa [xor_zero, tagged] using this _ []
  · exact ⟨rfl, { r.low with marked := by simp only [Rare.step, turn, Vault.join, lv.marked] }, rfl,
      List.rel_append (List.rel_append (List.rel_append (kin_same _ (by simp [noted])) .nil) .nil) r.notes⟩
  · have p := (a.blank o.1).1; have p' := (a'.blank o.1).1
    have key (s u) : keyAt (picked (· ∈ v'.fallen) keys s (v'.start s)) u = xor (keyAt (picked (· ∈ v.fallen) keys s (v.start s)) u)
        (shift z δ (c'.after v (turn F g .own (.pick keys) v).2 (.pick keys) s u)) := by
      rw [← show v.ring = v.start from p, ← show v'.ring = v'.start from p']
      have := lv.key s u
      rcases u with _ | j | _ | _ | _ <;> try exact this
      simp only [keyAt, picked, Cells.after, lv.fallen]
      split; exacts [by rw [shift, if_neg List.not_mem_nil, xor_zero], lv.key s (.held j)]
    refine ⟨rfl, { r.low with dk := fun s => ?_, sent := fun s => ?_, key := key, start := fun s i j => ?_ }, by simp only [Cells.after, lv.fallen], r.notes⟩
    · exact (congrArg (fun f => (f s).dk) p').symm.trans ((lv.dk s).trans (congrArg (fun f => (f s).dk) p))
    · exact (congrArg (fun f => (f s).sent) p').symm.trans ((lv.sent s).trans (congrArg (fun f => (f s).sent) p))
    · simp only [Rare.step, turn, lv.fallen, lv.start s i j]
end Graupel.Reshare.Moves.Rare
