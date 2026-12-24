import Graupel.Moves.Quantum.Proof.KeyFreeLow
/-! # Two states of the stores that differ in the name of one handle: calls -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Free
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {i : ℕ} {e : Option (Seat L × Seat L)} {v v' : Vault L kem}
  {l l' : List (Mark L kem.CT)} {h : Label L kem.CT} {x : PrfIn kem.CT} {s : Seat L} {u : Under kem.CT} {k k' : Key}
  {X : Label L kem.CT → PrfIn kem.CT → Prop} {g g' : Val L kem} {κ : Pairs L kem} {Q Q' : ℕ} {ρ : Room L} {ek : Seat L → kem.EK}

/-- Inputs whose values are no keys of the stores. -/
def Spent : PrfIn kem.CT → Prop | .pair .. | .stored .. | .coinKey .. => False | _ => True
theorem Form.spent (n : Form i e l h x) (o : Spent x) : False := by
  obtain ⟨p, m, ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, rfl, -⟩⟩ := n <;> exact o
theorem coin_plain {me : Number} (o : ¬ (me.val < 128 ∧ v.Stray s s.2)) (j) (z : coinAt s me = (.held j : Under kem.CT)) : ¬ v.Stray s j := by
  unfold coinAt at z; split at z <;> cases z; exact fun p => o ⟨‹_›, p⟩
theorem ref_plain {ref} (o : ∀ j, ref = .held j → ¬ v.Stray s j) (j) (z : refAt ref = (.held j : Under kem.CT)) : ¬ v.Stray s j := by
  cases ref <;> cases z; exact o _ rfl
theorem Low.same (r : Low i e v v') (n : ∀ j, u = .held j → ¬ v.Stray s j) :
    keyAt (v'.ring s) u = keyAt (v.ring s) u ∨ ∃ h ∈ v.label s u, Near i e h :=
  (r.key s u).imp_right fun z => z.resolve_left fun ⟨j, a, b⟩ => n j a b
theorem Low.made (r : Low i e v v') (n k) : keyAt (v'.ring s) (.made n k) = keyAt (v.ring s) (.made n k) ∨ ∃ h ∈ v.label s (.made n k), Near i e h :=
  r.same fun _ z => by cases z
/-- The first reads of a call name the same places and inputs. -/
theorem Low.firsts (r : Low i e v v') {y} (p : ¬ Odd l v s y) : List.Forall₂ (fun a a' : Read kem => a'.1 = a.1 ∧ a'.2.2 = a.2.2 ∧
    (a'.2.1 = a.2.1 ∨ ∃ h ∈ v.label s a.1, Near i e h)) (firsts F v s y) (firsts F v' s y) := by
  rcases y with _ | _ | _ | ⟨n, me, k, tid, got⟩ | _ | _ | _ | ⟨n, rid, handle, share, N⟩ <;> simp only [Named.firsts, Named.reads, readAt]
  · exact .cons ⟨rfl, rfl, r.same (u := .held _) fun _ z => by cases z; exact p⟩ .nil
  · exact .cons ⟨rfl, rfl, r.same (coin_plain p)⟩ .nil
  · exact .cons ⟨rfl, rfl, r.same (coin_plain fun z => p (.inl z))⟩ .nil
  · rw [r.sent]
    rcases (v.ring s).sent n k with _ | y; · exact .nil
    exact .cons ⟨rfl, rfl, .inl (congrArg (kem.decaps · got) (r.dk s))⟩ (.cons ⟨rfl, rfl, .inl rfl⟩ .nil)
  · exact .cons ⟨rfl, rfl, r.made _ _⟩ .nil
  · exact .cons ⟨rfl, rfl, r.same (ref_plain fun _ z => by subst z; exact p)⟩ .nil
  · exact .cons ⟨rfl, rfl, r.same (ref_plain fun _ z => by subst z; exact p)⟩ .nil
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun j _ => ⟨rfl, rfl, r.made _ _⟩
/-- A public read of one state is a read of the other. -/
theorem Low.public (r : Low i e v v') (o : Live e v) {c : Door L kem} (p : ∀ s ek y, c = .key s ek y → ¬ Odd l v s y) {a}
    (m : (a, k, x) ∈ raws F v c) (n : within i a = none) : (a, k, x) ∈ raws F v' c := by
  rcases c with ⟨s, ek, y⟩ | _ | _ | _ | _
  · obtain ⟨b, m, z⟩ := List.mem_map.1 m
    obtain ⟨n₁, n₂, q⟩ := List.append_of_mem m
    have t := r.firsts (F := F) (p s ek y rfl)
    rw [q] at t
    obtain ⟨b', m', t₁, t₂, t₃⟩ : ∃ b' ∈ Named.firsts F v' s y, b'.1 = b.1 ∧ b'.2.2 = b.2.2 ∧ (b'.2.1 = b.2.1 ∨ ∃ h ∈ v.label s b.1, Near i e h) := by
      generalize Named.firsts F v' s y = w at t
      clear q m
      induction n₁ generalizing w with
      | nil => cases t with | cons t _ => exact ⟨_, List.mem_cons_self, t⟩
      | cons _ _ ih => cases t with | cons _ t => exact (ih _ t).imp fun _ z => ⟨List.mem_cons_of_mem _ z.1, z.2⟩
    refine List.mem_map.2 ⟨b', m', ?_⟩
    cases z
    rw [t₁, t₂]
    rcases r.seen o t₃ (x := b.2.2) with ⟨h, -, -, q, z, -⟩ | ⟨z, z', -⟩
    · rw [z, within_some, if_pos q] at n; cases n
    · rw [z, Named.seen, z']
  · rw [raws, r.shown o]; exact m
  all_goals exact m
/-- All that the comparison of one call needs. -/
structure Scene (i : ℕ) (e : Option (Seat L × Seat L)) (X : Label L kem.CT → PrfIn kem.CT → Prop) (v v' : Vault L kem) (g g' : Val L kem)
    (l : List (Mark L kem.CT)) (s : Seat L) (y : KeyCall L kem.CT) : Prop extends Low i e v v', Agree i X g g' where
  one : 1 ≤ i
  live : Live e v
  form : ∀ h x, X h x → Form i e l h x
  honest : s ∉ v.fallen
  even : .odd ∉ l
  fits : ¬ Odd l v s y
namespace Scene
variable {y : KeyCall L kem.CT} (r : Scene i e X v v' g g' l s y) (a : Sane κ Q ρ (v, l))
include r
theorem look (n : ∀ j, u = .held j → ¬ v.Stray s j) (o : Spent x) : look g' v' s u x = look g v s u x :=
  r.toLow.peek r.live (r.same n) r.toAgree r.form fun _ _ _ z => (r.form _ _ z).spent o
omit r in
theorem capsule {n me fresh k tid d} (r : Scene i e X v v' g g' l s (.send n me fresh k tid d)) :
    capsule g' v' s ek me fresh k tid d = capsule g v s ek me fresh k tid d := by
  simp only [Named.capsule, r.fallen, r.keys, r.look (x := .capsule me fresh k tid) (coin_plain fun p => r.fits (.inl p)) trivial]
theorem said : said g' v' s ek y = said g v s ek y := by
  cases y
  case link | keep => rfl
  case send => exact congrArg Prod.fst r.capsule
  case sign => exact r.look (fun _ z => by cases z; exact r.fits) trivial
  case draw => exact r.look (coin_plain r.fits) trivial
  case point => exact r.look nofun trivial
  case tag => exact r.look (ref_plain fun _ z => by subst z; exact r.fits) trivial
  case test t => exact congrArg (fun c : Key => decide (c = t)) (r.look (x := .tag _) (ref_plain fun _ z => by subst z; exact r.fits) trivial)
theorem fields : let w := (turn F g (.key s ek y) v).2; let w' := (turn F g' (.key s ek y) v').2
    w'.dest = w.dest ∧ w'.link = w.link ∧ w'.origin = w.origin := by
  cases y <;> simp only [turn, Vault.after, more, Vault.note, r.dest, r.link, r.origin, r.fallen, r.sent, and_self]
  split <;> simp only [and_self]
theorem news : List.Forall₂ (Close i e) (news F g (.key s ek y) v) (news F g' (.key s ek y) v') := by
  have flat {n n' : List (Read kem)} (t : List.Forall₂ (fun a a' : Read kem => a'.1 = a.1 ∧ a'.2.2 = a.2.2 ∧
      (a'.2.1 = a.2.1 ∨ ∃ h ∈ v.label s a.1, Near i e h)) n n') :
      List.Forall₂ (Close i e) (n.flatMap fun c => marks v s c.1 c.2.1 c.2.2) (n'.flatMap fun c => marks v' s c.1 c.2.1 c.2.2) := by
    induction t with
    | nil => exact .nil
    | cons t _ ih => rw [List.flatMap_cons, List.flatMap_cons, t.1, t.2.1]; exact List.rel_append (r.toLow.marks r.live t.2.2) ih
  have t := flat (r.toLow.firsts (F := F) r.fits)
  rw [news_key, news_key]
  by_cases o : Keeps y
  · cases y <;> try exact o.elim
    have p {w : Vault L kem} (o : s ∉ w.fallen) (k a b) : marks w s .hk k (.coinKey a b) = [] := by simp [marks, Vault.label, Vault.Hidden, Label.ends, o]
    simp only [closing, Named.reads, List.flatMap_cons, readAt, p r.honest, p (r.fallen ▸ r.honest : s ∉ v'.fallen)]
    exact .cons (.inr (.inr ⟨_, _, rfl, rfl⟩)) t
  · rw [reads_plain F g v s o, reads_plain F g' v' s o]
    refine List.rel_append ?_ t
    cases y <;> first | exact .nil | exact (o trivial).elim | skip
    simp only [closing, r.capsule, r.fallen]; exact .cons (.inl rfl) .nil
include a
omit r in
theorem halves {n me k tid got} (r : Scene i e X v v' g g' l s (.link n me k tid got)) {y} (z : (v.ring s).sent n k = some y) :
    xor (peek g' v' s (.sent n k y.1) y.2 (half me k tid y.1 got me k)) (peek g' v' s (.got got) (opened .own v' s n me k tid got y) (half me k tid y.1 got k me)) =
    xor (peek g v s (.sent n k y.1) y.2 (half me k tid y.1 got me k)) (peek g v s (.got got) (opened .own v s n me k tid got y) (half me k tid y.1 got k me)) ∨
      ∃ h ∈ (turn F g (.key s ek (.link n me k tid got)) v).2.link s n k, Near i e h := by
  by_cases c : i = 4 ∧ ∃ d, v.dest s n k = some d ∧ ∃ p ∈ e, Alike p (s, d)
  · obtain ⟨rfl, d, o, p, m, c⟩ := c
    refine .inr ⟨if me < k then .link tid y.1 got s d else .link tid got y.1 d s, by simp [turn, Vault.after, z, o, put], ?_⟩
    split
    · exact ⟨le_refl 4, p, m, c⟩
    · exact ⟨le_refl 4, p, m, c.symm⟩
  have p := r.fits
  simp only [Odd, z, Option.isSome_some, true_and, not_forall, not_not] at p
  obtain ⟨d, p⟩ := p
  obtain ⟨me', tid', d', p', q⟩ := a.sent _ _ _ _ z
  obtain ⟨ne, -, same⟩ := a.seated (List.suffix_refl _) r.even p p'
  obtain rfl : d' = d := by rcases same with o | o; exacts [by cases o; rfl, absurd rfl o.1]
  refine .inl (congrArg₂ _ (r.toLow.peek r.live (.inl rfl) r.toAgree r.form fun h m _ t => c ?_)
    (r.toLow.peek r.live (.inl (congrArg (kem.decaps · got) (r.dk s))) r.toAgree r.form fun h m o t => c ?_))
  · obtain ⟨b, j, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨w, m, ⟨_, _, _, t, -⟩ | ⟨_, _, _, _, _, _, _, _, _, t, -, rfl, -, t'⟩ | ⟨_, _, _, _, _, _, _, _, _, t, -⟩⟩ := r.form _ _ t <;> cases t
    exact ⟨t', b, j, _, m, .inl rfl⟩
  · obtain ⟨_, b, rfl, -⟩ := got_spec m
    obtain ⟨w, m, ⟨_, _, _, t, -⟩ | ⟨_, _, _, _, _, _, _, _, _, t, t₁, rfl, t₂, t'⟩ | ⟨_, _, _, _, _, _, _, _, _, t, -⟩⟩ := r.form _ _ t <;> cases t
    cases t₁
    obtain rfl : b = d' := by
      rcases (a.seated (List.suffix_refl _) r.even p t₂).2.2 with w | w
      · cases w; exact absurd rfl ne
      · exact (w.2 rfl (k, d') (by simp) (k, b) (by simp) rfl).symm
    exact ⟨t', b, (q.resolve_right fun w => o.1 w.2).1, _, m, .inr rfl⟩
theorem ring (u) : keyAt (ringed F g' v' s ek y) u = keyAt (ringed F g v s ek y) u ∨ Apart' i e (turn F g (.key s ek y) v).2 s u := by
  rcases y with _ | _ | _ | ⟨n, me, k, tid, got⟩ | _ | _ | _ | ⟨n, rid, handle, share, N⟩ <;>
    try exact carry (r.key s u) (fun _ _ => rfl) fun _ _ _ => rfl
  · simp only [ringed, r.sent]
    rcases z : (v.ring s).sent n k with _ | y
    · exact carry (r.key s u) (fun _ _ => by simp [turn, Vault.after, z, more]) fun _ _ _ => by simp [turn, Vault.after, z, more]
    simp only [Option.elim]
    by_cases o : u = .made n k
    · subst o; simp only [keyAt, put, update_self]; exact (r.halves a z).imp_right .inr
    have := carry (w := (turn F g (.key s ek (.link n me k tid got)) v).2) (r.key s u)
      (fun _ _ => by simp only [turn, Vault.after]; split <;> rfl) fun n' k' q => by
        simp only [turn, Vault.after]; split; swap; · rfl
        simp only [update_self]; exact Rare.put_ne fun p => o (by cases p; exact q)
    rcases u with _ | _ | _ | _ | ⟨n', k'⟩ <;> try exact this
    simp only [keyAt, Rare.put_ne (show (n', k') ≠ (n, k) from fun p => o (by cases p; rfl))]; exact this
  · have other (o : ∀ j, u ≠ .held j) := carry (w := (turn F g (.key s ek (.keep n rid handle share N)) v).2) (r.key s u)
      (fun j z => absurd z (o j)) fun _ _ _ => rfl
    rcases u with _ | j | _ | _ | _ <;> try exact other fun _ z => by cases z
    have z : (turn F g (.key s ek (.keep n rid handle share N)) v).2.label s (.held j) =
        some (if j = s.2 then .coin s (some rid) else .pair s.1 (some rid) (min s.2 j) (max s.2 j)) := by simp [turn, Vault.after, Vault.label]
    by_cases o : j = s.2
    · subst o
      by_cases c : X (.hk s) (.coinKey handle (record F s.2 share N (pairs g v s n rid)))
      · obtain ⟨w, m, ⟨_, _, _, t, -, rfl, t'⟩ | ⟨_, _, _, _, _, _, _, _, _, t, -⟩ | ⟨_, _, _, _, _, _, _, _, _, t, -⟩⟩ := r.form _ _ c <;> cases t
        exact .inr (.inr ⟨_, z, by rw [if_pos rfl]; exact ⟨t'.ge, _, m, .inl rfl⟩⟩)
      · left
        simp only [ringed, keyAt, update_self, Named.look, Named.peek]
        rw [aim_shut (h := .hk s) rfl ⟨r.honest, r.honest⟩, aim_shut (v := v') (h := .hk s) rfl (r.toLow.hidden ▸ ⟨r.honest, r.honest⟩)]
        exact r.coin _ _ _ _ _ _ c
    simp only [ringed, keyAt, update_of_ne o, pairs, o, if_false]
    by_cases c : Near (kem := kem) i e (.pair s.1 (some rid) (min s.2 j) (max s.2 j))
    · exact .inr (.inr ⟨_, z, by rwa [if_neg o]⟩)
    refine .inl (r.toLow.peek r.live (r.toLow.made n (newNo j)) r.toAgree r.form fun h m _ t => c ?_)
    obtain ⟨w, m', ⟨_, _, _, -, t, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, t, -⟩ | ⟨_, _, _, b, b', _, _, _, c', rfl, t, t₁, t₂, t'⟩⟩ := r.form _ _ t <;> cases t
    obtain rfl : s.1 = c' := by
      obtain ⟨_, _, _, _, q | q⟩ := a.link _ _ _ _ m <;> cases q <;> rcases t₁ with rfl | rfl <;> rcases t₂ with q | q <;>
        simp only [Prod.swap, Prod.mk.injEq] at q <;> first | exact congrArg Prod.fst q.1 | exact congrArg Prod.fst q.2
    exact ⟨t'.ge, w, m', t₂⟩
theorem low : Low i e (turn F g (.key s ek y) v).2 (turn F g' (.key s ek y) v').2 := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := turn_key F g v s ek y
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := turn_key F g' v' s ek y
  refine ⟨q₁ ▸ p₁ ▸ r.keys, q₃ ▸ p₃ ▸ r.fallen, r.fields.1, r.fields.2.1, r.fields.2.2, q₄ ▸ p₄ ▸ r.marked, fun b => ?_, fun b => ?_,
    fun b u => ?_, q₂ ▸ p₂ ▸ r.start, by rw [turn_log, turn_log]; exact List.rel_append r.news r.log⟩ <;> rw [p₅, q₅] <;> by_cases o : b = s
  · subst o; rw [update_self, update_self, (ringed_keys ..).1, (ringed_keys ..).1, r.dk]
  · rw [update_of_ne o, update_of_ne o, r.dk]
  · subst o; rw [update_self, update_self]
    cases y <;> simp only [ringed, r.sent]
    · rw [r.capsule]
    · cases (v.ring b).sent _ _ <;> simp only [Option.elim, r.sent]
  · rw [update_of_ne o, update_of_ne o, r.sent]
  · subst o; rw [update_self, update_self]; exact r.ring a u
  · rw [update_of_ne o, update_of_ne o]
    refine carry (r.key b u) (fun _ _ => ?_) fun _ _ _ => ?_ <;> cases y <;> simp only [turn, Vault.after, more, Vault.note, update_of_ne o] <;>
      split <;> simp only [update_of_ne o]
end Scene
/-- One call gives one reply in both states, and the states stay side by side. -/
theorem Low.step (r : Low i e v v') (one : 1 ≤ i) (t : Agree i X g g') (f : ∀ h x, X h x → Form i e l h x) (a : Sane κ Q ρ (v, l))
    (a' : Sane κ Q' ρ (v', l')) {c : Door L kem} (o : ρ.Lets c) (even : .odd ∉ warned l v c ++ l) (w : Live e (turn F g c v).2) :
    (turn F g c v).1 = (turn F g' c v').1 ∧ Low i e (turn F g c v).2 (turn F g' c v').2 := by
  have w₀ : Live e v := fun p m => (w p m).imp (mt fun z => (turn_fallen ..).2 (.inl z)) (mt fun z => (turn_fallen ..).2 (.inl z))
  rcases c with ⟨s, ek, y⟩ | ⟨k, x⟩ | ⟨s, share⟩ | ⟨rid, b⟩ | keys
  · have sc : Scene i e X v v' g g' l s y := ⟨r, t, one, w₀, f, mt (a.fallen s).1 o.1, fun p => even (List.mem_append_right _ p),
      fun p => even (by simp [warned, p])⟩
    exact ⟨sc.said.symm, sc.low a⟩
  · exact ⟨(r.ask w₀ t f).symm, { r with log := .cons (.inl rfl) r.log }⟩
  · have n (p) (m : p ∈ e) : s ≠ p.1 ∧ s ≠ p.2 := (w p m).imp (fun z q => z (q ▸ mem_insert_self ..)) fun z q => z (q ▸ mem_insert_self ..)
    have key (u) (c : ∀ j, u = .held j → ¬ v.Stray s j) (j : ∀ h, v.label s u = some h → h.ends.1 = s ∨ h.ends.2 = s) :
        keyAt (v'.ring s) u = keyAt (v.ring s) u := by
      refine (r.same c).resolve_right fun ⟨h, z, _, p, m, q⟩ => ?_
      have := n p m
      rcases q with rfl | rfl <;> rcases j h z with j | j; exacts [this.1 j.symm, this.2 j.symm, this.2 j.symm, this.1 j.symm]
    have nw : news F g' (.fall s share) v' = news F g (.fall s share) v := by
      simp only [Named.news, r.origin]
      rcases q : v.origin s with _ | q'; · rfl
      simp only [Option.elim, record]
      rw [show (v'.ring s).hk = (v.ring s).hk from key .hk (fun _ e => by cases e) fun _ e => by cases e; exact .inl rfl]
      congr 7; funext j
      split; swap; · rfl
      split; · rfl
      refine congrArg _ (key (.held j) (fun _ e => by cases e; simpa [Vault.Stray, q]) fun h e => ?_)
      simp only [Vault.label, *, if_false, Option.some.injEq] at e; subst e
      rcases le_total s.2 j with o | o <;> simp [Label.ends, o]
    refine ⟨(r.start s n).symm, { r with
      fallen := congrArg (insert s) r.fallen, key := fun b u => carry (r.key b u) (fun _ _ => rfl) fun _ _ _ => rfl, log := ?_ }⟩
    rw [turn_log, turn_log, nw]
    exact List.rel_append (List.forall₂_same.2 fun _ _ => .inl rfl) r.log
  · exact ⟨rfl, { r with marked := by simp only [turn, Vault.join, r.marked] }⟩
  · have p : v.ring = v.start := (a.blank o.1).1
    have p' : v'.ring = v'.start := (a'.blank o.1).1
    refine ⟨rfl, { r with dk := fun s => ?_, sent := fun s => ?_, key := fun s u => ?_, start := fun s z => ?_ }⟩
    · exact (congrArg (fun f => (f s).dk) p').symm.trans ((r.dk s).trans (congrArg (fun f => (f s).dk) p))
    · exact (congrArg (fun f => (f s).sent) p').symm.trans ((r.sent s).trans (congrArg (fun f => (f s).sent) p))
    · refine carry (v := v) ?_ (fun _ _ => rfl) fun _ _ _ => rfl
      simp only [turn, ← p, ← p']
      have := r.key s u
      rcases u with _ | j | _ | _ | _ <;> try exact this
      simp only [keyAt, picked, r.fallen]
      split; exacts [.inl rfl, this]
    · simp only [turn, r.fallen, r.start s z]
end Graupel.Reshare.Moves.Named.Free
