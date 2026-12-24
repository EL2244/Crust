import Graupel.Moves.Quantum.Proof.WalkPointSend
/-! # A call that opens a capsule keeps the relation, and the two worlds with points -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Common Common.Hop Adaptive.Tables
open Function hiding eval
open Adaptive.Tables.Box (Distinct)
open Graupel.Reshare.Moves.Rare (Sealed Paired more marks aim)
variable {E : Evaluator} {L : Line} {kem : Kem} {n : L.Place → ℕ} (F : Prims E L kem.CT) {σ : Seeded kem} {z : (box L σ n).Coins}
  {back : Bool} {ρ : Room L} {s s' : St kem n} {b : Seat L} {ek : Seat L → kem.EK} (G : (w : Spot L kem.CT ⊕ Pt kem) → Both L kem w)
  {u : Under kem.CT} {κ : Key} {w : Twin kem}

/-- The input on the own capsule c and the capsule got, for the direction from i to j. -/
def twin (me k : Number) (tid : Digest) (c got : kem.CT) (i j : Number) : Twin kem :=
  (i, j, tid, if me < k then c else got, if me < k then got else c)
theorem eval_link {Z τ : Type} {R : Z → Type} (g' : (z : Z) → R z) (h : (y : Need L kem.CT) → τ → Prog Z R (y.Ans × τ)) {r me k tid got c key}
    {g : Ring kem} (e : g.sent r k = some (c, key)) {t t₁ t₂ t₃ : τ} {x κ y : Key}
    (e₁ : eval g' (h (.prf (.sent r k c) key (twin me k tid c got me k).input) t) = (x, t₁)) (e₂ : eval g' (h (.unwrap got) t₁) = (κ, t₂))
    (e₃ : eval g' (h (.prf (.got got) κ (twin me k tid c got k me).input) t₂) = (y, t₃)) : eval g' ((store F b.2 (.link r me k tid got) g).serve h t) =
      (((), { g with sent := put g.sent r k none, made := put g.made r k (xor x y) }), t₃) := by
  have one {β : Type} {y t r} (f : y.Ans → Prog (Need L kem.CT) Need.Ans β) (e : eval g' (h y t) = r) :
      eval g' ((Prog.ask y f).serve h t) = eval g' ((f r.1).serve h r.2) := e ▸ eval_bind ..
  simp only [store, e]
  exact (one _ e₁).trans ((one _ e₂).trans (one _ e₃))
theorem calm_odd {l : List (Mark L kem.CT)} {β} (c : Calm β l) : .odd ∉ l := fun m =>
  let ⟨p, t, e⟩ := List.append_of_mem m; c ⟨_, t, ⟨p, e.symm⟩, fun z => z.2, .inl (.inl rfl)⟩
theorem warned_suffix (l) (v v' : Vault L kem) (x y) : warned l v x ++ l <:+ ledger F l v v' x y := by
  rw [ledger, List.append_assoc]; exact List.suffix_append ..
variable (z back) in
/-- The value that the left stores read. -/
def worth (t : Shell kem n) (b : Seat L) (u : Under kem.CT) (κ : Key) (w : Twin kem) : Key :=
  eval (pull G) (reading (left z back t) t.v κ w.input (aim t.v b u κ w.input))
theorem eval_left (t : Shell kem n) : eval (pull G) (supply (left z back t) b ek (.prf u κ w.input) t.v) =
    (worth z back G t b u κ w, more t.v (marks t.v b u κ w.input)) := by
  rw [supply_eq _ _ _ _ _ _ (unlogged_coined _ _ _ _ _), eval_map]; rfl
theorem needs_sent {pub r k c last} (t : Shell kem n) : needs (σ := σ) pub back b ek (.prf (.sent r k c) κ w.input) (t, last) =
    match (t.v.dest b r k).bind fun d => t.used.find? fun y => y.1.1 = d ∧ pub.2 y.1 = c with
    | some y => (fun r => (r.1, r.2, last)) <$> named pub back t y.1 (.sent y.1) w | none => (·, t, last) <$> Steady.plain pub t κ w := rfl
theorem needs_got {pub c last} (t : Shell kem n) : needs (σ := σ) pub back b ek (.prf (.got c) κ w.input) (t, last) =
    call (Box.Call.open b c) >>= fun
      | .inl e => (fun r => (r.1, r.2, last)) <$> named pub back t e (.got e) w | .inr k => (·, t, last) <$> Steady.plain pub t k w :=
  congrArg (Prog.ask _) (funext fun | .inl _ => rfl | .inr _ => rfl)
variable (d : Distinct (shown σ z)) (a : Tied σ z back ρ s s')
include d a
/-- A read with no name is a read at a string. -/
theorem Tied.by_string (o : s.1.v.label b u = none) : eval (ans σ G z) (Steady.plain (shown σ z) s'.1 κ w) = worth z back G s.1 b u κ w ∧
    Tied σ z back ρ (grow s (marks s.1.v b u κ w.input)) s' := by
  simp only [worth, aim, marks, o]
  exact ⟨(a.plain_value G d κ w).symm, a.extend (g' := []) rfl (fun _ m _ _ _ u => by cases List.mem_singleton.1 m; exact (u.elim id nofun).elim)
    nofun (by simp) (by simp) (List.Subset.refl _) (fun _ _ => .inl) nofun⟩
/-- A read under the name of a slot. -/
theorem Tied.by_name {y p} (m : y ∈ s.1.used) (o : s.1.v.label b u = some (nameOf σ z y)) (i : sentIn w.input = some ((shown σ z).2 y.1))
    (j : p = .sent y.1 ∨ p = .got y.1) (e : (start z).value p = κ) (k : back → κ = (start z).key y.1) : ∃ N,
    eval (ans σ G z) (named (shown σ z) back s'.1 y.1 p w) = (worth z back G s.1 b u κ w, { s'.1 with noted := N }) ∧
    Tied σ z back ρ (grow s (marks s.1.v b u κ w.input)) ({ s'.1 with noted := N }, s'.2) := by
  have hs : eval (ans σ G z) (hash p w) = open' G κ w := e ▸ eval_hash G fun _ v => by
    rcases j with rfl | rfl <;> rcases v with v | v <;> cases v <;> exact i
  have f {c} : Formed [(.event (.used (nameOf σ z y) κ w.input c) : Mark L kem.CT)] := fun _ m _ _ _ u => by
    cases List.mem_singleton.1 m; obtain ⟨rfl, -, rfl⟩ := Rare.uses_used u; exact .rfl
  by_cases h : s.1.v.Hidden (nameOf σ z y)
  · rw [worth, Rare.aim_shut o h, Rare.marks_shut o h id, named]
    cases back
    · exact ⟨_, by rw [if_neg (by simp), eval_map, hs]; erw [there_value G (by trivial)], a.extend (g := [_]) (g' := []) rfl f nofun (by simp) (fun _ _ _ _ => nofun)
        (List.Subset.refl _) (fun _ _ => .inl) nofun⟩
    refine ⟨(y.1, w) :: s'.1.noted, ?_, a.extend (g := [_]) (g' := []) rfl f nofun (by simp) (fun _ _ x v _ => ?_) (List.subset_cons_self ..) (fun _ _ v => ?_) nofun⟩
    · rw [if_pos ⟨rfl, i, .inr ⟨a.coins ▸ (a.slots y m).2.2.1.2 h, y, a.used ▸ m, rfl⟩⟩, eval_map]; erw [a.own_value G rfl m]
    · obtain ⟨rfl, rfl, v, -⟩ := Event.used.inj (List.mem_singleton.1 v)
      exact ⟨y, m, rfl, k rfl, twin_inj v ▸ List.mem_cons_self⟩
    · exact (List.mem_cons.1 v).symm.imp_right fun v => by cases v; exact ⟨rfl, i, y, m, rfl, k rfl ▸ List.mem_cons_self⟩
  have t {N} (sub : s'.1.noted ⊆ N) (sup : N ⊆ s'.1.noted) : Tied σ z back ρ (grow s (marks s.1.v b u κ w.input)) ({ s'.1 with noted := N }, s'.2) := by
    simp only [marks, o, h, if_false]
    exact a.extend (g := [_, _]) (g' := []) rfl (Formed.append (l := [_]) (fun _ m _ _ _ u => by cases List.mem_singleton.1 m; exact (u.elim id nofun).elim) f)
      nofun (by simp) (by simp) sub (fun _ _ v => .inl (sup v)) nofun
  rw [worth, Rare.aim_open fun _ v => by rwa [Option.some.inj (v.symm.trans o)], named]
  erw [a.plain_value G d]
  rcases a.plain_eq d κ w with ⟨y', m', v, -, -, c⟩ | ⟨v, c⟩ <;> rw [c]
  · obtain ⟨rfl, i', -⟩ := a.noted _ _ v
    rw [d _ _ (Option.some.inj (i'.symm.trans i))] at v ⊢
    exact ⟨_, by rw [if_pos ⟨rfl, i, .inl v⟩, eval_map], t (List.subset_cons_self ..) (List.cons_subset.2 ⟨v, List.Subset.refl _⟩)⟩
  · refine ⟨_, ?_, t (List.Subset.refl _) (List.Subset.refl _)⟩
    rw [if_neg fun ⟨q, _, v'⟩ => h (v'.elim (v y m · (k q)) fun v' => (a.slots y m).2.2.1.1 (a.coins ▸ v'.1)), eval_map, hs,
      eval_hash G fun _ u => by rcases u with u | u <;> cases u]; rfl
/-- The read under the secret of the own capsule. -/
theorem Tied.mine {r k c key key' last} (e : (s.1.v.ring b).sent r k = some (c, key)) (e' : (s'.1.v.ring b).sent r k = some (c, key'))
    (i : sentIn w.input = some c) : ∃ N, eval (ans σ G z) (needs (shown σ z) back b ek (.prf (.sent r k c) key' w.input) (s'.1, last)) =
      (worth z back G s.1 b (.sent r k c) key w, { s'.1 with noted := N }, last) ∧
    Tied σ z back ρ (grow s (marks s.1.v b (.sent r k c) key w.input)) ({ s'.1 with noted := N }, s'.2) := by
  rw [needs_sent, a.like.dest]
  rcases a.sent _ _ _ _ _ _ e e' with ⟨o, rfl⟩ | ⟨y, m, o, j, rfl⟩
  · obtain ⟨p, q⟩ := a.by_string G d (b := b) (u := .sent r k c) (κ := key') (w := w) (by simp [Vault.label, o])
    exact ⟨_, by simp only [o, Option.bind_none]; exact (eval_map ..).trans (congrArg (·, _) p), q⟩
  · obtain ⟨rfl, -⟩ := Label.capsule.inj j
    obtain ⟨N, p, q⟩ := a.by_name G d (b := b) (u := .sent r k ((shown σ z).2 y.1)) m (by rw [j]; simp [Vault.label, o]) i (.inl rfl) rfl fun _ => rfl
    refine ⟨N, ?_, q⟩
    simp only [o, Option.bind_some]
    rcases f : s'.1.used.find? _ with _ | y'
    · simpa using List.find?_eq_none.1 f y (a.used ▸ m)
    · dsimp only
      rw [d _ _ (by simpa using List.find?_some f : y'.1.1 = y.1.1 ∧ (shown σ z).2 y'.1 = (shown σ z).2 y.1).2, eval_map]
      exact congrArg (fun r => (r.1, r.2, last)) p
/-- The read under the secret of the capsule that was got, unless it opens to another secret on the way back. -/
theorem Tied.theirs {c key' last} (i : sentIn w.input = some c) : let κ := kem.decaps (s.1.v.ring b).dk c
    (∃ N, eval (ans σ G z) (needs (shown σ z) back b ek (.prf (.got c) key' w.input) (s'.1, last)) =
      (worth z back G s.1 b (.got c) κ w, { s'.1 with noted := N }, last) ∧
    Tied σ z back ρ (grow s (marks s.1.v b (.got c) κ w.input)) ({ s'.1 with noted := N }, s'.2)) ∨
    back ∧ ¬ Calm false (grow s (marks s.1.v b (.got c) κ w.input)).2 := by
  intro κ
  have hκ : κ = kem.decaps (σ.gen (z.1 b)).2 c := by simp only [κ, (a.dk b).1]
  simp only [needs_got, eval_bind, eval_call, ans, ← hκ]
  rcases o : s.1.v.label b (.got c) with _ | h
  · obtain ⟨p, q⟩ := a.by_string G d (κ := κ) (w := w) o
    refine .inl ⟨_, ?_, q⟩
    rcases f : Box.pickOne _ with _ | e
    · exact (eval_map ..).trans (congrArg (·, _) p)
    obtain ⟨rfl, rfl⟩ := pick_some f
    have un (y) (m : y ∈ s.1.used) : y.1 ≠ e := fun v => by
      simpa [v] using List.findSome?_eq_none_iff.1 o _ (a.slots y m).2.2.2
    have un' (x) : (e, x) ∉ s'.1.noted := fun v => let ⟨_, _, y, m, j, _⟩ := a.noted _ _ v; un y m j
    rw [← p]
    rcases a.plain_eq d κ w with ⟨y, m, v, -⟩ | ⟨-, c⟩
    · exact absurd (d _ _ (Option.some.inj ((a.noted _ _ v).2.1.symm.trans i))) (un y m)
    simp only [Option.elim, named]
    rw [if_neg fun ⟨_, _, v⟩ => v.elim (un' _) fun ⟨_, y, m, j⟩ => un y (a.used ▸ m) j, eval_map, eval_map, c,
      eval_hash G (p := .str κ) fun _ u => (by rcases u with u | u <;> cases u), eval_hash G (p := .got e) fun _ u => (by rcases u with u | u <;> cases u; assumption), hκ]; rfl
  obtain ⟨k, j, rfl, m⟩ := Rare.got_spec o
  obtain ⟨y, m', e⟩ := a.wraps _ _ _ _ m
  obtain ⟨rfl, rfl, rfl⟩ := Label.capsule.inj e
  by_cases v : back → κ = (start z).key y.1
  · obtain ⟨N, p, q⟩ := a.by_name G d m' o i (.inr rfl) hκ.symm v
    refine .inl ⟨N, ?_, q⟩
    rcases f : Box.pickOne _ with _ | e'
    · exact absurd ⟨rfl, rfl⟩ (pick_none f y.1)
    · rw [d _ _ (pick_some f).2]
      exact (eval_map ..).trans (congrArg (fun r => (r.1, r.2, last)) p)
  · have bad (c) : Bad s.2 (.event (.used (nameOf σ z y) κ w.input c)) false :=
      ⟨nofun, .inr (.inl (.inl ⟨_, _, _, κ, _, _, by cases c; exacts [.inr rfl, .inl ⟨rfl, rfl, rfl⟩], a.log _ (a.slots y m').2.2.2,
        fun q => v fun _ => q.symm⟩))⟩
    refine .inr ⟨(Classical.not_imp.1 v).1, fun c => ?_⟩
    by_cases h : s.1.v.Hidden (nameOf σ z y)
    · rw [Rare.marks_shut o h id] at c; exact c.head (bad true)
    · simp only [marks, o] at c; erw [if_neg h] at c; exact c.tail.head (bad false)
theorem Tied.link {r me k tid got} : Next F z back ρ G (.inl (.key b ek (.link r me k tid got))) s s' := by
  have re : real F z back (.inl (.key b ek (.link r me k tid got))) s.1 =
    (fun y => (y.1, { s.1 with v := y.2 })) <$> stores F (left z back s.1) (.key b ek (.link r me k tid got)) s.1.v := rfl
  have a₀ := a.warn (.key b ek (.link r me k tid got))
  have se := (a.like.ring b).2.2.2 r k
  rcases e : (s.1.v.ring b).sent r k with _ | ⟨c, key⟩ <;> rcases e' : (s'.1.v.ring b).sent r k with _ | ⟨c', key'⟩ <;> rw [e, e'] at se <;> cases se
  · refine a.close F G (y := ()) (t := s.1) (t' := s'.1) (g := []) (g' := []) ?_ ?_ rfl rfl (a₀.next _)
    · simp only [re, stores, store, e, Option.elim, serve_pure, eval_map, eval_pure, Vault.after, Option.bind_none, update_eq_self]
    · simp only [shells, store, e', Option.elim, serve_pure, eval_map, eval_pure, Vault.after, Option.bind_none, update_eq_self]
  by_cases calm : Calm true (warned s.2 s.1.v (.key b ek (.link r me k tid got)) ++ s.2)
  swap; · exact .inr ((a₀.ends calm).mono (by simp only [booked, eval_map]; exact warned_suffix ..) (by simp only [booked, eval_map]; exact warned_suffix ..))
  have ne : me ≠ k := by
    rintro rfl
    have o : ¬ Odd s.2 s.1.v b (.link r me me tid got) := fun o => calm_odd calm (by simp [warned, o])
    simp only [Odd, e, Option.isSome_some, true_and, not_forall, not_not] at o
    exact calm_odd calm (List.mem_append_right _ (a.aimed _ _ _ _ _ o.choose_spec))
  obtain ⟨N, p, a₁⟩ := a₀.mine G d (ek := ek) (last := .coinKey 0 0) (w := twin me k tid c got me k) e e' (by
    by_cases p : me < k <;> simp [sentIn, twin, Twin.input, p])
  let g := marks s.1.v b (.sent r k c) key (twin me k tid c got me k).input
  let κ := kem.decaps (s.1.v.ring b).dk got
  let g' := marks (more s.1.v g) b (.got got) κ (twin me k tid c got k me).input
  let x := xor (worth z back G s.1 b (.sent r k c) key (twin me k tid c got me k))
    (worth z back G { s.1 with v := more s.1.v g } b (.got got) κ (twin me k tid c got k me))
  let ring (v : Vault L kem) := update v.ring b { v.ring b with sent := Reshare.put (v.ring b).sent r k none, made := Reshare.put (v.ring b).made r k x }
  let link (v : Vault L kem) := (v.dest b r k).elim v.link fun i => update v.link b (Reshare.put (v.link b) r k
    (some (if me < k then .link tid c got b i else .link tid got c i b)))
  have af (v : Vault L kem) (q) {y} (u : (v.ring b).sent r k = some (c, y)) (R) : v.after (more v q) b R (.link r me k tid got) =
      { more v q with ring := update v.ring b R, link := link v } := by
    simp only [Vault.after, u, link, Option.bind_some]; cases v.dest b r k <;> rfl
  have ev : eval (pull G) (real F z back (.inl (.key b ek (.link r me k tid got))) s.1) =
      ((), { s.1 with v := { more s.1.v (g' ++ g) with ring := ring s.1.v, link := link s.1.v } }) := by
    rw [re, stores, eval_map, eval_map, eval_link F _ _ e (eval_left G s.1) rfl (eval_left G { s.1 with v := more s.1.v g })]
    exact congrArg (fun v => ((), { s.1 with v })) ((congrArg (s.1.v.after · b _ _) Rare.more_more).trans (af _ _ e _))
  rcases a₁.theirs G d (ek := ek) (b := b) (c := got) (key' := 0) (w := twin me k tid c got k me) (by
    rcases lt_or_gt_of_ne ne with p | p <;> simp [sentIn, twin, Twin.input, p, p.not_gt]) with ⟨N', p', a₂⟩ | ⟨rfl, bad⟩
  · rw [grow_grow] at a₂
    refine a.close F G (t' := { s'.1 with noted := N', v := { s'.1.v with ring := ring s'.1.v, link := link s'.1.v } }) (g := g' ++ g) (g' := [])
      ev ?_ rfl rfl ((a₂.next _).swap { a₂.like with link := by simp only [link, a.like.dest, a.like.link], ring := fun i => ?_ } ⟨rfl, rfl, rfl⟩ rfl
        (fun i => ⟨?_, (a.dk i).2⟩) (fun i r' k' h u => ?_) fun i r' k' c' q q' u v => ?_)
    · rw [shells, eval_map, eval_link F _ _ e' p rfl p']
      exact congrArg (fun v => ((), { s'.1 with noted := N', v })) (af _ [] e' _)
    · by_cases j : i = b; swap; · simp only [ring, update_of_ne j]; exact a.like.ring i
      subst j; simp only [ring, update_self, (a.like.ring i).2.2.1]
      refine ⟨(a.like.ring i).1, (a.like.ring i).2.1, trivial, fun r' k' => ?_⟩
      by_cases j : (r', k') = (r, k)
      · cases j; simp [Reshare.put]
      · simp only [Rare.put_ne j]; exact (a.like.ring i).2.2.2 r' k'
    · by_cases j : i = b
      · subst j; simp only [ring, update_self]; exact (a.dk i).1
      · simp only [ring, update_of_ne j]; exact (a.dk i).1
    · simp only [link] at u
      cases v : s.1.v.dest b r k <;> simp only [v, Option.elim] at u
      · exact a.links _ _ _ _ u
      by_cases j : i = b; swap; · rw [update_of_ne j] at u; exact a.links _ _ _ _ u
      subst j; rw [update_self] at u
      rcases Rare.mem_put u with ⟨-, u⟩ | ⟨-, u⟩
      exacts [by cases u; split <;> exact id, a.links _ _ _ _ u]
    · by_cases j : i = b; swap; · simp only [ring, update_of_ne j] at u v; exact a.sent _ _ _ _ _ _ u v
      subst j; simp only [ring, update_self] at u v
      exact a.sent _ _ _ _ _ _ ((Rare.mem_put u).resolve_left nofun).2 ((Rare.mem_put v).resolve_left nofun).2
  · have no (v : Vault L kem) (u κ x y) : .event (.recorded y) ∉ (marks v b u κ x).map (Mark.event (L := L)) := fun m => by
      obtain ⟨_, m, ⟨⟩⟩ := List.mem_map.1 m
      rcases Rare.mem_marks m with ⟨m, -⟩ | ⟨_, -, ⟨m, -⟩ | ⟨m, -⟩⟩ <;> cases m
    rw [grow_grow] at bad
    refine .inr (Ends.mono (back := true) (decided_apart bad (fun y m => ?_) ((calm_iff a₀.view a₀.formed a₀.formed').1 calm)
      fun y m => mem_view a₀.view m id nofun) ?_ (by simp only [booked, eval_map]; exact warned_suffix ..))
    · rw [List.map_append] at m; exact (List.mem_append.1 m).elim (no _ _ _ _ _) (no _ _ _ _ _)
    · simp only [booked, eval_map, ev]; rw [ledger_eq F (g := g' ++ g) rfl]; exact List.suffix_append ..
theorem Tied.step (x) (o : ρ.Lets x) : Next F z back ρ G x s s' := by
  rcases x with (⟨b, ek, x⟩ | _ | _ | _ | _) | x
  · cases x <;> first | exact a.send F G o | exact a.link F G d | exact a.simple F G trivial
  exacts [a.ask F G d .., a.fall F G _, a.join F G .., a.pick F G _, a.look F G d x]
omit a d
theorem tied_first (g : Seat L → Ring kem) (e : ∀ i, (g i).sent = fun _ _ => none) :
    Tied σ z back (.first n) (fresh (keyed σ z g)) (fresh (.first (shown σ z).1 g)) where
  like := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ => rfl, rfl⟩
  used := rfl
  coins := rfl
  view := rfl
  formed := nofun
  formed' := nofun
  keys := rfl
  dk i := ⟨rfl, rfl, e i⟩
  log := nofun
  links := nofun
  fallen := by simp [fresh, keyed, Vault.first]
  cap _ := (zero_add _).le
  slots := nofun
  wraps := nofun
  coin := nofun
  sent _ _ _ _ _ _ u v := .inl ⟨rfl, (Prod.mk.inj (Option.some.inj (v.symm.trans u))).2⟩
  claims := nofun
  noted := nofun
  blind := nofun
  aimed := nofun
end Graupel.Reshare.Moves.Steady.Walk
