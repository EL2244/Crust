import Rime.Proof.Identity.Game.ShakeTokenHeld
open Common.Hop Rime.Identity Rime.Keygen
noncomputable section
namespace Rime.Shake.Identity.Token
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge
open Rime.Identity (Todo todo finish plan_todo)
open scoped ENNReal
variable {ρ : Row} {σ α β VK Z : Type} {V : Z → Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable {K : Swing.Reading (Tm W₀ lab σ) V} {g : (z : Z) → V z}
theorem cp_of_map {p p' : Prog Z V α} (φ : α → β) (h : φ <$> p = φ <$> p') : Cp g (fun a b => φ a = φ b) p p' := fun F F' e => by
  have m (q : Prog Z V α) : avg (fixed g q) (fun a => ⨆ (x) (_ : φ x = φ a), F x) = avg (fixed g (φ <$> q)) fun c => ⨆ (x) (_ : φ x = c), F x := by
    rw [fixed_map, avg_map]; rfl
  refine (avg_le_avg fun a _ => le_iSup₂ (f := fun x (_ : φ x = φ a) => F x) a rfl).trans ?_
  rw [m, h, ← m]
  exact avg_le_avg fun b _ => iSup₂_le fun a u => e a b u
def Replied (o o' : Option (Mark σ)) (r r' : Rime.Reply (Gm W₀ lab σ)) : Prop := (r = r' ∧ ∀ e, r ≠ .two e) ∨
  ∃ (a : Fin ρ.n → SecondEntry (Gm W₀ lab σ)) (b b' : Fin ρ.n → Mark σ), r = .two (fun j => (a j, b j)) ∧ r' = .two (fun j => (a j, b' j)) ∧
    ∀ j, em (b j) = em (b' j) ∧ ∀ x ∈ o, ∀ x' ∈ o', (b j = x ↔ b' j = x')
theorem em_msg {x x' : Mark σ} (h : em x = em x') : x.1.1 = x'.1.1 := congrArg (·.1.1) h
theorem ei_cases {a a' : Rime.Run (Gm W₀ lab σ)} (h : ei a = ei a') : (a = a' ∧ held (some a) = none) ∨
    ∃ s rs U e m x x', a = .two s rs U e (m, x) ∧ a' = .two s rs U e (m, x') := by
  cases a <;> cases a' <;> first | exact .inl ⟨h, rfl⟩ | cases h | skip
  rename_i x _ _ _ _ x'
  obtain ⟨m, x⟩ := x; obtain ⟨m', x'⟩ := x'
  simp only [ei, Rime.Run.two.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
  exact .inr ⟨_, _, _, _, _, _, _, rfl, rfl⟩
theorem todo_eq (p i) {a a' : Rime.Run (Gm W₀ lab σ)} {r r'} (h : ei a = ei a') (u : Replied (held (some a)) (held (some a')) r r') :
    todo (T := Tm W₀ lab σ) p i a r = todo p i a' r' ∧ a.spill (T := Tm W₀ lab σ) i r = a'.spill i r' ∧ a.sigma = a'.sigma := by
  rcases ei_cases h with ⟨rfl, n⟩ | ⟨s, rs, U, e, m, x, x', rfl, rfl⟩ <;> rcases u with ⟨rfl, v⟩ | ⟨c, b, b', rfl, rfl, v⟩
  · exact ⟨rfl, rfl, rfl⟩
  · cases a <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd n (Option.some_ne_none _)
  · cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | exact (v _ rfl).elim
  · refine ⟨?_, rfl, rfl⟩
    have t : ((c i, b i) = (m, x)) = ((c i, b' i) = (m, x')) :=
      propext (Prod.mk_inj.trans ((and_congr_right' ((v i).2 x rfl x' rfl)).trans Prod.mk_inj.symm))
    simp only [todo, Run.step, t, fun j => em_msg (v j).1]
def Carry (msg : Mark σ → Message (Gm W₀ lab σ)) : Prop :=
  (∃ x, msg = fun z => .two (x, z)) ∨ ∃ U P b, msg = fun z => .certification U P (b, z)
def Form : Todo (marks lab σ) (Next (Gm W₀ lab σ)) × Dig → Prop
  | (.done b, _) => carried b.1 = none ∧ held b.2 = none
  | (.sign c _ _ k, _) => (context c).length < 256 ∧ Carry (fun z => (k z).1) ∧
      (∀ z z', em z = em z' → (k z).2.map ei = (k z').2.map ei) ∧ ∀ z, ∀ w ∈ held (k z).2, w = z
theorem form_todo (p i) (a : Rime.Run (Gm W₀ lab σ)) (r) : Identity.Ends Form (todo (T := Tm W₀ lab σ) p i a r) := by
  cases a <;> cases r
  case one.one =>
    rw [todo]
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
    exact Identity.ends_pure ⟨short_round, .inl ⟨_, rfl⟩, fun z z' e => by simp only [Option.map_some, ei, e],
      fun _ _ e => (Option.some.inj e).symm⟩
  case four.four =>
    rw [todo]
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
    exact Identity.ends_pure ⟨short_certify, .inr ⟨_, _, _, rfl⟩, fun _ _ _ => rfl, fun _ _ e => by cases e⟩
  case two.two | three.three =>
    refine ends_map ?_
    rw [Run.step]
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only | split
    all_goals exact Identity.ends_pure ⟨rfl, rfl⟩
  all_goals exact ends_map ends_failure
theorem bare_spill (i) (a : Rime.Run (Gm W₀ lab σ)) (r) : Identity.Ends (carried · = none) (a.spill (T := Tm W₀ lab σ) i r) := by
  unfold Run.spill; split <;> repeat first | exact Identity.ends_pure rfl | refine ends_bind fun _ => ?_
theorem map_mapM {ι : Type} (φ : α → β) (f : ι → Y (Tm W₀ lab σ) α) (l : List ι) :
    List.map φ <$> l.mapM f = l.mapM fun i => φ <$> f i := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, ← ih, _root_.map_bind, map_pure, bind_map_left, List.map_cons]
theorem at_cases {I I' : Runs W₀ lab σ} (h : er I = er I') (m : ℕ) : (I[m]? = none ∧ I'[m]? = none) ∨
    (∃ i, I[m]? = some (i, none) ∧ I'[m]? = some (i, none)) ∨ ∃ i a a', I[m]? = some (i, some a) ∧ I'[m]? = some (i, some a') ∧ ei a = ei a' := by
  have := congrArg (·[m]?) h
  simp only [er, List.getElem?_map] at this
  rcases e : I[m]? with _ | ⟨i, _ | a⟩ <;> rcases e' : I'[m]? with _ | ⟨i', _ | a'⟩ <;> simp_all
theorem brought_eq (s : Rime.State (Tm W₀ lab σ)) {I} (h : er s.runs = er I) (m) {o o' r r'} (u : Replied o o' r r') :
    List.map ef <$> brought s (.step m r) = List.map ef <$> brought { s with runs := I } (.step m r') := by
  rcases u with ⟨rfl, v⟩ | ⟨c, b, b', rfl, rfl, v⟩
  · cases r <;> first | rfl | exact (v _ rfl).elim
  · rcases at_cases h m with ⟨e, e'⟩ | ⟨i, e, e'⟩ | ⟨i, a, a', e, e', n⟩ <;> simp only [brought, e, e']
    rcases ei_cases n with ⟨rfl, z⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
    · cases a <;> first | rfl | exact absurd z (Option.some_ne_none _)
    · simp only [map_mapM, _root_.map_bind, map_pure, ef, fun j => (v j).1]
theorem spot_ef (s : Now (Tm W₀ lab σ)) (l : Option (List (Forged (Gm W₀ lab σ)))) :
    (Shell.spot s l).map ef = Shell.spot s (l.map (List.map ef)) := by
  cases l with
  | none => rfl
  | some l => simp only [Shell.spot, Option.getD_some, Option.map_some, List.find?_map]; rfl
def Bare (s s' : Now (Tm W₀ lab σ)) (r r' : Option (Message (Gm W₀ lab σ)) × Now (Tm W₀ lab σ)) : Prop :=
  r.1 = r'.1 ∧ (∀ y ∈ r.1, carried y = none) ∧ Keeps s s' r.2 r'.2
def Drawn (m : ℕ) (s s' : Now (Tm W₀ lab σ)) (u u' : Key → Option (Message (Gm W₀ lab σ)) × Now (Tm W₀ lab σ)) : Prop :=
  ∃ (y : Rime.Signed) (msg : Mark σ → Message (Gm W₀ lab σ)), y.1.length < 256 ∧ y.1 ≠ [] ∧ Carry msg ∧ ∀ t t',
    (u t).1 = some (msg (mk y t)) ∧ (u' t').1 = some (msg (mk y t')) ∧ en (u t).2 = en (u' t').2 ∧
    Sets m (mk y t) s (u t).2 ∧ Sets m (mk y t') s' (u' t').2
theorem less_set (s : Now (Tm W₀ lab σ)) (m i) {o} (n : held o = none) (G') :
    Less s ({ s.1 with runs := s.1.runs.set m (i, o) }, G') := fun k z h =>
  (mark_set s m i o G' k z h).elim (·.2) fun e => by rw [n] at e; cases e.2
theorem cq_tail (st : Stamps K) {γ : Type} {R : γ → γ → Prop} {D : (Key → γ) → (Key → γ) → Prop}
    {q : Y (Tm W₀ lab σ) (Todo (Gm W₀ lab σ).W.identity (Next (Gm W₀ lab σ)) × Dig)} (hq : Identity.Ends Form q)
    {sp : Y (Tm W₀ lab σ) (Message (Gm W₀ lab σ))} (hs : Identity.Ends (carried · = none) sp) (s : Dig) (vk) (k : Party (Gm W₀ lab σ))
    (fin fin' : Option (Message (Gm W₀ lab σ)) → Option (Job (Gm W₀ lab σ).W.identity (Next (Gm W₀ lab σ)) × Dig) →
      Option (Next (Gm W₀ lab σ)) × List (Party (Gm W₀ lab σ) × Rime.Signed) → γ)
    (hb : ∀ y j o, (∀ z ∈ y, carried z = none) → held (o.1.bind (·.2)) = none → R (fin y j o) (fin' y j o))
    (hd : ∀ c d U f e, Form (.sign c d U f, e) → let y : Rime.Signed := (context c, d.bytes)
      D (fun t => fin (some (f (mk y t)).1) (some (.sign c d t f, e)) (some (f (mk y t)), [(k, y)]))
        fun t => fin' (some (f (mk y t)).1) (some (.sign c d t f, e)) (some (f (mk y t)), [(k, y)])) :
    Cq g R D ((as k (q >>= Identity.finish (T := Tm W₀ lab σ) s) >>= fun j => Job.run vk k (j.map (·.1)) >>= fun o =>
        o.1.elim (as k sp) (fun x => pure (some x.1)) >>= fun y => pure (fin y j o)).via K)
      ((as k (q >>= Identity.finish (T := Tm W₀ lab σ) s) >>= fun j => Job.run vk k (j.map (·.1)) >>= fun o =>
        o.1.elim (as k sp) (fun x => pure (some x.1)) >>= fun y => pure (fin' y j o)).via K) := by
  have spill (j l) : Cp g R ((as k sp >>= fun y => pure (fin y j (none, l))).via K) ((as k sp >>= fun y => pure (fin' y j (none, l))).via K) := by
    rw [Hop.via_bind, Hop.via_bind, Swing.as_via]
    exact (cp_same (Keygen.leaves_via _ hs)).bind fun y _ e => e.1 ▸ cp_pure (hb y j _ e.2 rfl)
  have e : (as k (q >>= Identity.finish (T := Tm W₀ lab σ) s)).via K = q.run.via (Swing.own K k) >>= fun o =>
      o.elim (pure none) fun a => (Identity.finish (T := Tm W₀ lab σ) s a).run.via (Swing.own K k) :=
    (Swing.as_via ..).trans ((Hop.via_bind _ q.run _).trans (congrArg _ (funext fun o => by cases o <;> rfl)))
  rw [Hop.via_bind, Hop.via_bind, e, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine (cp_same (Keygen.leaves_via _ hq)).then ?_
  rintro o _ ⟨rfl, h⟩
  rcases o with _ | ⟨b | ⟨c, d, U, f⟩, e⟩
  · exact (spill none []).cq
  · exact (cp_pure (hb (some b.1) (some (.done b, e)) (some b, []) (fun _ u => Option.some.inj u ▸ (h _ rfl).1) (h _ rfl).2)).cq
  have w : (Identity.finish (T := Tm W₀ lab σ) s (Todo.sign c d U f, e)).run.via (Swing.own K k) =
      .draw (unif Key) fun t => pure (some (Job.sign c d t f, e)) := by
    show (Swing.own K k (.h (.draw s U .sig))).bind _ = _
    rw [st.draw]; rfl
  have job (t : Key) : (Job.run (T := Tm W₀ lab σ) vk k (some (.sign c d t f))).via K = pure (if Honest k then
      (if vk.isSome then some (f (mk (context c, d.bytes) t)) else none, [(k, context c, d.bytes)]) else (none, [])) := by
    rw [Job.run]
    split_ifs with a b
    all_goals first | rfl | rw [Hop.via_map, Keygen.via_call, st.sign]
    · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 b
      exact congrArg Prog.ret (by simp [Option.filter, mk])
    · obtain rfl : vk = none := by simpa using b
      exact congrArg Prog.ret (by simp [Option.filter])
  rw [Option.elim_some, w]
  show Cq g R D (.draw (unif Key) fun t => (Job.run vk k (some (.sign c d t f)) >>= _).via K)
    (.draw (unif Key) fun t => (Job.run vk k (some (.sign c d t f)) >>= _).via K)
  have go {δ : Type} (t : Key) (n : _ → Shell.Full (Tm W₀ lab σ) δ) : (Job.run vk k (some (.sign c d t f)) >>= n).via K = (n _).via K :=
    (Hop.via_bind ..).trans (congrArg (· >>= fun a => (n a).via K) (job t))
  rw [funext fun t => go t _, funext fun t => go t _]
  split_ifs
  · exact cq_family (hd c d U f e (h _ rfl))
  · exact (cp_draw fun t => spill _ _).cq
  · exact (cp_draw fun t => spill _ _).cq
theorem cq_step (st : Stamps K) (m) {s s' : Now (Tm W₀ lab σ)} (h : en s = en s') {r r'}
    (v : Replied (markAt s m) (markAt s' m) r r') :
    Cq g (Bare s s') (Drawn m s s') ((Shell.serve (.step m r) s).via K) ((Shell.serve (.step m r') s').via K) := by
  obtain ⟨I, P', f', rfl, i, j⟩ := en_form h
  obtain ⟨s, P, u, f⟩ := s
  have idle : Cq g (Bare (s, ⟨P, u, f⟩) ({ s with runs := I }, ⟨P', u, f'⟩)) (Drawn m (s, ⟨P, u, f⟩) ({ s with runs := I }, ⟨P', u, f'⟩))
      (pure (none, (s, ⟨P, u, f⟩))) (pure (none, ({ s with runs := I }, ⟨P', u, f'⟩))) :=
    (cp_pure ⟨rfl, nofun, h, Less.refl _, Less.refl _⟩).cq
  unfold Shell.serve
  rcases f with _ | f <;> rcases f' with _ | f' <;> try cases j
  swap
  · rw [if_pos (.inr rfl), if_pos (.inr rfl)]; exact idle
  rw [if_neg (by simp [Call.isOra]), if_neg (by simp [Call.isOra]), Hop.via_bind, Hop.via_bind]
  refine (cp_of_map (Option.map (List.map ef)) ?_).then fun l l' e => ?_
  · have b := congrArg (fun q : Y (Tm W₀ lab σ) _ => (Shell.low (q.run.via base)).via K) (brought_eq s i m v)
    simpa only [OptionT.run_map, Hop.via_map, low_map] using b
  have e' := spot_ef ((s, ⟨P, u, none⟩) : Now (Tm W₀ lab σ)) l
  rw [e, ← spot_ef] at e'
  rw [spot_eq s I P P' u none none]
  generalize Shell.spot ((s, ⟨P, u, none⟩) : Now (Tm W₀ lab σ)) l = o at e'
  generalize Shell.spot ((s, ⟨P, u, none⟩) : Now (Tm W₀ lab σ)) l' = o' at e'
  rcases o with _ | y <;> rcases o' with _ | y' <;> try cases e'
  swap
  · exact (cp_pure ⟨rfl, nofun, en_of (s := s) i e', Less.refl _, Less.refl _⟩).cq
  obtain ⟨seed, vk, _ | p, away, J, signers, links, log⟩ := s
  · exact idle
  rcases at_cases i m with ⟨a, a'⟩ | ⟨k, a, a'⟩ | ⟨k, a, a', c, c', n⟩
  · simp only [work', a, a']; exact idle
  · simp only [work', a, a']; exact idle
  simp only [markAt, c, c', Option.bind_some] at v
  obtain ⟨t₁, t₂, t₃⟩ := todo_eq p k n v
  simp only [work', c, c', plan_todo, ← t₁, ← t₂, ← t₃]
  refine cq_tail st (form_todo p k a r) (bare_spill k a r) _ _ _ _ _ (fun y j o b n => ⟨rfl, b, ?_, less_set _ _ _ n _, less_set _ _ _ n _⟩)
    fun c d U f e w => ⟨_, fun z => (f z).1, w.1, context_ne c, w.2.1, fun t t' => ⟨rfl, rfl, ?_, fun x z b => ?_, fun x z b => ?_⟩⟩
  · exact en_of (s := ⟨seed, vk, some p, away, J, signers, links, log⟩) (er_set i _ _ rfl) rfl
  · exact en_of (s := ⟨seed, vk, some p, away, J, signers, links, log⟩) (er_set i _ _ (w.2.2.1 _ _ rfl)) rfl
  · exact (mark_set _ _ _ _ _ x z b).imp_right fun b => ⟨b.1, w.2.2.2 _ _ b.2⟩
  · exact (mark_set _ _ _ _ _ x z b).imp_right fun b => ⟨b.1, w.2.2.2 _ _ b.2⟩
theorem serve_ack (j gid t) (s : Now (Tm W₀ lab σ)) (n : s.2.forged = none) :
    Shell.serve (.away j (.ack gid t)) s = work' (.away j (.ack gid t)) s := by
  unfold Shell.serve; rw [if_neg (by simp [Call.isOra, n])]; rfl
theorem ack_form (st : Stamps K) (j gid) {s s' : Now (Tm W₀ lab σ)} (h : en s = en s') : ∃ (o : Bool) (u u' : Now (Tm W₀ lab σ)),
    Keeps s s' u u' ∧ ∀ t, let x := if o then some (mk (context "ack", B.bytes gid) t) else none
      (Shell.serve (.away j (.ack gid t)) s).via K = pure (x, u) ∧ (Shell.serve (.away j (.ack gid t)) s').via K = pure (x, u') := by
  obtain ⟨I, P', f', rfl, i, e⟩ := en_form h
  obtain ⟨s, P, u, f⟩ := s
  have same : Keeps (s, ⟨P, u, f⟩) ({ s with runs := I }, ⟨P', u, f'⟩) (s, ⟨P, u, f⟩) ({ s with runs := I }, ⟨P', u, f'⟩) :=
    ⟨h, Less.refl _, Less.refl _⟩
  rcases f with _ | f <;> rcases f' with _ | f' <;> try cases e
  swap
  · exact ⟨false, _, _, same, fun _ => ⟨rfl, rfl⟩⟩
  by_cases a : Honest (G := Gm W₀ lab σ) j
  · refine ⟨(s.vk j).isSome, (s, ⟨P, (j, context "ack", B.bytes gid) :: u, none⟩),
      ({ s with runs := I }, ⟨P', (j, context "ack", B.bytes gid) :: u, none⟩), ⟨en_of (s := s) i rfl, fun _ _ h => h, fun _ _ h => h⟩, fun t => ?_⟩
    have one (J Q) : (Shell.serve (.away j (.ack gid t)) (({ s with runs := J }, ⟨Q, u, none⟩) : Now (Tm W₀ lab σ))).via K =
        pure (if (s.vk j).isSome then some (mk (context "ack", B.bytes gid) t) else none,
          { s with runs := J }, ⟨Q, (j, context "ack", B.bytes gid) :: u, none⟩) := by
      rw [serve_ack _ _ _ _ rfl]
      simp only [work']
      rw [if_pos ⟨a, fun _ _ => nofun⟩]
      show (Job.run (s.vk j) j (some (.sign "ack" gid t id)) >>= _).via K = _
      rw [Job.run, dif_pos a, Hop.via_bind, Hop.via_map, Keygen.via_call, st.sign]
      cases s.vk j <;> exact congrArg Prog.ret (by simp [Option.filter, mk, Away.root])
    exact ⟨one s.runs P, one I P'⟩
  · refine ⟨false, _, _, same, fun t => ⟨?_, ?_⟩⟩
    all_goals
      rw [serve_ack _ _ _ _ rfl]
      simp only [work']
      rw [if_neg fun k => a k.1]; rfl
end Rime.Shake.Identity.Token
