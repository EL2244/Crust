import NunatakCores.Wire.All.Proof.Steps
/-! # The game with all entries beside the game with one hidden signer -/
noncomputable section
namespace NunatakCores.Wire.All
open Classical Finset Function Common Common.KeyOnly Entries
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {e : Extra Γ} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key}
variable {k : Γ.Party → R.Keys} {M : Entries.Notes p Γ} {B : Book p Γ} {X : Full p Γ} {W : Side p Γ} {s : Seen p} {V : Vault p} {L : Links p R}
variable {c : Name → PMF High}

variable (e C' Q key k) in
def front : (x : Bytes ⊕ Move p R) → State p R → P (Two (fun _ => Out) Move.Reply x × State p R)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => move e C' Q key k x s
/-- The attempt whose dither a call may read. -/
def nameOf : Call p Γ → Option Name
  | .act n (.top i ..) | .act n (.openBlock i ..) | .act n (.openNonce i _) | .act n (.finish i ..) => some (n, i)
  | _ => none
variable (p R) in
abbrev Rest := (Entries.Notes p Γ × Book p Γ × Full p Γ) × Links p R
variable (Q) in
def kind : Bytes ⊕ Move p R → Rest p R → Touch Name
  | .inl _, _ => .idle
  | .inr (.old x _, _), t => (nameOf x).elim .idle fun a => if t.1.2.1.rounds a = none then .idle else .read a
  | .inr (.step n x, _), t => Entries.kind Q (.inr (.step n x)) t.1
variable (e C' Q g key k) in
def core (x : Bytes ⊕ Move p R) (t : Rest p R) (u : High) : PMF (Two (fun _ => Out) Move.Reply x × Rest p R) :=
  (fixed (V := fun _ => Out) g (front e C' Q key k x ((t.1.1, t.1.2.1, t.1.2.2, fun _ => u), t.2))).map
    fun r => (r.1, (r.2.1.1, r.2.1.2.1, r.2.1.2.2.1), r.2.2)

theorem post_congr {U U' : Name → High} {N : Named R} {j} {l : Label p} (h : B.rounds l.attempt ≠ none → U l.attempt = U' l.attempt) :
    post C' key k N B X U L j l = post C' key k N B X U' L j l := by
  simp only [post]; split
  next z => rw [h (z.trans_ne nofun)]
  next => rfl
theorem sends_name {x : Call p Γ} {o j l} (h : sends B x o = some (j, l)) : nameOf x = some l.attempt := by
  unfold sends at h
  split at h
  · cases h; rfl
  · obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 h; rfl
  · obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 h; rfl
  · cases h
theorem top_name {x : Call p Γ} {a} (h : some a = topName x B) : nameOf x = some a ∧ B.rounds a ≠ none := by
  unfold topName at h; split at h
  · split_ifs at h with z; cases h; exact ⟨rfl, z⟩
  · cases h
theorem move_other {x : Call p Γ} (h : ¬ Wire.Finishes x) (st : Stays x) (N : Named R) (s W) : move e C' Q key k (.old x st, N) (s, W) =
    Entries.move e Q key (.old x st) s >>= fun o => (fun m => ((o.1, m.1), o.2, m.2)) <$> sample ((sends o.2.2.1 x o.1).elim (.pure (none, W))
      fun z => post C' key k N o.2.2.1 o.2.2.2.1 o.2.2.2.2 W z.1 z.2) := by
  cases x with
  | act n y => cases y <;> first | rfl | exact (h trivial).elim
  | _ => rfl
/-- A call that stays, with one dither in place of all. -/
def oldOn (e : Extra Γ) (C' : Finset Γ.Party) (Q : ℕ) (g : Bytes → Out) (key : Key) (k : Γ.Party → R.Keys) (x : Call p Γ) (st : Stays x) (N : Named R)
    (t : Rest p R) (u : High) : PMF ((x.Reply × Option (Message p R)) × Rest p R) :=
  (Entries.core Q g key e (.inr (.old x st)) t.1 u).bind fun o => ((sends o.2.2.1 x o.1).elim (.pure (none, t.2))
    fun z => post C' key k N o.2.2.1 o.2.2.2 (fun _ => u) t.2 z.1 z.2).map fun m => ((o.1, m.1), o.2, m.2)
theorem old_reads {x : Call p Γ} (h : ¬ Wire.Finishes x) (st : Stays x) (N : Named R) (U : Name → High) (u : High)
    (hu : ∀ a, nameOf x = some a → B.rounds a ≠ none → U a = u) :
    fixed (V := fun _ => Out) g (front e C' Q key k (.inr (.old x st, N)) ((M, B, X, U), L)) =
      (oldOn e C' Q g key k x st N ((M, B, X), L) u).map fun r => (r.1, (r.2.1.1, r.2.1.2.1, r.2.1.2.2, U), r.2.2) := by
  have d := deep_dithers (g := g) (key := key) (only_all (Q := Q) st B) X (U := U) (U' := fun _ => u)
    fun a z => hu a (top_name z).1 (top_name z).2
  simp only [front, move_other h, fixed_seq, fixed_fmap, fixed_draw, oldOn, Entries.core, Entries.front, Entries.move, d, PMF.bind_map,
    PMF.map_bind, PMF.map_comp, comp_def]
  refine bind_congr_support _ fun o ho => ?_
  have gr := leaves_fixed (leaves_serve (grows_step (Q := Q) st B) _ _) _ _ ho
  rcases z : sends o.1.2 x o.1.1 with _ | ⟨j, l⟩
  · rfl
  · simp only [Option.elim]; rw [post_congr (U' := fun _ => u) fun y => hu _ (sends_name z) (gr.rounds ▸ y)]
theorem core_old {x : Call p Γ} (h : ¬ Wire.Finishes x) (st : Stays x) (N : Named R) (t : Rest p R) (u : High) :
    core e C' Q g key k (.inr (.old x st, N)) t u = oldOn e C' Q g key k x st N t u := by
  rw [core, old_reads h st N _ u fun _ _ _ => rfl, PMF.map_comp]; exact PMF.map_id _
theorem finish_reads (n i j ψ st) (N : Named R) (U : Name → High) (u : High) (hu : B.rounds (n, i) ≠ none → U (n, i) = u) :
    fixed (V := fun _ => Out) g (front e C' Q key k (.inr (.old (.act n (.finish i j ψ)) st, N)) ((M, B, X, U), L)) =
      (core e C' Q g key k (.inr (.old (.act n (.finish i j ψ)) st, N)) ((M, B, X), L) u).map
        fun r => (r.1, (r.2.1.1, r.2.1.2.1, r.2.1.2.2, U), r.2.2) := by
  simp only [core, front, move]
  cases waits B (n, i) j with
  | none => simp only [fixed_ret, PMF.pure_map]
  | some v =>
    simp only []; split_ifs
    · simp only [fixed_fmap, fixed_draw, PMF.map_comp, comp_def]; rw [post_congr (U' := fun _ => u) hu]
    all_goals simp only [fixed_ret, PMF.pure_map]
theorem core_step (n x) (N : Named R) (t : Rest p R) (u) : core e C' Q g key k (.inr (.step n x, N)) t u =
    (Entries.core Q g key e (.inr (.step n x)) t.1 u).map fun r => ((r.1, none), r.2, t.2) := by
  simp only [core, front, move, Entries.core, Entries.front, fixed_fmap, PMF.map_comp, comp_def]

theorem front_early (x : Bytes ⊕ Move p R) (t : State p R) :
    (fixed (V := fun _ => Out) g (front e C' Q key k x t)).map (fun r => (r.1, ((r.2.1.1, r.2.1.2.1, r.2.1.2.2.1), r.2.2), r.2.1.2.2.2)) =
      early (unif High) 0 (kind Q) (core e C' Q g key k) x (((t.1.1, t.1.2.1, t.1.2.2.1), t.2), t.1.2.2.2) := by
  obtain ⟨⟨M, B, X, U⟩, L⟩ := t
  rcases x with x | ⟨⟨x, st⟩ | ⟨n, x⟩, N⟩
  · simp only [early, kind, core, front, fixed_fmap, fixed_ask, PMF.pure_map]
  · have one (u) (hu : ∀ a, nameOf x = some a → B.rounds a ≠ none → U a = u) :
        (fixed (V := fun _ => Out) g (front e C' Q key k (.inr (.old x st, N)) ((M, B, X, U), L))).map
          (fun r => (r.1, ((r.2.1.1, r.2.1.2.1, r.2.1.2.2.1), r.2.2), r.2.1.2.2.2)) =
        (core e C' Q g key k (.inr (.old x st, N)) ((M, B, X), L) u).map fun r => (r.1, r.2, U) := by
      rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
      · rw [finish_reads n i j ψ st N U u (hu _ rfl), PMF.map_comp]; rfl
      · rw [old_reads h st N U u hu, core_old h, PMF.map_comp]; rfl
    simp only [early, kind]
    rcases z : nameOf x with _ | a
    · exact one 0 (by simp [z])
    · by_cases y : B.rounds a = none
      · simp only [Option.elim, if_pos y]; exact one 0 fun a' h h' => by rw [z] at h; cases h; exact absurd y h'
      · simp only [Option.elim, if_neg y]; exact one _ fun a' h _ => by rw [z] at h; cases h; rfl
  · have := congrArg (PMF.map fun r => ((r.1, (none : Option (Message p R))), (r.2.1, L), r.2.2))
      (Entries.front_early (e := e) (Q := Q) (g := g) (key := key) (.inr (.step n x)) (M, B, X, U))
    simp only [front, move, Entries.front, fixed_fmap, PMF.map_comp, comp_def] at this ⊢
    rw [this]
    simp only [early, kind]
    split <;> simp only [core_step, PMF.map_bind, PMF.map_comp, comp_def]

/-- Both games send the same message. -/
theorem post_eq (ok : e.Ok) (h : Rel Q g key M X c B W s V) (f : Fine Q g key (B, s, V)) {j} {l : Label p} (sent : Sent B j l) (N : Named R) {ρ}
    (hρ : ∀ a v ψ r, l = .release a v ψ → B.At a.1 r → ρ = mine W.masks W.bits r a j) :
    post C' key k N (plain B) X (fun _ => V.dithers l.attempt) L j l = postOn Links.send C' key k { N with rest := ρ } (B, s, V) L j l := by
  obtain ⟨r, hr, hj⟩ := sent.crew f
  have rd := f.rounded _ _ (sent.top f)
  have num := f.numbered rd
  obtain ⟨⟨ρ₀, void⟩, z⟩ := Option.ne_none_iff_exists'.1 rd
  have en : B.entered l.attempt ≠ none := fun y => num ((h.inv.linked.number _).2 y)
  simp only [post, postOn, show (plain B).requests = B.requests from rfl, show (plain B).rounds = B.rounds from rfl,
    show B.requests[_]? = _ from hr, show B.rounds _ = _ from z, Option.elim, values, show roundOf B l.attempt = ρ₀ by rw [roundOf, z]; rfl]
  congr 1
  have ag := h.agree
  have items : (X.draw l.attempt (V.dithers l.attempt)).items.1.xi = (V.draw s l.attempt).items.1.xi ∧
      (X.draw l.attempt (V.dithers l.attempt)).items.2 = (V.draw s l.attempt).items.2 := by
    simp only [Full.draw, Vault.draw, h.inv.exact.copies, Option.getD_none, Vault.items, ag.plans _ num, ag.cores, (ag.xi _).1, and_self]
  have top : (X.draw l.attempt (V.dithers l.attempt)).top ⟨⟨default, 0, 0⟩, fun b => X.named ((X.plans l.attempt).block b), 0⟩ ρ₀ =
      (V.draw s l.attempt).top (s.tries l.attempt).setting ρ₀ := by
    funext i
    rw [h.inv.wf.setting _ num]
    simp only [Draw.top, items.2, Seen.setting, ag.named, ag.plans _ num]
    rfl
  have low : (X.draw l.attempt (V.dithers l.attempt)).xi' = (V.draw s l.attempt).xi' := funext fun i => by simp only [Draw.xi', items.2]
  cases l with
  | release a v ψ =>
    funext i
    obtain ⟨-, e2, e3, -⟩ := h.entered _ r en hr
    obtain ⟨b1, b2, b3, b4⟩ := h.begun (n := a.1) (i := a.2) hr (h.ins _ _ e3).1
    have nm : r.Names a.1 a.2 (.nonce (r.plan a.1 a.2).nonce) := ⟨b1, .inl rfl⟩
    have bits := (h.named ok hr b2 nm.has (((h.ins _ _ e3).2 r hr).1 _ nm)).1
    simp only [term, shared, ite_self, hρ a v ψ r rfl hr, mine, released, sum_singleton, bits, Label.attempt] at e2 ⊢
    split_ifs with y
    · simp only [y, update_self, e2, Draw.release, Vault.draw, h.inv.exact.copies, Option.getD_none, Vault.items, show (s.tries a).plan = _ from h.inv.linked.plan _ r en hr]
    · rw [update_of_ne y, (h.masks _ j).resolve_right fun ⟨r', x, z⟩ => by cases hr.unique x; exact y z]
  | _ => simp only [term, shared, top, low, items.1]

variable (Q g key) in
def Tied (t : Rest p R × (Name → PMF High)) (u : (Entries.Notes p Γ × Book p Γ × Side p Γ) × Base p Γ × Links p R) : Prop :=
  u.2.1.1 = u.1.2.1 ∧ u.2.2 = t.1.2 ∧ Both Q g key (t.1.1, t.2) (u.1, u.2.1.2) ∧ Fine Q g key u.2.1
theorem coupled_support {α β : Type} {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (h : Coupled Rel 1 0 a b) {P : β → Prop}
    (hP : ∀ y ∈ b.support, P y) : Coupled (fun x y => Rel x y ∧ P y) 1 0 a b := fun F F' one le => by
  rw [mean_congr b (g' := fun y => if P y then F' y else ⊤) fun y hy => (if_pos (hP y hy)).symm]
  exact h F _ one fun x y r => by split_ifs with z; exacts [le x y ⟨r, z⟩, le_top]
theorem wire_fine (ok : Γ.Ok) (x) (u : Base p Γ × Links p R) (f : Fine Q g key u.1) : ∀ r ∈ (wire C' Q g key k x u).support, Fine Q g key r.2.1 := by
  intro r hr
  rcases x with x | ⟨x, N⟩
  · rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  replace hr := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨r, hr, rfl⟩ := hr
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
  · simp only [moveOn, finishOn] at hr
    split at hr
    · split_ifs at hr
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact f.ended ..
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact f.close ..
      · rwa [(PMF.mem_support_pure_iff _ _).1 hr]
    · rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  · rw [moveOn_other h] at hr
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (f.step ok ho).1

theorem couple (ok : e.Ok) (x : Bytes ⊕ Move p R) (t u) (h : Tied Q g key t u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tied Q g key r.2 r'.2) 1 0 (lazily (unif High) 0 (kind Q) (core e C' Q g key k) x t)
      (under (wire C' Q g key k) (outer e Q) x u) := by
  obtain ⟨⟨⟨M', B', X⟩, L⟩, c⟩ := t
  obtain ⟨⟨M, B, W⟩, ⟨B₂, s, V⟩, L₂⟩ := u
  obtain ⟨rfl, rfl, both, f⟩ : B₂ = B ∧ L₂ = L ∧ Both Q g key ((M', B', X), c) ((M, B, W), s, V) ∧ Fine Q g key (B₂, s, V) := h
  obtain ⟨rfl, rfl, h⟩ : M' = M ∧ B' = plain B₂ ∧ Rel Q g key M X c B₂ W s V := both
  rename' M' => M, B₂ => B, L₂ => L
  suffices Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.2.1.1 = r'.2.1.2.1 ∧ r'.2.2.2 = r.2.1.2 ∧ Both Q g key (r.2.1.1, r.2.2) (r'.2.1, r'.2.2.1.2)) 1 0
      (lazily (unif High) 0 (kind Q) (core e C' Q g key k) x (((M, plain B, X), L), c)) (under (wire C' Q g key k) (outer e Q) x ((M, B, W), (B, s, V), L)) by
    refine (coupled_support this (P := fun r => Fine Q g key r.2.2.1) fun r hr => ?_).mono (fun _ _ z => ⟨z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2⟩) le_rfl le_rfl
    obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_inv (Inv := fun u => Fine Q g key u.1) (wire_fine ok.parties) _ (s := ((B, s, V), L)) f r hr'
  rcases x with x | ⟨⟨x, st⟩ | ⟨n, x⟩, N⟩
  · simp only [lazily, kind, core, front, fixed_fmap, fixed_ask, PMF.pure_map, under, outer, lawWith_map, lawWith_call]
    have : wire C' Q g key k (.inl x) ((B, s, V), L) = .pure (g x, (B, s, V), L) := rfl
    rw [this, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, rfl, h⟩
  swap
  · have := Coupled.map (f := fun r => ((r.1, (none : Option (Message p R))), (r.2.1, L), r.2.2))
      (g := fun r => ((r.1, (none : Option (Message p R))), r.2.1, (r.2.1.2.1, r.2.2), L))
      (Rel := fun r r' => r.1 = r'.1 ∧ r'.2.2.1.1 = r'.2.1.2.1 ∧ r'.2.2.2 = r.2.1.2 ∧ Both Q g key (r.2.1.1, r.2.2) (r'.2.1, r'.2.2.1.2))
      ((Entries.couple (g := g) (key := key) (Q := Q) ok (.inr (.step n x)) ((M, plain B, X), c) ((M, B, W), s, V) ⟨rfl, rfl, h⟩).mono
        (fun r r' z => ⟨by rw [z.1], rfl, rfl, z.2⟩) le_rfl le_rfl)
    convert this using 1
    · simp only [lazily, kind]
      split <;> simp only [core_step, PMF.map_bind, PMF.map_comp, comp_def]
    · simp only [under, outer, relay_step ok.parties h.inv, Entries.outer, PMF.map_comp, comp_def]
  obtain ⟨u, hu, lz⟩ : ∃ u, (∀ a, nameOf x = some a → B.rounds a ≠ none → V.dithers a = u) ∧
      lazily (unif High) 0 (kind Q) (core e C' Q g key k) (.inr (.old x st, N)) (((M, plain B, X), L), c) =
        (core e C' Q g key k (.inr (.old x st, N)) ((M, plain B, X), L) u).map fun r => (r.1, r.2, c) := by
    simp only [lazily, kind, show (plain B).rounds = B.rounds from rfl]
    rcases z : nameOf x with _ | a
    · exact ⟨0, nofun, rfl⟩
    · by_cases y : B.rounds a = none
      · exact ⟨0, by rintro _ ⟨⟩ h; exact absurd y h, by simp only [Option.elim, if_pos y]⟩
      · have en : B.entered a ≠ none := fun z => f.numbered y ((h.inv.linked.number _).2 z)
        obtain ⟨r, hr, -⟩ := h.inv.sound.entered a en
        have := (h.entered a r en hr).1
        refine ⟨V.dithers a, by rintro _ ⟨⟩ _; rfl, ?_⟩
        simp only [Option.elim, if_neg y, this, PMF.pure_bind]
        rw [← this, update_eq_self]
  rw [lz]
  simp only [under, outer, relay, lawWith_map, ask, lawWith_call, wire, shown, PMF.map_comp, comp_def]
  refine .map ?_
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | no
  · simp only [core, front, move, moveOn, finishOn, show waits (plain B) (n, i) j = waits B (n, i) j from rfl,
      show told (plain B) = told B from rfl]
    rcases w : waits B (n, i) j with _ | v
    · simp only [fixed_ret, PMF.pure_map]; exact .pure ⟨rfl, trivial, rfl, rfl, rfl, h⟩
    have gr (S) (i' : Inv Q g key { B.close j (n, i) with sent := S } s V) : Rel Q g key M X c { B.close j (n, i) with sent := S } W s V :=
      h.old { Entries.Grows.refl B with } i' h.agree (.refl ..)
    simp only []; split_ifs
    · obtain ⟨-, r, hr, -, op, -⟩ := h.inv.sound.phase _ _ _ _ (waits_some w)
      have tp := (h.inv.sound.opens _ _ _ _ op).1.1
      have := post_eq (C' := C') (k := k) (L := L) (l := .release (n, i) v ψ) (j := j) ok (gr _ (f.ended j (n, i)).inv) (f.ended j (n, i))
        ⟨by simp, _, tp⟩ N (ρ := rest B W (.act n (.finish i j ψ))) (by
          rintro _ _ _ r' ⟨⟩ hr'; simp only [rest, show B.requests[n]? = some r' from hr', Option.elim])
      simp only [fixed_fmap, fixed_draw, PMF.map_comp, comp_def]
      refine .map ((Coupled.of_eq ?_).mono (fun _ _ z => z ▸ ⟨rfl, trivial, rfl, rfl, rfl, gr _ (f.ended j (n, i)).inv⟩) le_rfl le_rfl)
      rw [← hu _ rfl (f.rounded _ j (tp.trans_ne nofun))]; exact this
    · simp only [fixed_ret, PMF.pure_map]; exact .pure ⟨rfl, trivial, rfl, rfl, rfl, gr _ (f.close j (n, i)).inv⟩
    · simp only [fixed_ret, PMF.pure_map]; exact .pure ⟨rfl, trivial, rfl, rfl, rfl, h⟩
  · rw [core_old no, moveOn_other no, oldOn, otherOn]
    have step := couple_old (g := g) (key := key) ok h st (u := u) fun a z => hu a (top_name z).1 (top_name z).2
    have same (o : x.Reply) : complete B W x o = o := by
      cases x with
      | act n y => cases y <;> first | rfl | exact (no trivial).elim
      | _ => rfl
    simp only [Entries.relay, same, run_map] at step
    have step' : Coupled (fun r r' => r.1 = r'.1 ∧ Both Q g key (r.2, c) ((M, r'.2.1, W), r'.2.2)) 1 0
        (Entries.core Q g key e (.inr (.old x st)) (M, plain B, X) u) (base Q g key x (B, s, V)) := by
      rw [base_run ok.parties h.inv, ← PMF.map_id (Entries.core ..)]
      rw [← PMF.map_id (Entries.core ..)] at step
      exact .map step.of_map
    have := (coupled_support step' fun o ho => And.intro (f.step ok.parties ho) (And.intro
      (leaves_fixed (leaves_serve (grows_step (Q := Q) st B) _ _) _ _ (mem_base ho)).rounds
      (leaves_fixed (leaves_serve (sends_step (Q := Q) no B) _ _) _ _ (mem_base ho)).1)).bind (k₂ := 1) (ε₂ := 0)
      (Rel₂ := fun r r' => r.1 = r'.1 ∧ r'.2.2 = r.2.2 ∧ Both Q g key (r.2.1, c) ((M, r'.2.1.1, W), r'.2.1.2))
      (f := fun o => ((sends o.2.2.1 x o.1).elim (.pure (none, L))
        fun z => post C' key k N o.2.2.1 o.2.2.2 (fun _ => u) L z.1 z.2).map fun m => ((o.1, m.1), o.2, m.2))
      (f' := fun o => ((sends o.2.1 x o.1).elim (.pure (none, L))
        fun z => postOn Links.send C' key k { N with rest := rest B W x } o.2 L z.1 z.2).map fun m => ((o.1, m.1), o.2, m.2)) (by
      rintro ⟨o, M', B', X'⟩ ⟨_, B₂, s', V'⟩ ⟨⟨rfl, both⟩, ⟨f', kp⟩, rd, sn⟩
      obtain ⟨rfl, rfl, h'⟩ : M' = M ∧ B' = plain B₂ ∧ Rel Q g key M X' c B₂ W s' V' := both
      have pl : sends (plain B₂) x o = sends B₂ x o := by unfold sends; split <;> rfl
      simp only [pl]
      refine .map ((Coupled.of_eq ?_).mono (fun _ _ z => z ▸ ⟨rfl, rfl, rfl, rfl, h'⟩) le_rfl le_rfl)
      rcases z : sends B₂ x o with _ | ⟨j, l⟩
      · rfl
      · have ρ : B.rounds l.attempt ≠ none := rd ▸ f'.rounded _ _ ((sn j l z).1.top f')
        have : V'.dithers l.attempt = u := (congrArg Draw.dither (kp.draw _ ρ).1).trans (hu _ (sends_name z) ρ)
        simp only [Option.elim, ← this]
        exact post_eq ok h' f' (sn j l z).1 N fun a v ψ _ y => absurd y ((sn j l z).2 a v ψ))
    simpa only [mul_one, mul_zero, add_zero] using this.mono (fun _ _ z => ⟨z.1, trivial, z.2.1, z.2.2⟩) le_rfl le_rfl
end NunatakCores.Wire.All
