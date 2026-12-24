import Common.Threshold.Proof.Rounds.Evidence
import Common.Threshold.Proof.Rounds.Form
import Common.Threshold.Proof.MldsaUsual
/-! # The session with charges beside obedient cheaters, and the two controls -/
noncomputable section
namespace Common.Threshold.Rounds.Evidence
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Witness.GiveUp Sigs
open Votes (Open)
variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {code : ℕ × Ballot N → Bytes} {tag : ℕ → ℕ} {auth : Prop}
variable {g : (x : Q) → R x} {name : ℕ} {C : Finset (Fin N)}

abbrev static : Model (scheme (Γ := Γ) code tag) := Model.static fun c => c.T - 1
theorem static_open (s) : Open (static (Γ := Γ) (code := code) (tag := tag)) s :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ h => Nat.zero_lt_of_lt h.1⟩
/-- The keys, and the charge that each machine keeps. -/
abbrev Books (N : ℕ) (Γ : SigScheme Q R) := (Fin N → Γ.PK × Γ.SK) × (Fin N → Option (Charge N Γ))
def Keeps (x : Books N Γ) (i : Fin N) (d : Γ.SK × Option (Charge N Γ)) : Prop := d = ((x.1 i).2, x.2 i)
variable (g code tag) in
def Says (x : Books N Γ) (i : Fin N) (y : Input (scheme (Γ := Γ) code tag)) (o : (scheme (Γ := Γ) code tag).Out) : Prop :=
  (o.2 = x.2 i ∨ o.2 = none) ∧ ∀ t, y.2 = .inl t → ∀ m ∈ job code tag i y.1 t, o.2 = x.2 i ∧ o.1 ∈ (fixed g (Γ.sign (x.1 i).2 m)).support
variable (g) in
def Drawn (x : Books N Γ) (pub : Fin N → Γ.PK) : Prop := ∀ i, x.1 i ∈ (fixed g Γ.keygen).support ∧ pub i = (x.1 i).1
theorem stepwise (x : Books N Γ) : Stepwise (S := scheme (Γ := Γ) code tag) g (Keeps x) (Says code tag g x) := by
  rintro i run (y | y) d bad ⟨⟩ hl rfl ⟨⟩ _ r hr
  swap
  · cases hl
  rw [step_act, fixed_map] at hr
  obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  replace hr := hr'
  simp only [act] at hr
  cases hj : job code tag i run y with
  | none =>
    simp only [hj, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact ⟨rfl, .inr rfl, fun t e m hm => by cases e; rw [hj] at hm; cases hm⟩
  | some m =>
    simp only [hj, fixed_map] at hr
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, .inl rfl, fun t e m' hm => by cases e; rw [hj] at hm; cases hm; exact ⟨rfl, hs⟩⟩
theorem commands (pub s t m) : ((coordinator (Γ := Γ) code tag auth).lead pub s t m).Calls sends 0 := by
  refine Prog.Calls.map ?_
  cases t with
  | sign h P msg =>
    refine Prog.Calls.ite (Prog.Calls.bind_le (round_sends fun c x e => ?_) (b := 0) (fun _ => Prog.Calls.bind_le
      (oracles_sends _) (b := 0) (fun _ => Prog.Calls.bind_le (oracles_sends _) (b := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl) trivial
    split_ifs at e; cases e; rfl
  | _ => trivial
theorem starts (r) (hr : r ∈ (fixed g (scheme (Γ := Γ) code tag).setup).support) :
    Inv auth g name 0 (fun _ => none) [] (start C r) ∧ Bijective ((scheme (Γ := Γ) code tag).card r.1) ∧
      ∃ x : Books N Γ, (Drawn g x r.1 ∧ x.2 = fun _ => none) ∧ ∀ i, Keeps x i (r.2.1 i) := by
  obtain ⟨ks, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (fixed_map g _ _ ▸ hr)
  exact ⟨.start C _, bijective_id, (ks, fun _ => none), ⟨fun i => ⟨mem_support_each g _ ks hk i, rfl⟩, rfl⟩, fun _ => rfl⟩
theorem fitting {x b past u} {c : Config (scheme (Γ := Γ) code tag)}
    (me : Meek (coordinator code tag auth) (Keeps x) (Says code tag g x) name C b past u c)
    {k : ℕ × Finset (Fin N)} (hk : #(k.2 ∩ C) < k.1) : static.Fitting c.log ⟨k.1, k.2, ()⟩ := by
  have : ∀ X : Finset (Fin N), (∀ x, x ∈ X ↔ x ∈ k.2 ∧ ¬ c.log.Clean x) → #X < k.1 ∧ #X ≤ k.1 - 1 := fun X h => by
    rw [show X = k.2 ∩ C from Finset.ext fun x => by rw [h, mem_inter, show c.log.Clean x ↔ _ from me.clean x, not_not]]
    omega
  exact this _ fun x => mem_filter
variable {next : (Fin N → Γ.PK) → List (Record (scheme (Γ := Γ) code tag)) → Task (types N Γ)} {n : ℕ}
/-- All sessions are served, or in one of them a member gave no valid vote. -/
theorem served_or (hD : DetVerifier Γ) (hn : 0 < n) (pk : Picks C next) :
    let K := coordinator (Γ := Γ) code tag auth
    ∀ y ∈ (fixed g (static.play C (K.beside (obedient name next) n))).support, Sure g (K.served static {} name y.1 y.2) ∨
      ∃ x, Drawn g x y.2.log.pub ∧ ∃ i < n, ∃ (q : Request (types N Γ)) (f : Frame (scheme (Γ := Γ) code tag)), ∃ o,
        f.card ∈ q.signers ∧ Named q.share ∧ f.heard = some o ∧ Says code tag g x f.card (Nat.pair name i, .inl (.sign q)) o ∧
        (∀ v ∈ o.1, ¬ Sure g (Γ.verify (y.2.log.pub f.card) (code (tag (Nat.pair name i), q.share.key, q.msg)) v)) ∧
        (f.card ∉ C → (signer code tag f.card).Slipped {Nat.pair name i} g y.2.log) := by
  intro K y hy
  obtain ⟨e, x, m, b, u, ⟨dr, nc⟩, I, me, tasks⟩ := obedient_ends (F := fun x p => Drawn g x p ∧ x.2 = fun _ => none) stepwise
    inferInstance commands (fun _ _ _ _ _ => trivial) (Inv auth g name) starts (fun p l => by
      obtain ⟨k, m, e, -⟩ := pk p l; exact ⟨_, k.2, m, e⟩) (fun _ _ _ _ t h => h.session hD (static_open _) t) y hy
  obtain ⟨l, c⟩ := y
  refine or_iff_not_imp_right.2 fun lack => ?_
  have each : ∀ r l', r :: l' <:+ l → ∃ (k : ℕ × Finset (Fin N)) (msg : Bytes), r.task = .sign ⟨k, k.1, k.2, ()⟩ k.2 msg ∧
      (#(k.2 ∩ C) < k.1 ∧ k.1 ≤ #k.2) ∧ r.verdict.found = [] ∧ ∃ sig, r.verdict.sig = some sig ∧ Sure g ((scheme code tag).verify c.log.pub k msg sig) := by
    intro r l' q
    obtain ⟨k, msg, e', h₁, h₂⟩ := pk c.log.pub l'
    have sh := (I.shows r l' q).1
    have et := (tasks r l' q).trans e'
    simp only [Shows, et] at sh
    rw [if_pos (show Named ⟨k, k.1, k.2, ()⟩ from rfl)] at sh
    obtain ⟨vote, ok, G, ev, val, miss, guilt, inp, -⟩ := sh
    have sub : ∀ f ∈ r.frames, f ∈ l.flatMap (·.frames) := fun _ hf => List.mem_flatMap.2 ⟨r, q.subset List.mem_cons_self, hf⟩
    have all : ∀ j ∈ k.2 ∩ k.2, ok j := fun j hj => by_contra fun no => by
      obtain ⟨f, hf, rfl, bad⟩ := miss j hj no
      obtain ⟨o, i, ho, hi, w⟩ := (me.frames f (sub f hf)).1
      obtain rfl : i = f.card := hi
      rw [inp f hf] at w
      refine lack ⟨x, dr, l'.length, by rw [← e]; exact q.length_le, ⟨⟨k, k.1, k.2, ()⟩, k.2 ∩ k.2, msg, ()⟩, f, o, hj, rfl, ho, w,
        fun v hv => bad v (by rw [ho]; exact hv), fun hc => ?_⟩
      have cl : c.log.Clean f.card := (me.clean f.card).2 hc
      obtain ⟨y, hy, j', hj', ev'⟩ := I.sane.step (sub f hf) cl ((me.frames f (sub f hf)).2 cl)
      obtain rfl : j' = f.card := hj'
      rw [inp f hf] at ev'
      refine ⟨fun run hr y' o' n' e₁ => ?_, fun run hr => by rw [mem_singleton.1 hr]; exact ⟨_, _, _, ev'⟩⟩
      obtain rfl := mem_singleton.1 hr
      obtain ⟨rfl, rfl⟩ := I.sane.once _ _ _ _ _ _ _ _ e₁ ev'
      exact ⟨_, if_pos ⟨hj, rfl⟩, fun ⟨w, hw, sure⟩ => bad w (by rw [hy]; exact hw) sure⟩
    have none : G = ∅ := eq_empty_of_forall_notMem fun j hj => by
      obtain ⟨-, f, hf, z, hz, -⟩ := (guilt j).1 hj
      obtain ⟨o, i, ho, rfl, w⟩ := (me.frames f (sub f hf)).1
      rw [ho, Option.bind_some, w.1.elim (fun e => e.trans (by rw [nc])) id] at hz; cases hz
    refine ⟨k, msg, et, ⟨h₁, h₂⟩, ?_, _, by rw [ev], verifies val subset_rfl h₂ fun j hj => all j (by simpa using hj)⟩
    rw [ev, none, filter_false_of_mem fun j hj => not_not.2 (all j hj)]
    simp [names]
  obtain ⟨r, l', rfl⟩ := List.exists_cons_of_length_pos (show 0 < l.length from e ▸ hn)
  obtain ⟨k, msg, et, hk, -, sig, ev, ok⟩ := each r l' List.suffix_rfl
  refine goal_sure (et ▸ safe_sign me.cards.1 id rfl (fitting me hk.1) me.still)
    (fun _ f hf cl => .inl ((me.frames f hf).2 cl)) fun d hd b hb => ?_
  simp only [Coordinator.done, et, ev, Option.elim_some] at hd
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  refine ⟨fun _ _ _ x => x.elim, ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩, et ▸ has_whole hk.2, ok d hd, ⟨_, msg, et⟩, fun q hq => ?_,
    fun j _ => ⟨⟨j, rfl, trivial⟩, fun cl => ⟨cl, fun x hx _ => ?_, fun h => h.2⟩⟩⟩
  · rw [et] at hx; cases hx; exact subset_rfl
  · rw [et] at hx; cases hx
  · rw [et]; exact trivial
  · obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hq
    obtain ⟨_, _, _, _, e', -⟩ := each q l₂ (e ▸ List.suffix_append _ _)
    exact e'
  · rw [et] at hx; cases hx
    simp only [Record.Had, et]
    exact (holds_given (fun q hq => I.keys q (List.mem_cons_of_mem _ hq)) _ _).2 rfl
theorem serve_sure (hD : DetVerifier Γ) (hn : 0 < n) (pk : Picks C next) (g) (sg : Signs Γ g) :
    let K := coordinator (Γ := Γ) code tag auth; K.adv (obedient name next) static (.fixed g) C n (K.served static {}) = 1 := by
  intro K
  have := one_le_game (g := g) (M := static) (∅ : Finset Unit) (K.served static {} name) (fun _ => K.served static {} name)
    (K.beside (obedient name next) n) C fun y hy => by
    refine .inl ((served_or hD hn pk y hy).resolve_right fun ⟨x, dr, i, _, q, f, o, hs, nm, _, w, bad, _⟩ => ?_)
    obtain ⟨s, es, v⟩ := signs_some g sg _ _ (dr _).1 _ (w.2 _ rfl _ (if_pos ⟨hs, nm⟩)).2
    exact bad s es (by rw [(dr _).2]; exact v)
  rw [sum_empty, Env.pr_not] at this
  exact le_antisymm (Env.pr_le_one _ _) (sub_nonpos.1 this)
theorem unserved_le (hD : DetVerifier Γ) (hn : 0 < n) (pk : Picks ∅ next) (g) :
    let K := coordinator (Γ := Γ) code tag auth; let A := K.beside (obedient name next) n
    (Env.fixed g).Pr (Not <$> static.game ∅ (K.served static {} name) A) ≤
      ∑ x ∈ range n ×ˢ univ, static.adv (.fixed g) ∅ ((signer code tag x.2).slip {Nat.pair name x.1}) A := by
  intro K A
  refine one_le_game (M := static) (range n ×ˢ univ) (K.served static {} name) (fun x => (signer code tag x.2).slip {Nat.pair name x.1}) A ∅
    fun y hy => (served_or hD hn pk y hy).imp_right fun ⟨_, _, i, hi, _, f, _, _, _, _, _, _, sl⟩ =>
      ⟨(i, f.card), mem_product.2 ⟨mem_range.2 hi, mem_univ _⟩, fun b hb => ?_⟩
  rw [Signer.slip_fixed hD, PMF.support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ sl (by simp)
theorem caught : Caught := by
  intro Q R N Γ code tag auth B M C n hD op K
  refine Form.zero_of_fixed B C n _ fun g => ?_
  refine (game_le_sum (g := g) (M := M) (∅ : Finset Unit) (overlooked K M B.name) (fun _ => overlooked K M B.name) (K.beside B n) C
    fun y hy won => ?_).trans_eq sum_empty
  obtain ⟨-, m, u, I⟩ := life_ends (g := g) (K := K) (M := M) B C n (Inv auth g B.name) (fun r _ => .start C r)
    (fun _ _ _ _ h m => h.moves op m) (fun _ _ _ _ t h => h.session hD op t) y hy
  obtain ⟨r, l', e, -, -, d, -, b, hb, w⟩ := goal_won won
  have sh := (I.shows r l' (e ▸ List.suffix_rfl)).1
  obtain ⟨t, rs, v⟩ := r
  cases t with
  | sign h P msg =>
    dsimp only at hb
    rw [fixed_map, PMF.mem_support_map_iff] at hb
    obtain ⟨out, ho, rfl⟩ := hb
    obtain ⟨z, hz, w⟩ := w
    obtain ⟨f, hf, q⟩ := forall₂_right (support_mapM g _ _ _ ho) hz
    cases hc : f.heard.bind (·.2) with
    | none => rw [hc] at q; simp at q; exact (q w).elim
    | some y' =>
      rw [hc, Option.elim_some, fixed_map, PMF.mem_support_map_iff] at q
      obtain ⟨ok, hok, rfl⟩ := q
      obtain ⟨a, nm, hp, ne, no⟩ := w
      simp only [Shows, if_pos nm] at sh
      obtain ⟨vote, ok', G, ev, -, -, guilt, inp, -⟩ := sh
      rw [inp f hf] at hok
      refine (no ?_).elim
      rw [ev]
      exact List.mem_append_right _ (mem_names.2 ⟨_, (guilt _).2 ⟨hp, f, hf, y', hc, rfl, ne, (sure_iff g (hD _ _ _) hok).1 a⟩, rfl⟩)
  | _ => simp at hb; exact (hb w).elim

section Plant
variable {code : ℕ × Ballot 2 → Bytes} {m m' : Bytes}
  {find : (Fin 2 → Γ.PK) → Prog (Move (scheme (Γ := Γ) code tag)) Move.Reply (Option Γ.Sig)}
/-- If `find` keeps the invariants and gives a result that meets `Found`, each end frames party 1, or the result is no valid
signature. -/
theorem plant_ends (hD : DetVerifier Γ) (ne : m' ≠ m) (Found : Option Γ.Sig → Log (scheme (Γ := Γ) code tag) → Prop)
    (grow : ∀ o w w', Found o w → w'.pub = w.pub → w.events <:+ w'.events → Found o w')
    (finds : ∀ x b u c, Drawn g x c.log.pub → c.log.events = [] → Meek (coordinator code tag True) (Keeps x) (Says code tag g x) 0 ∅ b [] u c →
      ∀ y ∈ (guarded g (coordinator code tag True) 0 static [] (find b.1) u c).support,
        Meek (coordinator code tag True) (Keeps x) (Says code tag g x) 0 ∅ b [] y.1.2 y.2 ∧ Found y.1.1 y.2.log) :
    ∀ y ∈ (fixed g (static.play ∅ ((coordinator code tag True).beside (plant m m' find) 1))).support,
      Sure g ((coordinator code tag True).framed static 1 0 y.1 y.2) ∨ ∃ o, Found o y.2.log ∧ Once y.2.log ∧
        ¬ ∃ s ∈ o, Sure g (Γ.verify (y.2.log.pub 1) (code (tag (Nat.pair 0 0), (2, univ), m')) s) := by
  intro y hy
  obtain ⟨e, x, k, b, u, dr, ⟨I, -⟩, me, was⟩ := meek_ends (K := coordinator code tag True) (M := static) (F := Drawn g) stepwise
    inferInstance commands (fun _ _ _ _ _ => trivial) (fun k u l c => Inv True g 0 k u l c ∧ (l = [] → c.log.events = []))
    (Inv True g 0) (fun x c _ t => t = .sign both univ m ∧ ∃ o, Found o c.log ∧ ∀ s ∈ o, x.2 0 = some (1, m', s))
    (fun x p _ r c => r.task = .sign both univ m ∧ ∃ o, (∀ w, w.pub = p → c.log.events <:+ w.events → Found o w) ∧
      ∀ s ∈ o, x.2 0 = some (1, m', s))
    (fun r hr => by
      obtain ⟨a, b, x, c, d⟩ := starts (auth := True) (name := 0) (C := ∅) r hr
      exact ⟨⟨a, fun _ => by simp⟩, b, x, c.1, d⟩)
    (fun x k b u l c hl dr I me y hy => by
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
      have pl := plays_of_guarded _ _ _ y hy
      have I' := Plays.keeps (I := fun a => Inv True g 0 k a.1 [] a.2) (fun _ _ h mv => h.moves (static_open _) mv) pl I.1
      obtain ⟨a, ha, hy⟩ := (guarded_bind _ _ _ _).1 hy
      obtain ⟨me', fd⟩ := finds x b u c dr (I.2 rfl) me a ha
      obtain ⟨⟨o, u'⟩, c'⟩ := a
      have par : (univ : Finset (Fin 2)).toList = (Task.sign (both (Γ := Γ)) univ m).parties.toList := by
        simp [Task.parties, Task.old, Task.new]
      cases o with
      | none =>
        obtain rfl := (guarded_pure _ _ _).1 hy
        exact ⟨x, dr, I', ⟨me'.1, me'.2, me'.3, me'.4, me'.5, me'.6, me'.7, me'.8, me'.9⟩, par, ⟨_, _, _, rfl⟩,
          ⟨rfl, none, fd, nofun⟩, fun _ _ q => by simp at q⟩
      | some s =>
        obtain ⟨a, ha, hy⟩ := (guarded_bind _ _ _ _).1 hy
        obtain ⟨a, ha', rfl⟩ := (guarded_map _ _ _ _).1 ha
        obtain rfl := (guarded_pure _ _ _).1 hy
        have hn : ∀ j, b.2.1 j = none := fun j => (me'.held j).2 fun q => by simpa using (me'.bad j).1 q
        obtain ⟨o, eo, st⟩ := guarded_foreign (K := coordinator code tag True) (M := static) (s := 0) (run := Nat.pair 1 1)
          (x := .inr (1, m', s))
          (by simp) ⟨(me'.held 0).1 (hn 0), trivial, fun h => by cases h⟩ ha'
        have keep : ∀ j, Keeps (x.1, update x.2 0 (some (1, m', s))) j ((b.2.1 j).getD (a.2.state j)) := fun j => by
          have old := me'.states
          simp only [hn, Option.getD_none, Keeps] at old ⊢
          obtain ⟨-, -, ⟨⟩, -, q, sh, hq, e⟩ := st
          rw [step_act, fixed_map] at hq
          simp only [act, Pg.pure_eq, fixed_ret, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
          rw [e, hq.1.2]
          by_cases ej : j = 0
          · subst ej; simp [old 0]
          · simp [ej, old j]
        have me₂ := me'.foreign (M := static) (W' := Says code tag g (x.1, update x.2 0 (some (1, m', s)))) (by simp) trivial st nofun keep
        have eu : a.1.2 = u' := congrArg Prod.snd eo
        exact ⟨(x.1, update x.2 0 (some (1, m', s))), dr, I', eu ▸ ⟨me₂.1, me₂.2, me₂.3, me₂.4, me₂.5, me₂.6, me₂.7, me₂.8, me₂.9⟩, par,
          ⟨_, _, _, rfl⟩, ⟨rfl, some s, grow _ _ _ fd st.pub (st.events ▸ List.suffix_cons _ _), fun s' e => by cases e; simp⟩,
          fun _ _ q => by simp at q⟩)
    (fun _ _ _ _ t h => (h.session hD (static_open _) t).mono fun _ _ h => ⟨h, nofun⟩)
    (fun x c l r c' ⟨a, o, f, h⟩ q => ⟨a, o, fun w e q' => grow o _ w f e (q.trans q'), h⟩)
    (fun x p l r c c' ⟨a, o, f, h⟩ q => ⟨a, o, fun w e q' => f w e (q.trans q'), h⟩) y hy
  obtain ⟨l, c⟩ := y
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 e
  obtain ⟨et, o, fd, ch⟩ := was r [] List.suffix_rfl
  refine or_iff_not_imp_right.2 fun no => ?_
  obtain ⟨s, rfl, sure⟩ := not_not.1 fun n => no ⟨o, fd _ rfl List.suffix_rfl, I.sane.once, n⟩
  have sh := (I.shows r [] List.suffix_rfl).1
  simp only [Shows, et] at sh
  rw [if_pos (show Named both from rfl)] at sh
  obtain ⟨vote, ok, G, ev, -, -, guilt, inp, all, -⟩ := sh
  obtain ⟨f, hf, e₀⟩ := all 0 (by simp [both])
  obtain ⟨o, i, ho, hi, w⟩ := (me.frames f (by simpa using hf)).1
  obtain rfl : i = 0 := hi.trans e₀
  rw [inp f hf] at w
  have g₁ : 1 ∈ G := (guilt 1).2 ⟨by simp [both], f, hf, (1, m', s), by
    rw [ho]; exact (w.2 _ rfl _ (if_pos ⟨by simp [both], rfl⟩)).1.trans (ch s rfl), rfl, ne, sure⟩
  refine goal_sure (et ▸ safe_sign me.cards.1 id rfl (fitting me (k := (2, univ)) (by simp)) me.still)
    (fun _ f hf cl => .inl ((me.frames f hf).2 cl)) fun d _ b hb => ?_
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  refine ⟨⟨{1}, false⟩, by rw [ev]; exact List.mem_append_right _ (mem_names.2 ⟨1, g₁, rfl⟩), fun ⟨_, _, j, hj, h⟩ => ?_⟩
  exact h.elim (· ((me.clean j).2 (by simp))) fun h => nomatch h.1
end Plant
theorem search_frames : SearchFrames := by
  intro Q R Γ code g m m' found ne hD val K M
  have := one_le_game (g := g) (M := M) (∅ : Finset Unit) (K.framed M 1 0) (fun _ => K.framed M 1 0)
    (K.beside (plant m m' fun pub => pure (some (found (pub 1)))) 1) ∅ fun y hy => by
    refine .inl ((plant_ends hD ne (fun o w => ∃ s ∈ o, Sure g (Γ.verify (w.pub 1) (code (Nat.pair 0 0, (2, univ), m')) s))
      (fun _ _ _ h e _ => e ▸ h) (fun x b u c dr _ me y hy => ?_) y hy).resolve_right fun ⟨o, a, _, b⟩ => b a)
    obtain rfl := (guarded_pure _ _ _).1 hy
    refine ⟨me, _, rfl, fun v hv => ?_⟩
    have := val _ (dr 1).1
    rw [PMF.apply_eq_one_iff, ← (dr 1).2, ← me.pub] at this
    rw [← me.pub, this] at hv
    exact hv ▸ trivial
  rw [sum_empty, Env.pr_not] at this
  exact le_antisymm (Env.pr_le_one _ _) (sub_nonpos.1 this)
theorem stale_frames : StaleFrames := by
  intro Q R Γ code g m m' G ε δ ne hD δ0 hε hδ K M
  have := one_le_game (g := g) (M := M) {()} (K.framed M 1 0) (fun _ => (signer code (fun _ => 0) 1).slip {Nat.pair 1 0})
    (K.beside (plant m m' fun _ => earlier m') 1) ∅ fun y hy => by
    refine (plant_ends hD ne (fun o w => ∃ ch n, .step 1 (Nat.pair 1 0) (.inl (.sign ⟨both, univ, m', ()⟩)) (o, ch) n ∈ w.events)
      (fun _ _ _ ⟨a, b, h⟩ _ q => ⟨a, b, q.subset h⟩) (fun x b u c dr ev me y hy => ?_) y hy).imp_right
      fun ⟨o, ⟨ch, n, e⟩, once, no⟩ => ⟨(), mem_singleton_self _, fun b hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (guarded_map _ _ _ _).1 hy
      have hn : ∀ j, b.2.1 j = none := fun j => (me.held j).2 fun q => by simpa using (me.bad j).1 q
      obtain ⟨o, eo, st⟩ := guarded_foreign (by simp) ⟨(me.held 1).1 (hn 1), trivial, fun _ t ⟨_, _, q⟩ => by simp [ev] at q⟩ ha
      have keep : ∀ j, Keeps x j ((b.2.1 j).getD (a.2.state j)) := fun j => by
        have old := me.states
        simp only [hn, Option.getD_none] at old ⊢
        obtain ⟨-, -, k, hk, q, sh, hq, e⟩ := st
        rw [e]
        by_cases ej : j = 1
        · subst ej; simpa using (stepwise x 1 _ _ _ _ _ rfl (old 1) k hk _ hq).1
        · dsimp only; rw [@update_of_ne _ _ (_) _ _ ej]; exact old j
      refine ⟨(congrArg Prod.snd eo : a.1.2 = u) ▸ me.foreign (M := static) (by simp) trivial st nofun keep, o.1.2, o.2, ?_⟩
      rw [st.events, show a.1.1 = some o from congrArg Prod.fst eo]
      exact List.mem_cons_self
    · rw [Signer.slip_fixed hD, PMF.support_pure, Set.mem_singleton_iff] at hb
      rw [hb]
      refine ⟨fun run hr y' o' n' e' => ?_, fun run hr => by rw [mem_singleton.1 hr]; exact ⟨_, _, _, e⟩⟩
      obtain rfl := mem_singleton.1 hr
      obtain ⟨rfl, rfl⟩ := once _ _ _ _ _ _ _ _ e' e
      exact ⟨_, if_pos ⟨mem_univ _, rfl⟩, no⟩
  rw [sum_singleton, Env.pr_not] at this
  have h := this.trans (slip_fixed_le g hD δ0 hε hδ)
  rw [card_singleton, pow_one] at h
  exact sub_le_comm.1 h
theorem premises : Premises := by
  refine ⟨fun N => ?_, fun _ _ _ _ _ => ⟨fun _ _ _ _ _ => trivial, fun _ _ h => Nat.zero_lt_of_lt h.1⟩,
    ⟨fun _ _ _ => trivial, fun m => ?_⟩, ⟨fun _ _ _ => trivial, fun _ _ => by simp⟩,
    fun _ _ _ _ => ⟨_, _, rfl, by decide, by decide⟩, fun _ _ _ _ => ⟨_, _, rfl, by decide, by decide⟩,
    fun _ _ _ _ _ _ _ => ⟨(2, univ), _, rfl, by decide, by decide⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · obtain ⟨f, hf⟩ := exists_injective_nat (ℕ × Ballot N)
    exact ⟨fun x => List.replicate (f x) 0, fun x y e => hf (by simpa using congrArg List.length e)⟩
  · simp [verifyOpt]
end Common.Threshold.Rounds.Evidence
