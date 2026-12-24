import Common.Threshold.Proof.Rounds.EvidenceForge
import Common.Threshold.Proof.Rounds.Meek
/-! # The session with charges: what its record shows, and the bounds -/
noncomputable section
namespace Common.Threshold.Rounds.Evidence
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Witness.GiveUp Sigs
open Votes (Open Spends)
variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {code : ℕ × Ballot N → Bytes} {tag : ℕ → ℕ} {auth : Prop}
variable {g : (x : Q) → R x} {M : Model (scheme (Γ := Γ) code tag)} {s : ℕ} {l : List (Record (scheme (Γ := Γ) code tag))}

variable (g s) in
/-- What the record of the session with the number `k` shows. -/
def Shows (pub : Fin N → Γ.PK) (k : ℕ) (r : Record (scheme (Γ := Γ) code tag)) : Prop := match r.task with
  | .sign h P m => let run := Nat.pair s k; let x : Input (scheme (Γ := Γ) code tag) := (run, .inl (.sign ⟨h, P ∩ h.key.2, m, ()⟩))
    if Named h then ∃ (vote : Fin N → Option Γ.Sig) (ok : Fin N → Prop) (G : Finset (Fin N)),
      r.verdict = { sig := some fun c => if ok c then (vote c).map (tag run, ·) else none
                    found := names {c ∈ P ∩ h.key.2 | ¬ ok c} true ++ names G false } ∧
      (∀ c, ok c → ∃ v, vote c = some v ∧ Sure g (Γ.verify (pub c) (code (tag run, h.key, m)) v)) ∧
      (∀ c ∈ P ∩ h.key.2, ¬ ok c → ∃ f ∈ r.frames, f.card = c ∧
        ∀ v ∈ f.heard.bind (·.1), ¬ Sure g (Γ.verify (pub c) (code (tag run, h.key, m)) v)) ∧
      (∀ j, j ∈ G ↔ j ∈ P ∩ h.key.2 ∧ ∃ f ∈ r.frames, ∃ y ∈ f.heard.bind (·.2), y.1 = j ∧ y.2.1 ≠ m ∧
        Sure g (Γ.verify (pub j) (code (tag run, h.key, y.2.1)) y.2.2)) ∧
      (∀ f ∈ r.frames, f.input = x) ∧ (∀ c ∈ P ∩ h.key.2, ∃ f ∈ r.frames, f.card = c) ∧ r.frames.length ≤ N
    else r.verdict = { found := names P true }
  | _ => r.verdict = {}
theorem Shows.key {pub k} {r : Record (scheme (Γ := Γ) code tag)} (h : Shows g s pub k r) : r.verdict.key = none := by
  unfold Shows at h
  split at h
  · dsimp only at h
    split_ifs at h
    · obtain ⟨_, _, _, h, -⟩ := h; rw [h]
    · rw [h]
  · rw [h]
variable (g s auth) in
structure Inv (m : ℕ) (u : Mail (scheme (Γ := Γ) code tag)) (l : List (Record (scheme (Γ := Γ) code tag)))
    (c : Config (scheme (Γ := Γ) code tag)) : Prop where
  sane : Sane (coordinator code tag auth) s (l.flatMap (·.frames)) u c
  count : m = l.length
  low : Below m (l.flatMap (·.frames))
  shows : ∀ r l', r :: l' <:+ l → Shows g s c.log.pub l'.length r ∧ Below l'.length (l'.flatMap (·.frames))
theorem Inv.start (C r) : Inv auth g s 0 (fun _ => none) [] (start (S := scheme (Γ := Γ) code tag) C r) :=
  ⟨.start C r, rfl, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
theorem Inv.moves (op : Open M s) {m} {x y : Mail (scheme (Γ := Γ) code tag) × Config (scheme code tag)} (h : Inv auth g s m x.1 l x.2)
    (mv : Moves g (coordinator code tag auth) s M x y) : Inv auth g s m y.1 l y.2 :=
  ⟨h.sane.moves op.1 mv, h.count, h.low, fun r l' q => mv.pub ▸ h.shows r l' q⟩
theorem Inv.keys {m u} {c : Config (scheme (Γ := Γ) code tag)} (I : Inv auth g s m u l c) : ∀ q ∈ l, q.verdict.key = none := fun q hq => by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
  exact (I.shows q l₂ (List.suffix_append _ _)).1.key
theorem Inv.session (hD : DetVerifier Γ) (op : Open M s) {m u c} (h : Inv auth g s m u l c) (t) :
    Leads g (coordinator code tag auth) s M t l ((coordinator code tag auth).lead c.log.pub s t m) (u, [], c) fun x z =>
      Inv auth g s x.2 z.1 (closing t l x.1 z) z.2.2 := by
  have key : Leads g (coordinator code tag auth) s M t l ((coordinator code tag auth).lead c.log.pub s t m) (u, [], c) fun x z =>
      x.2 = m + 1 ∧ Below (m + 1) (z.2.1.flatten ++ l.flatMap (·.frames)) ∧ Shows g s c.log.pub m ⟨t, z.2.1, x.1⟩ := by
    have low : Below (m + 1) (l.flatMap (·.frames)) := fun f hf => (h.low f hf).trans_le (Nat.le_add_right _ _)
    cases t with
    | sign h' P msg =>
      dsimp only
      split_ifs with nm
      swap
      · exact ⟨rfl, low, by simp only [Shows, if_neg nm]⟩
      rw [Pg.map_bind, call_bind]
      intro u' c' said pl
      beta_reduce
      rw [Pg.map_bind, leads_bind, leads_oracles]
      intro ok hok
      rw [Pg.map_bind, leads_bind, leads_oracles]
      intro bad hbad
      replace hok := mem_support_each g _ ok hok
      replace hbad := mem_support_each g _ bad hbad
      have snt : ∀ d ∈ P ∩ h'.key.2, sent (coordinator code tag auth) s (.sign h' P msg) l (fun c : Fin N => if c ∈ P ∩ h'.key.2 then
          some (Nat.pair s m, .inl (.sign ⟨h', P ∩ h'.key.2, msg, ()⟩)) else none) [] d = some _ := fun d hd =>
        sent_some.2 ⟨if_pos hd, fits_fresh (t := .sign h' P msg) (y := .sign ⟨h', P ∩ h'.key.2, msg, ()⟩) (fun _ => rfl)
          (by simp [Task.parties, Task.old, (mem_inter.1 hd).1]) ⟨rfl, rfl, nm ▸ inter_subset_right⟩ h.low⟩
      refine ⟨rfl, h.low.round (z := (u, [], c)) h.sane.set (fun d x e => by split_ifs at e; cases e; simp) pl, ?_⟩
      simp only [Shows, if_pos nm, Record.frames, after, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine ⟨_, ok, _, rfl, fun d o => ?_, fun d hd no => ?_, fun j => ⟨fun hj => ?_, fun ⟨hj, f, hf, y, hy, e, ne, v⟩ => ?_⟩,
        fun f hf => ?_, fun d hd => ?_, ?_⟩
      · have := hok d
        dsimp only at this
        generalize Option.bind _ _ = w at this ⊢
        cases w with
        | none => simp at this; exact (this o).elim
        | some v => exact ⟨v, rfl, (sure_iff g (hD _ _ _) this).1 o⟩
      · obtain ⟨y, -, hh, fr⟩ := frame_of_sent (said := said) (snt d hd) pl
        refine ⟨_, fr, rfl, fun v hv sure => no (sure _ ?_)⟩
        have := hok d
        have hv' : (said d).bind (·.1) = some v := hv
        simpa only [hh, hv', Option.elim_some] using this
      · obtain ⟨d, b, y, hy, rfl⟩ := (mem_filter.1 hj).2
        have := hbad d
        dsimp only at this
        rw [Option.mem_def.1 hy] at this
        obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.1 hy
        obtain ⟨o, h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₁
        obtain ⟨f, hf, -, q⟩ := frame_of_heard (rs := []) (fun _ h => by simp at h) h₃
        simp only [decide_eq_true_eq] at h₂
        exact ⟨h₂.1, f, hf, y, by rw [q]; exact h₄, rfl, h₂.2, (sure_iff g (hD _ _ _) this).1 b⟩
      · subst e
        obtain ⟨-, b, e⟩ := mem_framesOf.1 hf
        have ch : Option.filter (fun x => decide (x.1 ∈ P ∩ h'.key.2 ∧ x.2.1 ≠ msg)) ((heard (coordinator code tag auth) s (.sign h' P msg) l
            (fun c : Fin N => if c ∈ P ∩ h'.key.2 then some (Nat.pair s m, .inl (.sign ⟨h', P ∩ h'.key.2, msg, ()⟩)) else none) [] u' said
            f.card).bind (·.2)) = some y := Option.filter_eq_some_iff.2 ⟨by rw [heard, b, Option.bind_some, ← e]; exact hy, by simp_all⟩
        refine mem_filter.2 ⟨mem_univ _, f.card, v _ ?_, y, ch, rfl⟩
        have := hbad f.card
        dsimp only at this
        rwa [ch] at this
      · obtain ⟨-, b, -⟩ := mem_framesOf.1 hf
        have : f.card ∈ P ∩ h'.key.2 := by
          by_contra n
          simp [due, sent, n] at b
        obtain ⟨y, e, -⟩ := frame_of_sent (said := said) (snt _ this) pl
        exact congrArg Prod.fst (Option.some.inj ((due_sub b).symm.trans e))
      · obtain ⟨y, -, -, fr⟩ := frame_of_sent (said := said) (snt d hd) pl
        exact ⟨_, fr, rfl⟩
      · exact (List.length_filterMap_le _ _).trans (by simpa using card_le_univ (Task.sign h' P msg).parties)
    | _ => exact ⟨rfl, low, rfl⟩
  have pub := leads_inv (g := g) (K := coordinator code tag auth) (s := s) (M := M) (t := t) (l := l)
    (I := fun z => z.2.2.log.pub = c.log.pub) (fun z _ _ _ _ h p => p.pub.trans h) (fun _ _ h _ _ _ => h)
    ((coordinator code tag auth).lead c.log.pub s t m) (u, [], c) rfl
  refine ((key.and pub).and (Sane.leads op.1 _ (z := (u, [], c)) h.sane)).mono fun x z ⟨⟨⟨e, b, sh⟩, p⟩, sn⟩ =>
    ⟨sn, by rw [e, h.count, List.length_cons], e ▸ b, fun r l' q => ?_⟩
  rcases List.suffix_cons_iff.1 q with q | q
  · cases q; exact ⟨p ▸ h.count ▸ sh, h.count ▸ h.low⟩
  · exact p ▸ h.shows r l' q

variable (code tag) in
def signer (c : Fin N) : Signer (scheme (Γ := Γ) code tag) Γ N where
  i := c
  j := c
  pk pub := pub c
  sk d := d.1
  job := job code tag c
  got o := o.1
  mk' ks := (fun i => (ks i).1, fun i => ((ks i).2, none), ())
  setup := rfl
  keys _ := ⟨rfl, rfl⟩
  keep bad run x k st z := by
    rw [step_act]
    refine leaves_map _ _ ?_
    rcases x with y | x
    · simp only [act]
      cases job code tag c run y
      exacts [rfl, leaves_map _ _ (leaves_all _ fun _ => rfl)]
    · exact rfl
  signs run y m e bad k st z := by
    rw [step_act]
    simp only [act, e, Pg.map_map]
    exact ⟨_, rfl, fun _ => rfl⟩
theorem mem_names {P : Finset (Fin N)} {b} {f : Finding (types N Γ)} : f ∈ names P b ↔ ∃ c ∈ P, f = ⟨{c}, b⟩ := by
  simp [names, eq_comm]
/-- Enough valid votes of members are a valid signature. -/
theorem verifies {pub : Fin N → Γ.PK} {k m n} {vote : Fin N → Option Γ.Sig} {ok : Fin N → Prop}
    (val : ∀ c, ok c → ∃ v, vote c = some v ∧ Sure g (Γ.verify (pub c) (code (n, k, m)) v)) {X : Finset (Fin N)} (sub : X ⊆ k.2)
    (hT : k.1 ≤ #X) (all : ∀ c ∈ X, ok c) :
    Sure g ((scheme (Γ := Γ) code tag).verify pub k m fun c => if ok c then (vote c).map (n, ·) else none) := by
  intro b hb
  obtain ⟨o, ho, hb⟩ := (mem_support_fixed_bind g).1 hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  rw [hb]
  refine hT.trans (card_le_card fun c hc => mem_filter.2 ⟨sub hc, ?_⟩)
  obtain ⟨v, e, sure⟩ := val c (all c hc)
  have := mem_support_each g _ o ho c
  simp only [if_pos (all c hc), e, Option.map_some, Option.elim_some] at this
  exact sure _ this
/-- A goal is won only if a signer failed in the last session or, for framing, a charge was forged. -/
theorem leaf (inj : Injective code) {M : Model (scheme (Γ := Γ) code id)} {l} (op : Open M s) {m u} {c : Config (scheme (Γ := Γ) code id)}
    (h : Inv auth g s m u l c) : let K := coordinator (Γ := Γ) code id auth
    let Slip := ∃ j, (signer code id j).Slipped {Nat.pair s (l.length - 1)} g c.log
    (True ∈ (fixed g (K.framed M 1 s l c)).support → Slip ∨ ∃ j, Forged g j l c.log) ∧
    (True ∈ (fixed g (K.stalled M {} s l c)).support ∨ True ∈ (fixed g (K.unexplained M {} 1 s l c)).support → Slip) := by
  intro K Slip
  suffices main : ∀ r l', l = r :: l' → r.task.Safe M c.log → ∀ d ∈ (fixed g (K.done s M c.log r l')).support,
      ((∃ f ∈ r.verdict.found, ¬ K.Stands s c.log r l' 1 f) → Slip ∨ ∃ j, Forged g j l c.log) ∧ (K.Due c.log.pub r.task → ¬ d →
        (r.task.Has {} (K.Ready s c.log r l') ∨
          r.task.Has {} (fun _ => True) ∧ ∀ f ∈ r.verdict.found, ¬ K.Stands s c.log r l' 1 f) → Slip) by
    refine ⟨fun w => ?_, fun w => ?_⟩
    swap
    rcases w with w | w
    all_goals
      obtain ⟨r, l', e, safe, -, d, hd, b, hb, w⟩ := goal_won w
      simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
      subst hb
      have := main r l' e safe d hd
    exacts [this.2 w.1 w.2.2 (.inl w.2.1), this.2 w.1 w.2.2.1 (.inr ⟨w.2.1, w.2.2.2⟩), this.1 w]
  rintro r l' rfl safe d hd
  obtain ⟨sh, low⟩ := h.shows r l' List.suffix_rfl
  have sub : ∀ f ∈ r.frames, f ∈ (r :: l').flatMap (·.frames) := fun f hf => List.mem_append_left _ hf
  have holds := holds_given (w := c.log) (l := l') fun q hq => h.keys q (List.mem_cons_of_mem _ hq)
  obtain ⟨t, rs, v⟩ := r
  cases t with
  | sign h' P msg =>
    have stands : ∀ j ∈ P, ∀ b, ¬ K.Stands s c.log ⟨.sign h' P msg, rs, v⟩ l' 1 ⟨{j}, b⟩ → c.log.Clean j ∧ (b = true →
        K.Able s c.log ⟨.sign h' P msg, rs, v⟩ l' j ∧ ¬ K.Late ⟨.sign h' P msg, rs, v⟩ l' j) := fun j hj b n => by
      have : ∀ p : ¬ c.log.Clean j ∨ b = true ∧ ¬ K.Ready s c.log ⟨.sign h' P msg, rs, v⟩ l' j, False :=
        fun p => n ⟨by simpa [Task.parties, Task.old, Task.new] using hj, by simp, j, mem_singleton_self j, p⟩
      exact ⟨not_not.1 fun q => this (.inl q), fun e => not_not.1 fun q => this (.inr ⟨e, q⟩)⟩
    have pos : 0 < h'.com.T := op.2 _ _ (safe.2.2 _ rfl).1
    simp only [Shows] at sh
    split_ifs at sh with nm
    · obtain ⟨vote, ok, G, ev, val, miss, guilt, inp, -, len⟩ := sh
      have fin : ∀ j ∈ P ∩ h'.key.2, ¬ ok j → K.Able s c.log ⟨.sign h' P msg, rs, v⟩ l' j ∧ ¬ K.Late ⟨.sign h' P msg, rs, v⟩ l' j → Slip := by
        intro j hj no able
        obtain ⟨f, hf, rfl, bad⟩ := miss j hj no
        obtain ⟨y, hy, j', rfl, e⟩ := h.sane.step (sub f hf) able.1.1 (not_not.1 fun n => able.2 (.inl ⟨f, hf, rfl, n⟩))
        rw [inp f hf] at e
        refine ⟨f.card, fun run hr y' o n e' => ?_, fun run hr => by rw [mem_singleton.1 hr]; exact ⟨_, _, _, e⟩⟩
        obtain rfl := mem_singleton.1 hr
        obtain ⟨rfl, rfl⟩ := h.sane.once _ _ _ _ _ _ _ _ e' e
        exact ⟨_, if_pos ⟨hj, nm⟩, fun ⟨w, hw, sure⟩ => bad w (by rw [hy]; exact hw) sure⟩
      have lack : P ⊆ h'.com.parties → ¬ d → ∀ X : Finset (Fin N), X ⊆ P → h'.com.T ≤ #X → ∃ j ∈ X, j ∈ P ∩ h'.key.2 ∧ ¬ ok j := by
        intro p nd X x hT
        rw [nm] at p hT
        by_contra n
        simp only [Coordinator.done, show v = _ from ev, Option.elim_some] at hd
        exact nd (verifies (tag := id) val (x.trans p) hT (fun j hj => not_not.1 fun e => n ⟨j, hj, mem_inter.2 ⟨x hj, p (x hj)⟩, e⟩) d hd)
      refine ⟨fun ⟨f, hf, n⟩ => ?_, fun due nd has => ?_⟩
      · rw [ev] at hf
        rcases List.mem_append.1 hf with hf | hf <;> obtain ⟨j, hj, rfl⟩ := mem_names.1 hf
        · exact .inl (fin j (mem_filter.1 hj).1 (mem_filter.1 hj).2 ((stands j (mem_inter.1 (mem_filter.1 hj).1).1 _ n).2 rfl))
        · obtain ⟨hp, f, hf₁, y, hy, rfl, ne, sure⟩ := (guilt j).1 hj
          refine .inr ⟨y.1, fun q => (stands _ (mem_inter.1 hp).1 _ n).1.2 ⟨_, rfl, q⟩, ⟨(code (Nat.pair s l'.length, h'.key, y.2.1), y.2.2), ?_, sure⟩,
            fun x hx run y' o n' ev' jb => ?_⟩
          · rw [List.take_of_length_le (by exact (List.length_filterMap_le _ _).trans len)]
            exact List.mem_filterMap.2 ⟨f, hf₁, by
              rw [Option.mem_def.1 hy, inp f hf₁, Option.filter_some, if_pos (by simpa using ne)]; rfl⟩
          · obtain ⟨f', hf', e₁⟩ := List.mem_filterMap.1 hx
            obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e₁
            have nz : z.2.1 ≠ msg := (of_decide_eq_true (Option.filter_eq_some_iff.1 hz).2).2
            rw [inp f' hf'] at jb
            cases y' with
            | sign q =>
              simp only [job] at jb
              split_ifs at jb
              obtain ⟨rfl, e₂⟩ := Prod.mk.inj (inj (Option.some.inj jb))
              obtain ⟨f₂, h₂, -, e₃⟩ := h.sane.command (run := Nat.pair s l'.length) (by simp) ⟨_, _, ev'⟩
              rcases List.mem_append.1 h₂ with h₂ | h₂
              · rw [inp f₂ h₂] at e₃
                obtain rfl := Command.sign.inj (Sum.inl.inj (Prod.mk.inj e₃).2)
                exact nz (Prod.mk.inj e₂).2.symm
              · have := low f₂ h₂; rw [e₃] at this; simp at this
            | _ => cases jb
      · rcases has with has | ⟨has, n⟩
        · obtain ⟨X, x₁, x₂, x₃⟩ := has_old has rfl
          obtain ⟨j, hj, x, e⟩ := lack (due.1 _ rfl) nd X x₁ x₂
          exact fin j x e (x₃ j hj)
        · obtain ⟨X, x₁, x₂, -⟩ := has_old has rfl
          obtain ⟨j, hj, x, e⟩ := lack (due.1 _ rfl) nd X x₁ x₂
          exact fin j x e ((stands j (mem_inter.1 x).1 _ (n _ (by
            rw [ev]; exact List.mem_append_left _ (mem_names.2 ⟨j, mem_filter.2 ⟨x, e⟩, rfl⟩)))).2 rfl)
    · subst sh
      have un : ∀ j ∈ P, ¬ K.Able s c.log ⟨.sign h' P msg, rs, { found := names P true }⟩ l' j := fun j hj ab =>
        nm ((holds h' j).1 (ab.2.1 _ rfl hj))
      refine ⟨fun ⟨f, hf, n⟩ => ?_, fun _ _ has => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := mem_names.1 hf
        exact (un j hj ((stands j hj _ n).2 rfl).1).elim
      · rcases has with has | ⟨has, n⟩ <;> obtain ⟨X, x₁, x₂, x₃⟩ := has_old has rfl <;> obtain ⟨j, hj⟩ := card_pos.1 (pos.trans_le x₂)
        · exact (un j (x₁ hj) (x₃ j hj).1).elim
        · exact (un j (x₁ hj) ((stands j (x₁ hj) _ (n _ (mem_names.2 ⟨j, x₁ hj, rfl⟩))).2 rfl).1).elim
  | prepare =>
    obtain rfl : v = {} := sh
    exact ⟨fun ⟨f, hf, _⟩ => (nomatch hf), fun _ nd => by simp [Coordinator.done] at hd; exact (nd hd).elim⟩
  | _ =>
    obtain rfl : v = {} := sh
    exact ⟨fun ⟨f, hf, _⟩ => (nomatch hf), fun due => due.2.2.elim⟩
theorem corrupt_stays {τ : Types} {S : Scheme τ Q R} {α} (M : Model S) (C) (A : Adversary S α) :
    ∀ y ∈ (fixed g (M.play C A)).support, ∀ i ∈ C, y.2.log.Corrupt i := by
  intro y hy
  obtain ⟨r, -, hy⟩ := (mem_support_fixed_bind g).1 hy
  refine leaves_support g _ (leaves_serve M.answer (fun c => ∀ i ∈ C, c.log.Corrupt i) (fun x c h =>
    leaves_mono _ (answer_events M x c) fun r e i hi => ?_) _ _ fun i hi => by simpa [Log.Corrupt] using hi) y hy
  rcases e.2 with q | ⟨_, q⟩ | ⟨_, _, _, _, _, _, _, q⟩ <;> simp only [Log.Corrupt, q]
  exacts [h i hi, List.mem_cons_of_mem _ (h i hi), List.mem_cons_of_mem _ (h i hi)]
/-- The game of EUF-CMA as a program. -/
def eufGame (B : Γ.Forger (Bytes × Γ.Sig)) : Prog Q R Prop := do
  let k ← Γ.keygen; let ((m, s), log) ← (B k.1).serve (Γ.oracle k.2) []
  pure ((← Γ.verify k.1 m s) ∧ m ∉ log.map Prod.fst)
theorem meet : Meet := by
  intro Q R N Γ _ code auth G ε δ B M C n inj hD δ0 op K
  let A := K.beside B n
  let slip (j : Fin N) := M.game C ((signer code id j).slip {Nat.pair B.name (n - 1)}) A
  have ends := fun g => life_ends (g := g) (K := K) (M := M) B C n (Inv auth g B.name) (fun r _ => .start C r) (fun _ _ _ _ h m => h.moves op m)
    fun _ _ _ _ t h => h.session hD op t
  have sure : ∀ g j (y : List (Record (scheme (Γ := Γ) code id)) × Config _), y.1.length = n → (signer code id j).Slipped {Nat.pair B.name (y.1.length - 1)} g y.2.log →
      Sure g ((signer code id j).slip {Nat.pair B.name (n - 1)} y.1 y.2) := fun g j y e sl b hb => by
    rw [Signer.slip_fixed hD, PMF.support_pure, Set.mem_singleton_iff] at hb; rw [hb, ← e]; exact sl
  have two : ∀ win, win = K.stalled M {} ∨ win = K.unexplained M {} 1 → ∀ g,
      (Env.fixed g).Pr (M.game C (win B.name) A) ≤ ∑ j, (Env.fixed g).Pr (slip j) := fun win hw g =>
    game_le_sum (M := M) univ (win B.name) (fun j => (signer code id j).slip {Nat.pair B.name (n - 1)}) A C fun y hy won => by
      obtain ⟨e, m, u, I⟩ := ends g y hy
      obtain ⟨j, sl⟩ := (leaf inj op I).2 (by rcases hw with rfl | rfl; exacts [.inl won, .inr won])
      exact ⟨j, mem_univ _, sure g j y e sl⟩
  have one : ∀ g, (Env.fixed g).Pr (M.game C (K.framed M 1 B.name) A) ≤ ∑ x ∈ (univ \ C).disjSum univ,
      (Env.fixed g).Pr (Sum.elim (fun j => eufGame (toEuf M C A j)) slip x) := fun g => by
    refine (game_le_sum (M := M) ((univ \ C).disjSum univ) (K.framed M 1 B.name) (Sum.elim (fun j l c => pure (Forged g j l c.log))
      fun j => (signer code id j).slip {Nat.pair B.name (n - 1)}) A C fun y hy won => ?_).trans ?_
    · obtain ⟨e, m, u, I⟩ := ends g y hy
      rcases (leaf inj op I).1 won with ⟨j, sl⟩ | ⟨j, F⟩
      · exact ⟨.inr j, by simp, sure g j y e sl⟩
      · exact ⟨.inl j, by simpa using fun q => F.1 (corrupt_stays M C A y hy j q), fun b hb => by simp at hb; exact hb.2 F⟩
    · rw [sum_disjSum, sum_disjSum]
      exact add_le_add (sum_le_sum fun j hj => forged_le g M j C A hD (mem_sdiff.1 hj).2) le_rfl
  have close : ∀ E : Env Q R, (∀ j, E.Pr (slip j) ≤ ε + δ ^ #({Nat.pair B.name (n - 1)} : Finset ℕ)) → ∑ j, E.Pr (slip j) ≤ N * (ε + δ) :=
    fun E h => by simpa [mul_add] using sum_le_card_nsmul univ _ _ fun j _ => h j
  refine ⟨fun g hε hδ => ?_, fun ν s h c hc hε hδ sp => ?_⟩
  · have := close _ fun j => slip_fixed_le g hD δ0 hε hδ
    exact ⟨(one g).trans (by rw [sum_disjSum]; exact add_le_add le_rfl this), (two _ (.inl rfl) g).trans this,
      (two _ (.inr rfl) g).trans this⟩
  · have := close _ fun j => slip_random_le ν hD hc δ0 hε hδ sp (answer_calls M hc)
    exact ⟨(random_le_sum ν _ _ _ one).trans (by rw [sum_disjSum]; exact add_le_add le_rfl this),
      (random_le_sum ν _ _ _ (two _ (.inl rfl))).trans this, (random_le_sum ν _ _ _ (two _ (.inr rfl))).trans this⟩
theorem mapM_calls {α β : Type} {f : α → Prog Q R β} {c : ℕ} (hf : ∀ x, (f x).Calls (fun _ => true) c) (l : List α) :
    (l.mapM f).Calls (fun _ => true) (c * l.length) := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons x l ih =>
    rw [List.mapM_cons]
    exact Prog.Calls.bind_le (hf x) (fun _ => Prog.Calls.bind_le ih (b := 0) (fun _ => trivial) le_rfl) (by rw [List.length_cons, Nat.mul_add]; omega)
theorem cost : Cost := by
  intro Q R N Γ _ code tag
  refine ⟨fun M C A j q s h c hc hA pk => ⟨?_, ?_⟩, fun auth pub s t k => Prog.Calls.map ?_⟩
  · refine Prog.Calls.bind_le (beside_right _ 0) (b := q) (fun ks => ?_) (by omega)
    refine Prog.Calls.bind_le (a := 1 * q) (b := 0) (Prog.Calls.serve (fun x g => ?_) (hA _).1 _)
      (fun _ => Prog.Calls.bind_le (beside_right _ 0) (b := 0) (fun _ => trivial) le_rfl) (by omega)
    rcases answerAt_cases M j x g with ⟨e, -⟩ | ⟨run, y, m, hj, -, rfl, e⟩
    · rw [e]; exact beside_right _ _
    · rw [show answerAt M j _ g = _ from e]
      cases y with
      | sign => exact (Prog.Calls.call_one _).map
      | _ => cases hj
  · refine Prog.Calls.bind_le (beside_left (Prog.Calls.each fun _ => hc.1)) (b := h + c * s + c * N) (fun ks => ?_)
      (le_of_eq (by ring))
    refine Prog.Calls.bind_le (a := 1 * h + c * s) (b := c * N) (calls_serve (I := fun _ => True) (fun x g _ => ⟨?_, leaves_all _ fun _ => trivial⟩)
      (hA _).2.2 (hA _).2.1 trivial) (fun _ => Prog.Calls.bind_le (beside_left (mapM_calls (fun x => (hc.2.2 _ _ _).map) _)) (b := 0)
        (fun _ => trivial) (Nat.mul_le_mul_left _ (List.length_take_le _ _))) (by omega)
    rcases answerAt_cases M j x g with ⟨e, -⟩ | ⟨run, y, m, -, -, rfl, e⟩
    · rw [e, one_mul]; exact beside_left (answer_calls M hc x g)
    · rw [show answerAt M j _ g = _ from e]; exact (Prog.Calls.call_zero rfl _).map
  · cases t with
    | sign h P m =>
      exact Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.call_one _) (b := 0) (fun _ => Prog.Calls.bind_le (oracles_rounds _) (b := 0)
        (fun _ => Prog.Calls.bind_le (oracles_rounds _) (b := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl) trivial
    | _ => trivial
end Common.Threshold.Rounds.Evidence
