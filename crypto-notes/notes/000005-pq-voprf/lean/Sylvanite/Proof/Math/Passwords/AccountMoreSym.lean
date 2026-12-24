import Sylvanite.Proof.Math.Passwords.AccountMoreLin
import Sylvanite.Proof.Math.Passwords.HardenObl
import Sylvanite.Proof.Math.Passwords.HardenRogueWp
/-! The symbolic game for `more`. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Sylvanite.Comp Harden Back Obl Web

variable (shape : Bytes → Option Shape)

def blankAt (refs : List Bytes) (c : Cfg) (h : Bytes) : Bytes :=
  (refs[c.key]?.bind fun k => (Record.bytes ⟨k, h, c.stretch, List.replicate num(64 + digestBytes) 0⟩).toOption).getD []

theorem blank_read {refs c h r} (e : Record.read.all (blankAt refs c h) = .ok r) : Fit r r ∧ r.envelope = zeros num(64 + digestBytes) := by
  obtain ⟨y, z, w, x⟩ := Record.read_eq_ok.1 e
  refine ⟨⟨rfl, y, z⟩, ?_⟩
  unfold blankAt at x
  simp only [Record.bytes] at x
  rcases k : refs[c.key]? with _ | k' <;> rcases p : put8 r.kref with _ | p' <;> simp only [k, p] at x
  · cases x
  · cases x
  · cases x
  · rcases q : put8 k' with _ | q' <;> simp only [Option.bind_some, q] at x
    · cases x
    · exact (List.append_inj' (Except.ok.inj x) (by simp [w])).2

def mask (h : List ℕ) (j : ℕ) (r : Except Err Unit) : Except Err Unit := if j ∈ h ∧ r = .error .denied then .ok () else r

/-- The quiet checks, and what each check that passed in sight opened. -/
abbrev Side := List ℕ × List (ℕ × Bytes × Bool × Sides)

def rekeyS (c : Cfg) (o : Bytes × Bool × Sides) (s : Sym) : Hon ℕ ℕ ℕ (Except Err Bytes × Sym) := s.begin c fun w => do
  let n ← enrolment shape (w.blank o.1).kref
  check .malformed o.2.1
  Sym.go shape w (w.blank o.1) n o.2.2 none

def gain (s : Sym) (h : Side) (j : ℕ) (t : Sym) : Side :=
  (h.1, if j ∈ h.1 then h.2 else (t.opened.drop s.opened.length).map (j, ·) ++ h.2)

/-- `right` says whether the password of a quiet check is the record's. -/
def actS (right : Two → Two → Bool) (u : Bytes) : ∀ q : More, Sym × Side → Hon ℕ ℕ ℕ (q.Ans × Sym × Side)
  | .draw, s => Pure.pure ((), s)
  | .call (.rekey ..), s => Pure.pure (.error .malformed, s)
  | .call (.finish j resp), s => (fun o => (mask s.2.1 j o.1, o.2, gain s.1 s.2 j o.2)) <$> Sym.step shape u (.finish j resp) s.1
  | .call q, s => (fun o => (o.1, o.2, s.2)) <$> Sym.step shape u q s.1
  | .stray c i a pw, s => s.1.stored[i]?.elim (Pure.pure (.error .malformed, s)) fun x =>
    (fun o => (o.1, o.2, s.2)) <$> s.1.begin c fun w => do
      let r ← lift (Record.read.all (blankAt (s.1.keys.map (·.1)) c x.1.handle))
      Sym.go shape w r 1 (a, pw) (some (none, Sym.stale w r))
  | .quiet c i pw, s => s.1.stored[i]?.elim (Pure.pure (.error .malformed, s)) fun x =>
    (fun o => (o.1, o.2, s.1.jobs.length :: s.2.1, s.2.2)) <$> s.1.begin c fun w => Sym.go shape w x.1 1 (x.2.2.2.1, pw)
      (some (if right pw x.2.2.2.2 then some (x.2.1, x.2.2.1) else none, Sym.stale w x.1))
  | .move c j, s => (s.2.2.lookup j).elim (Pure.pure (.error .malformed, s)) fun o =>
    (fun r => (r.1, r.2, s.2)) <$> rekeyS shape c o s.1

def mute (x : JobS) : JobS := { x with kind := x.kind.map fun k => (none, k.2) }
/-- Forgets the verdicts of the quiet checks `h` and the list of opened records. -/
def er (h : List ℕ) (c : Sym) : Sym :=
  { c with opened := [], jobs := c.jobs.mapIdx fun j x => if j ∈ h then x.map mute else x }
def erased {β} (o : β × Sym × Side) : β × Sym × Side := (o.1, er o.2.2.1 o.2.1, o.2.2)

def actI (u : Bytes) (q : More) (s : Sym × Side) := erased <$> actS shape (fun _ _ => false) u q s

theorem mute_mute (x : Option JobS) : (x.map mute).map mute = x.map mute := by
  rcases x with _ | ⟨_, _, _ | _⟩ <;> rfl

theorem er_jobs {h h' : List ℕ} (e : h ⊆ h') (l : List (Option JobS)) (t) :
    ((l.mapIdx fun j x => if j ∈ h then x.map mute else x) ++ t).mapIdx (fun j x => if j ∈ h' then x.map mute else x) =
      (l ++ t).mapIdx fun j x => if j ∈ h' then x.map mute else x := by
  simp only [List.mapIdx_append, List.mapIdx_mapIdx, List.length_mapIdx]
  congr 2; funext j x
  by_cases a : j ∈ h
  · simp only [a, e a, if_true]; exact mute_mute x
  · simp [a]

theorem er_set (h : List ℕ) (l : List (Option JobS)) (i) :
    ((l.mapIdx fun j x => if j ∈ h then x.map mute else x).set i none).mapIdx (fun j x => if j ∈ h then x.map mute else x) =
      (l.set i none).mapIdx fun j x => if j ∈ h then x.map mute else x := by
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp only [List.getElem_mapIdx, List.getElem_set]
  split_ifs <;> simp only [mute_mute]

theorem er_begin {h h' : List ℕ} (e : h ⊆ h') (g : List (ℕ × Bytes × Bool × Sides)) (c : Sym) (cf f) :
    (fun o => (o.1, er h' o.2, h', g)) <$> c.begin cf f = (fun o => (o.1, er h' o.2, h', g)) <$> (er h c).begin cf f := by
  simp only [Sym.begin, Functor.map_map, er, er_jobs e]

theorem er_act (right u q) (c : Sym) (h G) : erased <$> actS shape right u q (c, h, G) = actI shape u q (er h c, h, G) := by
  have same : (er h (er h c)) = er h c := by simpa [er] using er_jobs (List.Subset.refl h) c.jobs []
  have no {β} (x : β) : erased <$> (Pure.pure (x, c, h, G) : Hon ℕ ℕ ℕ _) = erased <$> Pure.pure (x, er h c, h, G) := by
    simp only [map_pure, erased, same]
  have bg := er_begin (List.Subset.refl h) G
  unfold actI
  rcases q with _ | (_ | _ | ⟨cf, i | a, pw⟩ | _ | ⟨j, resp⟩) | ⟨cf, i, a, pw⟩ | ⟨cf, i, pw⟩ | ⟨cf, j⟩
  on_goal 10 =>
    simp only [actS]
    cases G.lookup j
    · exact no _
    · simp only [Option.elim, rekeyS, Functor.map_map, erased]; exact bg ..
  · exact no _
  · simp only [actS, Sym.step, Functor.map_map, erased]
    congr 1; funext k
    simpa [er] using (er_jobs (List.Subset.refl h) c.jobs []).symm
  · simp only [actS, Sym.step]
    split
    · exact no _
    · simp only [Functor.map_map, erased]; exact bg ..
  · simp only [actS, Sym.step, show (er h c).stored = c.stored from rfl]
    split
    · split
      · exact no _
      · simp only [Functor.map_map, erased]; exact bg ..
    · exact no _
  · simp only [actS, Sym.step, show (er h c).unknown = c.unknown from rfl]
    split
    · exact no _
    · simp only [Functor.map_map, erased]; exact bg { c with unknown := a :: c.unknown } ..
  · exact no _
  · have g : (er h c).jobs[j]?.join = if j ∈ h then c.jobs[j]?.join.map mute else c.jobs[j]?.join := by
      simp only [er, List.getElem?_mapIdx]
      rcases c.jobs[j]? with _ | _ | _ <;> split_ifs <;> simp [*]
    simp only [actS, Sym.step, g]
    rcases c.jobs[j]?.join with _ | ⟨p, v, _ | ⟨ex, st⟩⟩
    · simp only [Option.map_none, ite_self, map_pure, erased, same, gain, List.drop_length]
    · simp only [Option.map_some, mute, Option.map_none, ite_self, Functor.map_map, erased, er, er_set, gain, List.drop_length]
    · by_cases m : j ∈ h
      · simp only [m, if_true, Option.map_some, mute, Functor.map_map, erased, er, er_set, ExceptT.run_bind, map_bind, gain]
        refine bind_congr ?_
        rintro (e | lab)
        · rfl
        · by_cases x : ex = some (p.tag, lab) <;> simp [x, Pw.check, mask, m] <;> rfl
      · simp only [m, if_false, Functor.map_map, erased, er, er_set, gain, List.drop_left]
  · simp only [actS, show (er h c).stored = c.stored from rfl, show (er h c).keys = c.keys from rfl]
    cases c.stored[i]?
    · exact no _
    · simp only [Option.elim, Functor.map_map, erased]; exact bg ..
  · simp only [actS, show (er h c).stored = c.stored from rfl, show (er h c).jobs.length = c.jobs.length by simp [er]]
    rcases c.stored[i]? with _ | x
    · exact no _
    · simp only [Option.elim, Functor.map_map, erased]
      rw [← er_begin (List.subset_cons_self ..)]
      simp only [Sym.begin, Sym.go, Functor.map_map, ExceptT.run_bind, map_bind, ExceptT.run_map, Bool.false_eq_true, if_false]
      refine bind_congr ?_
      rintro (e | w)
      · rfl
      · simp only [ExceptT.run_map, Functor.map_map]
        congr 1; funext o
        rcases o with _ | o
        · rfl
        · simp [er, List.mapIdx_append, mute, Except.map, Except.toOption]

def need : More → Sym → Option Two
  | .call q, c => c.need q
  | _, _ => none

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {ob : O → Bytes} {Leak : Type}
  {hard : Stretch → Bytes → Bytes → Bytes} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {ω : Fn0 O} {b : Bool} {d : Bytes}

omit shape in
theorem PR.and_right {α β} {Φ : α → β → Lg O → Prop} {P : β → Prop} {l c c'}
    (h : PR (ef := ef) (blank := blank) ob ω Φ l c c') (p : c'.All P) :
    PR (ef := ef) (blank := blank) ob ω (fun a b l => Φ a b l ∧ P b) l c c' := by
  induction h with
  | pure h => cases p; exact .pure ⟨h, ‹_›⟩
  | eff e _ ih => cases p; rename_i k; exact .eff e fun r => ih r (k r)
  | left x _ ih => exact .left x (ih p)
  | right x _ ih => cases p; rename_i k; exact .right x (ih (k _))
  | coin q _ ih => cases p; rename_i k; exact .coin q fun r e => ih r e (k r e)
  | coinL q _ ih => exact .coinL q fun r e => ih r e p
  | bad h => exact .bad h

/-- At most one record opens in a step. -/
def Once (c t : Sym) : Prop := t.opened = c.opened ∨ ∃ x, t.opened = c.opened ++ [x]

theorem begin_once (c : Sym) (cf f) : (c.begin cf f).All fun o => Once c o.2 := .map (.of_forall _ fun _ => .inl rfl)

theorem step_once (u q) (c : Sym) : (Sym.step shape u q c).All fun o => Once c o.2 := by
  rcases q with _ | _ | ⟨_, _ | _, _⟩ | ⟨_, i⟩ | ⟨j, _⟩ <;> simp only [Sym.step]
  · exact .map (.of_forall _ fun _ => .inl rfl)
  · split; exacts [.pure _ (.inl rfl), begin_once ..]
  · split
    · split; exacts [.pure _ (.inl rfl), begin_once ..]
    · exact .pure _ (.inl rfl)
  · split; exacts [.pure _ (.inl rfl), .map (.of_forall _ fun _ => .inl rfl)]
  · cases c.opened[i]?; exacts [.pure _ (.inl rfl), begin_once ..]
  · split
    · exact .pure _ (.inl rfl)
    · exact .map (.of_forall _ fun _ => .inl rfl)
    · refine .map (.of_forall _ ?_)
      rintro (_ | _)
      exacts [.inl (List.append_nil _), .inr ⟨_, rfl⟩]

/-- The numbers in `got` point at what the symbolic game noted. -/
def Got (c : Sym) (g : List (ℕ × ℕ)) (G : List (ℕ × Bytes × Bool × Sides)) : Prop :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ c.opened[x.2]? = some y.2) g G

theorem Got.once {c t g G} (h : Got c g G) (o : Once c t) : Got t g G := List.Forall₂.imp (fun x y e => ⟨e.1, by
  rcases o with o | ⟨_, o⟩ <;> rw [o]
  · exact e.2
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e.2).1]; exact e.2⟩) h

theorem Got.lookup {c g G} (h : Got c g G) (j) :
    Option.Rel (fun i o => c.opened[i]? = some o) (g.lookup j) (G.lookup j) := by
  induction h with
  | nil => exact .none
  | @cons x y _ _ e _ ih =>
    obtain ⟨x, i⟩ := x; obtain ⟨_, o⟩ := y; obtain ⟨rfl, e⟩ := e
    simp only [List.lookup_cons]
    split
    exacts [.some e, ih]

theorem act_run (hd : d.length = 32) {l} {s : HS X} {a : Rear ℕ ℕ} {c : Sym} (h : R ob hard ω b d l s a.back c) {G} (hG : Got c a.got G) (q : More) (u : Bytes)
    (hu : ∀ n, need q c = some n → u = hashF (fn ω) 32 "decoy handle" [d, pick b n]) :
    PR (ef := ef) (blank := blank) ob ω (fun o o' l => o.1.1 = o'.1.1 ∧ o'.2 = eraseH X o.2 ∧ (o.1.2.hushed = o'.1.2.2.1 ∧ Got o'.1.2.1 o.1.2.got o'.1.2.2.2) ∧
        R ob hard ω b d l o.2 o.1.2.back o'.1.2.1) l
      ((Rear.act shape b q a).sim (hcall hard S X ver) s)
      ((actS shape (fun p e => pick b p = pick b e) u q (c, a.hushed, G)).sim (scall hard S X ver) (eraseH X s)) := by
  have lift {β γ} {x : Hon ℕ ℕ ℕ (β × Back ℕ ℕ)} {y : Hon ℕ ℕ ℕ (β × Sym)}
      (r : Run (ω := ω) (b := b) (d := d) (hard := hard) (S := S) (ver := ver) l s x y) (f : β → γ) (g : List ℕ)
      (y₁ : y.All fun o => Once c o.2) (k : Back ℕ ℕ → List (ℕ × ℕ) := fun _ => a.got)
      (k' : Sym → List (ℕ × Bytes × Bool × Sides) := fun _ => G)
      (kk : ∀ x t, x.opened = t.opened.map (·.2.2) → Once c t → Got t (k x) (k' t) := by exact fun _ _ _ o => hG.once o) :
      PR (ef := ef) (blank := blank) ob ω (fun o o' l => o.1.1 = o'.1.1 ∧ o'.2 = eraseH X o.2 ∧ (o.1.2.hushed = o'.1.2.2.1 ∧ Got o'.1.2.1 o.1.2.got o'.1.2.2.2) ∧
        R ob hard ω b d l o.2 o.1.2.back o'.1.2.1) l
        (((fun o => (f o.1, ({ a with back := o.2, hushed := g, got := k o.2 } : Rear ℕ ℕ))) <$> x).sim (hcall hard S X ver) s)
        (((fun o => (f o.1, o.2, g, k' o.2)) <$> y).sim (scall hard S X ver) (eraseH X s)) := by
    have := (PR.and_right r (All.map (T := fun o : β × Sym × HS X => Once c o.2.1) (all_sim y₁ _ _))).map (Ψ := fun (o : (γ × Rear ℕ ℕ) × HS X) (o' : (γ × Sym × Side) × HS X) l => o.1.1 = o'.1.1 ∧
        o'.2 = eraseH X o.2 ∧ (o.1.2.hushed = o'.1.2.2.1 ∧ Got o'.1.2.1 o.1.2.got o'.1.2.2.2) ∧ R ob hard ω b d l o.2 o.1.2.back o'.1.2.1)
      (f := fun o => ((f o.1, { a with back := o.2.1, hushed := g, got := k o.2.1 }), o.2.2))
      (f' := fun o => ((f o.1, o.2.1, g, k' o.2.1), o.2.2))
      fun _ _ _ _ e => ⟨congrArg f e.1.1, e.1.2.1, ⟨rfl, kk _ _ e.1.2.2.osides e.2⟩, e.1.2.2⟩
    erw [Functor.map_map, Functor.map_map] at this
    erw [sim_map, sim_map]
    exact this
  have no {β} (x : β) : PR (ef := ef) (blank := blank) ob ω (fun (o : (β × Rear ℕ ℕ) × HS X) (o' : (β × Sym × Side) × HS X) l =>
      o.1.1 = o'.1.1 ∧ o'.2 = eraseH X o.2 ∧ (o.1.2.hushed = o'.1.2.2.1 ∧ Got o'.1.2.1 o.1.2.got o'.1.2.2.2) ∧ R ob hard ω b d l o.2 o.1.2.back o'.1.2.1) l
      (.pure ((x, a), s)) (.pure ((x, c, a.hushed, G), eraseH X s)) := .pure ⟨rfl, rfl, ⟨rfl, hG⟩, h⟩
  rcases q with _ | q | ⟨cf, i, ac, pw⟩ | ⟨cf, i, pw⟩ | ⟨cf, j⟩
  on_goal 5 =>
    simp only [Rear.act, actS]
    have := hG.lookup j
    revert this; generalize a.got.lookup j = x; generalize G.lookup j = y
    rintro (@⟨i, o, e⟩ | _)
    swap; · exact no _
    have k := step_run (S := S) (ver := ver) (shape := shape) hd h (.rekey cf i) u nofun
    have z : Sym.step shape u (.rekey cf i) c = rekeyS shape cf o c := by simp only [Sym.step, e]; rfl
    rw [z] at k
    exact lift k id _ (begin_once ..)
  · exact no _
  · have k := step_run (S := S) (ver := ver) (shape := shape) hd h q u hu
    cases q
    case rekey => exact no _
    case finish j _ => 
      refine lift k (mask a.hushed j) _ (step_once ..)
        (fun x => if j ∉ a.hushed ∧ a.back.opened.length < x.opened.length then (j, a.back.opened.length) :: a.got else a.got)
        (fun t => (gain c (a.hushed, G) j t).2) fun x t e o => ?_
      have := hG.once o
      simp only [gain, e, h.osides, List.length_map]
      by_cases m : j ∈ a.hushed
      · simpa [m] using this
      · rcases o with o | ⟨y, o⟩
        · simpa [m, o] using this
        · simp only [m, o, not_false_eq_true, List.length_append, List.length_singleton, Nat.lt_succ_self, and_self, if_true,
            if_false, List.drop_left, List.map_singleton, List.singleton_append]
          exact .cons ⟨rfl, by simp [o]⟩ this
    all_goals exact lift k id _ (step_once ..)
  all_goals
    simp only [Rear.act, actS, h.len]
    have := Obl.forall₂_get h.stored i
    revert this; generalize a.back.stored[i]? = x; generalize c.stored[i]? = y
    rintro (@⟨⟨bs, an, e⟩, ⟨r', tg, lab, _⟩, rfl, r, p, f, m⟩ | _)
    swap; · exact no _
    dsimp only at p f m
    refine lift (begin_run hd h cf _ false fun w _ ok => ?_) id _ (begin_once ..)
  · have e : strayed (a.back.shop.keys.map (·.1)) cf bs = blankAt (c.keys.map (·.1)) cf r'.handle := by
      rw [strayed, p, h.keys, f.1]; rfl
    simp only [verify, bind_assoc, pure_bind, Option.elim, e]
    refine .hashL fun l₁ x₁ _ => .same _ fun r₀ z => T.hashL (k := fun x => start shape w _ x r₀ 1 >>= _) fun l₂ x₂ i => ?_
    exact go_T w (blank_read z).1 1 (ac, pw) rfl i (.inr _) _ ⟨rfl, .inl ⟨(blank_read z).2, rfl⟩⟩
  · simp only [verify, bind_assoc, pure_bind, Option.elim, p]
    refine .hashL fun l₁ x₁ _ => T.hashL (k := fun x => start shape w _ x r 1 >>= _) fun l₂ x₂ i => ?_
    refine go_T w f 1 (an, pw) rfl i (.inr _) _ ⟨by rw [f.1]; rfl, .inr ⟨tg, lab, _, m.mono (List.Subset.trans x₁ x₂), ?_⟩⟩
    by_cases z : pick b pw = pick b e <;> simp [z]

end Sylvanite.Pw.Account
