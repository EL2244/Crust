import Lang.EraseSim
/-! Erasure: what is seen of a checked entry is computed by the erased run from public inputs, the oracle and the events
that are no leakage, one at a time. -/
namespace Threshold.Lang
variable {O : Oracle} {f : Ev Store → Ev Bytes} {Γ Δ : Levels} {s t : St}

theorem Sims.value (hf : Keeps f) (h : Low Γ s t) {e : Expr} (he : e.ok Γ = true) :
    Sims O f (value keepAll s e) (value' t e) fun v v' => e.hi Γ = false → v = v' := by
  unfold Lang.value value'
  rw [← h.leak e he]
  refine (Sims.words hf _).bind fun _ _ _ => ?_
  cases hv : e.eval s with
  | none => exact Sims.fault
  | some v => exact Sims.pure fun hi => by rw [← h.eval e hi, hv]; rfl

theorem Sims.shown (hf : Keeps f) (h : Low Γ s t) {e : Expr} (he : e.pub Γ = true) :
    Sims O f (shown keepAll s e) (shown' t e) Eq := by
  simp only [Expr.pub, Bool.and_eq_true, Bool.not_eq_true'] at he
  refine (Sims.value hf h he.1).bind fun v v' hv => ?_
  obtain rfl := hv he.2
  exact (Sims.words hf _).bind fun _ _ _ => Sims.pure rfl

theorem Sims.region (hf : Keeps f) (h : Low Γ s t) {x : Slice} (hx : x.ok Γ = true) :
    Sims O f (region keepAll s x) (region' t x) fun r r' => r = r' ∧ r.a = x.a ∧ r.len ≤ (s.arr r.a).size := by
  simp only [Slice.ok, Bool.and_eq_true] at hx
  refine (Sims.shown hf h hx.1).bind fun _ _ e => ?_
  subst e
  refine (Sims.shown hf h hx.2).bind fun _ _ e => ?_
  subst e
  exact (Sims.check _).left fun _ hc => Sims.pure ⟨rfl, rfl, by simp at hc; simp only; omega⟩

theorem Sims.regions (hf : Keeps f) (h : Low Γ s t) : ∀ xs : List Slice, xs.all (·.ok Γ) = true →
    Sims O f (xs.mapM (Lang.region keepAll s)) (xs.mapM (region' t)) fun rs rs' => rs = rs' ∧ rs.map (·.a) = xs.map (·.a)
  | [], _ => Sims.pure ⟨rfl, rfl⟩
  | x :: xs, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at hx
    rw [List.mapM_cons, List.mapM_cons]
    refine (Sims.region hf h hx.1).bind fun r _ e => (Sims.regions hf h xs hx.2).bind fun rs _ e' => Sims.pure ?_
    exact ⟨by rw [e.1, e'.1], by simp only [List.map_cons, e.2.1, e'.2]⟩

theorem Sims.values (hf : Keeps f) (h : Low Γ s t) : ∀ (j : Nat) (es : List Expr), argsIn Γ Δ j es = true →
    Sims O f (es.mapM (Lang.value keepAll s)) (es.mapM (value' t)) (SameLow Δ.var j)
  | _, [], _ => Sims.pure (SameLow.nil _ _)
  | j, e :: es, hx => by
    simp only [argsIn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hx
    rw [List.mapM_cons, List.mapM_cons]
    refine (Sims.value hf h hx.1.1).bind fun v _ e => (Sims.values hf h (j + 1) es hx.2).bind fun vs _ e' => Sims.pure ?_
    refine SameLow.cons (fun hj => e ?_) e'
    rcases hx.1.2 with h1 | h1
    · exact h1
    · rw [hj] at h1; cases h1

theorem arrsIn_all : ∀ (j : Nat) (xs : List Slice), arrsIn Γ Δ j xs = true → xs.all (·.ok Γ) = true
  | _, [], _ => rfl
  | j, x :: xs, hx => by
    simp only [arrsIn, Bool.and_eq_true] at hx
    simp only [List.all_cons, hx.1.1, arrsIn_all (j + 1) xs hx.2, Bool.and_self]

theorem Sims.loop {g : Nat → St → Full St} {g' : Nat → St → K St}
    (hg : ∀ k s t, Low Γ s t → Sims O f (g k s) (g' k t) (Low Γ)) :
    ∀ (n k : Nat) {s t : St}, Low Γ s t → Sims O f (loop g n k s) (loop' g' n k t) (Low Γ)
  | 0, _, _, _, h => Sims.pure h
  | n + 1, k, s, t, h => (hg k s t h).bind fun _ _ h' => Sims.loop hg n (k + 1) h'

theorem rise {a b : Bool} (h : (!a || b) = true) (hb : b = false) : a = false := by cases a <;> cases b <;> simp_all

theorem Sims.call (hf : Keeps f) (h : Low Γ s t) {hd : Head} {body : Stmt} {res : Expr} {x : Option Nat} {args : List Expr}
    {arrs : List Slice} (hc : callOk Γ Δ hd res x args arrs = true)
    (ih : ∀ s t, Low Δ s t → Sims O f (exec (askO O) keepAll body s) (exec' body t) (Low Δ)) :
    Sims O f (exec (askO O) keepAll (.call hd body res x args arrs) s) (exec' (.call hd body res x args arrs) t) (Low Γ) := by
  simp only [callOk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  refine (Sims.values hf h 0 args h1).bind fun vs vs' hv => (Sims.regions hf h arrs (arrsIn_all 0 _ h2)).bind ?_
  rintro rs _ ⟨rfl, hr⟩
  refine (Sims.check _).left fun _ _ => ?_
  refine (ih _ _ (Low.frame hd hv (h.reads 0 arrs rs h2 hr) (by simp [h.read_size]))).bind fun u v hu => ?_
  have hb := hu.back 0 hd.params arrs rs h h3 hr
  cases x with
  | none => exact (Sims.value hf hu h4).bind fun _ _ _ => Sims.pure hb
  | some x =>
    simp only [resOut, Bool.and_eq_true] at h4
    exact (Sims.value hf hu h4.1).bind fun _ _ e => Sims.pure (hb.set x fun hx => e (rise h4.2 hx))

theorem Sims.exec (hf : Keeps f) (c : Stmt) : ∀ {Γ : Levels} (s t : St), c.ok Γ = true → Low Γ s t →
    Sims O f (exec (askO O) keepAll c s) (exec' c t) (Low Γ) := by
  induction c with
  | skip => exact fun _ _ _ h => Sims.pure h
  | stop => exact fun _ _ _ _ => Sims.stop
  | seq a b iha ihb =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    exact (iha s t hc.1 h).bind fun s t h => ihb s t hc.2 h
  | set x e =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    exact (Sims.value hf h hc.1).bind fun _ _ e => Sims.pure (h.set x fun hx => e (rise hc.2 hx))
  | put a i e =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (Sims.shown hf h hc.1.1).bind ?_
    rintro j _ rfl
    refine (Sims.value hf h hc.1.2).bind fun _ _ e => (Sims.check _).left fun _ _ => Sims.pure ?_
    exact h.change a (fun _ => size_wr) (fun _ => size_wr) fun hx _ => by rw [e (rise hc.2 hx), h.arr a hx]
  | ite c a b iha ihb =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (Sims.shown hf h hc.1.1).bind ?_
    rintro v _ rfl
    split
    · exact ihb s t hc.2 h
    · exact iha s t hc.1.2 h
  | «for» i lo hi body ih =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (Sims.shown hf h hc.1.1).bind ?_
    rintro l _ rfl
    refine (Sims.shown hf h hc.1.2).bind ?_
    rintro u _ rfl
    exact Sims.loop (fun k s t h => ih (s.set i k) (t.set i k) hc.2 (h.set i fun _ => rfl)) _ _ h
  | call hd body res x args arrs ih =>
    intro Γ s t hc h; simp only [Stmt.ok] at hc
    cases hl : anyVar Γ hd.vars args || anyArr Γ hd.params arrs <;>
      (rw [hl] at hc; simp only [cond, Bool.and_eq_true] at hc; exact Sims.call hf h hc.1 fun s t => ih s t hc.2)
  | xof d dst parts =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true, Bool.or_eq_true] at hc
    refine (Sims.regions hf h parts hc.1.2).bind ?_
    rintro rs _ ⟨rfl, hr⟩
    refine (Sims.region hf h hc.1.1).bind ?_
    rintro r _ ⟨rfl, ha, hl⟩
    rw [← h.sz, Nat.min_eq_left hl]
    refine (Sims.hash hf _ _ _).bind fun _ _ _ => (Sims.xof _ _ _ _).bind fun y y' e => Sims.pure (h.write r fun hx => ?_)
    rcases hc.2 with h1 | h1
    · rw [← ha, hx] at h1; cases h1
    · rw [e (h.parts parts rs h1 hr)]
  | reveal x e =>
    intro Γ s t hc h
    refine (Sims.value hf h hc).bind fun v _ _ => (Sims.reveal hf _).bind ?_
    rintro _ _ rfl
    exact Sims.pure (h.set x fun _ => rfl)
  | reveals dst src =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (Sims.region hf h hc.1).bind ?_
    rintro r _ ⟨rfl, -⟩
    refine (Sims.region hf h hc.2).bind fun r' _ _ => (Sims.check _).left fun _ _ => (Sims.reveal hf _).bind ?_
    rintro _ _ rfl
    exact Sims.pure (h.write r fun _ => rfl)
  | commit dst src b =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (Sims.region hf h hc.1).bind ?_
    rintro r _ ⟨rfl, -⟩
    refine (Sims.region hf h hc.2).bind fun r' _ _ => (Sims.check _).left fun _ _ => (Sims.commit hf _).bind ?_
    rintro _ _ rfl
    exact Sims.pure (h.publish r _)
  | reply a b =>
    intro Γ s t hc h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    exact (Sims.region hf h hc.1.1).bind fun _ _ _ => (Sims.region hf h hc.1.2).bind fun _ _ _ =>
      (Sims.reply _ _).bind fun _ _ _ => Sims.pure h

/-- The marks of a view are the view of the marks. -/
theorem marks_map (hf : Keeps f) {t : Events} (hn : Ev.fault ∉ t) : Seen.marks (t.map f) = (noLeak t).map f := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    have ih := ih fun m => hn (List.mem_cons_of_mem _ m)
    have : (f x).isLeak = x.isLeak := by
      cases x with
      | fault => exact absurd List.mem_cons_self hn
      | reply a b => exact hf.reply a b
      | _ => simp [hf.leak, hf.hash, hf.reveal, hf.commit, Ev.isLeak]
    simp only [List.map_cons, Seen.marks_cons, this, noLeak, List.filter_cons] at ih ⊢
    cases x.isLeak <;> simp [ih]

/-- Inputs of equal lengths that are equal where the entry calls them public. -/
def Agree (Γ : Levels) (ins ins' : List Bytes) : Prop :=
  ins.map (·.length) = ins'.map (·.length) ∧ ∀ a, Γ.arr a = false → ins[a]? = ins'[a]?

theorem erase_follows {p : Proc} (hp : p.checked = true) (O : Oracle) {ins ins' : List Bytes}
    (hA : Agree (p.head.env true) ins ins') {f : Ev Store → Ev Bytes} (hf : Keeps f) (hn : Ev.fault ∉ trace O p ins) :
    (erase p ins').Follows O ((trace O p ins).map f) := by
  cases hfit : p.head.fits 0 (ins.map (·.length)) with
  | false => rw [trace_of_not_fits O p ins hfit] at hn; simp at hn
  | true =>
    have hl : Low (p.head.env true) (p.head.frame [] (ins.map (·.toArray))) (p.head.frame [] (ins'.map (·.toArray))) :=
      Low.frame _ (SameLow.nil _ _)
        ⟨by simpa using congrArg List.length hA.1, fun i hi => by simp only [List.getElem?_map, hA.2 i (by simpa using hi)]⟩
        (by simpa [Function.comp_def] using hA.1)
    obtain ⟨ev, e, h⟩ := Sims.exec (O := O) hf p.body _ _ hp hl []
    have e' : trace O p ins = ev := by rw [trace_of_fits O p ins hfit]; exact e
    rw [e'] at hn ⊢
    unfold Sim.Follows
    rw [marks_map hf hn, ← List.append_nil ((noLeak ev).map f)]
    split at h
    · obtain ⟨b, -, h⟩ := h
      simpa [erase] using h (fun _ => .done) []
    · exact h hn _ []

theorem eraseEntry_follows {p : Proc} (hp : p.entryChecked = true) (O : Oracle) (pub sec inp msg priv coins : Bytes)
    {f : Ev Store → Ev Bytes} (hf : Keeps f) (hn : Ev.fault ∉ trace O p [pub, sec, inp, msg, priv, coins]) :
    (eraseEntry p pub inp msg sec.length priv.length coins.length).Follows O
      ((trace O p [pub, sec, inp, msg, priv, coins]).map f) := by
  simp only [Proc.entryChecked, Bool.and_eq_true] at hp
  refine erase_follows hp.1.1.1 O ⟨by simp, fun a ha => ?_⟩ hf hn
  match a with
  | 0 | 2 | 3 | _ + 6 => rfl
  | 1 => rw [hp.1.1.2] at ha; cases ha
  | 4 => rw [hp.1.2] at ha; cases ha
  | 5 => rw [hp.2] at ha; cases ha

end Threshold.Lang
