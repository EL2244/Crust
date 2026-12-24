import AllLive.Proof.Sessions.Eval
/-! # The law of each request at fixed oracles, and what it does to the states and records -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
variable {G : Setting} {α β : Type} (g : Tbl G) (μ : Masking G) (b : Fixed G) {s : Front G} {K : Kept G}

def tokAt (n : ℕ) (sw : G.r.Wraps) : Tok G.r := ⟨n, 0, 0, 0, g (.tok n), sw⟩
def Front.add (s : Front G) (i : G.Party) (gid : Dig) (p : Phase G.r) : Front G := { s with states := s.states ++ [(i, gid, p)] }
theorem commit_law {i gid} (hl : s.loaded i = some gid) (hq : s.states.length < G.qc) :
    fixed g (step (masked μ) b (.commit i) s K) = (Outer.succeeds G.r.K (32 * G.r.V, 1) (G.r.V, 1)).bind fun ok =>
      if ok then (unif G.r.Wraps).map fun sw => ((some (g (.tok s.states.length), sw), s.add i gid (.committed (tokAt g s.states.length sw))),
        K.note (.tok s.states.length) (g (.tok s.states.length)))
      else .pure ((none, s.add i gid .spent), K) := by
  simp only [step, hl, hq, if_true]
  rw [fixed_then, up, fixed_map]
  show (PMF.map _ (PMF.bind _ _)).bind _ = _
  rw [PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ok => ?_)
  cases ok
  · exact (congrArg (PMF.bind · _) (PMF.pure_map _ _)).trans (PMF.pure_bind _ _)
  · show (PMF.map _ (PMF.bind _ _)).bind _ = PMF.map _ _
    rw [PMF.map_bind, PMF.bind_bind]
    exact congrArg _ (funext fun sw => (congrArg (PMF.bind · _) (PMF.pure_map _ _)).trans (PMF.pure_bind _ _))
/-- The session that a Reveal binds, and the records before it writes. -/
def sessionAt (gid : Dig) (ctx msg : Bytes) (cms : G.Party → Dig) (sum : G.r.Wraps) : Session G.r :=
  ⟨muAt g b (format ctx msg), g (.s (.session gid (muAt g b (format ctx msg)) cms sum)), cms, sum⟩
def bindLog (gid : Dig) (ctx msg : Bytes) (cms : G.Party → Dig) (sum : G.r.Wraps) (K : Kept G) : Kept G :=
  (heard g (digest call b.k.pk (format ctx msg)) K).note (.s (.session gid (muAt g b (format ctx msg)) cms sum))
    (sessionAt g b gid ctx msg cms sum).ssid
def Kept.write (K : Kept G) (A : Mat) (gid : Dig) (i : G.Party) (a : Tok G.r) (e : Session G.r) : Kept G :=
  { K with written := update K.written (gid, i, a.sd) (some (a.cm, a.sw - cellsOf A a.y)), opened := (i, a, e) :: K.opened }
def Front.bind (s : Front G) (n : ℕ) (i : G.Party) (gid : Dig) (a : Tok G.r) (e : Session G.r) (ctx msg : Bytes) : Front G :=
  { s.put n i gid (.revealed a e) with bound := (i, e.ssid, ctx, msg) :: s.bound }
theorem reveal_law {n i gid a ctx msg cms sum} (hs : s.states[n]? = some (i, gid, .committed a)) (hr : Room s.bound i)
    (hc : ctx.length < 256 ∧ cms i = a.cm) : fixed g (step (masked μ) b (.reveal n ctx msg cms sum) s K) =
    (unif Seed).bind fun sd => (each G.r.K fun _ => nonceLaw G.r).map fun y =>
      ((some sd, s.bind n i gid { a with sd := sd, y := y } (sessionAt g b gid ctx msg cms sum) ctx msg),
        (bindLog g b gid ctx msg cms sum K).write b.k.a.2 gid i { a with sd := sd, y := y } (sessionAt g b gid ctx msg cms sum)) := by
  simp only [step, hs, hr, hc, and_self, if_true]
  rw [fixed_then, fixed_digest, PMF.pure_bind, fixed_then]
  show (PMF.pure _).bind _ = _
  rw [PMF.pure_bind, fixed_then, up, fixed_map]
  show (PMF.map _ (PMF.bind _ _)).bind _ = _
  rw [PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun sd => ?_)
  show (PMF.map _ (PMF.bind _ _)).bind _ = PMF.map _ _
  rw [PMF.map_bind, PMF.bind_bind]
  exact congrArg _ (funext fun y => (congrArg (PMF.bind · _) (PMF.pure_map _ _)).trans (PMF.pure_bind _ _))
def padsAt (K : Kept G) (gid : Dig) (sds : G.Party → Seed) : G.Party → G.r.Wraps := fun j => padAt g K.written gid j (sds j)
def bitsAt (i : G.Party) (a : Tok G.r) (picks : Fin G.r.K → Option Pick) (u : Fin G.r.K → ℤ × Rime.B 8) (k : Fin G.r.K) : Bool :=
  (picks k).any fun p => acceptAt G.r (b.k.x i) (a.y k) p.c (u k)
/-- The log after the digests at the seeds were read. -/
def Opens (K K₁ : Kept G) (gid : Dig) (sds : G.Party → Seed) : Prop := Grown g K K₁ ∧
  ∀ j, K.written (gid, j, sds j) = none → (Low.s (.commit gid j (sds j)), g (.s (.commit gid j (sds j)))) ∈ K₁.log
def Kept.test (K : Kept G) (x : G.Party × Tok G.r × Session G.r × (G.Party → G.r.Wraps)) : Kept G := { K with tested := x :: K.tested }
theorem flag_law {n i gid a e} (sds) (hs : s.states[n]? = some (i, gid, .revealed a e)) : ∃ K₁, Opens g K K₁ gid sds ∧
    fixed g (step (masked μ) b (.flag n sds) s K) =
      let pads := padsAt g K gid sds; let picks := picksAt g b e pads; let lb := g.value (.s (labelOf e picks))
      let K₂ := K₁.note (.s (labelOf e picks)) lb
      if (fun j => cmAt g K.written gid j (sds j)) = e.cms then
        (Outer.succeeds G.r.padDraws (2 ^ 31, 1) (1, 1)).bind fun ok => if ok then (testLaw G.r true).map fun u =>
          ((some (bitsAt b i a picks u), s.put n i gid (.flagged a e lb picks (bitsAt b i a picks u))), K₂.test (i, a, e, pads))
        else .pure ((none, s.put n i gid .spent), K₂)
      else .pure ((none, s.put n i gid .spent), K₁) := by
  obtain ⟨K₁, gr, lg, ev⟩ := fixed_opens g μ b gid id sds K
  refine ⟨K₁, ⟨gr, lg⟩, ?_⟩
  simp only [step, hs]
  rw [fixed_then]; erw [ev]; rw [PMF.pure_bind]
  dsimp only [id]
  split_ifs
  · rw [fixed_then, fixed_pads, PMF.pure_bind, fixed_then, fixed_picks, PMF.pure_bind, fixed_then, gr.fields.1]
    show (PMF.pure _).bind _ = _
    rw [PMF.pure_bind, fixed_then, up, fixed_map]
    show (PMF.map _ (PMF.bind _ _)).bind _ = _
    rw [PMF.map_bind, PMF.bind_bind]
    refine congrArg _ (funext fun ok => ?_)
    cases ok
    · exact (congrArg (PMF.bind · _) (PMF.pure_map _ _)).trans (PMF.pure_bind _ _)
    · show (PMF.map _ (PMF.bind _ _)).bind _ = PMF.map _ _
      rw [PMF.map_bind, PMF.bind_bind]
      exact congrArg _ (funext fun u => (congrArg (PMF.bind · _) (PMF.pure_map _ _)).trans (PMF.pure_bind _ _))
  · rfl
/-- The code of one attempt of a Respond, with the part of the response that is no mask of an honest pair. -/
def part' (i : G.Party) (a : Tok G.r) (lb : Dig) (k : Fin G.r.K) (p : Pick) : Vec 5 Fq :=
  modq (a.y k + shift p.c (b.k.x i)).1 + knownAt g b i lb k
def answers (i : G.Party) (a : Tok G.r) (e : Session G.r) (lb : Dig) (picks : Fin G.r.K → Option Pick) (want : Finset (Fin G.r.K))
    (k : Fin G.r.K) : LK G (Option (Vec 5 Fq)) := match picks k with
  | some p => if k ∈ want then do
      some <$> (masked μ).mask b i e.ssid lb k (modq (a.y k + shift p.c (b.k.x i)).1 + (← known (masked μ) b i lb k))
    else pure none
  | none => pure none
theorem respond_eq {n i gid a e lb picks bits want} (hs : s.states[n]? = some (i, gid, .flagged a e lb picks bits))
    (hw : Wanted bits want) : step (masked μ) b (.respond n want) s =
    (each G.r.K (answers μ b i a e lb picks want) >>= fun z => pure (some z, s.put n i gid .spent) : LK G _) := by
  simp only [step, hs, hw, if_true]; rfl

/-! ## Moves -/
/-- `K'` is `K` with more true entries in the log and any responses sent. -/
def Later (K K' : Kept G) : Prop := Grown g K { K' with sent := K.sent }
variable {g}
theorem Grown.later {K K' : Kept G} (h : Grown g K K') : Later g K K' := by obtain ⟨l, rfl, t⟩ := h; exact ⟨l, rfl, t⟩
theorem Later.fields {K K' : Kept G} (h : Later g K K') : K'.written = K.written ∧ K'.opened = K.opened ∧ K'.tested = K.tested ∧
    (∀ e ∈ K.log, e ∈ K'.log) ∧ ∀ e ∈ K'.log, e ∈ K.log ∨ e.2 = g.value e.1 :=
  ⟨(Grown.fields h).1, (Grown.fields h).2.2.1, (Grown.fields h).2.2.2, fun _ => Grown.mem h,
    Grown.true (K' := { K' with sent := K.sent }) h⟩
theorem grown_bindLog (gid ctx msg cms sum) : Grown g K (bindLog g b gid ctx msg cms sum K) := (grown_heard g _ K).trans (.note _ _)
variable (g) in
inductive Move (s : Front G) (K : Kept G) : Front G → Kept G → Prop
  | idle : Move s K s K
  | deal d : s.asked = false → Move s K { s with asked := true, dealt := d } K
  | load i d : s.dealt = some d → i ∉ G.C → Move s K { s with loaded := update s.loaded i (some (g (.s (.group d.1)))) } K
  | void i gid : s.loaded i = some gid → Move s K (s.add i gid .spent) K
  | commit i gid sw : s.loaded i = some gid →
      Move s K (s.add i gid (.committed (tokAt g s.states.length sw))) (K.note (.tok s.states.length) (g (.tok s.states.length)))
  | drop n i gid p K' : s.states[n]? = some (i, gid, p) → Later g K K' → Move s K (s.put n i gid .spent) K'
  | reveal n i gid a ctx msg cms sum sd y : s.states[n]? = some (i, gid, .committed a) → ctx.length < 256 → cms i = a.cm →
      Move s K (s.bind n i gid { a with sd := sd, y := y } (sessionAt g b gid ctx msg cms sum) ctx msg)
        ((bindLog g b gid ctx msg cms sum K).write b.k.a.2 gid i { a with sd := sd, y := y } (sessionAt g b gid ctx msg cms sum))
  | flag n i gid a e sds K₁ u : s.states[n]? = some (i, gid, .revealed a e) → Opens g K K₁ gid sds →
      (fun j => cmAt g K.written gid j (sds j)) = e.cms →
      Move s K (s.put n i gid (.flagged a e (g.value (.s (labelOf e (picksAt g b e (padsAt g K gid sds))))) (picksAt g b e (padsAt g K gid sds))
          (bitsAt b i a (picksAt g b e (padsAt g K gid sds)) u)))
        ((K₁.note (.s (labelOf e (picksAt g b e (padsAt g K gid sds)))) (g.value (.s (labelOf e (picksAt g b e (padsAt g K gid sds)))))).test
          (i, a, e, padsAt g K gid sds))
/-- Code that changes the record of responses alone. -/
def Sends' (p : LK G α) : Prop := ∀ K, Leaves (fun r => r.2 = { K with sent := r.2.sent }) (p K)
theorem Sends'.pure (a : α) : Sends' (pure a : LK G α) := fun _ => rfl
theorem Sends'.bind {p : LK G α} {f : α → LK G β} (h : Sends' p) (h' : ∀ a, Sends' (f a)) : Sends' (p >>= f) := fun K =>
  leaves_bind (p := p K) (h K) fun y e => by
    have := h' y.1 y.2
    have l {γ : Type} {P P' : γ → Prop} {q : L G γ} (a : Leaves P q) (w : ∀ x, P x → P' x) : Leaves P' q := by
      induction q with
      | ret x => exact w x a
      | draw _ _ ih => exact fun x => ih x (a x)
      | ask _ _ ih => exact fun x => ih x (a x)
    exact l this fun x ex => by rw [ex, e]
theorem Sends'.each {n : ℕ} {f : Fin n → LK G α} (h : ∀ j, Sends' (f j)) : Sends' (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .pure _
theorem sends_ask (x) : Sends' (ask (masked μ) b x) := fun _ => leaves_map _ fun _ => rfl
theorem sends_up (p : L G α) : Sends' (up p : LK G α) := fun _ => leaves_map _ fun _ => rfl
theorem sends_ite {c : Prop} {_ : Decidable c} {p q : LK G α} (h : Sends' p) (h' : Sends' q) : Sends' (if c then p else q) := by
  split_ifs <;> assumption
theorem sends_answers (hμ : μ.Keeps) (i a e lb picks want k) : Sends' (answers μ b i a e lb picks want k) := by
  unfold answers; split
  · exact sends_ite (.bind (.bind (.each fun _ => sends_ite ((sends_ask μ b _).bind fun _ => .pure _) (.pure _)) fun _ => .pure _)
      fun _ => Sends'.bind (fun K => hμ _ _ _ _ _ _ K) fun _ => .pure _) (.pure _)
  · exact .pure _
/-- Dealing keeps the records. -/
theorem dealing_keeps (ek) (K : Kept G) : Leaves (fun r => r.2 = K) (dealing (masked μ) b ek K) := by
  have same {γ : Type} {p : LK G γ} : (∀ K, Leaves (fun r => r.2 = K) (p K)) → ∀ {δ : Type} {f : γ → LK G δ},
      (∀ a K, Leaves (fun r => r.2 = K) (f a K)) → ∀ K, Leaves (fun r => r.2 = K) ((p >>= f) K) :=
    fun h _ _ h' K => leaves_bind (p := p K) (h K) fun y e => e ▸ h' y.1 y.2
  have all {γ : Type} {n : ℕ} {f : Fin n → LK G γ} (h : ∀ j K, Leaves (fun r => r.2 = K) (f j K)) :
      ∀ K, Leaves (fun r => r.2 = K) ((each n f : LK G _) K) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact same (h 0) fun _ => same (ih fun j => h j.succ) fun _ _ => rfl
  have one (x) (K : Kept G) : Leaves (fun r => r.2 = K) (ask (masked μ) b x K) := leaves_map _ fun _ => rfl
  have lift {γ : Type} (p : L G γ) (K : Kept G) : Leaves (fun r => r.2 = K) ((up p : LK G γ) K) := leaves_map _ fun _ => rfl
  have ret {γ : Type} (a : γ) (K : Kept G) : Leaves (fun r => r.2 = K) ((pure a : LK G γ) K) := rfl
  unfold dealing
  refine same (all fun i => same (lift _) fun _ K => ?_) (fun _ => same (all fun _ => ?_) fun _ => ret _) K
  · dsimp only; split_ifs
    · exact same (one _) (fun _ => same (one _) fun _ => ret _) K
    · exact same (lift _) (fun _ => ret _) K
  · exact fun _ => leaves_map _ fun _ => rfl
variable {μ}
theorem step_move (hμ : μ.Keeps) (x : Req G) : ∀ r ∈ (fixed g (step (masked μ) b x s K)).support, Move g b s K r.1.2 r.2 := by
  intro r h
  have sure {y : x.Rep × Front G} {K'} (h : r ∈ (PMF.pure (y, K')).support) : r = (y, K') := (PMF.mem_support_pure_iff _ _).1 h
  cases x with
  | deal ek =>
    simp only [step] at h; split_ifs at h with c₁ c₂
    · rw [sure h]; exact .idle
    · refine leaves_fixed (P := fun r => Move g b s K r.1.2 r.2) (leaves_bind (dealing_keeps μ b _ K) fun y e => ?_) r h
      exact e ▸ .deal _ (by simpa using c₁)
    · rw [sure h]; exact .deal s.dealt (by simpa using c₁)
  | load i p =>
    cases e : s.dealt <;> simp only [step, e] at h
    · rw [sure h]; exact .idle
    · split_ifs at h with c
      · rw [sure h, ← e]; exact .load i _ e c.1
      · rw [sure h]; exact .idle
  | commit i =>
    cases e : s.loaded i with
    | none => simp only [step, e] at h; rw [sure h]; exact .idle
    | some gid =>
      by_cases c : s.states.length < G.qc
      · rw [commit_law g μ b e c] at h
        obtain ⟨ok, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
        split_ifs at h
        · obtain ⟨sw, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact .commit i gid sw e
        · rw [sure h]; exact .void i gid e
      · simp only [step, e, c, if_false] at h; rw [sure h]; exact .idle
  | reveal n ctx msg cms sum =>
    rcases e : s.states[n]? with _ | ⟨i, gid, a | _ | _ | _⟩
    case some.committed =>
      by_cases c₁ : Room s.bound i
      · by_cases c₂ : ctx.length < 256 ∧ cms i = a.cm
        · rw [reveal_law g μ b e c₁ c₂] at h
          obtain ⟨sd, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
          obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
          exact .reveal n i gid a ctx msg cms sum sd y e c₂.1 c₂.2
        · simp only [step, e, c₁, c₂, if_true, if_false] at h; rw [sure h]; exact .drop n i gid _ K e (Grown.refl g K).later
      · simp only [step, e, c₁, if_false] at h; rw [sure h]; exact .idle
    all_goals simp only [step, e] at h; rw [sure h]; exact .idle
  | flag n sds =>
    rcases e : s.states[n]? with _ | ⟨i, gid, _ | ⟨a, c⟩ | _ | _⟩
    case some.revealed =>
      obtain ⟨K₁, o, ev⟩ := flag_law g μ b (K := K) sds e
      rw [ev] at h; dsimp only at h; split_ifs at h with c₁
      · obtain ⟨ok, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
        split_ifs at h
        · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact .flag n i gid a c sds K₁ u e o c₁
        · rw [sure h]; exact .drop n i gid _ _ e (o.1.trans (.note _ _)).later
      · rw [sure h]; exact .drop n i gid _ _ e o.1.later
    all_goals simp only [step, e] at h; rw [sure h]; exact .idle
  | respond n want =>
    rcases e : s.states[n]? with _ | ⟨i, gid, _ | _ | ⟨a, c, lb, picks, bits⟩ | _⟩
    case some.flagged =>
      by_cases w : Wanted bits want
      · rw [respond_eq μ b e w] at h
        rw [fixed_then, PMF.mem_support_bind_iff] at h
        obtain ⟨y, hy, h⟩ := h
        have ey := leaves_fixed (Sends'.each (sends_answers μ b hμ i a c lb picks want) K) y hy
        rw [sure h]
        refine .drop n i gid _ y.2 e ?_
        rw [ey]; exact (Grown.refl g K)
      · simp only [step, e, w, if_false] at h; rw [sure h]; exact .drop n i gid _ K e (Grown.refl g K).later
    all_goals simp only [step, e] at h; rw [sure h]; exact .idle
end AllLive.Proof
