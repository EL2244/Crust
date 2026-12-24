import RobustTools.Proof.BatchToFacts
/-! What each call of the wider engine does to the state of the parties. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {i j : G.H} {n : ℕ} {L : G.Live}
  {t : G.Table} {y : G.Entry} {T : Tape G} {α : Type}

theorem message_part {z z' : ℕ → G.K.Λ} {k : ℕ} (h : ∀ a < k, z a = z' a) : (L.message t j y z).part j k = (L.message t j y z').part j k := by
  unfold Msg.part
  split_ifs with c
  · unfold Live.message
    dsimp only
    split_ifs
    · exact congrArg (fun s => SeedEngine.Stage.partAt _ s _ _ - _)
        (SeedEngine.Proof.TreeAt.after_congr _ _ (fun _ _ => rfl) h)
    · rfl
    · rfl
  · rfl

/-- A message with the coins of its tree. -/
def Sends (T : Tb G) (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) (m : G.Msg) : Prop :=
  ∃ z, m = L.message t j y z ∧ Coined T L.req.prog j (L.view.len + 1) L.view.now m z

theorem mem_send {r} (hr : r ∈ (lawWith (tape X) (lift (L.send X t j y)) T).support) :
    if L.view.len < L.req.prog.last then ∃ m, r.1 = (.round m, { L with sent := m }) ∧ Sends r.2.tab L t j y m
    else ∃ m, r.1 = (.verdict m, L) := by
  unfold Live.send at hr
  dsimp only at hr
  split_ifs at hr ⊢ with c d
  · rw [bind_map_left, mem_lift_bind] at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain rfl := mem_lift_pure.1 hr
    obtain ⟨w, p, -⟩ := mem_grow_pure hx
    refine ⟨_, rfl, _, rfl, ?_⟩
    rw [Coined, if_pos d]
    refine ⟨_, w.congr fun k hk => ?_⟩
    obtain ⟨z, a, b⟩ := p k hk
    rw [b, message_part a]
  · rw [pure_bind] at hr
    obtain rfl := mem_lift_pure.1 hr
    exact ⟨_, rfl, _, rfl, by rw [Coined, if_neg d]⟩
  · exact ⟨_, congrArg Prod.fst (mem_lift_pure.1 hr)⟩

theorem advance_chain {P : G.Program} {v v' : G.View} {sent : G.Msg} {e : G.Str} {T' : Tape G}
    (hr : (some v', T') ∈ (lawWith (tape X) (lift (advance call X P j v sent e)) T).support) :
    ∃ a, T'.tab (.chain (v.len + 1) v.now e) = some a ∧ a.1 = v'.now := by
  unfold advance at hr
  dsimp only at hr
  split at hr
  · cases mem_lift_pure.1 hr
  split at hr
  · cases mem_lift_pure.1 hr
  rw [mem_lift_bind] at hr
  obtain ⟨a, ha, hr⟩ := hr
  refine ⟨a.1, lift_grows hr _ _ (mem_lift_call ha), ?_⟩
  have last {c : Prop} {d : Decidable c} {s : G.Step} {T₁ : Tape G} (h : (some v', T') ∈ (lawWith (tape X) (lift (pure
      (@ite _ c d none (some (⟨v.rid, v.steps ++ [(s, a.1.1)]⟩ : G.View))))) T₁).support) : a.1.1 = v'.now := by
    have := congrArg Prod.fst (mem_lift_pure.1 h)
    dsimp only at this
    split at this
    · cases this
    · obtain rfl := Option.some.inj this
      simp [View.now]
  split_ifs at hr <;> obtain ⟨o, -, hr⟩ := mem_lift_bind.1 hr <;> obtain ⟨z, -, hr⟩ := mem_lift_bind.1 hr <;> exact last hr

/-- The new view of a run that has taken a reply. -/
structure Heard (X : G.Profile) (T : Tb G) (P : G.Program) (v : G.View) (e : G.Str) (v' : G.View) : Prop where
  leads : Leads X T P v.rid v'
  rid : v'.rid = v.rid
  len : v'.len = v.len + 1
  pre : v'.upto v.len = v
  chain : ∃ a, T (.chain (v.len + 1) v.now e) = some a ∧ a.1 = v'.now

theorem Heard.mono {T T' : Tb G} {P v e v'} (h : Heard X T P v e v') (g : Grows T T') : Heard X T' P v e v' :=
  ⟨h.leads.mono g, h.rid, h.len, h.pre, h.chain.imp fun _ a => ⟨g _ _ a.1, a.2⟩⟩
theorem Sends.mono {T T' : Tb G} {m} (h : Sends T L t j y m) (g : Grows T T') : Sends T' L t j y m := by
  obtain ⟨z, a, b⟩ := h
  refine ⟨z, a, ?_⟩
  unfold Coined at *
  split_ifs at *
  exacts [b.imp fun _ w => w.mono g, b]

theorem mem_speaks {r} (hr : r ∈ (lawWith (tape X) (lift (speaks (E := E) X L t j)) T).support) :
    r.1.2.req = L.req ∧ r.1.2.view = L.view ∧ (r.1.1 = none ↔ ¬ L.view.len < L.req.prog.last) := by
  unfold speaks at hr
  split_ifs at hr with c
  · rw [lift_map, mem_lawWith_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    have := mem_send hx
    rw [if_pos c] at this
    obtain ⟨m, a, -⟩ := this
    simp [a, c]
  · obtain rfl := mem_lift_pure.1 hr
    simp [c]

theorem mem_hears {e r} (hl : Leads X T.tab L.req.prog L.view.rid L.view) (lt : L.view.len < L.req.prog.last)
    (hr : r ∈ (lawWith (tape X) (lift (hears (E := E) X L t j e)) T).support) : r.1.2.req = L.req ∧
    match r.1.1 with
    | none => r.1.2 = L
    | some (v, o) => r.1.2.view = v ∧ Heard X r.2.tab L.req.prog L.view e v ∧ (o = none ↔ ¬ v.len < L.req.prog.last) := by
  unfold hears at hr
  obtain ⟨⟨o, T'⟩, ho, hr⟩ := mem_lift_bind.1 hr
  rcases o with _ | v
  · obtain rfl := mem_lift_pure.1 hr
    exact ⟨rfl, rfl⟩
  · dsimp only at hr
    have g := lift_grows hr
    rw [lift_map, mem_lawWith_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨a, b, c⟩ := mem_speaks hx
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := mem_advance hl lt ho
    exact ⟨a, b, Heard.mono ⟨h₁, h₂, h₃, h₄, advance_chain ho⟩ g, c⟩

/-! ## Calls -/

variable {R : G.Real} {a : Aux G} {tb : Tb₁ E}
theorem mem_up {c : Plus G} {s : RS G × Tb₁ E} {r} (hr : r ∈ (lawWith (below X M) (up₁ c) s).support) :
    (r.1, r.2.1) ∈ (plusReal E.entry X M c s.1).support := (Lock.mem_left (h := peeked X M E.entry) hr).1

theorem mem_hashes (p : Prog G.Hash (Setting.Hash.Ans G) α) {s : RS G × Tb₁ E} {r}
    (hr : r ∈ (lawWith (below X M) (p.via fun z => up₁ (.hash z)) s).support) :
    r.2.1.1.1 = s.1.1.1 ∧ r.2.1.2 = s.1.2 ∧ (r.1, r.2.1.1.2) ∈ (lawWith (tape X) (lift p) s.1.1.2).support := by
  induction p using Prog.induction_do generalizing s with
  | hp b => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨rfl, rfl, mem_lift_pure.2 rfl⟩
  | hs _ d k ih =>
    rw [via_bind, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨h₁, h₂⟩ := mem_lawWith_sample.1 hx
    obtain ⟨b, c, e⟩ := ih x.1 hr
    rw [h₂] at b c e
    exact ⟨b, c, mem_lift_bind.2 ⟨(x.1, s.1.1.2), mem_lawWith_sample.2 ⟨h₁, rfl⟩, e⟩⟩
  | hc z k ih =>
    rw [via_bind, via_call, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    have := mem_up hx
    obtain ⟨⟨⟨R, T⟩, a⟩, tb⟩ := s
    simp only [plusReal, real_hash, PMF.map_comp, PMF.mem_support_map_iff] at this
    obtain ⟨w, hw, e⟩ := this
    obtain ⟨b, c, d⟩ := ih x.1 hr
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [← e₂] at b c d
    refine ⟨b, c, mem_lift_bind.2 ⟨w, by rwa [lift_call, lawWith_call], ?_⟩⟩
    rw [show w.1 = x.1 from e₁]
    exact d

theorem mem_aside {Q : Type} {V : Q → Type} (p : Prog Q V α) (k : (x : Q) → Prog (Ask₁ E) (Ans₁ E) (V x))
    (hk : ∀ x s, ∀ r ∈ (lawWith (below X M) (k x) s).support, r.2.1 = s.1) {s : RS G × Tb₁ E} {r}
    (hr : r ∈ (lawWith (below X M) (p.via k) s).support) : r.2.1 = s.1 := by
  rw [lawWith_via] at hr
  exact lawWith_inv (Inv := fun u : RS G × Tb₁ E => u.1 = s.1) (fun x u h r hr => (hk x u r hr).trans h) p rfl r hr

theorem mem_hash₁ (z : E.Hash) (s : RS G × Tb₁ E) : ∀ r ∈ (lawWith (below X M) (hash₁ z) s).support, r.2.1 = s.1 := fun r hr => by
  rw [hash₁, lawWith_call] at hr
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl

theorem mem_onTape {β : Type} {p : Prog G.Hash (Setting.Hash.Ans G) (β × G.Real)} {r} (hr : r ∈ (onTape X p T).support) :
    ((r.1, r.2.1), r.2.2) ∈ (lawWith (tape X) (lift p) T).support := by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact hw

theorem mem_fix {k r} (hr : r ∈ (plusReal y X M (.fix k) ((R, T), a)).support) :
    r.2.1.1 = { R with known := some (R.known.getD k) } ∧ r.2.1.2.tab = T.tab ∧ r.2.2 = a := by
  simp only [plusReal, realHost, under, engine₀, engine, lift_pure, pure_bind, lawWith_call_seq, tape, PMF.pure_bind, lawWith_pure,
    PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  exact ⟨rfl, by dsimp only; split_ifs <;> rfl, rfl⟩

theorem mem_draw {r} (hr : r ∈ (plusReal y X M (.draw i) ((R, T), a)).support) :
    r.2.1.1.runs = R.runs ∧ r.2.1.1.hid = R.hid ∧ r.2.1.1.known = R.known ∧ r.2.1.2.tab = T.tab ∧ r.2.2 = a ∧ r.2.1.1.store = R.store := by
  simp only [plusReal, realHost, under, engine₀, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hr
  split_ifs at hw
  · rw [mem_lawWith_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [lawWith_call] at hx
    exact ⟨rfl, rfl, rfl, by rw [mem_tape_salt hx], rfl, rfl⟩
  · obtain rfl := mem_lawWith_pure.1 hw
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_start {x priv r} (hr : r ∈ (plusReal y X M (.start i x priv) ((R, T), a)).support) : Grows T.tab r.2.1.2.tab ∧ r.2.2 = a ∧
    match r.1 with
    | none => r.2.1.1 = R
    | some (n, q, rid) => n = R.count i ∧ X.parse x = some q ∧ r.2.1.2.tab (.name x) = some rid ∧ (R.salt i).isSome ∧
      ∃ L : G.Live, L.req = q ∧ L.view = ⟨rid, []⟩ ∧ L.las = R.store.at (some i) ∧
        r.2.1.1 = { R with salt := update R.salt i none, runs := put R.runs i n (.joining L) } := by
  simp only [plusReal, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  rw [real_eq (c := .start i x priv) nofun nofun] at hw
  have hw := mem_onTape hw
  refine ⟨(lift_grows hw :), rfl, ?_⟩
  simp only [engine] at hw
  split at hw
  · obtain ⟨e, -⟩ := Prod.mk.inj (mem_lift_pure.1 hw)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [e₁, e₂, Option.bind_none]
  · rename_i q hq
    split_ifs at hw with f
    · obtain ⟨b, hb, hw⟩ := mem_lift_bind.1 hw
      obtain ⟨e, e₃⟩ := Prod.mk.inj (mem_lift_pure.1 hw)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp only [e₁, e₂, hq, Option.bind_some, Option.map_some, e₃]
      exact ⟨trivial, trivial, mem_lift_call hb, by rw [f.2.1]; rfl, _, rfl, rfl, rfl, rfl⟩
    · obtain ⟨e, -⟩ := Prod.mk.inj (mem_lift_pure.1 hw)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp only [e₁, e₂, Option.bind_none]

theorem mem_enter {r} (e : R.runs i n = .joining L) (ok : ¬ a.spoiled L.view.rid ∧ AllIn (mirrors R) L.req.prog L.view.rid)
    (lt : L.view.len < L.req.prog.last) (hr : r ∈ (plusReal y X M (.enter i n) ((R, T), a)).support) :
    Grows T.tab r.2.1.2.tab ∧ r.2.2 = a ∧ ∃ m J, r.1 = some (L.view, some m) ∧ Sends r.2.1.2.tab L (R.table L.req.prog) i y m ∧
      r.2.1.1 = { R with runs := put R.runs i n (.live { L with sent := m }), joined := J } := by
  simp only [plusReal, e] at hr
  rw [if_pos ok, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  rw [real_eq (c := .join ..) nofun nofun] at hw
  have hw := mem_onTape hw
  refine ⟨(lift_grows hw :), rfl, ?_⟩
  simp only [engine, e, if_true] at hw
  obtain ⟨b, hb, hw⟩ := mem_lift_bind.1 hw
  obtain ⟨e, e₃⟩ := Prod.mk.inj (mem_lift_pure.1 hw)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  have := mem_send hb
  rw [if_pos lt] at this
  obtain ⟨m, c, d⟩ := this
  refine ⟨m, _, ?_, e₃ ▸ d, by rw [e₂, c]⟩
  simp only [e₁, e₂, c, Plain.put_self, mirror, spoken, copy]

theorem mem_hear {e r} (h : R.runs i n = .live L) (ok : ¬ a.spoiled L.view.rid) (hl : Leads X T.tab L.req.prog L.view.rid L.view)
    (lt : L.view.len < L.req.prog.last) (hr : r ∈ (plusReal y X M (.hear i n e) ((R, T), a)).support) :
    Grows T.tab r.2.1.2.tab ∧ r.2.2 = a ∧
    match r.1 with
    | none => r.2.1.1 = R
    | some (v, o) => Heard X r.2.1.2.tab L.req.prog L.view e v ∧ (o = none ↔ ¬ v.len < L.req.prog.last) ∧
      (∀ m, o = some m → Sends r.2.1.2.tab { L with view := v } (R.table L.req.prog) i y m) ∧
      r.2.1.1 = { R with runs := put R.runs i n (.live { L with view := v, sent := o.getD L.sent }) } := by
  simp only [plusReal, h] at hr
  rw [if_pos ok, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  rw [real_eq (c := .reply ..) nofun nofun] at hw
  have hw := mem_onTape hw
  refine ⟨(lift_grows hw :), rfl, ?_⟩
  simp only [engine, h, if_pos lt] at hw
  obtain ⟨⟨o, T'⟩, ho, hw⟩ := mem_lift_bind.1 hw
  rcases o with _ | v
  · obtain ⟨e, -⟩ := Prod.mk.inj (mem_lift_pure.1 hw)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [e₁, e₂, Plain.put_self, spoken, if_true]
  · dsimp only at hw
    have g := lift_grows hw
    obtain ⟨b, hb, hw⟩ := mem_lift_bind.1 hw
    obtain ⟨e', e₃⟩ := Prod.mk.inj (mem_lift_pure.1 hw)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := mem_advance hl lt ho
    have hd : Heard X w.2.2.tab L.req.prog L.view e v := Heard.mono ⟨h₁, h₂, h₃, h₄, advance_chain ho⟩ g
    have := mem_send hb
    split_ifs at this with c
    · obtain ⟨m, k, d⟩ := this
      simp only [e₁, e₂, k, Plain.put_self, mirror, spoken, copy, reduceCtorEq, if_false]
      exact ⟨hd, by simpa using c, fun m' q => Option.some.inj q ▸ e₃ ▸ d, rfl⟩
    · obtain ⟨m, k⟩ := this
      simp only [e₁, e₂, k, Plain.put_self, mirror, spoken, copy, reduceCtorEq, if_false]
      exact ⟨hd, by simpa using c, nofun, rfl⟩

theorem mem_finish {r} (h : R.runs i n = .live L) (len : L.view.len = L.req.prog.last) (free : ∀ p, L.req.prog.target p = none)
    (hr : r ∈ (plusReal y X M (.finish i n) ((R, T), a)).support) : r.2.1.2 = T ∧ r.2.2 = a ∧ (r.2.1.1 = R ∨
      ∃ out mem, r.2.1.1 = { R with runs := put R.runs i n (.passed L.view.rid out), memory := mem }) := by
  simp only [plusReal, h] at hr
  split_ifs at hr
  · rw [real_eq (c := .verdict ..) nofun nofun] at hr
    simp only [engine, h] at hr
    rw [if_pos ⟨len, fun p q => by simp [free p] at q, fun c _ => by simp⟩, onTape_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl, .inr ⟨_, _, rfl⟩⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨rfl, rfl, .inl rfl⟩

end RobustTools.Proof.Batch.Turns
