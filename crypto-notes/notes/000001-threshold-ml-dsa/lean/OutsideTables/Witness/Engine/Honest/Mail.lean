import OutsideTables.Witness.Engine.Honest.Batch
import MoulinTables.Witness.Engine.Honest.MailBatch

/-! # One honest batch on the messages of the engine -/
noncomputable section
namespace OutsideTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinTables (KeyTest)
open MoulinCores.Run (Post.post Post.Acts Post.posts')
open MoulinCores.Run.Honest (Meet)
open MoulinCores.Run.Honest.Drive (forSet foldSet)
open SeedEngine.Proof.Honest (Hits)
variable {p : Profile} {F : Frame p} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Helper}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {cap : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {key : Key} {υ : F.Dg → F.Rounds} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {s : F.Home} {u : (F.setting ∅ C').Real} {α : Type}

variable (X hash) in
/-- The honest helpers under a fixed function. -/
def parties (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Setting.Call.Ans _ z × (F.setting ∅ C').Real) := fixed hash (engine X.profile z u)
variable (Cs X cap H g key υ hash) in
abbrev onMail := stepOn Cs cap H g (F.mailPorts ∅ C') (parties X hash) key υ
theorem mail_engine (z : F.Mail ∅ C') (u) : lawWith (onMail Cs X cap H g key υ hash) (mail (.inr (.engine z))) (s, u) =
    (parties X hash z.call u).map fun r => (r.1, s, r.2) := by
  rw [mail, askOn, lawWith_call, onMail, step_turn, turn, plain_map, plain_port, lawWith_map, PMF.map_comp]; erw [lawWith_call]; rfl
variable (Cs X cap H g key υ hash) in
/-- The calls of a batch, beside the memory `s`. -/
def beside (s : F.Home) (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Setting.Call.Ans _ z × (F.setting ∅ C').Real) :=
  (lawWith (onMail Cs X cap H g key υ hash) (toMail z) (s, u)).map fun r => (r.1, r.2.2)
theorem acts : Post.Acts X.profile hash (beside Cs X cap H g key υ hash s) () := fun u => by
  have e (z : F.Mail ∅ C') : ((lawWith (onMail Cs X cap H g key υ hash) (mail (.inr (.engine z))) (s, u)).map fun r => (r.1, r.2.2)) =
      parties X hash z.call u := by rw [mail_engine, PMF.map_comp]; exact PMF.map_id _
  exact ⟨fun z => e (.hash z), fun j n m => e (.join j n m), fun j n y => e (.reply j n y), fun j n y => e (.verdict j n y)⟩
theorem law_toMail (q : Prog (F.setting ∅ C').Call (Setting.Call.Ans _) α) (u) : lawWith (onMail Cs X cap H g key υ hash) (q.via toMail) (s, u) =
    (lawWith (beside Cs X cap H g key υ hash s) q u).map fun r => (r.1, s, r.2) := by
  have one (z u) : lawWith (onMail Cs X cap H g key υ hash) (toMail z) (s, u) = (beside Cs X cap H g key υ hash s z u).map fun r => (r.1, s, r.2) := by
    have e (z : F.Mail ∅ C') : lawWith (onMail Cs X cap H g key υ hash) (mail (.inr (.engine z))) (s, u) =
        ((lawWith (onMail Cs X cap H g key υ hash) (mail (.inr (.engine z))) (s, u)).map fun r => (r.1, r.2.2)).map fun r => (r.1, s, r.2) := by
      rw [mail_engine, PMF.map_comp, PMF.map_comp]; rfl
    cases z
    case hash z => exact e (.hash z)
    case join j n y _ => exact e (.join j n y)
    case reply j n y _ => exact e (.reply j n y)
    case verdict j n y => exact e (.verdict j n y)
    all_goals rw [beside, toMail, lawWith_pure, PMF.pure_map, PMF.pure_map]
  induction q using Prog.induction_do generalizing u with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    simp only [via_bind, via_call]
    rw [lawWith_seq, lawWith_seq, lawWith_call, one, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

variable (F C' υ) in
/-- The known streams, with the pieces `υ_U`. -/
def table : (F.setting ∅ C').Table := { zero F C' with src := fun rid => withRounds ((zero F C').src rid) (υ rid) }

/-- **An honest batch can pass on the messages of the engine,** under each fixed function whose coins meet no node, and each helper then holds points of the true
values. -/
theorem meet_mail {k ε ε'} (J : Joined Cs X k ε ε') (ht : KeyTest key.2) {x : OutsideTables.Order p} (fits : x.Fits) {d rid} (hid)
    (lay : ∀ ν, X.layout ⟨x, ν⟩ = X.layout ⟨x, fun _ => d⟩) (rd : ∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y)
    (bk : let o : F.Order := ⟨x, fun _ => d⟩; let P := o.program (X.layout o)
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x)
    (name : ∀ x, hash (.name x) = rid) (off : ∀ r d e P i, ¬ Hits P i (hash (.chain r d e)).2.1) :
    Meet false (lawWith (onMail Cs X cap H g key υ hash) (prepareMail X write lead back x d) ({}, Real.first hid)) fun e => ∃ salt y, let o : F.Order := ⟨x, salt⟩
      e.1 = (some key.pub, o, rid) ∧ Done key o rid e.2.1 ∧ Passed X (F.mailPorts ∅ C') (parties X hash) key o rid ((hid.mix (table F C' υ)).src rid) y e.2.2 := by
  let q := Witness.plan X ⟨x, fun _ => d⟩ key.2 0 (table F C' υ) write lead back
  let tb := hid.mix q.known
  have gd := ((programGood p F ∅ C' X J.frame J.rules).1.good (.inl ⟨x, fun _ => d⟩) _ (if_pos fits)).1
  have qf : q.Fits X.profile := Witness.plan_fits fits lay Wired.not_linked rd bk
  have loop (v : Slot F.R × Entry → F.words.R) (y : Slot F.R × Entry → p.Helper → F.words.R) (l : List (Slot F.R × Entry)) (u : (F.setting ∅ C').Real) :
      lawWith (parties X hash) (l.forM fun i => (F.mailPorts ∅ C').store i (v i) (y i)) u =
      .pure ((), { u with store := l.foldl (fun t i => t.put (.ring 16) i (v i) (y i)) u.store }) := by
    induction l generalizing u with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  have fix (s : F.Home) (u : (F.setting ∅ C').Real) (hs : ¬ s.fixed) (hu : u.known = none) : onMail Cs X cap H g key υ hash (.inr (.fix (zero F C'))) (s, u) =
      .pure ((), { s with fixed := True }, { u with known := some fun _ => table F C' υ }) := by
    rw [onMail, step_turn, turn, if_neg hs, plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    rw [parties, engine, hu]
    exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
  rw [prepareMail, lawWith_seq, mail, askOn, lawWith_call, show onMail Cs X cap H g key υ hash _ _ = _ from step_key ht (loop ..), PMF.pure_bind, lawWith_seq, mail, askOn, lawWith_call]
  erw [store_fold]
  dsimp only
  rw [fix _ _ not_false rfl, PMF.pure_bind]
  dsimp only
  generalize hs : ({ keyed F key with fixed := True } : F.Home) = s₀
  generalize hu : ({ ({ Real.first hid with store := storeOf key.2 0 } : (F.setting ∅ C').Real) with known := some _ } : (F.setting ∅ C').Real) = u₀
  have k₀ : s₀.desk.book.key ≠ none := by subst hs; nofun
  have k₁ : s₀.fixed := by subst hs; trivial
  have k₂ : u₀.known.isSome := by subst hu; rfl
  have k₃ : u₀.store = q.lasting := by subst hu; funext k l; cases k <;> first | rfl | exact l.elim
  refine (foldSet (Inv := fun D (t : p.Helper → F.Dg) r => ∃ a b d e, r = ({ s₀ with salts := a }, { u₀ with count := b, salt := d, stood := e }) ∧
      ∀ j, if j ∈ D then a j = 1 ∧ b j = 1 ∧ d j = some (t j) ∧ e j = u₀.store else a j = 0 ∧ b j = 0)
    (fun D j t r _ hj hD ⟨a, b, d, e', hr, i⟩ => ?ga) ⟨s₀.salts, u₀.count, u₀.salt, u₀.stood, rfl, fun j => by subst hs hu; exact ⟨rfl, rfl⟩⟩).seq
    fun ⟨salt, r⟩ ⟨sa, co, sl, so, hr, i⟩ => ?gb
  case ga =>
    subst hr
    refine .fmap (.call ?_)
    rw [onMail, step_turn, turn, if_neg (by exact k₀), plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    rw [parties, engine, if_pos ⟨notMem_empty _, by exact k₂⟩, fixed_map, show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
    refine .map (.map (.map (.of_all fun x _ => ⟨_, _, _, _, rfl, fun l => ?_⟩)))
    have := i l; have := i j
    by_cases z : l = j
    · subst z; simp_all
    · simp_all [update_of_ne z]
  dsimp only at hr i ⊢
  subst hr
  let o : F.Order := ⟨x, salt⟩
  have tbl (b d e ru P) : Real.table { u₀ with count := b, salt := d, stood := e, runs := ru } P = tb := by subst hu; rfl
  have ne : (univ : Finset p.Helper).Nonempty := ⟨lead, mem_univ _⟩
  refine (foldSet (Inv := fun D (t : F.Dg × (p.Helper → p.Helper → F.Mac)) r => (D.Nonempty → t.1 = rid) ∧ ∃ ru W c sl' st,
      r = ({ s₀ with salts := sa, runs := ru, desk := W, clash := c }, { u₀ with count := co, salt := sl', stood := so, runs := st }) ∧
      (¬ c ∧ (W = (keyed F key).desk ∧ D = ∅ ∨ W = filed key o rid)) ∧ (∀ j ∉ D, sl' j = sl j) ∧
      ∀ j ∈ D, ru j 1 = some (rid, o) ∧ st j 1 = .joining (q.live salt j ⟨rid, []⟩) ∧ ∀ v ∈ univ, v ≠ j → t.2 j v = tb.join rid j v)
    (fun D j t r _ hj hD ⟨_, ru, W, c, sl', st, hr, a₀, a₁, a₄⟩ => ?gc)
    ⟨fun h => absurd h not_nonempty_empty, s₀.runs, s₀.desk, s₀.clash, sl, u₀.runs, rfl, by subst hs; exact ⟨id, .inl ⟨rfl, rfl⟩⟩, fun _ _ => rfl, by simp⟩).seq
    fun ⟨t, r⟩ ⟨hrid, ru, W, c, sl', st, hr, a₀, _, a₄⟩ => ?gd
  case gc =>
    subst hr
    have := i j; rw [if_pos hj] at this
    refine .fmap (.call ?_)
    have pa : X.profile.parse (.inl o) = some ⟨q.prog, salt, q.source⟩ := (if_pos fits).trans (by rw [lay]; rfl)
    rw [onMail, step_turn, turn, if_pos (by refine ⟨k₁, ?_⟩; rcases a₀.2 with ⟨rfl, -⟩ | rfl <;> nofun), plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    simp only [parties, engine]
    erw [pa]
    dsimp only
    rw [if_pos ⟨hj, (a₁ j hD).trans this.2.2.1, trivial, by rw [this.2.2.2, k₃]; exact qf.needs, fun k x => x.elim, fun k x => x.elim⟩]
    obtain ⟨c', hc, fl⟩ := file_eq (o := o) (rid := rid) (s := { s₀ with salts := sa, runs := update ru j (update (ru j) (sa j) (some (rid, o))), desk := W, clash := c })
      (a₀.2.imp_left (·.1)) a₀.1
    refine .map (.map (.pure ⟨fun _ => name _, _, _, c', _, _, Prod.ext (by simp only [name]; exact fl) rfl, ⟨hc, .inr rfl⟩, fun l hl => ?_, fun l hl => ?_⟩))
    · simp only [mem_insert, not_or] at hl; exact (update_of_ne hl.1 ..).trans (a₁ l hl.2)
    · by_cases z : l = j
      · subst z
        refine ⟨by simp [this.1], ?_, fun v hv ne => ?_⟩
        · rw [this.2.1]
          refine (Proof.Honest.put_self ..).trans ?_
          simp only [name, Plan.live, k₃, this.2.2.2]
          congr 2 <;> funext k x <;> exact x.elim
        · simp only [Option.elim_some, update_self, name, tbl]; exact if_pos ⟨hv, ne⟩
      · obtain ⟨b₁, b₂, b₃⟩ := a₄ l (by simpa [z] using hl)
        exact ⟨by simpa [z] using b₁, by rw [Proof.Honest.put_ne _ z]; exact b₂, fun v hv ne => (congrFun (update_of_ne z ..) v).trans (b₃ v hv ne)⟩
  dsimp only at hr hrid a₄ ⊢
  subst hr
  obtain rfl : W = filed key o rid := a₀.2.resolve_left fun z => ne.ne_empty z.2
  have ps := Post.posts' (p := q) (hid := hid) (ν := salt) (s₀ := { u₀ with count := co, salt := sl', stood := so, runs := st }) (n := 1) (rid := rid)
    (mac := t.2) (Z := fun _ _ _ => True) rfl (tbl ..) (fun _ _ _ _ => rfl)
    (acts (Cs := Cs) (cap := cap) (H := H) (g := g) (key := key) (υ := υ) (s := { s₀ with salts := sa, runs := ru, desk := filed key o rid, clash := c }))
    (setting_ok F J.one J.layer.sub) gd qf (fun e => Witness.plan_accepts _ e) (fun r d e => off r d e _ r) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun y => by
      simp only [q, Witness.plan, Program.target, Order.program, Order.role]
      split_ifs
      · cases y <;> rfl
      · rfl) trivial
    (fun j hj v hv z => by rw [tbl]; exact (a₄ j hj).2.2 v hv z) fun j hj => (a₄ j hj).2.1
  refine Meet.seq (Φ := fun x => x.2.1 = { s₀ with salts := sa, runs := ru, desk := filed key o rid, clash := c } ∧ ∃ out : p.Helper → (F.setting ∅ C').Result,
      q.Passed (tb.src rid) rid x.1.2 (fun j => some (out j)) ∧ ∀ j ∈ univ, x.2.2.runs j 1 = .passed rid (out j))
    (by
      rw [law_toMail, hrid ne, MoulinTables.Run.Honest.gather_congr (u := Witness.plan X ⟨x, fun _ => d⟩ 0 0 (zero F C') write lead back) (q := q) rfl rfl rfl]
      exact .map (.of_all fun r hr => ⟨rfl, let ⟨out, a, b, _⟩ := (ps r hr).2.2; ⟨out, a, b⟩⟩))
    fun ⟨r, s₃, u₃⟩ ⟨e₃, out, ⟨_, _, g', y, sh, ou⟩, ru₃⟩ => .ret ⟨salt, y, by rw [hrid ne], ?_, ?_, q.hand (tb.src rid), q.prog.inView r.2, out, rfl, fun _ => rfl, fun a => ⟨?_, fun k n => ?_⟩⟩
  · dsimp only at e₃ ⊢
    subst e₃ hs
    exact done_of a₀.1 fun a => (a₄ a (mem_univ _)).1
  · erw [lawWith_call]; rw [← name (.inl o)]; rfl
  · erw [lawWith_call]
    exact congrArg (fun z => PMF.pure (Run.result z, u₃)) (ru₃ a (mem_univ _))
  · rw [Option.some.inj (ou a ⟨mem_univ _, notMem_empty _⟩), show o.program (X.layout o) = q.prog by rw [lay]; rfl]
    dsimp only
    cases z : q.prog.out k n with
    | none => rfl
    | some w =>
      exact congrArg some ((Proof.fills _ _ (F.kind k).pts _ ((F.kind k).isSlot w.wire.slot) C'.1 _ (y k n)).2.2 Set.univ (Set.subset_univ _)
        (by rw [C'.2]; exact sh k n w z) a trivial)

end OutsideTables.Run.Honest
