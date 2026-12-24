import MoulinTables.Witness.Two.Engine.Honest.OnEngine
import MoulinTables.Witness.Two.Engine.Honest.Moved
import MoulinTables.Witness.Two.Engine.Honest.Posts

/-! # One batch on the messages of the engine, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores.Run (Post.post Post.Acts Post.postsWritten)
open MoulinCores.Run.Honest (Meet resultOf put_other put_apply)
open MoulinCores.Run.Honest.Drive (forSet foldSet)
open SeedEngine.Proof.Honest (Hits mean_meets)
open MoulinTables.Honest (only_bind only_map only_call only_forM only_pure)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {N : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {key : Key} {υ : F.Dg → F.Rounds} {hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z} {s : F.Home} {u : (F.setting ∅ C').Real} {α : Type}
namespace Mail

variable (X hash) in
/-- The honest parties under a fixed function. -/
def parties (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Setting.Call.Ans _ z × (F.setting ∅ C').Real) := fixed hash (Setting.engine X.profile z u)
variable (X N H g key υ hash) in
abbrev onMail := stepOn N H g (F.mailPorts ∅ C') (parties X hash) key υ
theorem mail_engine (z : F.Mail ∅ C') (u) : lawWith (onMail X N H g key υ hash) (mail (.inr (.engine z))) (s, u) =
    (parties X hash z.call u).map fun r => (r.1, s, r.2) := by
  rw [mail, askOn, lawWith_call, onMail, step_turn, turn, plain_map, plain_port, lawWith_map, PMF.map_comp]; erw [lawWith_call]; rfl
variable (X N H g key υ hash) in
/-- The calls of a batch, beside the memory `s`. -/
def beside (s : F.Home) (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Setting.Call.Ans _ z × (F.setting ∅ C').Real) :=
  (lawWith (onMail X N H g key υ hash) (toMail z) (s, u)).map fun r => (r.1, r.2.2)
theorem acts : Post.Acts X.profile hash (beside X N H g key υ hash s) () := fun u => by
  have e (z : F.Mail ∅ C') : ((lawWith (onMail X N H g key υ hash) (mail (.inr (.engine z))) (s, u)).map fun r => (r.1, r.2.2)) =
      parties X hash z.call u := by rw [mail_engine, PMF.map_comp]; exact PMF.map_id _
  exact ⟨fun z => e (.hash z), fun j n m => e (.join j n m), fun j n y => e (.reply j n y), fun j n y => e (.verdict j n y)⟩
theorem law_toMail (q : Prog (F.setting ∅ C').Call (Setting.Call.Ans _) α) (u) : lawWith (onMail X N H g key υ hash) (q.via toMail) (s, u) =
    (lawWith (beside X N H g key υ hash s) q u).map fun r => (r.1, s, r.2) := by
  have one (z u) : lawWith (onMail X N H g key υ hash) (toMail z) (s, u) = (beside X N H g key υ hash s z u).map fun r => (r.1, s, r.2) := by
    have e (z : F.Mail ∅ C') : lawWith (onMail X N H g key υ hash) (mail (.inr (.engine z))) (s, u) =
        ((lawWith (onMail X N H g key υ hash) (mail (.inr (.engine z))) (s, u)).map fun r => (r.1, r.2.2)).map fun r => (r.1, s, r.2) := by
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

theorem mail_key (ht : KeyTest key.2) (hu : u.store = fun _ _ => none) :
    onMail X N H g key υ hash (.inr (.key (fun _ => {}) (fun _ => 0) fun _ => 0)) ({}, u) =
      .pure (some key.pub, keyed F C' key, { u with store := storeOf key.2 0 0 }) := by
  have loop {k : Sort' p} (v : F.Las k → (F.kind k).P) (y : F.Las k → p.Party → (F.kind k).P) (l : List (F.Las k)) (u : (F.setting ∅ C').Real) :
      lawWith (parties X hash) (l.forM fun i => (F.mailPorts ∅ C').store k i (v i) (y i)) u =
      .pure ((), { u with store := l.foldl (fun t i => t.put k i (v i) (y i)) u.store }) := by
    induction l generalizing u with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  rw [onMail, step_turn, turn, if_neg not_false]
  simp only [if_pos ht, Option.isSome_some, if_true, plain_bind]
  erw [plain_forM, plain_forM]
  rw [lawWith_seq]
  erw [loop (k := .ring p.row.wideTop)]
  rw [PMF.pure_bind, lawWith_seq]
  erw [loop (k := .wide)]
  rw [PMF.pure_bind, hu]
  dsimp only
  erw [store_fold]
  exact PMF.pure_map ..
theorem gather_congr {G : Setting} [G.Chosen] {u q : G.Plan} (h₁ : u.prog = q.prog) (h₂ : u.rule = q.rule) (h₃ : u.back = q.back) : u.gather = q.gather := by
  funext e o x; cases x <;> simp only [Plan.gather, h₁, h₂, h₃]

theorem meet_mail (good : ProgramGood) (ok : (F.setting ∅ C').Ok) {k ε} (J : Joined X k ε) (ht : KeyTest key.2) {d rid} (hid) {a : F.Index} (ha : a.val = 0)
    (lay : ∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) (rd : ∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y)
    (bk : let P := (order fun _ => d).program (X.layout (order fun _ => d))
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x)
    (name : ∀ x, hash (.name x) = rid) (off : let P := (order fun _ => d).program (X.layout (order fun _ => d))
      ∀ r g e, ¬ Hits P r (P.coins r (hash (.chain r g e)).2)) :
    Meet false (lawWith (onMail X N H g key υ hash) (prepareMail X write lead back d) ({}, Real.first hid)) fun e =>
      e.1 = some (key.pub, F.name rid a) ∧ Mailed (truePlan X write lead back key υ d) key hid rid a e.2.1 := by
  have fits (salt) : (order (F := F) salt).Fits := by have := a.2; simp only [Order.Fits, order]; omega
  let q := truePlan X write lead back key υ d
  let tb := hid.mix q.known
  have gd := ((good p F ∅ C' X J.frame J.rules).1.good (.inl (order fun _ => d)) _ (if_pos (fits _))).1
  have qf : q.Fits X.profile := plan_fits (fits _) lay ((good p F ∅ C' X J.frame J.rules).2 _).2 rd bk
  have fix (s : F.Home) (u : (F.setting ∅ C').Real) (hs : ¬ s.fixed) (hu : u.known = none) : onMail X N H g key υ hash (.inr (.fix (zero F C'))) (s, u) =
      .pure ((), { s with fixed := True }, { u with known := some fun _ => table F C' υ }) := by
    rw [onMail, step_turn, turn, if_neg hs, plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    rw [parties, engine, hu]
    exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
  rw [prepareMail, lawWith_seq, mail, askOn, lawWith_call, mail_key ht rfl, PMF.pure_bind, lawWith_seq, mail, askOn, lawWith_call, fix _ _ not_false rfl,
    PMF.pure_bind]
  dsimp only
  generalize hs : ({ keyed F C' key with fixed := True } : F.Home) = s₀
  generalize hu : ({ ({ Real.first hid with store := storeOf key.2 0 0 } : (F.setting ∅ C').Real) with known := some _ } : (F.setting ∅ C').Real) = u₀
  have k₀ : s₀.desk.book.key ≠ none := by subst hs; nofun
  have k₁ : s₀.fixed := by subst hs; trivial
  have k₂ : u₀.known.isSome := by subst hu; rfl
  have k₃ : u₀.store = q.lasting := by subst hu; rfl
  refine (foldSet (Inv := fun D (t : p.Party → F.Dg) r => ∃ a b d e, r = ({ s₀ with salts := a }, { u₀ with count := b, salt := d, stood := e }) ∧
      ∀ j, if j ∈ D then a j = 1 ∧ b j = 1 ∧ d j = some (t j) ∧ e j = u₀.store else a j = 0 ∧ b j = 0)
    (fun D j t r _ hj hD ⟨a, b, d, e', hr, i⟩ => ?ga) ⟨s₀.salts, u₀.count, u₀.salt, u₀.stood, rfl, fun j => by subst hs hu; exact ⟨rfl, rfl⟩⟩).seq
    fun ⟨salt, r⟩ ⟨sa, co, sl, so, hr, i⟩ => ?gb
  case ga =>
    subst hr
    refine .fmap (.call ?_)
    rw [onMail, step_turn, turn, if_neg (by exact k₀), plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    rw [parties, engine, if_pos ⟨notMem_empty _, by exact k₂⟩, Threshold.Witness.fixed_map, show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
    refine .map (.map (.map (.of_all fun x _ => ⟨_, _, _, _, rfl, fun l => ?_⟩)))
    have := i l; have := i j
    by_cases z : l = j
    · subst z; simp_all
    · simp_all [update_of_ne z]
  dsimp only at hr i ⊢
  subst hr
  have tbl (b d e ru P) : Real.table { u₀ with count := b, salt := d, stood := e, runs := ru } P = tb := by subst hu; rfl
  have ne : p.preparers.Nonempty := card_pos.1 (by have := J.frame.preparers; omega)
  refine (foldSet (Inv := fun D (t : F.Dg × (p.Party → p.Party → F.Mac)) r => (D.Nonempty → t.1 = rid) ∧ ∃ ru sl' st,
      r = ({ s₀ with salts := sa, runs := ru }, { u₀ with count := co, salt := sl', stood := so, runs := st }) ∧ (∀ j ∉ D, sl' j = sl j) ∧
      ∀ j ∈ D, ru j 1 = some (rid, order salt) ∧ st j 1 = .joining (q.live salt j ⟨rid, []⟩) ∧ ∀ v ∈ p.preparers, v ≠ j → t.2 j v = tb.join rid j v)
    (fun D j t r _ hj hD ⟨_, ru, sl', st, hr, a₁, a₄⟩ => ?gc)
    ⟨fun h => absurd h not_nonempty_empty, s₀.runs, sl, u₀.runs, rfl, fun _ _ => rfl, by simp⟩).seq fun ⟨t, r⟩ ⟨hrid, ru, sl', st, hr, _, a₄⟩ => ?gd
  case gc =>
    subst hr
    have := i j; rw [if_pos hj] at this
    refine .fmap (.call ?_)
    have pa : X.profile.parse (.inl (order salt)) = some ⟨q.prog, salt, q.source⟩ := (if_pos (fits salt)).trans (by rw [lay]; rfl)
    rw [onMail, step_turn, turn, if_pos (by exact ⟨k₁, k₀⟩), plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    simp only [parties, engine, pa]
    rw [if_pos ⟨hj, (a₁ j hD).trans this.2.2.1, trivial, by rw [this.2.2.2, k₃]; exact qf.needs, fun k x => x.elim, fun k x => x.elim⟩]
    refine .map (.map (.pure ⟨fun _ => name _, _, _, _, rfl, fun l hl => ?_, fun l hl => ?_⟩))
    · simp only [mem_insert, not_or] at hl; exact (update_of_ne hl.1 ..).trans (a₁ l hl.2)
    · by_cases z : l = j
      · subst z
        refine ⟨by simp [this.1, name], ?_, fun v hv ne => ?_⟩
        · rw [this.2.1]
          refine (Proof.Honest.put_self ..).trans ?_
          simp only [name, Plan.live, k₃]
          congr 2 <;> funext k x <;> exact x.elim
        · simp only [Option.elim_some, update_self, name, tbl]; exact if_pos ⟨hv, ne⟩
      · obtain ⟨b₁, b₂, b₃⟩ := a₄ l (by simpa [z] using hl)
        exact ⟨by simpa [z] using b₁, by rw [Proof.Honest.put_ne _ z]; exact b₂, fun v hv ne => (congrFun (update_of_ne z ..) v).trans (b₃ v hv ne)⟩
  dsimp only at hr hrid a₄ ⊢
  subst hr
  have ps := Post.postsWritten (p := q) (hid := hid) (ν := salt) (s₀ := { u₀ with count := co, salt := sl', stood := so, runs := st }) (n := 1) (rid := rid)
    (mac := t.2) (Z := fun _ _ _ => True) rfl (tbl ..) (fun _ _ _ _ => rfl)
    (acts (N := N) (H := H) (g := g) (key := key) (υ := υ) (s := { s₀ with salts := sa, runs := ru })) ok gd qf
    (fun e => plan_accepts good J _ e) off (fun _ _ _ _ _ _ _ _ => trivial) plan_tight trivial
    (fun j hj v hv z => by rw [tbl]; exact (a₄ j hj).2.2 v hv z) fun j hj => (a₄ j hj).2.1
  refine Meet.seq (Φ := fun x => x.2.1 = { s₀ with salts := sa, runs := ru } ∧ ∃ out : p.Party → (F.setting ∅ C').Result,
      q.Passed (tb.src rid) rid x.1.2 (fun j => some (out j)) ∧ (∀ j ∈ p.preparers, x.2.2.runs j 1 = .passed rid (out j)) ∧
      ∃ v : (F.setting ∅ C').View, v.rid = rid ∧ ∀ j, out j = Live.result (q.live salt j v) tb j)
    (by
      rw [law_toMail, hrid ne, gather_congr (u := plan X (order fun _ => d) 0 0 0 (zero F C') write lead back) (q := q) rfl rfl rfl]
      exact .map (.of_all fun r hr => ⟨rfl, (ps r hr).2.2⟩)) fun ⟨r, s₃, u₃⟩ ⟨e₃, out, pa, ru₃, vw⟩ => ?_
  dsimp only at e₃ pa ru₃ ⊢
  subst e₃
  refine (forSet (Inv := fun D r => ∃ mi pr, (pr rid).getD 0 = 0 ∧
      r = ({ s₀ with salts := sa, runs := ru, desk := { book := holding key.pub (F.name rid a) D }, pairs := pr, mine := mi }, u₃) ∧
      ∀ j, mi j = if j ∈ D then learn (keyMine F C' key j) rid (out j) 0 else keyMine F C' key j)
    (fun D j r _ hj hD ⟨mi, pr, hp, hr, i⟩ => ?ge) ⟨keyMine F C' key, fun _ => none, rfl, by subst hs; rfl, fun _ => rfl⟩).seq
    fun ⟨_, r⟩ ⟨mi, pr, _, hr, i⟩ => .ret ?gf
  case ge =>
    subst hr
    rw [lawWith_seq, mail, askOn, lawWith_call, onMail, step_turn, turn]
    simp only [(a₄ j hj).1, Option.elim_some, plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    rw [show parties X hash (.result j 1) u₃ = .pure (some (out j), u₃) from congrArg (fun z => PMF.pure (Run.result z, u₃)) (ru₃ j hj), PMF.pure_map,
      PMF.pure_map, PMF.pure_bind]
    simp only [Option.elim_some, hp]
    refine .ret ⟨_, update pr rid (some 0), by rw [update_self]; rfl, by rw [items_order _ _ ha, holding_insert hj hD], fun l => ?_⟩
    by_cases z : l = j
    · subst z; simp [i, hD]
    · simp [z, i]
  case gf =>
    dsimp only at hr; subst hr
    exact ⟨by simp only [Option.map_some, firstName, Frame.name, ha, add_zero, hrid ne], salt, _, out, by subst hs; rfl, rfl, pa, fun j hj => (i j).trans (if_pos hj), vw⟩

/-- The moves of a batch read no oracle of `Two/Wire/Game`. -/
def Early {Z : Type} : Bytes ⊕ F.Turn ∅ C' Z → Prop | .inr (.key ..) | .inr (.fix _) | .inr (.draw _) | .inr (.start ..) | .inr (.collect ..) | .inr (.engine _) => True | _ => False
theorem early_mail (d) : Only Early (prepareMail X write lead back d) := by
  have fold {α : Type} {f : α → p.Party → F.MailPlayer ∅ C' α} (h : ∀ a j, Only Early (f a j)) (l : List p.Party) (a) : Only Early (l.foldlM f a) := by
    induction l generalizing a with
    | nil => trivial
    | cons j l ih => rw [List.foldlM_cons]; exact only_bind (h ..) ih
  have via {α : Type} (m : Prog (F.setting ∅ C').Call (Setting.Call.Ans _) α) : Only Early (m.via toMail) := by
    induction m with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask z k ih => exact only_bind (by cases z <;> first | trivial | exact only_call trivial) ih
  have one (x) (h : Early (F := F) (C' := C') (.inr x)) : Only Early (mail (.inr x)) := only_call h
  exact only_bind (one _ trivial) fun _ => only_bind (one _ trivial) fun _ => only_bind (fold (fun _ j => only_map _ (one (.draw j) trivial)) ..) fun _ =>
    only_bind (fold (fun _ j => only_map _ (one (.start j _) trivial)) ..) fun _ => only_bind (via _) fun _ =>
      only_bind (only_forM (fun j => only_bind (one (.collect j 1 0) trivial) fun _ => only_pure _) _) fun _ => only_pure _
theorem early_free {N H g g' υ hash} {α : Type} {m : F.MailPlayer ∅ C' α} (h : Only Early m) {s r}
    (hr : r ∈ (lawWith (onMail X N H g key υ hash) m s).support) : r ∈ (lawWith (onMail X N H g' key υ hash) m s).support := by
  have all {ι : Type} (g : (z : Wire.Table F.R) → z.Val) (f : ι → Prog (F.setting ∅ C').Call (Setting.Call.Ans _) Unit) (l : List ι) : plainOn H g (l.forM fun i => port (f i)) = l.forM f := by
    induction l with
    | nil => rfl
    | cons i l ih => erw [plain_bind, plain_port]; exact congrArg _ (funext fun _ => ih)
  have one (x) (hx : Early x) (s) : onMail X N H g key υ hash x s = onMail X N H g' key υ hash x s := by
    obtain ⟨s, u⟩ := s
    rcases x with _ | x
    · exact hx.elim
    rw [onMail, onMail, step_turn, step_turn]
    congr 2
    cases x <;> first | exact hx.elim | skip
    all_goals simp only [turn]
    case key => split_ifs <;> first | rfl | simp only [plain_bind, all]; rfl
    case collect j n _ => cases s.runs j n <;> first | rfl | simp only [Option.elim_some, plain_map, plain_port]
    case engine => simp only [plain_map, plain_port]
    all_goals split_ifs <;> first | rfl | simp only [plain_map, plain_port]
  induction m generalizing s with
  | ret a => exact hr
  | draw l k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b (h b hb) hr⟩
  | ask x k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, one x h.1 s ▸ hb, ih _ (h.2 _) hr⟩
end Mail
open Mail

/-- **The batch on messages ends on the points of the true values.** -/
theorem mails (good : ProgramGood) (sets : ∀ (p : Profile) (F : Frame p) C C', 1 ≤ p.f → C ⊆ C'.1 → (F.setting C C').Ok) (shown : ValuesShown)
    (gives : Gives) : Mails := by
  intro p F C' X k N ε H g key d rid write lead back a t υ J big ha sl ht lay rd bk u n zero₀
  have fair : ((order fun _ => d).program (X.layout (order fun _ => d))).Fair :=
    (J.rules _ (by have := a.2; simp only [Order.Fits, order]; omega)).2.2.2.2.2.2.2.2
  have field (K : Type) [Field K] [Fintype K] : Fintype.card K = residues K := Nat.card_eq_fintype_card.symm.trans (Nat.card_congr
    (Equiv.ofBijective _ ⟨(IsLocalRing.residue K).injective, IsLocalRing.residue_surjective⟩))
  have off (c : (F.setting ∅ C').Rg) : ∃ x : ((F.setting ∅ C').ring c).Λ, ¬ SeedEngine.Meets ((F.setting ∅ C').ring c).node x := by
    by_contra! all
    have := mean_meets (P := (order fun _ => d).program (X.layout (order fun _ => d))) fair 0 c
    rw [mean_congr _ fun x _ => ind_pos (all _), mean_const] at this
    have le : 16 ≤ residues ((F.setting ∅ C').ring c).Λ := by
      rcases c with _ | c | _ | _
      exacts [big.trans (J.fields.2.1.trans_eq (field _)), c.elim, big.trans J.fields.2.2.1, big.trans (J.fields.2.2.2.trans_eq (field _))]
    have k : (16 : ENNReal) ≤ residues ((F.setting ∅ C').ring c).Λ := by exact_mod_cast le
    exact absurd (this.trans (ENNReal.div_le_div_left k _)) (not_le.2 (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num))
  choose x hx using off
  have onto (r : ℕ) : ∃ y, ((order fun _ => d).program (X.layout (order fun _ => d))).coins r y = fun c => (0, x c) := by
    exact ((PMF.mem_support_map_iff ..).1 ((congrArg PMF.support (fair.1 r)).ge (PMF.mem_support_uniformOfFintype _))).imp fun _ h => h.2
  choose y hy using onto
  let hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z := fun
    | .name _ => rid | .chain r d _ => (d, y r) | z => (Setting.Hash.law _ z).support_nonempty.some
  let hid : (F.setting ∅ C').Table := { zero F C' with src := fun _ _ => t }
  obtain ⟨⟨k', s, w⟩, hx', ek, m⟩ := meet_mail (N := N) (H := H) (g := g) (υ := fun _ => υ) (hash := hash) (lead := lead) (a := a) good
    (sets p F ∅ C' J.sets.1 J.sets.2) J ht hid ha lay rd bk (fun _ => rfl)
    fun r _ _ ⟨c, _, _, _, z⟩ => hx c (by change SeedEngine.Meets _ (Program.coins _ r (y r) c).2 at z; rwa [hy] at z)
  dsimp only at ek m
  subst ek
  obtain ⟨named, Y, mv⟩ := moved shown J.frame ha sl m zero₀
  obtain ⟨-, -, -, sf, desk, -⟩ := m
  refine ⟨hash, hid, s, w, Y, fun g' => early_free (early_mail d) hx', sf, desk, fun j hj => ?_⟩
  let q := truePlan X write lead back key (fun _ => υ) d
  have fr : Fair key.2 (q.hand ((hid.mix q.known).src rid)) := ⟨fun l => by
    show ((storeOf key.2 0 0 (.ring p.row.wideTop) l).map _).getD 0 = _
    rw [storeOf, if_pos rfl]; rfl, fun _ => rfl⟩
  obtain ⟨h₀, -⟩ := gives p F C' (X.layout (order fun _ => d)) (fun _ => d) key (q.hand ((hid.mix q.known).src rid)) named rid d j a g t υ
    (fun _ => none) J.frame fr ha sl rfl
  obtain ⟨e, b⟩ := mv j hj
  have bit := b.trans (funext fun c => (congrArg (· + _) (congrFun h₀.bit c)).trans (fill_add ..).symm)
  rw [e] at bit ⊢
  exact ⟨h₀.slot, h₀.key', h₀.mask, h₀.test, bit, h₀.seeds, h₀.coin⟩

end MoulinTables.Two.Run.Honest
