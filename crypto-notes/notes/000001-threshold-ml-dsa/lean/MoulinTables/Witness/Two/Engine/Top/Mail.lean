import MoulinTables.Witness.Two.Engine.Honest.MailBatch

/-! # One batch on the messages of the engine in two rounds, at each end and on any known table -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores.Run (Post.post Post.Acts Post.postsWritten)
open MoulinCores.Run.Honest (Meet resultOf put_other put_apply)
open MoulinCores.Run.Honest.Drive (forSet foldSet)
open SeedEngine.Proof.Honest (Hits)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {N : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {key : Key} {υ : F.Dg → F.Rounds} {hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z} {u : (F.setting ∅ C').Real}
namespace Mail

theorem mail_key' (ht : KeyTest key.2) (hu : u.store = fun _ _ => none) :
    onMail X N H g key υ hash (.inr (.key (fun _ => {}) (fun _ => 0) fun _ => 0)) ({ fixed := True }, u) =
      .pure (some key.pub, { keyed F C' key with fixed := True }, { u with store := storeOf key.2 0 0 }) := by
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

theorem mail_all (good : ProgramGood) (ok : (F.setting ∅ C').Ok) {k ε} (J : Joined X k ε) (ht : KeyTest key.2) {d rid} (hid kn) {a : F.Index} (ha : a.val = 0)
    (lay : ∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) (rd : ∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y)
    (bk : let P := (order fun _ => d).program (X.layout (order fun _ => d))
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x)
    (name : ∀ x, hash (.name x) = rid) (off : let P := (order fun _ => d).program (X.layout (order fun _ => d))
      ∀ r g e, ¬ Hits P r (P.coins r (hash (.chain r g e)).2)) :
    Meet true (lawWith (onMail X N H g key υ hash) (prepareMail X write lead back d) ({ fixed := True }, { Real.first hid with known := some fun _ => kn })) fun e =>
      e.1 = some (key.pub, F.name rid a) ∧ Mailed (plan X (order fun _ => d) key.2 0 0 kn write lead back) key hid rid a e.2.1 ∧
        ∀ j ∈ p.preparers, 0 < e.2.1.salts j := by
  have fits (salt) : (order (F := F) salt).Fits := by have := a.2; simp only [Order.Fits, order]; omega
  let q := plan X (order fun _ => d) key.2 0 0 kn write lead back
  let tb := hid.mix q.known
  have gd := ((good p F ∅ C' X J.frame J.rules).1.good (.inl (order fun _ => d)) _ (if_pos (fits _))).1
  have qf : q.Fits X.profile := plan_fits (fits _) lay ((good p F ∅ C' X J.frame J.rules).2 _).2 rd bk
  have fix (s : F.Home) (u : (F.setting ∅ C').Real) (hs : s.fixed) : onMail X N H g key υ hash (.inr (.fix (zero F C'))) (s, u) = .pure ((), s, u) := by
    rw [onMail, step_turn, turn, if_pos hs]; exact PMF.pure_map ..
  rw [prepareMail, lawWith_seq, mail, askOn, lawWith_call, mail_key' ht rfl, PMF.pure_bind, lawWith_seq, mail, askOn, lawWith_call, fix _ _ trivial,
    PMF.pure_bind]
  dsimp only
  generalize hs : ({ keyed F C' key with fixed := True } : F.Home) = s₀
  generalize hu : ({ ({ Real.first hid with known := some fun _ => kn } : (F.setting ∅ C').Real) with store := storeOf key.2 0 0 } : (F.setting ∅ C').Real) = u₀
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
  have i₀ := i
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
    exact ⟨by simp only [Option.map_some, firstName, Frame.name, ha, add_zero, hrid ne], ⟨salt, _, out, by subst hs; rfl, rfl, pa, fun j hj => (i j).trans (if_pos hj), vw⟩,
      fun j hj => by have := i₀ j; rw [if_pos hj] at this; exact lt_of_lt_of_eq one_pos this.1.symm⟩

end Mail
end MoulinTables.Two.Run.Honest
