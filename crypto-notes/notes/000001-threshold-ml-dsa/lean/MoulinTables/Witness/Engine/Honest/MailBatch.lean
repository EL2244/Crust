import MoulinTables.Witness.Engine.Honest.Mail
import MoulinTables.Witness.Engine.Honest.Point
import MoulinTables.Proof.Engine.Rules

/-! # One batch on the messages of the engine -/
noncomputable section
namespace MoulinCores.Run.Post
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View} {a : G.Replies} {o : G.H → G.Sent}
  {hash : (z : G.Hash) → Hash.Ans G z} {α : Type} {n : ℕ} {y : G.Entry}
variable {h : (c : G.Call) → G.Real → PMF (Call.Ans G c × G.Real)} {s₀ s : G.Real}
variable (clean : G.corrupt = ∅) (tb : s₀.table p.prog = hid.mix p.known) (ent : ∀ rid a j k, entryAt p hid rid a j k = y)
variable (ac : Acts X hash h y) (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) {rid : G.Dg}
  (no : ∀ a, ¬ p.Refused ((hid.mix p.known).src rid) a) (off : ∀ r g e, ¬ Hits p.prog r (p.prog.coins r (hash (.chain r g e)).2))
  {Z : ℕ → G.Dg → G.Replies → Prop}
  (keep : ∀ v a o (z : G.H → ℕ → G.K.Λ) e, v.rid = rid → (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) →
    Z v.len v.now a → Z (v.len + 1) (hash (.chain (v.len + 1) v.now e)).1 (more p v a o))
include clean tb ent ac ok hP fits no off keep
/-- `posts`, with the results written out. -/
theorem posts' (tight : ∀ x, p.prog.target x = none) {mac : G.H → G.H → G.Mac} (z₀ : Z 0 rid 0)
    (hm : ∀ j ∈ p.prog.targets, ∀ w ∈ p.prog.targets, w ≠ j → mac j w = (s₀.table p.prog).join rid j w)
    (hj : ∀ j ∈ p.prog.targets, s₀.runs j n = .joining (p.live ν j ⟨rid, []⟩)) :
    ∀ r ∈ (lawWith h (post p.prog p.gather p.write n y rid mac) s₀).support, Same s₀ r.2 ∧ Z p.prog.last r.1.1 r.1.2 ∧
      ∃ out : G.H → G.Result, p.Passed ((hid.mix p.known).src rid) rid r.1.2 (fun j => some (out j)) ∧
        (∀ j ∈ p.prog.targets, r.2.runs j n = .passed rid (out j)) ∧
        ∃ v : G.View, v.rid = rid ∧ ∀ j, out j = Live.result (p.live ν j v) (hid.mix p.known) j := by
  intro r hr
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₁, rd⟩ := sends (v := ⟨rid, []⟩) (a := 0) clean tb ent _ (fun j l => l = .joining (p.live ν j ⟨rid, []⟩))
    (fun w hw s hs hu r hr => by
      rw [lawWith_call, (ac s).2.1] at hr
      simp only [engine, hu] at hr
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        rw [hm j (mem_of_mem_erase hj) w hw (ne_of_mem_erase hj).symm, tb, ← hs.table tb]; rfl)] at hr
      obtain ⟨x, hx, hr⟩ := mem_fixed_seq hr
      exact ⟨0, _, x, hx, (PMF.mem_support_pure_iff ..).1 hr⟩) ⟨rfl, rfl, rfl, rfl⟩ hj r₁ h₁
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₂, v, e, ep, now, al, hz, rd₂⟩ := rounds_support (v := ⟨rid, []⟩) clean tb ent ac ok hP fits no off keep _ (zero_add _) rfl
    (along_first hP.shape _) z₀ g₁ rd r₂ h₂
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have got (w) : gotOf p r₂.1.2.1 w = fun _ => none := funext fun x => if_neg (by simp [tight])
  obtain ⟨g₃, b₃⟩ := all_support (n := n) _ (fun w l => ∃ u, l = .live { p.live ν w v with sent := u })
    (fun w _ l => l = .passed v.rid (Live.result (p.live ν w v) (hid.mix p.known) w)) (fun w hw s hs ⟨u, hu⟩ r hr => by
      have zero := along_verdict (ν := ν) (o := r₂.1.2.2) ok hP fits al e
        (fun l => by_contra fun c => no _ (.inr ⟨ep ▸ follows_depth hP.shape al e, l, ep ▸ c⟩)) hw fun j => by
          have := (rd₂ j).1
          unfold Said at this
          rw [if_neg (show ¬ v.len < p.prog.last by omega)] at this
          split_ifs at this with ht
          · rw [this]; simp only [Sent.toward, hw, true_and]
          · rw [this, if_neg fun c => ht (hP.shape.preparers.1 c.1)]; rfl
      rw [tab_all clean, ← hs.table tb] at zero
      rw [lawWith_call, (ac s).2.2.2] at hr
      simp only [engine, hu] at hr
      rw [if_pos ⟨e, fun x c => (nomatch (tight x).symm.trans c), fun c _ => zero c⟩] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      refine ⟨hs, ?_, fun l ne => put_ne _ ne ..⟩
      rw [← hs.table tb]
      exact put_self ..) g₂ (fun w hw => ((rd₂ w).2 hw).imp fun _ c => c.1) r₃ h₃
  refine ⟨g₃, e ▸ now ▸ hz, fun j => Live.result (p.live ν j v) (hid.mix p.known) j, ?_, fun j hj => ep ▸ (b₃ j).1 hj, v, ep, fun _ => rfl⟩
  exact ep ▸ along_passed (ν := ν) ok hP.shape fits al e fun j _ => by rw [got]; rfl

end MoulinCores.Run.Post

namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores.Run (Post.post Post.Acts Post.posts')
open MoulinCores.Run.Honest (Meet resultOf put_other put_apply)
open MoulinCores.Run.Honest.Drive (forSet foldSet)
open SeedEngine.Proof.Honest (Hits)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {N : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {key : Key} {υ : F.Dg → F.Rounds} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {s : F.Home} {u : (F.setting ∅ C').Real} {α : Type}

variable (X hash) in
/-- The honest parties under a fixed function. -/
def parties (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Call.Ans _ z × (F.setting ∅ C').Real) := fixed hash (engine X.profile z u)
variable (X N H g key υ hash) in
abbrev onMail := stepOn N H g (F.mailPorts ∅ C') (parties X hash) key υ
theorem mail_engine (z : F.Mail ∅ C') (u) : lawWith (onMail X N H g key υ hash) (mail (.inr (.engine z))) (s, u) =
    (parties X hash z.call u).map fun r => (r.1, s, r.2) := by
  rw [mail, askOn, lawWith_call, onMail, step_turn, turn, plain_map, plain_port, lawWith_map, PMF.map_comp]; erw [lawWith_call]; rfl
variable (X N H g key υ hash) in
/-- The calls of a batch, beside the memory `s`. -/
def beside (s : F.Home) (z : (F.setting ∅ C').Call) (u : (F.setting ∅ C').Real) : PMF (Call.Ans _ z × (F.setting ∅ C').Real) :=
  (lawWith (onMail X N H g key υ hash) (toMail z) (s, u)).map fun r => (r.1, r.2.2)
theorem acts : Post.Acts X.profile hash (beside X N H g key υ hash s) () := fun u => by
  have e (z : F.Mail ∅ C') : ((lawWith (onMail X N H g key υ hash) (mail (.inr (.engine z))) (s, u)).map fun r => (r.1, r.2.2)) =
      parties X hash z.call u := by rw [mail_engine, PMF.map_comp]; exact PMF.map_id _
  exact ⟨fun z => e (.hash z), fun j n m => e (.join j n m), fun j n y => e (.reply j n y), fun j n y => e (.verdict j n y)⟩
theorem law_toMail (q : Prog (F.setting ∅ C').Call (Call.Ans _) α) (u) : lawWith (onMail X N H g key υ hash) (q.via toMail) (s, u) =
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

theorem mail_key (ht : KeyTest key.2) (hu : u.store = fun _ _ => none) : onMail X N H g key υ hash (.inr (.key (fun _ => {}) fun _ => 0)) ({}, u) =
    .pure (some key.pub, keyed F C' key, { u with store := storeOf key.2 0 }) := by
  let v (i : F.R.Slot × Entry) : F.words.R := coefficient key i.2
  let y (i : F.R.Slot × Entry) := F.words.pts.fill (F.words.slot i.1) C'.1 (v i) 0
  have loop (l : List (F.R.Slot × Entry)) (u : (F.setting ∅ C').Real) : lawWith (parties X hash)
      (l.forM fun i => (F.mailPorts ∅ C').store i (v i) (y i)) u =
      .pure ((), { u with store := l.foldl (fun t i => t.put (.ring 16) i (v i) (y i)) u.store }) := by
    induction l generalizing u with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  rw [onMail, step_turn, turn, if_neg not_false]
  simp only [if_pos ht, Option.isSome_some, if_true, plain_bind]
  rw [lawWith_seq, show plainOn H g (univ.toList.forM fun i => port _) = univ.toList.forM fun i => (F.mailPorts ∅ C').store i (v i) (y i) from ?_,
    loop, PMF.pure_bind, hu, store_fold]
  · exact PMF.pure_map ..
  · induction (univ : Finset (F.R.Slot × Entry)).toList with
    | nil => rfl
    | cons i l ih => erw [plain_bind, plain_port]; exact congrArg _ (funext fun _ => ih)

variable (F C' υ) in
/-- The known streams, with the pieces `υ_U`. -/
def table : (F.setting ∅ C').Table := { zero F C' with src := fun rid => withRounds ((zero F C').src rid) (υ rid) }
variable (X write lead back key υ) in
abbrev truePlan (d : F.Dg) := plan X (order fun _ => d) key.2 0 (table F C' υ) write lead back
theorem gather_congr {G : Setting} [G.Chosen] {u q : G.Plan} (h₁ : u.prog = q.prog) (h₂ : u.rule = q.rule) (h₃ : u.back = q.back) : u.gather = q.gather := by
  funext e o x; cases x <;> simp only [Plan.gather, h₁, h₂, h₃]

/-- The state after the batch. -/
def Mailed (q : (F.setting ∅ C').Plan) (key : Key) (hid : (F.setting ∅ C').Table) (rid : F.Dg) (a : F.Index) (s : F.Home) : Prop :=
  ∃ salt e, ∃ out : p.Party → (F.setting ∅ C').Result, (s.shifts = fun _ => none) ∧ s.desk = { book := holding key.pub (F.name rid a) p.preparers } ∧
    q.Passed ((hid.mix q.known).src rid) rid e (fun j => some (out j)) ∧ (∀ j ∈ p.preparers, s.mine j = learn (keyMine F C' key j) rid (out j)) ∧
    ∃ v : (F.setting ∅ C').View, v.rid = rid ∧ ∀ j, out j = Live.result (q.live salt j v) (hid.mix q.known) j

theorem meet_mail {k ε} (J : Joined X k ε) (ht : KeyTest key.2) {d rid} (hid) {a : F.Index} (ha : a.val = 0)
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
  have gd := ((programGood p F ∅ C' X J.frame J.rules).1.good (.inl (order fun _ => d)) _ (if_pos (fits _))).1
  have qf : q.Fits X.profile := plan_fits (fits _) lay ((programGood p F ∅ C' X J.frame J.rules).2 _).2 rd bk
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
  generalize hu : ({ ({ Real.first hid with store := storeOf key.2 0 } : (F.setting ∅ C').Real) with known := some _ } : (F.setting ∅ C').Real) = u₀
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
  have ps := Post.posts' (p := q) (hid := hid) (ν := salt) (s₀ := { u₀ with count := co, salt := sl', stood := so, runs := st }) (n := 1) (rid := rid)
    (mac := t.2) (Z := fun _ _ _ => True) rfl (tbl ..) (fun _ _ _ _ => rfl)
    (acts (N := N) (H := H) (g := g) (key := key) (υ := υ) (s := { s₀ with salts := sa, runs := ru })) (setting_ok F J.sets.1 J.sets.2) gd qf
    (fun e => plan_accepts programGood J _ e) off (fun _ _ _ _ _ _ _ _ => trivial) plan_tight trivial
    (fun j hj v hv z => by rw [tbl]; exact (a₄ j hj).2.2 v hv z) fun j hj => (a₄ j hj).2.1
  refine Meet.seq (Φ := fun x => x.2.1 = { s₀ with salts := sa, runs := ru } ∧ ∃ out : p.Party → (F.setting ∅ C').Result,
      q.Passed (tb.src rid) rid x.1.2 (fun j => some (out j)) ∧ (∀ j ∈ p.preparers, x.2.2.runs j 1 = .passed rid (out j)) ∧
      ∃ v : (F.setting ∅ C').View, v.rid = rid ∧ ∀ j, out j = Live.result (q.live salt j v) tb j)
    (by
      rw [law_toMail, hrid ne, gather_congr (u := plan X (order fun _ => d) 0 0 (zero F C') write lead back) (q := q) rfl rfl rfl]
      exact .map (.of_all fun r hr => ⟨rfl, (ps r hr).2.2⟩)) fun ⟨r, s₃, u₃⟩ ⟨e₃, out, pa, ru₃, vw⟩ => ?_
  dsimp only at e₃ pa ru₃ ⊢
  subst e₃
  refine (forSet (Inv := fun D r => ∃ mi, r = ({ s₀ with salts := sa, runs := ru, desk := { book := holding key.pub (F.name rid a) D }, mine := mi }, u₃) ∧
      ∀ j, mi j = if j ∈ D then learn (keyMine F C' key j) rid (out j) else keyMine F C' key j)
    (fun D j r _ hj hD ⟨mi, hr, i⟩ => ?ge) ⟨keyMine F C' key, by subst hs; rfl, fun _ => rfl⟩).seq fun ⟨_, r⟩ ⟨mi, hr, i⟩ => .ret ?gf
  case ge =>
    subst hr
    rw [lawWith_seq, mail, askOn, lawWith_call, onMail, step_turn, turn]
    simp only [(a₄ j hj).1, Option.elim_some, plain_map, plain_port, lawWith_map]
    erw [lawWith_call]
    rw [show parties X hash (.result j 1) u₃ = .pure (some (out j), u₃) from congrArg (fun z => PMF.pure (Run.result z, u₃)) (ru₃ j hj), PMF.pure_map,
      PMF.pure_map, PMF.pure_bind]
    refine .ret ⟨_, by simp only [Option.elim_some]; rw [items_order _ _ ha, holding_insert hj hD], fun l => ?_⟩
    by_cases z : l = j
    · subst z; simp [i, hD]
    · simp [z, i]
  case gf =>
    dsimp only at hr; subst hr
    exact ⟨by simp only [Option.map_some, firstName, Frame.name, ha, add_zero, hrid ne], salt, _, out, by subst hs; rfl, rfl, pa, fun j hj => (i j).trans (if_pos hj), vw⟩

end MoulinTables.Run.Honest
