import OutsideTables.Witness.Engine.Honest.Mail
import OutsideTables.Witness.Signs
import MoulinTables.Witness.Engine.Honest.MailSigns

/-! # Honest runs around the engine serve both lists -/
noncomputable section
namespace OutsideTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores.Run.Honest (Meet host mem_unif mem_each)
open MoulinTables (Name Kit KeyTest)
open MoulinTables.Honest (calm only_bind only_map only_call only_pure)
open MoulinTables.Run.Honest (coupled_right)
open SeedEngine.Proof.Honest (Hits mean_meets)
open OutsideTables.Honest (Wanted kit_wanted)
variable {p : Profile} {F : Frame p} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {v : Choices p} {msg msg' : Bytes} {key : Key}

/-! ## The moves of the coordinator -/
section Only
variable {Q α ι : Type} {A : Q → Type} {ok : Q → Prop}
theorem only_mapM {f : ι → Prog Q A α} (h : ∀ j, Only ok (f j)) (l : List ι) : Only ok (l.mapM f) := by
  induction l with
  | nil => exact only_pure _
  | cons j l ih => rw [List.mapM_cons]; exact only_bind (h j) fun _ => only_bind ih fun _ => only_pure _
theorem only_each {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ j, Only ok (f j)) : Only ok (each n f) := by
  induction n with
  | zero => exact only_pure _
  | succ n ih => rw [each_succ]; exact only_bind (h 0) fun _ => only_bind (ih fun _ => h _) fun _ => only_pure _
theorem only_via {Y : Type} {B : Y → Type} {f : (y : Y) → Prog Q A (B y)} (h : ∀ y, Only ok (f y)) (c : Prog Y B α) : Only ok (c.via f) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact only_bind (h z) ih
/-- A list keeps to the moves of its five actions. -/
theorem only_serve {τ : Type} {h : Hands p Q A τ} (a : ∀ z, Only ok (h.hash z)) (b : ∀ e l i, Only ok (h.plus e l i)) (c : ∀ l, Only ok (h.list l))
    (d : ∀ l i π, Only ok (h.ahead l i π)) (e : ∀ l i π x, Only ok (h.test l i π x)) (k help l lead) : Only ok (h.serve k help l lead) := by
  have prep (e i) : Only ok (h.prepare k l e i) := by
    refine only_bind (b ..) fun y => only_bind (only_bind (a _) fun _ => only_bind (a _) fun _ => only_pure _) fun mu =>
      only_bind (only_each fun t => only_bind (a _) fun _ => only_bind (a _) fun _ => only_pure _) fun c => ?_
    cases MoulinTables.firstRank fun t => (c t).2
    exacts [only_pure _, only_map _ (d ..)]
  have fill (e n held) : Only ok (h.fill k l e n held) := by
    induction n generalizing held with
    | zero => exact only_pure _
    | succ n ih => exact only_bind (prep ..) fun x => by cases x; exacts [only_pure _, ih _]
  have acc (σ) : Only ok (accepts h.hash 55 k.pk l.msg σ) := by
    rw [show accepts h.hash 55 k.pk l.msg σ = (accepts call 55 k.pk l.msg σ : P Prop).via h.hash by rw [via_accepts']; simp only [via_call]]
    exact only_via a _
  have rounds (s n i held) : Only ok (h.rounds k help l s lead n i held) := by
    induction n generalizing i held with
    | zero => exact only_pure _
    | succ n ih =>
      refine only_bind (fill ..) fun x => ?_
      rcases x with _ | held
      · exact only_pure _
      dsimp only
      rcases held[i]? with _ | ⟨y, π, x⟩
      · exact only_pure _
      refine only_bind (e ..) fun z => ?_
      cases z
      exacts [ih .., only_bind (acc _) fun _ => only_pure _]
  exact only_bind (c l) fun _ => only_map _ (rounds ..)
end Only
theorem only_after (b : Name) (k) (ν : Named F.R) : Only (Later b ν) (after b Cs v k ν msg msg') := by
  have one (x : Move F.R) (h : Later b ν (.inr x)) : Only (Later b ν) (Wire.play x) := only_call h
  have ev {γ : Type} {S} {f : p.Holder → Wire.Player F.R γ} (h : ∀ j, Only (Later b ν) (f j)) : Only (Later b ν) (Wire.everyone Cs S f) := only_mapM h _
  have sv (T : Tally F.R) (l lead) : Only (Later b ν) ((T.hands ∅ Cs v).serve k (v.helped ∅) l lead) := by
    refine only_serve (fun _ => only_call (by exact trivial)) (fun _ _ _ => only_map _ (one _ (by exact trivial))) (fun l => ?_) (fun l i π => ?_) (fun l i π x => ?_) ..
    · exact only_bind (ev fun _ => by exact only_map _ (one _ (by exact trivial))) fun _ => only_bind (ev fun _ => by exact one _ (by exact trivial)) fun _ => only_pure _
    · exact only_bind (ev fun _ => by exact only_map _ (one _ (by exact trivial))) fun _ =>
        only_map _ (only_map _ (ev fun _ => by exact only_map _ (one _ (by exact trivial))))
    · refine only_bind (ev fun _ => by exact one _ (by exact trivial)) fun _ => only_bind (only_each fun t => ?_) fun _ =>
        only_bind (only_each fun _ => by exact one _ (by exact trivial)) fun _ => ?_
      · split_ifs
        exacts [only_pure _, only_map _ (one _ trivial)]
      · dsimp only
        split_ifs
        · refine only_bind (ev fun _ => by exact only_map _ (one _ (by exact trivial))) fun _ => only_bind (only_each fun t => ?_) fun _ =>
            only_bind (ev fun _ => by exact one _ (by exact trivial)) fun _ => only_pure _
          split_ifs
          exacts [only_pure _, one _ trivial]
        · exact only_bind (ev fun _ => by exact one _ (by exact trivial)) fun _ => only_pure _
  refine only_bind (ev fun j => by exact only_bind (one _ (by exact trivial)) fun _ => only_map _ (one _ (by exact rfl))) fun _ =>
    only_bind (only_each fun _ => by exact only_map _ (one _ (by exact ⟨rfl, rfl⟩))) fun _ =>
      only_bind (only_each fun _ => by exact only_map _ (one _ (by exact trivial))) fun _ =>
        only_bind (ev fun _ => by exact one _ (by exact trivial)) fun _ => only_bind (sv ..) fun o => ?_
  cases o.result with
  | none => exact only_pure _
  | some x => dsimp only; split_ifs; exacts [only_map _ (sv ..), only_pure _]

section Ports
variable {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)}
/-- What is named at a hand-off is not read on the engine. -/
theorem lower_named (o : F.Order) (b k) (ν : Named F.R) : (after b Cs v k ν msg msg').via (lower (C' := C') β B o) = (after b Cs v k {} msg msg').via (lower β B o) := by
  simp only [after, via_bind, via_each, via_map, Wire.play, via_call, lower]
/-- Streams that give calm nonces and wanted kits under the name 0, with known pieces zero but for `υ_U`. -/
theorem exists_streams (ok : F.Ok) (runs : Stands ∅ Cs cap v key) (tame : Tame v H key msg msg') (cover : v.cover = 0) (i : ℕ) {rid : F.Dg} :
    ∃ (t : F.Sources × F.Values) (υ : F.Rounds) (I : MoulinTables.Vault p.helpers),
      Gives C' g key rid (Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)) I ∧
      (∀ n < v.stock, I.nonces (nameOf 0 n) = calm (p := p.helpers) key (v.cover n)) ∧ ∀ n < 2 * v.stock, Wanted H key i v msg msg' n (I.kits (nameOf 0 n)) := by
  letI := exactDraws
  have sp {β : Type} [Zero β] : spread (C' := C') (fun _ => (0 : β)) = 0 := funext fun i => by simp [spread]
  have kit (n : ℕ) : ∃ w ∈ (kitDraw (p := p) 0).support, Wanted H key i v msg msg' n w := by
    obtain ⟨z, hz, w⟩ := kit_wanted (V := {}) runs tame i n 0 0
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    simp only [MoulinTables.Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
    obtain ⟨υ, hυ, hid, hh, E, hE, o, ho, rfl⟩ := hy
    refine ⟨_, ?_, by simpa only [update_self] using w⟩
    simp only [kitDraw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨υ, hυ, hid, hh, E, hE, o, ho, rfl⟩
  choose w hw wa using kit
  have hn : calm (p := p.helpers) key 0 ∈ (nonceDraw (p := p) key.2 0).support := by
    have := MoulinTables.Honest.nonce_reaches (p := p.helpers) key 0 0 {}
    simp only [MoulinTables.Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
    obtain ⟨x, hx, r, hr, μ, hμ, e⟩ := this
    simp only [nonceDraw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x, hx, r, hr, μ, hμ, by simpa only [update_self] using congrArg (·.2.nonces 0) e⟩
  obtain ⟨l, -, -, c⟩ := coupled_right (lawTouch p F ∅ C' key.2 (fun _ => (default, 0)) (fun a => g (.guards (item rid a))) ok)
    (b := (fun _ => calm (p := p.helpers) key 0, fun a => w a, (default, 0), 0)) (by
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, mem_each fun _ => by erw [sp]; exact hn, _, mem_each fun a => by erw [sp]; exact hw a, _, mem_unif _, _, mem_unif _, rfl⟩)
  exact ⟨_, l.2, { nonces _ := calm (p := p.helpers) key 0, kits n := w n.unpair.2 }, fun a => ⟨(c a).1, by simpa only [item, Nat.unpair_pair] using (c a).2.1, (c a).2.2⟩,
    fun n _ => by rw [cover]; rfl, fun n _ => by simpa only [Nat.unpair_pair] using wa n⟩

variable (C' H g Cs cap key v msg msg') in
/-- No two requests have one name, and the output `o` and the memory `s` are those of an end of the game on messages that notes the noise, on the nonces and kits `I` and for
some points of `C⁺`, at which `Φ` holds. -/
def Mirrors (I : MoulinTables.Vault p.helpers) (o : Outcome p) (s : F.Home) (Φ : Outcome p × Calm.State F.R → Prop) : Prop := ¬ s.clash ∧
  ∃ y : (F.setting ∅ C').Outs, ∃ r ∈ (notedAfter H g C'.1 Cs cap key v (namedBy y) msg msg' I).support, r.1 = o ∧ r.2.1 = seen (namedBy y) I s ∧ Φ r
variable {X : F.Rules ∅ C'} {k : ℕ} {ε ε' : ℝ} {υ : F.Dg → F.Rounds} {rid : F.Dg} {t : F.Streams} {I : MoulinTables.Vault p.helpers}
theorem law_after (J : Joined Cs X k ε ε') (fits : v.order.Fits) (nm : F.number rid = 0) {salt y s u} (dn : Done key ⟨v.order, salt⟩ rid s)
    (ps : Passed X E h key ⟨v.order, salt⟩ rid t y u) (gv : Gives C' g key rid t I) :
    let l := lawWith (stepOn Cs cap H g E h key υ) ((after (F.number rid) Cs v key.pub {} msg msg').via (lower β B ⟨v.order, salt⟩)) (s, u)
    l.map (fun r => (r.1, seen (namedBy y) I r.2.1)) = (notedAfter H g C'.1 Cs cap key v (namedBy y) msg msg' I).map (fun r => (r.1, r.2.1)) ∧
      ∀ r ∈ l.support, ¬ r.2.1.clash := by
  obtain ⟨dk, sh, kept⟩ := dn
  obtain ⟨law, calm⟩ := afterBatch (H := H) (cap := cap) (υ := υ) J fits ps gv (only_after (Cs := Cs) (v := v) (msg := msg) (msg' := msg') _ key.pub _) kept
  have st : seen (namedBy y) I s = (desk key v F.R, { items := I }) := by rw [seen, dk, sh, filed, nm]; rfl
  rw [lower_named] at law calm
  exact ⟨by rw [notedAfter_map, ← st, ← nm]; exact law, calm⟩
/-- **After a batch both lists are served,** behind any ports at which each helper has passed with its points of the true values, at each end. -/
theorem serves_after (J : Joined Cs X k ε ε') (runs : Stands ∅ Cs cap v key) (shut : Shut ∅ Cs v g {}) (nm : F.number rid = 0) {salt y s u}
    (dn : Done key ⟨v.order, salt⟩ rid s) (ps : Passed X E h key ⟨v.order, salt⟩ rid t y u) (gv : Gives C' g key rid t I) :
    ∀ e ∈ (lawWith (stepOn Cs cap H g E h key υ) ((after (F.number rid) Cs v key.pub {} msg msg').via (lower β B ⟨v.order, salt⟩)) (s, u)).support,
      Mirrors C' Cs cap H g v msg msg' key I e.1 e.2.1 (ServedAt H key v msg msg') := fun e he => by
  obtain ⟨law, calm⟩ := law_after (H := H) (cap := cap) (υ := υ) (msg := msg) (msg' := msg') J runs.2.2.2.1 nm dn ps gv
  obtain ⟨r, hr, eq⟩ := (PMF.mem_support_map_iff ..).1 (law ▸ (PMF.mem_support_map_iff ..).2 ⟨e, he, rfl⟩)
  exact ⟨calm e he, y, r, hr, congrArg Prod.fst eq, congrArg Prod.snd eq, after_served (ν := namedBy y) runs J.layer shut rfl rfl I r hr⟩
/-- From a batch that can pass on all streams to an end at which all tests pass. -/
theorem meets_after (J : Joined Cs X k ε ε') (runs : Stands ∅ Cs cap v key) (shut : Shut ∅ Cs v g {}) (tame : Tame v H key msg msg') {i : ℕ} (hi : i + 1 < v.stock)
    (nm : F.number rid = 0) {batch : F.Player ∅ C' Z β B (Option Public × F.Order × F.Dg)} {u : F.Sources × F.Values → τ}
    (passes : ∀ t υ, Meet false (lawWith (stepOn Cs cap H g E h key fun _ => υ) batch ({}, u t)) fun e => ∃ salt y, let o : F.Order := ⟨v.order, salt⟩
      e.1 = (some key.pub, o, rid) ∧ Done key o rid e.2.1 ∧ Passed X E h key o rid (Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)) y e.2.2) :
    ∃ t υ I, Gives C' g key rid (Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)) I ∧
      ∃ e ∈ (lawWith (stepOn Cs cap H g E h key fun _ => υ) (coordinator Cs batch v msg msg') ({}, u t)).support,
        Mirrors C' Cs cap H g v msg msg' key I e.1 e.2.1 fun r => ServedAt H key v msg msg' r ∧ MetAt H key v i r := by
  let v₀ : Choices p := { v with cover := 0 }
  obtain ⟨t, υ, I, gv, hI⟩ := exists_streams (C' := C') (g := g) (v := v₀) J.frame runs tame rfl i (rid := rid)
  obtain ⟨⟨r, s, w⟩, hr, salt, y, rfl, dn, ps⟩ := passes t υ
  obtain ⟨e, he, met⟩ := after_met (g := g) (v := v₀) (ν := namedBy y) runs J.layer tame hi shut rfl rfl hI
  obtain ⟨law, calm⟩ := law_after (H := H) (cap := cap) (υ := fun _ => υ) (msg := msg) (msg' := msg') J runs.2.2.2.1 nm dn ps gv
  obtain ⟨e', he', eq⟩ := (PMF.mem_support_map_iff ..).1 (law.symm ▸ (PMF.mem_support_map_iff ..).2 ⟨e, he, rfl⟩)
  exact ⟨t, υ, I, gv, e', mem_lawWith_seq.2 ⟨_, hr, he'⟩, calm e' he', y, e, he, (congrArg Prod.fst eq).symm, (congrArg Prod.snd eq).symm,
    after_served (ν := namedBy y) runs J.layer shut rfl rfl I e he, met⟩
end Ports

/-! ## The claims -/
/-- **An honest run on the functionality serves both lists,** from a dealer's key on, under fixed functions that give each request the name 0 and meet `Shut`.
Other names are not shown to be served. This holds at each
end, on the nonces, kits, screens and factors of the streams, and for each position before the last all tests pass at some end. Corrupt holders follow the steps. -/
def SignsOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules ∅ C') (k cap : ℕ) (ε ε' : ℝ) (v : Choices p)
  (d rid : F.Dg) (msg msg' : Bytes) H g key hash, Joined Cs X k ε ε' → Stands ∅ Cs cap v key → Shut ∅ Cs v g {} → F.number rid = 0 → (∀ x, hash (.name x) = rid) →
  let ends t υ := (lawWith (stepOn Cs cap H g (F.runPorts ∅ C') (host X.profile matching hash) key fun _ => υ) (coordinator Cs (prepare X v.order d) v msg msg')
    ({}, start fun _ => t)).support
  let gives t υ := Gives C' g key rid (Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ))
  (∀ t υ I, gives t υ I → ∀ e ∈ ends t υ, Mirrors C' Cs cap H g v msg msg' key I e.1 e.2.1 (ServedAt H key v msg msg')) ∧
  ∀ i, Tame v H key msg msg' → i + 1 < v.stock → ∃ t υ I, gives t υ I ∧ ∃ e ∈ ends t υ,
    Mirrors C' Cs cap H g v msg msg' key I e.1 e.2.1 fun r => ServedAt H key v msg msg' r ∧ MetAt H key v i r
/-- **An honest run on the messages of the engine reaches such an end,** under fixed functions whose coins also meet no node. The layouts do not read the salts of helpers, and
packed values and strings for messages that are zero at the coins of the link read as they were written. -/
def SignsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules ∅ C') (k cap : ℕ) (ε ε' : ℝ) (v : Choices p)
  (d rid : F.Dg) (msg msg' : Bytes) H g key hash write lead back, Joined Cs X k ε ε' → Stands ∅ Cs cap v key → Shut ∅ Cs v g {} → F.number rid = 0 →
  (∀ x, hash (.name x) = rid) → (∀ r d e P i, ¬ Hits P i (hash (.chain r d e)).2.1) → (∀ ν, X.layout ⟨v.order, ν⟩ = X.layout ⟨v.order, fun _ => d⟩) →
  (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) → (let o : F.Order := ⟨v.order, fun _ => d⟩; let P := o.program (X.layout o)
    ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) →
  ∀ i, Tame v H key msg msg' → i + 1 < v.stock →
    ∃ t υ I, Gives C' g key rid (Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)) I ∧
    ∃ e ∈ (lawWith (stepOn Cs cap H g (F.mailPorts ∅ C') (parties X hash) key fun _ => υ) (coordinator Cs (prepareMail X write lead back v.order d) v msg msg')
      ({}, Real.first { zero F C' with src := fun _ _ => t })).support,
      Mirrors C' Cs cap H g v msg msg' key I e.1 e.2.1 fun r => ServedAt H key v msg msg' r ∧ MetAt H key v i r

theorem signsOnRuns : SignsOnRuns := by
  intro p F C' Cs X k cap ε ε' v d rid msg msg' H g key hash J runs shut nm name ends gives
  have pre {all} (t υ) := (meet_prepare (all := all) (Cs := Cs) (cap := cap) (H := H) (g := g) (υ := fun _ => υ) (hash := hash) J.frame J.rules
    runs.2.2.2.2.2.2.2 runs.2.2.2.1 d fun _ => t)
  simp only [name] at pre
  refine ⟨fun t υ I gv e he => ?_, fun i tame hi => meets_after (u := fun t => start fun _ => t) J runs shut tame hi nm fun t υ =>
    (pre t υ).mono fun _ _ ⟨salt, m⟩ => ⟨salt, 0, m⟩⟩
  obtain ⟨⟨r, s, w⟩, hr, he⟩ := mem_lawWith_seq.1 he
  obtain ⟨salt, rfl, dn, ps⟩ := pre (all := true) t υ _ hr
  exact serves_after J runs shut nm dn ps gv e he
theorem signsOnEngine : SignsOnEngine := by
  intro p F C' Cs X k cap ε ε' v d rid msg msg' H g key hash write lead back J runs shut nm name off lay rd bk i tame hi
  exact meets_after (u := fun t => Real.first { zero F C' with src := fun _ _ => t }) J runs shut tame hi nm fun t υ =>
    meet_mail (lead := lead) J runs.2.2.2.2.2.2.2 runs.2.2.2.1 _ lay rd bk name off
/-- Some function in place of the engine's hash gives each request the name 0, and its coins meet no node if each check ring has 16 or more residues. -/
theorem exists_hash {X : F.Rules ∅ C'} {k ε ε'} (J : Joined Cs X k ε ε') (big : 16 ≤ k) (o : F.Order) : ∃ (rid : F.Dg) (hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z),
    F.number rid = 0 ∧ (∀ x, hash (.name x) = rid) ∧ ∀ r d e P i, ¬ Hits P i (hash (.chain r d e)).2.1 := by
  let rid : F.Dg := (Fintype.equivFin F.Dg).symm ⟨0, Fintype.card_pos⟩
  have off (c : (F.setting ∅ C').Rg) : ∃ x : ((F.setting ∅ C').ring c).Λ, ¬ Meets ((F.setting ∅ C').ring c).node x := by
    by_contra! all
    have := mean_meets (P := Frame.Order.program o (X.layout o)) (Program.fair_first rfl rfl) 0 c
    rw [mean_congr _ fun x _ => ind_pos (all _), mean_const] at this
    have le : 16 ≤ residues ((F.setting ∅ C').ring c).Λ := by
      rcases c with _ | c | _
      exacts [big.trans (J.fields.2.1.trans_eq (Witness.residues_K (F := F)).symm), c.elim, big.trans J.fields.2.2]
    have k : (16 : ENNReal) ≤ residues ((F.setting ∅ C').ring c).Λ := by exact_mod_cast le
    exact absurd (this.trans (ENNReal.div_le_div_left k _)) (not_le.2 (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num))
  choose x hx using off
  exact ⟨rid, fun | .name _ => rid | .chain _ d _ => (d, fun c => (0, x c), ()) | z => (Setting.Hash.law _ z).support_nonempty.some, by simp [Frame.number, rid],
    fun _ => rfl, fun _ _ _ _ _ ⟨c, _, _, _, z⟩ => hx c z⟩

end OutsideTables.Run.Honest
