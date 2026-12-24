import ExactSeeds.SlotBatch.Proof.Prep.RealRefine
/-! # Calls that read no hidden stream -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Dealing B} {K : Link G Δ} {X : G.Profile} {L : Reading G N} {A : Mat}
  {M : G.Program → G.Matching} {t : St K}
variable (X L A) in
/-- The state between two calls. -/
def Good (t : St K) : Prop := Inv X L A t ∧ Rests L A t fun _ => False
def St.side (t : St K) (s : G.Func) : St K := { t with s := s }
variable (X L A) in
/-- Two tests agree under the kernel. -/
def Agree {α : Type} (F : α × G.Func × G.oracle.σ → ℝ≥0∞)
    (F' : α × (G.Dg → Option (Page K)) × State G Δ.rule × G.oracle.σ → ℝ≥0∞) : Prop :=
  ∀ a (t : St K) T, Good X L A t → t.mean L A (fun s => F (a, s, T)) = F' (a, t.book, (t.s, t.v), T)
theorem side_step {α : Type} (m : Prog G.Hash (Hash.Ans G) (α × G.Func)) (real : G.Func → Prog G.Hash (Hash.Ans G) (α × G.Func))
    (e : ∀ hid, real (t.dress hid) = (fun r => (r.1, (t.side r.2).dress hid)) <$> m)
    (leaves : Leaves (fun r => Good X L A (t.side r.2) ∧ (t.side r.2).coord L A = t.coord L A) m) {F F'} (hF : Agree X L A F F') (T) :
    t.mean L A (fun s => mean (lawWith G.oracle.answer (real s) T) fun r => F (r.1.1, r.1.2, r.2)) =
      mean (lawWith G.oracle.answer m T) fun r => F' (r.1.1, t.book, (r.1.2, t.v), r.2) := by
  simp only [St.mean, e, mean_lawWith_map]
  rw [mean_comm]
  refine mean_congr _ fun r hr => ?_
  obtain ⟨a, b⟩ := lawWith_leaves leaves T r hr
  rw [← b]
  exact hF r.1.1 (t.side r.1.2) r.2 a
theorem RecOk.side {rid R s} (r : RecOk X L A t rid R) (k : s.known = t.s.known) (st : s.streams = t.s.streams) :
    RecOk X L A (t.side s) rid R := by
  refine ⟨k ▸ r.known, r.parse, r.car, r.las, r.terms, r.own, r.stage, r.unopened, fun y a => ?_⟩
  have p := r.page y a
  have st' : (t.side s).s.streams = t.s.streams := st
  exact ⟨p.x, p.req, p.first, p.las, p.joined, p.opened, st' ▸ p.fake, st' ▸ p.kept, p.priv, p.fresh, p.live,
    by simpa only [Page.note, St.side, st] using p.passed, p.mended⟩
variable (X L A) in
/-- The side of the parties moves to `s`, and the kernel stays. -/
def Moves (t : St K) (s : G.Func) : Prop :=
  Inv X L A (t.side s) ∧ (t.side s).coord L A = t.coord L A ∧ (∀ S, Rests L A t S → Rests L A (t.side s) S) ∧
    ∀ hid, (t.side s).dress hid = { s with
      hid := hid, records := fun rid => (t.book rid).elim (s.records rid) fun _ => (t.dress hid).records rid }
/-- A change of the side of the parties that keeps the streams, and the records of all pages. -/
theorem Inv.keep (h : Inv X L A t) {s : G.Func} (k : s.known = t.s.known) (hd : s.hid = t.s.hid)
    (old : ∀ rid, t.book rid ≠ none → s.records rid = t.s.records rid)
    (record : ∀ rid R, s.records rid = some R → t.s.records rid = some R ∨ RecOk X L A (t.side s) rid R)
    (salt : ∀ i, s.salt i ≠ none → i ∉ G.corrupt ∧ t.s.known.isSome)
    (made : ∀ g m k o a v, s.made g = some m → m k o = some (a, v) → v ∈ (G.kind k).W)
    (store : ∀ k l v, s.store k l = some v → v.1 ∈ (G.kind k).W) (joining : ∀ i n rid, s.stand i n = .joined rid → i ∉ G.corrupt)
    (going : ∀ i n rid r, s.stand i n = .going rid r → i ∉ G.corrupt ∧ ∃ R, s.records rid = some R ∧ R.Joined)
    (went : ∀ i n y, s.went i n = some y → Plain y.1) : Moves X L A t s := by
  have st : s.streams = t.s.streams := funext fun P => funext fun rid => by simp only [Setting.Func.streams, k, hd]
  refine ⟨⟨fun i a => k ▸ salt i a, fun rid R e => (record rid R e).elim (fun a => (h.record rid R a).side k st) id, made, store,
    joining, going, went, fun rid y e => old rid (by simp [show t.book rid = some y from e]) ▸ h.booked rid y e, h.values⟩,
    funext fun rid => ?_, fun S a rid y c e => ?_, fun hid => ?_⟩
  · unfold St.coord St.side
    cases e : t.book rid with
    | none => rfl
    | some y => simp only [old rid (by simp [e]), pageLaw, Page.note, st]
  · have := a rid y c e
    simpa only [Settled, Page.note, St.side, st] using this
  · refine congrArg (fun r => ({ s with hid := hid, records := r } : G.Func)) (funext fun rid => ?_)
    unfold St.dress St.side
    dsimp only
    cases e : t.book rid with
    | none => rfl
    | some y => simp only [Option.elim, old rid (by simp [e]), st]
theorem Good.keep (h : Good X L A t) {s : G.Func} (k : s.known = t.s.known) (hd : s.hid = t.s.hid) (r : s.records = t.s.records)
    (salt : ∀ i, s.salt i ≠ none → i ∉ G.corrupt ∧ t.s.known.isSome) (made : s.made = t.s.made)
    (store : ∀ k l v, s.store k l = some v → v.1 ∈ (G.kind k).W) (joining : ∀ i n rid, s.stand i n = .joined rid → i ∉ G.corrupt)
    (going : ∀ i n rid r, s.stand i n = .going rid r → i ∉ G.corrupt ∧ ∃ R, t.s.records rid = some R ∧ R.Joined)
    (went : ∀ i n y, s.went i n = some y → Plain y.1) : Good X L A (t.side s) ∧ (t.side s).coord L A = t.coord L A :=
  have := h.1.keep k hd (fun _ _ => congrFun r _) (fun _ _ e => .inl (r ▸ e)) salt (made ▸ h.1.made) store joining (r ▸ going) went
  ⟨⟨this.1, this.2.2.1 _ h.2⟩, this.2.1⟩
theorem put_cases {β : Type} {s : G.H → ℕ → β} {i n b j m c} (h : Setting.put s i n b j m = c) : j = i ∧ m = n ∧ b = c ∨ s j m = c := by
  unfold Setting.put at h
  by_cases a : j = i
  · subst a
    rw [update_self] at h
    by_cases a : m = n
    · subst a; rw [update_self] at h; exact .inl ⟨rfl, rfl, h⟩
    · rw [update_of_ne a] at h; exact .inr h
  · rw [update_of_ne a] at h; exact .inr h
theorem dress_none {rid} (h : t.book rid = none) (hid) : (t.dress hid).records rid = t.s.records rid := by simp only [St.dress, h]; rfl
theorem dress_some {rid y R} (h : t.book rid = some y) (hR : t.s.records rid = some R) (hid) :
    (t.dress hid).records rid = some (truly y.R R (pick (hid rid) (t.s.streams y.R.req.prog rid))) := by simp only [St.dress, h, hR]; rfl
/-- The records of both states agree in name, request, private values and first pass. -/
theorem dress_view (h : Inv X L A t) (hid rid) : ((t.dress hid).records rid).map (fun R => (R.x, R.req, R.priv, R.first)) =
    (t.s.records rid).map fun R => (R.x, R.req, R.priv, R.first) := by
  cases e : t.book rid with
  | none => rw [dress_none e]
  | some y =>
    obtain ⟨R, hR⟩ := h.booked rid y e
    have p := (h.record rid R hR).page y e
    rw [dress_some e hR, hR, Option.map_some, Option.map_some, ← p.x, ← p.req, ← p.first]; rfl

theorem user_side (h : Good X L A t) (c : G.User) :
    (∀ hid, user X c (t.dress hid) = (fun r => (r.1, (t.side r.2).dress hid)) <$> user X c t.s) ∧
    Leaves (fun r => Good X L A (t.side r.2) ∧ (t.side r.2).coord L A = t.coord L A) (user X c t.s) := by
  have i := h.1
  cases c with
  | store k l v y =>
    refine ⟨fun _ => rfl, h.keep rfl rfl rfl i.salt rfl (fun k' l' w e => ?_) i.joining i.going i.went⟩
    simp only [Setting.Store.put] at e
    split_ifs at e with c
    · by_cases a : k' = k
      · subst a
        rw [update_self] at e
        by_cases a : l' = l
        · subst a; rw [update_self] at e; cases e; exact c.2.1
        · rw [update_of_ne a] at e; exact i.store _ _ _ e
      · rw [update_of_ne a] at e; exact i.store _ _ _ e
    · exact i.store _ _ _ e
  | draw j =>
    refine ⟨fun _ => by simp only [user]; rw [apply_ite (Functor.map _), Functor.map_map]; rfl, ?_⟩
    simp only [user]
    split_ifs with c
    · refine fun a => h.keep rfl rfl rfl (fun j' e => ?_) rfl i.store i.joining i.going i.went
      by_cases a : j' = j
      exacts [a ▸ c, i.salt j' fun b => e ((update_of_ne a ..).trans b)]
    · exact ⟨h, rfl⟩
  | give j n y => exact ⟨fun _ => rfl, h.keep rfl rfl rfl i.salt rfl i.store i.joining i.going i.went⟩
  | result j n => exact ⟨fun _ => rfl, h, rfl⟩
  | peek j n late =>
    refine ⟨fun hid => congrArg (fun a => pure (a, t.dress hid)) ?_, h, rfl⟩
    show (t.s.went j n).bind _ = _
    cases e : t.s.went j n with
    | none => rfl
    | some y =>
      have p := (i.went j n y e).reads j
      simp only [Option.bind_some, (p _ (Setting.Program.held j (t.s.streams y.1 y.2))).1,
        (p _ (Setting.Program.held j (t.s.streams y.1 y.2))).2]
      refine if_congr Iff.rfl (if_congr ?_ rfl rfl) rfl
      have := dress_view i hid y.2
      cases a : (t.dress hid).records y.2 <;> cases b : t.s.records y.2 <;> simp_all
  | start j x priv =>
    simp only [user]
    cases hx : X.parse x with
    | none => exact ⟨fun _ => rfl, h, rfl⟩
    | some y =>
      dsimp only
      by_cases fits : y.Fits j (t.s.salt j) priv (fun g k o => if t.s.holds j g then ((t.s.made g).bind (· k o)).bind (·.1) else none)
        (t.s.stood j)
      swap
      · exact ⟨fun _ => (if_neg fits).trans (by rw [if_neg fits]; rfl), by rw [if_neg fits]; exact ⟨h, rfl⟩⟩
      have hj := i.salt j (by rw [fits.2.1]; nofun)
      have salt (j') (e : update t.s.salt j none j' ≠ none) : j' ∉ G.corrupt ∧ t.s.known.isSome := by
        by_cases a : j' = j
        exacts [a ▸ hj, i.salt j' (by rwa [update_of_ne a] at e)]
      have shut {rid z} (e : t.book rid = some z) {R} (hR : t.s.records rid = some R) : ¬ (R.x = x ∧ R.priv j = none) := fun c => by
        have r := i.record rid R hR
        have : R.req = y := Option.some.inj (r.parse.symm.trans (c.1 ▸ hx))
        have := (r.page z e).joined j (this ▸ fits.1) hj.1
        simp [c.2] at this
      let new (rid : G.Dg) : G.Record := (t.s.records rid).getD ⟨x, y,
        fun k c => ((y.prog.reads k c).bind fun _ => ((t.s.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
        t.s.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
      have key {rid} (c : (new rid).x = x ∧ (new rid).priv j = none) : t.book rid = none ∧ Moves X L A t
          { ({ t.s with salt := update t.s.salt j none } : G.Func).note rid { new rid with priv := update (new rid).priv j (some priv) } with
            stand := Setting.put t.s.stand j (t.s.count j) (.joined rid) } := by
        have b : t.book rid = none := by
          by_contra b
          obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 b
          obtain ⟨R, hR⟩ := i.booked rid z e
          exact shut e hR (by simpa only [new, hR, Option.getD_some] using c)
        refine ⟨b, i.keep rfl rfl (fun n e => update_of_ne (fun a : n = rid => e (a ▸ b)) ..) (fun n R e => ?_) salt i.made i.store (fun j' n m e => ?_)
          (fun j' n m r e => ?_) i.went⟩
        · by_cases a : n = rid
          · subst a
            obtain rfl := Option.some.inj ((update_self n _ t.s.records).symm.trans e)
            refine .inr ?_
            cases hR : t.s.records n with
            | some R =>
              have r := i.record n R hR
              simp only [new, hR, Option.getD_some]
              exact ⟨r.known, r.parse, r.car, r.las, r.terms, r.own, r.stage, r.unopened, fun z e => by simp [St.side, b] at e⟩
            | none =>
              simp only [new, hR, Option.getD_none]
              refine ⟨hj.2, hx, fun k c => ?_, fun k l => ?_, rfl, rfl, rfl, fun _ => ⟨not_false, rfl⟩, fun z e => by simp [St.side, b] at e⟩
              · dsimp only
                cases y.prog.reads k c
                · exact zero_mem _
                cases a : t.s.made (y.source k c).1
                · exact zero_mem _
                rename_i m
                cases a' : m k (y.source k c).2
                · simp only [Option.bind_some, a']; exact zero_mem _
                · simp only [Option.bind_some, a']; exact i.made _ _ _ _ _ _ a a'
              · simp only [Setting.Store.at]
                cases a : t.s.store k l
                exacts [zero_mem _, i.store _ _ _ a]
          · exact .inl ((update_of_ne a ..).symm.trans e)
        · rcases put_cases e with ⟨rfl, -⟩ | e
          exacts [hj.1, i.joining _ _ _ e]
        · rcases put_cases e with ⟨-, -, e⟩ | e
          · cases e
          obtain ⟨a, R, hR, J⟩ := i.going _ _ _ _ e
          by_cases c' : m = rid
          · subst c'
            refine ⟨a, _, update_self m _ t.s.records, fun l l₁ l₂ => ?_⟩
            simp only [new, hR, Option.getD_some] at l₁ ⊢
            by_cases c' : l = j
            exacts [by simp [c'], by rw [update_of_ne c']; exact J l l₁ l₂]
          · exact ⟨a, R, (update_of_ne c' ..).trans hR, J⟩
      refine ⟨fun hid => (if_pos fits).trans ?_, ?_⟩
      · rw [if_pos fits, map_bind]
        refine congrArg _ (funext fun rid => congrArg pure ?_)
        by_cases c : (new rid).x = x ∧ (new rid).priv j = none
        · obtain ⟨b, -, -, -, d⟩ := key c
          refine Eq.trans ?_ (congrArg (fun r : _ × G.Func => (r.1, (t.side r.2).dress hid)) (if_pos c)).symm
          rw [dress_none b]
          refine (if_pos c).trans (congrArg (_, ·) (Eq.trans ?_ (d hid).symm))
          simp only [Setting.Func.note]
          congr 1
          funext n
          by_cases a : n = rid
          · simp only [a, update_self, b, Option.elim]; rfl
          · simp only [update_of_ne a]
            cases e : t.book n
            exacts [dress_none e hid, rfl]
        · refine Eq.trans ?_ (congrArg (fun r : _ × G.Func => (r.1, (t.side r.2).dress hid)) (if_neg c)).symm
          refine if_neg fun c' => c ?_
          have := dress_view i hid rid
          cases a : (t.dress hid).records rid <;> cases b : t.s.records rid <;> simp_all [new]
      · rw [if_pos fits]
        refine leaves_any _ fun rid => ?_
        by_cases c : (new rid).x = x ∧ (new rid).priv j = none
        · obtain ⟨-, a, b, d, -⟩ := key c
          show _ ∧ _
          rw [if_pos c]
          exact ⟨⟨a, d _ h.2⟩, b⟩
        · show _ ∧ _
          rw [if_neg c]
          exact h.keep rfl rfl rfl salt rfl i.store i.joining i.going i.went
end ExactSeeds.SlotBatch.Prep.Proof.Sim
