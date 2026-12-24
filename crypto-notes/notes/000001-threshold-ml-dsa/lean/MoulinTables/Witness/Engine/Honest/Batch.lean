import MoulinTables.Witness.Engine.Honest.Plan
import MoulinTables.Proof.Engine.Relation
import MoulinCores.Witness.Engine.Honest.Drive
import MoulinCores.Witness.Engine.Honest.Turns
import MoulinCores.Proof.Engine.Wired.Values

/-! # One honest batch on the functionality -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Drive
/-- `drives`, with the run written out. -/
theorem drivesRun : ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (hash : (z : G.Hash) → Hash.Ans G z) (P : G.Program)
  (rule : Rule G) (rid g : G.Dg) (n : ℕ) (y : G.Read → G.Entry) (s : G.Func) (B : G.Record) (w : G.H → G.Priv) (all : Bool),
  G.corrupt = ∅ → P.Shape X → P.Meets → P.targets = P.preparers → P.tail = 0 → Begun P rid n s B w g →
  let h := B.hand (s.streams B.req.prog rid)
  P.Values h → (∀ j ∈ P.preparers, P.allowed j (w j)) →
  (∀ e, (∀ j ∈ P.preparers, P.Stands h w e j) → P.Linked → P.gap h e = 0) →
  (∀ e, (∀ p, P.Checked p → e p = P.truth h w e p) → (∀ p, P.IsSum (.prog p) → ∃ m, e p = rule p m) →
    ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) e))) →
  (all = false → ∀ p S term ws cut b, P.role p = .sum S term ws cut b → ∀ (e : G.H → G.Replies) e',
    ∑ j ∈ S, P.privately j (P.own j h (w j)) (e j) (y (P.early j (Program.held j h.t))) p + P.summed h e' p = 0) →
  Meet all (lawWith (host X M hash) ((drive P rule rid n g).via (handOn y)) s) fun r =>
    ∀ j ∈ P.preparers, r.2.stand j n = .passed (resultOf P rid h (P.run h w r.1 P.depth) g j) := by
  intro G _ X M hash P rule rid g n y s₀ B₀ w all clean sh me tg short b h hv al gap test hz
  have u : Setup X P B₀ w := ⟨clean, sh, tg, short, b.record.2, fun j hj => (b.joined j hj).1⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := b.fresh
  have base : Base rid g n s₀ B₀ s₀ B₀ := ⟨b.record.1, ⟨rfl, rfl, rfl, rfl, f₆⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  rw [lawWith_via]
  change Meet all (lawWith (side X M hash y) _ s₀) _
  refine (forSet (Inv := fun D s => Base rid g n s₀ B₀ s B₀ ∧ s.made g = none ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .going rid 1 else .joined rid) (fun D j s _ hj hD ⟨i, i', k⟩ => .call ?_)
    ⟨base, b.digest, fun j hj => (b.joined j hj).2⟩).seq fun ⟨_, s₁⟩ ⟨i, i', k⟩ => ?_
  · rw [side_go ((k j hj).trans (if_neg hD)) i.record (i.joined u)]
    refine .pure ⟨⟨i.record, i.kept, i.same, i.others.1, fun l m x => (Drive.put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)),
      i.others.2.2⟩, i', fun l hl => (Drive.put_apply ..).trans ?_⟩
    by_cases x : l = j
    · simp [x]
    · simp [x, k l hl]
  have start : Within P rule rid g n y s₀ B₀ w (all = false) 0 0 ∅ 0 s₁ B₀ := by
    refine ⟨i, ⟨f₂, f₇, i'⟩, fun j hj => (k j hj).trans (by simp [hj]), fun _ _ _ => by omega, fun p _ => ⟨congrFun f₁ p, fun _ => rfl⟩, fun p c => ?_, fun _ _ _ _ c => by simp at c; omega,
      by simp [f₅], fun _ _ _ => rfl, fun _ _ _ _ _ _ z => absurd z (notMem_empty _), by simp [f₄],
      fun p S term ws cut b x c => ⟨0, by simp, by simp [f₄], fun _ => rfl, fun z => ?_⟩⟩
    · have := (sh.places p).1
      unfold Program.Fitted at this
      refine ⟨fun how ⟨S, φ, o⟩ => ?_, fun j v o _ => ?_, fun S term ws cut b o => ?_⟩ <;> rw [o] at this <;> omega
    · obtain rfl := subset_empty.1 z
      simp [(sum_senders sh x).2.2 rfl]
  refine (start.rounds u hz).seq fun ⟨e, s₂⟩ ⟨B₂, i₂⟩ => (i₂.enterAll u hz le_rfl).seq fun ⟨m, s₃⟩ ⟨B, i₃⟩ => ?_
  obtain ⟨-, -, -, t₄⟩ := i₃.true u me hv al gap test
  refine (forSet (Inv := fun D s => ∃ f, Base rid g n s₀ B₀ s { B with first := f } ∧ (f = none ∧ s.made g = none ∨ f = some (g, 0)) ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .passed (resultOf P rid h (P.run h w e P.depth) g j) else .going rid (P.depth + 2))
    (fun D j s _ hj hD ⟨f, i, i', k⟩ => .call ?_) ⟨none, i₃.stage.2.1 ▸ i₃.base, .inl ⟨rfl, i₃.stage.2.2⟩, fun j hj => (i₃.stand j hj).trans (by simp [hj])⟩).seq
    fun ⟨_, s₄⟩ ⟨f, i, _, k⟩ => .ret fun j hj => (k j hj).trans (if_pos hj)
  rw [side_judge ((k j hj).trans (if_neg hD)) i.record (i.priv u hj) ⟨i.streams ▸ t₄ _ f, by rcases i' with ⟨rfl, x⟩ | rfl; exacts [x, rfl]⟩
    (by rcases i' with ⟨rfl, -⟩ | rfl <;> rfl)]
  refine .pure ⟨some (g, 0), ⟨by simp [Func.note], i.kept, i.same, fun r x => (update_of_ne x ..).trans (i.others.1 r x),
    fun l m x => (Drive.put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)), fun g' x => (update_of_ne x ..).trans (i.others.2.2 g' x)⟩,
    .inr rfl, fun l hl => (Drive.put_apply ..).trans ?_⟩
  by_cases x : l = j
  · have run : Record.run { B with first := f } (s₀.streams B₀.req.prog rid) (w j) = P.run h w e P.depth := i₃.run u _
    have hd : Record.hand { B with first := f } (s₀.streams B₀.req.prog rid) = h := i₃.base.hand_eq _
    have st : s.streams P rid = s₀.streams B₀.req.prog rid := i₃.base.prog u ▸ i.streams
    simp only [x, and_self, if_true, mem_insert_self, Record.result, st, run, hd, i₃.base.prog u]; rfl
  · simp [x, k l hl]

end MoulinCores.Run.Honest

namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores.Run.Honest (Meet drive host handOn resultOf drivesRun put_other put_apply)
open MoulinCores.Run.Honest.Drive (forSet foldSet)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {N : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {key : Key} {υ : F.Dg → F.Rounds} {α γ : Type}

section Ports
variable {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)}
theorem plain_port (m : Prog Q A α) : plainOn H g (port m) = m := by
  rw [plainOn, port, via_via]; simp only [via_call]; exact via_self m
theorem plain_bind (m : F.Code Q A α) (k : α → F.Code Q A γ) : plainOn H g (m >>= k) = plainOn H g m >>= fun a => plainOn H g (k a) := via_bind ..
theorem plain_map (m : F.Code Q A α) (k : α → γ) : plainOn H g (k <$> m) = k <$> plainOn H g m := via_map ..
theorem step_turn (x s u) : stepOn N H g E h key υ (.inr x) (s, u) =
    (lawWith h (plainOn H g (turn N E key υ x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
end Ports

variable {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {s : F.Home} {f : (F.setting ∅ C').Func}
variable (X N H g hash key υ) in
/-- One move on the functionality. -/
abbrev step := stepOn N H g (F.runPorts ∅ C') (host X.profile matching hash) key υ
abbrev ask' (x : Bytes ⊕ F.Turn ∅ C' (F.setting ∅ C').Adv) := askOn (F := F) (C' := C') ℕ (Adv.Ans (F.setting ∅ C')) x

section Via
variable {Q Q' ι : Type} {R : Q → Type} {R' : Q' → Type} {a b : (z : Q) → Prog Q' R' (R z)}
theorem via_forM {f : ι → Prog Q R Unit} (h : ∀ j, (f j).via a = (f j).via b) (l : List ι) : (l.forM f).via a = (l.forM f).via b := by
  induction l with
  | nil => rfl
  | cons j l ih => erw [via_bind, via_bind, h]; exact congrArg _ (funext fun _ => ih)
theorem via_foldlM {f : α → ι → Prog Q R α} (h : ∀ x j, (f x j).via a = (f x j).via b) (l : List ι) (x : α) :
    (l.foldlM f x).via a = (l.foldlM f x).via b := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => rw [List.foldlM_cons, via_bind, via_bind, h]; exact congrArg _ (funext ih)
end Via
theorem via_drive (P : (F.setting ∅ C').Program) (rule rid n d) :
    (drive P rule rid n d).via (F.runPorts ∅ C').pass = (drive P rule rid n d).via (handOn id) := by
  have all (e) : (MoulinCores.Run.Honest.enterAll P n e).via (F.runPorts ∅ C').pass = (MoulinCores.Run.Honest.enterAll P n e).via (handOn id) :=
    via_foldlM (fun _ _ => by rw [via_map, via_map, via_call, via_call]; rfl) _ _
  simp only [drive, via_bind, all]
  rw [via_forM (b := handOn id) (fun _ => by rw [via_call, via_call]; rfl), via_foldlM (b := handOn id) fun e r => by
    simp only [MoulinCores.Run.Honest.roundOf, via_bind, via_call, all, via_pure]; rfl]
  congr! 6
  rw [via_pure, via_pure, via_forM (b := handOn id) fun _ => by rw [via_call, via_call]; rfl]
/-- Calls of the engine leave the memory of the preparers. -/
theorem law_engine (m : (F.setting ∅ C').Acts α) (s f) : lawWith (step X N H g key υ hash) (m.via fun z => ask' (.inr (.engine z))) (s, f) =
    (lawWith (host X.profile matching hash) (m.via (F.runPorts ∅ C').pass) f).map fun r => (r.1, s, r.2) := by
  induction m using Prog.induction_do generalizing f with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    simp only [via_bind, via_call]
    rw [lawWith_seq, lawWith_seq, ask', askOn, lawWith_call, step, step_turn, turn, plain_map, plain_port, lawWith_map, PMF.map_comp, PMF.bind_map,
      PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

variable (F C' key) in
/-- The points of the key, with zero at `C⁺`. -/
def keyMine (j : p.Party) : Mine F.R where
  s₁ t l := F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) 0 j
  gram i := F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) 0 j
variable (F C' key) in
def keyed : F.Home := { desk := { book := { key := some key.pub, keyed := True, made := Set.univ } }, mine := keyMine F C' key }

theorem store_fold : let v (i : F.R.Slot × Entry) : F.words.R := coefficient key i.2
    univ.toList.foldl (fun (t : (F.setting ∅ C').Store) i => t.put (.ring 16) i (v i) (F.words.pts.fill (F.words.slot i.1) C'.1 (v i) 0)) (fun _ _ => none) =
      storeOf key.2 0 := by
  intro v
  let y (i : F.R.Slot × Entry) := F.words.pts.fill (F.words.slot i.1) C'.1 (v i) 0
  have put (l : List (F.R.Slot × Entry)) (t : (F.setting ∅ C').Store) : let t' := l.foldl (fun t i => t.put (.ring 16) i (v i) (y i)) t
      (∀ k, k ≠ .ring 16 → t' k = t k) ∧ ∀ i, t' (.ring 16) i = if i ∈ l ∧ t (.ring 16) i = none then some (v i, y i) else t (.ring 16) i := by
    induction l generalizing t with
    | nil => exact ⟨fun _ _ => rfl, fun i => by simp⟩
    | cons i l ih =>
      have sh : (F.kind (.ring 16)).pts.Shares (F.words.slot i.1) Set.univ p.f (y i) (v i) := by
        have := (Proof.fills _ _ F.words.pts _ (F.words.isSlot i.1) C'.1 (v i) 0).1
        rwa [C'.2] at this
      have ap := put_apply t (.ring 16) i (v i) (y i) (intCast_mem _ _) sh
      have := ih (t.put (.ring 16) i (v i) (y i))
      refine ⟨fun k e => (this.1 k e).trans (put_other t e ..), fun i' => (this.2 i').trans ?_⟩
      rw [ap]
      by_cases a : i' = i
      · subst a; by_cases b : t (.ring 16) i' = none <;> simp [b]
      · simp [a]
  have := put univ.toList fun _ _ => none
  funext k i
  by_cases e : k = .ring 16
  · subst e; rw [this.2, if_pos ⟨mem_toList.2 (mem_univ _), rfl⟩]; rfl
  · rw [this.1 k e]
    cases k with
    | ring n => exact (if_neg fun x => e (congrArg _ x)).symm
    | _ => exact i.elim
theorem step_key (ht : KeyTest key.2) (hf : f.store = fun _ _ => none) :
    step X N H g key υ hash (.inr (.key (fun _ => {}) fun _ => 0)) ({}, f) = .pure (some key.pub, keyed F C' key, { f with store := storeOf key.2 0 }) := by
  let v (i : F.R.Slot × Entry) : F.words.R := coefficient key i.2
  let y (i : F.R.Slot × Entry) := F.words.pts.fill (F.words.slot i.1) C'.1 (v i) 0
  have loop (l : List (F.R.Slot × Entry)) (f : (F.setting ∅ C').Func) : lawWith (host X.profile matching hash)
      (l.forM fun i => (F.runPorts ∅ C').store i (v i) (y i)) f =
      .pure ((), { f with store := l.foldl (fun t i => t.put (.ring 16) i (v i) (y i)) f.store }) := by
    induction l generalizing f with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  rw [step, step_turn, turn, if_neg not_false]
  simp only [if_pos ht, Option.isSome_some, if_true, plain_bind]
  rw [lawWith_seq, show plainOn H g (univ.toList.forM fun i => port _) = univ.toList.forM fun i => (F.runPorts ∅ C').store i (v i) (y i) from ?_,
    loop, PMF.pure_bind, hf, store_fold]
  · exact PMF.pure_map ..
  · induction (univ : Finset (F.R.Slot × Entry)).toList with
    | nil => rfl
    | cons i l ih => erw [plain_bind, plain_port]; exact congrArg _ (funext fun _ => ih)
theorem step_fix (k) (hs : ¬ s.fixed) (hf : f.known = none) : step X N H g key υ hash (.inr (.fix k)) (s, f) =
    .pure ((), { s with fixed := True }, { f with known := some fun _ rid => withRounds (k.src rid) (υ rid) }) := by
  rw [step, step_turn, turn, if_neg hs, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  rw [MoulinCores.Run.Honest.host, adversary, hf]
  exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
theorem step_draw (j) (hk : s.desk.book.key ≠ none) (hf : f.known.isSome) : step X N H g key υ hash (.inr (.draw j)) (s, f) =
    (unif F.Dg).map fun a => (some a, { s with salts := update s.salts j (s.salts j + 1) },
      { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store }) := by
  rw [step, step_turn, turn, if_neg hk, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  rw [MoulinCores.Run.Honest.host, user, if_pos ⟨notMem_empty _, hf⟩, Threshold.Witness.fixed_map, show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
  simp only [PMF.map_comp]; rfl
variable (X) in
/-- The record of a new name. -/
def fresh (f : (F.setting ∅ C').Func) (o : F.Order) : (F.setting ∅ C').Record :=
  let y : (F.setting ∅ C').Request := ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩
  ⟨.inl o, y, fun k c => ((y.prog.reads k c).bind fun _ => ((f.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0, f.store.at none, fun _ => none, 0, 0, fun _ _ => none,
    fun _ _ => none, fun _ => none, False, none⟩
theorem step_start {o : F.Order} {j} (ho : o.Fits) (hj : j ∈ p.preparers) (hs : f.salt j = some (o.salt j)) (hn : ∀ i, (f.stood j (.ring 16) i).isSome)
    (hk : s.fixed ∧ s.desk.book.key ≠ none) {B} (hB : (f.records (hash (.name (.inl o)))).getD (fresh X f o) = B) (hx : B.x = .inl o) (hp : B.priv j = none) :
    let rid := hash (.name (.inl o))
    step X N H g key υ hash (.inr (.start j (.inl o))) (s, f) = .pure (some (rid, f.count j),
      { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (rid, o))) },
      { f with salt := update f.salt j none, records := update f.records rid (some { B with priv := update B.priv j (some ()) })
               stand := put f.stand j (f.count j) (.joined rid) }) := by
  intro rid
  have fits : Request.Fits (G := F.setting ∅ C') ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ j (f.salt j) ()
      (fun g k o => if f.holds j g then ((f.made g).bind (· k o)).bind (·.1) else none) (f.stood j) := by
    refine ⟨hj, hs, trivial, fun k l h => ?_, fun k x => x.elim, fun k x => x.elim⟩
    cases k with
    | ring n => obtain rfl : n = 16 := h.2; exact hn l
    | _ => exact l.elim
  rw [step, step_turn, turn, if_pos hk, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  simp only [MoulinCores.Run.Honest.host, user, Rules.profile, if_pos ho, if_pos fits]
  subst hB
  exact (congrArg _ ((congrArg _ (congrArg PMF.pure (if_pos ⟨hx, hp⟩))).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
theorem step_collect {j m rid o out} (h₁ : s.runs j m = some (rid, o)) (h₄ : f.stand j m = .passed out) :
    step X N H g key υ hash (.inr (.collect j m)) (s, f) = .pure (True, { s with
      desk := { s.desk with book := (o.items rid).foldl (fun B y => still ∅ C'.1 N B (.hold j y)) s.desk.book }
      mine := update s.mine j (learn (s.mine j) rid out) }, f) := by
  rw [step, step_turn, turn]
  simp only [h₁, Option.elim_some, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  rw [MoulinCores.Run.Honest.host, user, h₄]
  exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)

/-! ## The whole batch -/
theorem flatMap_first {m : ℕ} (a : Fin m) (ha : a.val = 0) (f : Fin m → List α) (h : ∀ b, b.val ≠ 0 → f b = []) : (List.finRange m).flatMap f = f a := by
  cases m with
  | zero => exact a.elim0
  | succ m =>
    obtain rfl : a = 0 := Fin.ext ha
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_eq_nil_iff.2, List.append_nil]
    simp only [List.mem_map]; rintro _ ⟨b, -, rfl⟩; exact h _ (by simp)
theorem items_order (salt) (rid : F.Dg) {a : F.Index} (ha : a.val = 0) :
    (order salt).items rid = [.attempt (F.name rid a), .kit (F.name rid a), .coin (F.name rid a)] := by
  rw [Order.items, flatMap_first a ha _ fun b hb => by simp [order, hb]]; simp [order, ha]
/-- The book in which the parties of `D` hold the three items with the name `n`. -/
def holding (k : Public) (n : Name) (D : Finset p.Party) : Book p where
  key := some k
  keyed := True
  made := Set.univ
  mark j y := if j ∈ D then (if y = .attempt n then some .waits else if y = .kit n ∨ y = .coin n then some .free else none) else none
theorem holding_insert {k n} {D : Finset p.Party} {j} (hj : j ∈ p.preparers) (hD : j ∉ D) :
    [Item.attempt n, .kit n, .coin n].foldl (fun B y => still ∅ C'.1 N B (.hold j y)) (holding k n D) = holding k n (insert j D) := by
  have one (B : Book p) (y) (hk : B.key = some k) (hm : B.made = Set.univ) (z : B.mark j y = none) : still ∅ C'.1 N B (.hold j y) =
      B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free))) := by
    simp only [still, Book.step, hk, Book.act]
    rw [if_pos ⟨by simpa using hj, hm ▸ Set.mem_univ _, z⟩]; cases y <;> rfl
  simp only [List.foldl]
  rw [one _ (.attempt n) rfl rfl (by simp [holding, hD]), one _ (.kit n) rfl rfl (by simp [holding, hD, Book.setMarks]),
    one _ (.coin n) rfl rfl (by simp [holding, hD, Book.setMarks])]
  simp only [holding, Book.setMarks, update_idem, update_self]
  congr 1; funext l y
  by_cases e : l = j
  · subst e; simp only [update_self, update_apply, mem_insert_self, if_true, if_neg hD]
    rcases y with a | a | a <;> by_cases c : a = n <;> simp [c]
  · simp [e]
theorem square_even {C : Finset p.Party} (P : (F.setting C C').Program) (h e) (r : F.Root) :
    parity ((F.kind (.ring r.size)).pr (P.form (MoulinCores.Run.squared (rootWire r)) 1 none h e - 0)) = 0 := by
  obtain ⟨c, hc⟩ : P.wire (rootWire (C := C) (C' := C') r) none h e ∈ F.words.alg.range := by
    rw [rootWire, draw, MoulinCores.Run.Wired.wire_draw_none]; exact sum_mem fun U _ => (F.kind (.ring r.size)).up_mem _
  simp only [Program.form, Program.linear, MoulinCores.Run.squared, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero,
    Pi.one_apply, one_mul, ← hc]
  erw [← map_mul, ← map_add]
  have : (F.kind (.ring r.size)).pr (F.words.alg (c * c + c)) = MoulinCores.Circuits.square (ZMod.castHom (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.le_of_lt_succ r.size.2))) (ZMod (2 ^ (r.size.val + 1))) c) := by
    show ZMod.castHom (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.le_of_lt_succ r.size.2))) (ZMod (2 ^ (r.size.val + 1))) (F.words.pr _) = _
    rw [F.words.pr_alg, map_add, map_mul, MoulinCores.Circuits.square, sq]
  rw [this]; exact (Proof.lifted _).2.1 _

/-- The state after the batch. -/
def Prepared (X : F.Rules ∅ C') (key : Key) (υ : F.Dg → F.Rounds) (hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z) (t : F.Dg → F.Sources × F.Values)
    (d : F.Dg) (a : F.Index) (n : Name) (s : F.Home) : Prop :=
  ∃ salt h named, let o := order salt; let rid : F.Dg := hash (.name (.inl o)); let P := o.program (X.layout o)
    n = F.name rid a ∧ Fair key.2 h ∧ h.t = Setting.pick (G := F.setting ∅ C') (t rid) (withRounds (fun _ => (default, 0)) (υ rid)) ∧ (s.shifts = fun _ => none) ∧
    s.desk = { book := holding key.pub (F.name rid a) p.preparers } ∧
    ∀ j ∈ p.preparers, s.mine j = learn (keyMine F C' key j) rid (resultOf P rid h (P.run h (fun _ => ()) named P.depth) d j)

theorem meet_prepare {all} (good : ProgramGood) (ok : F.Ok) (rules : X.Ok) (ht : KeyTest key.2) (d t) {a : F.Index} (ha : a.val = 0) :
    Meet all (lawWith (step X N H g key υ hash) (prepare X d) ({}, start t)) fun e =>
      ∃ n, e.1 = some (key.pub, n) ∧ Prepared X key υ hash t d a n e.2.1 := by
  have fits (salt) : (order (F := F) salt).Fits := by have := a.2; simp only [Order.Fits, order]; omega
  rw [prepare, lawWith_seq, askOn, lawWith_call, step_key ht rfl, PMF.pure_bind, lawWith_seq, askOn, lawWith_call, step_fix _ not_false rfl, PMF.pure_bind]
  dsimp only
  generalize hs : ({ keyed F C' key with fixed := True } : F.Home) = s₀
  generalize hf : ({ ({ start t with store := storeOf key.2 0 } : (F.setting ∅ C').Func) with known := some _ } : (F.setting ∅ C').Func) = f₀
  have k₀ : s₀.desk.book.key ≠ none := by subst hs; nofun
  have k₁ : s₀.fixed := by subst hs; trivial
  have k₂ : f₀.known.isSome := by subst hf; rfl
  have k₃ (l) : (f₀.store (.ring 16) l).isSome := by subst hf; rfl
  refine (foldSet (Inv := fun D (u : p.Party → F.Dg) r => ∃ a b d e, r = ({ s₀ with salts := a }, { f₀ with count := b, salt := d, stood := e }) ∧
      ∀ j, if j ∈ D then a j = 1 ∧ b j = 1 ∧ d j = some (u j) ∧ e j = f₀.store else a j = 0 ∧ b j = 0)
    (fun D j u r _ hj hD ⟨a, b, d, e', hr, i⟩ => ?ga) ⟨s₀.salts, f₀.count, f₀.salt, f₀.stood, rfl, fun j => by subst hs hf; exact ⟨rfl, rfl⟩⟩).seq
    fun ⟨salt, r⟩ ⟨sa, co, sl, so, hr, i⟩ => ?gb
  case ga =>
    subst hr
    refine .fmap (.call ?_)
    rw [step_draw j (by exact k₀) (by exact k₂)]
    refine .map (.of_all fun x _ => ⟨_, _, _, _, rfl, fun l => ?_⟩)
    have := i l; have := i j
    by_cases z : l = j
    · subst z; simp_all
    · simp_all [update_of_ne z]
  dsimp only at hr i ⊢
  subst hr
  let o := order (F := F) salt; let rid : F.Dg := hash (.name (.inl o)); let P := o.program (X.layout o)
  let B (D : Finset p.Party) : (F.setting ∅ C').Record := { fresh X f₀ o with priv := fun j => if j ∈ D then some () else none }
  have ne : p.preparers.Nonempty := card_pos.1 (by have := ok.preparers; omega)
  refine (foldSet (Inv := fun D (u : F.Dg) r => (D.Nonempty → u = rid) ∧ ∃ ru sl' re st,
      r = ({ s₀ with salts := sa, runs := ru }, { f₀ with count := co, salt := sl', stood := so, records := re, stand := st }) ∧
      (∀ j ∉ D, sl' j = sl j) ∧ (re rid).getD (fresh X f₀ o) = B D ∧ (D.Nonempty → re rid ≠ none) ∧ ∀ j ∈ D, ru j 1 = some (rid, o) ∧ st j 1 = .joined rid)
    (fun D j u r _ hj hD ⟨_, ru, sl', re, st, hr, a₁, a₂, _, a₄⟩ => ?gc)
    ⟨fun h => absurd h not_nonempty_empty, s₀.runs, sl, f₀.records, f₀.stand, rfl, fun _ _ => rfl, by subst hf; rfl, fun h => absurd h not_nonempty_empty,
      by simp⟩).seq fun ⟨u, r⟩ ⟨hu, ru, sl', re, st, hr, _, a₂, a₃, a₄⟩ => ?gd
  case gc =>
    subst hr
    have := i j; rw [if_pos hj] at this
    refine .fmap (.call ?_)
    rw [step_start (B := B D) (fits salt) hj (by exact (a₁ j hD).trans this.2.2.1) (by exact fun l => this.2.2.2 ▸ k₃ l) (by exact ⟨k₁, k₀⟩)
      (by exact a₂) rfl (if_neg hD)]
    refine .pure ⟨fun _ => rfl, _, _, _, _, rfl, fun l hl => ?_, ?_, fun _ => by simp [rid, o], fun l hl => ?_⟩
    · simp only [mem_insert, not_or] at hl; exact (update_of_ne hl.1 ..).trans (a₁ l hl.2)
    · erw [update_self, Option.getD_some]
      simp only [B]; congr 1; funext l
      by_cases z : l = j <;> simp [z]
    · by_cases z : l = j
      · subst z; simp [Setting.put, this.1, this.2.1, rid, o]
      · simpa [Setting.put, z] using a₄ l (by simpa [z] using hl)
  dsimp only at hr hu ⊢
  subst hr
  obtain rfl := hu ne
  have rec' : re rid = some (B p.preparers) := by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (a₃ ne)
    rw [hz] at a₂ ⊢; exact congrArg some a₂
  have gd := ((good p F ∅ C' X ok rules).1.good (.inl o) _ (if_pos (fits salt))).1
  set f₁ : (F.setting ∅ C').Func := { f₀ with count := co, salt := sl', stood := so, records := re, stand := st } with hf₁
  set h := (B p.preparers).hand (f₁.streams P rid) with hh
  have fair : Fair key.2 h := fun l => by subst hf; rfl
  have hV : P.Values h := ⟨fun _ c => c.elim, fun k l => by
    cases k with
    | ring n =>
      by_cases e : n = 16
      · subst e; rw [fair]; exact intCast_mem _ _
      · subst hf
        show ((storeOf key.2 0 (.ring n) l).map _).getD 0 ∈ _
        rw [storeOf, if_neg e]; exact zero_mem _
    | _ => exact l.elim⟩
  have dr := drivesRun _ X.profile matching hash P (fun _ _ => 0) rid d 1 id f₁ (B p.preparers) (fun _ => ()) all rfl gd.shape gd.meets rfl rfl
    ⟨⟨rec', rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, id, rfl⟩, fun j hj => ⟨if_pos hj, (a₄ j hj).2⟩, by subst hf; rfl⟩ hV (fun _ _ => trivial)
    (fun _ _ l => absurd l ((good p F ∅ C' X ok rules).2 o).2) (fun e tr _ r _ _ _ x => ?_) fun _ x S term ws cut b hx => ?_
  · refine Meet.seq (Φ := fun x => x.2.1 = { s₀ with salts := sa, runs := ru } ∧
      ∀ j ∈ p.preparers, x.2.2.stand j 1 = .passed (resultOf P rid h (P.run h (fun _ => ()) x.1 P.depth) d j))
      (by erw [law_engine, via_drive]; exact .map (dr.mono fun _ _ z => ⟨rfl, z⟩)) fun ⟨out, s₃, f₃⟩ ⟨e₃, ps⟩ => ?_
    dsimp only at e₃ ps ⊢
    subst e₃
    refine (forSet (Inv := fun D r => ∃ mi, r = ({ s₀ with salts := sa, runs := ru, desk := { book := holding key.pub (F.name rid a) D }, mine := mi }, f₃) ∧
        ∀ j, mi j = if j ∈ D then learn (keyMine F C' key j) rid (resultOf P rid h (P.run h (fun _ => ()) out P.depth) d j) else keyMine F C' key j)
      (fun D j r _ hj hD ⟨mi, hr, i⟩ => ?ge) ⟨keyMine F C' key, by subst hs; rfl, fun _ => rfl⟩).seq fun ⟨_, r⟩ ⟨mi, hr, i⟩ => .ret ?gf
    case ge =>
      subst hr
      rw [lawWith_seq, askOn, lawWith_call]
      rw [step_collect (by exact (a₄ j hj).1) (ps j hj), PMF.pure_bind]
      refine .ret ⟨_, by rw [items_order _ _ ha, holding_insert hj hD], fun l => ?_⟩
      by_cases z : l = j
      · subst z; simp [i, hD]
      · simp [z, i]
    case gf =>
      dsimp only at hr; subst hr
      exact ⟨_, rfl, salt, h, out, by simp only [firstName, Frame.name, ha, add_zero]; rfl, fair, by subst hf; rfl, by subst hs; rfl, rfl, fun j hj => (i j).trans (if_pos hj)⟩
  · by_cases u : o.Has (Spot.square (F := F) x).item
    · have role : P.role (.square x) = .opened _ (MoulinCores.Run.squared (rootWire x)) .fixed := if_pos u
      simp only [Program.pub, role, Program.before]
      split_ifs
      · rw [tr _ (.inr ⟨_, _, _, role⟩)]
        simp only [Program.truth, Program.masked, role]
        exact square_even ..
      · simp [parity]
    · have role : P.role (.square x) = .idle := if_neg u
      simp [Program.pub, role, parity]
  · simp only [P, Order.program, Order.role] at hx
    split_ifs at hx
    cases x <;> cases hx

theorem batchPasses (good : ProgramGood) : BatchPasses := fun p F C' X k N ε H g hash key υ d t a J ha ht e he => by
  obtain ⟨-, -, salt, -, -, -, -, -, -, desk, -⟩ := meet_prepare (all := true) good J.frame J.rules ht d t ha e he
  exact ⟨hash (.name (.inl (order salt))), fun j hj => by simp [desk, holding, hj]⟩

end MoulinTables.Run.Honest
