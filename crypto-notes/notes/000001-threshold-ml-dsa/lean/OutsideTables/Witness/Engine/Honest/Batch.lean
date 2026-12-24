import OutsideTables.Witness.Engine.Honest.Mirror
import MoulinTables.Witness.Engine.Honest.Batch

/-! # One honest batch on the functionality -/
noncomputable section
namespace OutsideTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinTables (KeyTest)
open MoulinCores.Run.Honest (Meet drive host handOn resultOf drivesRun)
open MoulinCores.Run.Honest.Drive (forSet foldSet)
open MoulinTables.Run.Honest (via_forM via_foldlM)
variable {p : Profile} {F : Frame p} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {X : F.Rules ∅ C'} {cap : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {key : Key} {υ : F.Dg → F.Rounds} {α : Type} {s : F.Home} {o : F.Order} {rid : F.Dg}

variable (F key) in
/-- The memory after the key and the known streams. -/
def keyed : F.Home := { desk := { book := { key := some key.pub, keyed := True } } }
variable (key o rid) in
/-- The desk with the request under its name. -/
def filed : Desk F.R := { book := { key := some key.pub, keyed := True, orders := update (fun _ => none) (F.number rid) (some o.toOrder) } }
theorem file_eq (d : s.desk = (keyed F key).desk ∨ s.desk = filed key o rid) (c : ¬ s.clash) :
    ∃ c', ¬ c' ∧ s.file rid o = { s with desk := filed key o rid, clash := c' } := by
  obtain ⟨W, _, _, _, _, _, cl⟩ := s
  rcases d with rfl | rfl
  · exact ⟨cl, c, rfl⟩
  · exact ⟨cl ∨ o.toOrder ≠ o.toOrder, by simpa using c, by simp only [Home.file, filed, update_self]⟩
/-- The memory after the batch. -/
def Done (key : Key) (o : F.Order) (rid : F.Dg) (s : F.Home) : Prop := s.desk = filed key o rid ∧ (s.shifts = fun _ => none) ∧ Kept key o rid s
theorem done_of {sa ru c} (hc : ¬ c) (r : ∀ a, ru a 1 = some (rid, o)) :
    Done key o rid { keyed F key with fixed := True, salts := sa, runs := ru, desk := filed key o rid, clash := c } :=
  ⟨rfl, rfl, rfl, rfl, by simp [filed], r, fun _ => Iff.rfl, nofun, hc⟩
theorem step_key {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} (ht : KeyTest key.2) {u u' : τ}
    (loop : let v (i : Slot F.R × Entry) : F.words.R := coefficient key i.2
      lawWith h (univ.toList.forM fun i => E.store i (v i) (F.words.pts.fill (F.words.slot i.1) C'.1 (v i) 0)) u = .pure ((), u')) :
    stepOn Cs cap H g E h key υ (.inr (.key (fun _ _ => {}) fun _ => 0)) ({}, u) = .pure (some key.pub, keyed F key, u') := by
  have k : lawWith h (plainOn H g (wired ∅ C' Cs cap key (.key fun _ _ => {}) {})) u = .pure ((some key.pub, keyed F key), u) := by
    rw [plain_wired, move, fixed_bind, Calm.fixed_booked, Book.step, if_neg not_false, lawWith_map, OutsideTables.Honest.law_vault]
    simp only [Calm.wired, Stays, if_true, Vault.answer, if_pos ht, Calm.pure_eq', PMF.pure_map, PMF.pure_bind, fixed_pure]
    rfl
  have all {ι : Type} (f : ι → Prog Q A Unit) (l : List ι) : plainOn H g (l.forM fun i => port (F := F) (f i)) = l.forM f := by
    induction l with
    | nil => rfl
    | cons i l ih => erw [plain_bind, plain_port]; exact congrArg _ (funext fun _ => ih)
  rw [step_turn, turn, plain_bind, lawWith_seq, k, PMF.pure_bind]
  dsimp only
  rw [plain_bind, all, lawWith_seq]
  erw [loop, PMF.pure_bind]
  exact PMF.pure_map ..

variable {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {f : (F.setting ∅ C').Func}
variable (Cs X cap H g hash key υ) in
/-- One move on the functionality. -/
abbrev step := stepOn Cs cap H g (F.runPorts ∅ C') (host X.profile matching hash) key υ
abbrev ask' (x : Bytes ⊕ F.Turn ∅ C' (F.setting ∅ C').Adv) := askOn (F := F) (C' := C') ℕ (Adv.Ans (F.setting ∅ C')) x
theorem via_drive (P : (F.setting ∅ C').Program) (rule rid n d) :
    (drive P rule rid n d).via (F.runPorts ∅ C').pass = (drive P rule rid n d).via (handOn id) := by
  have all (e) : (MoulinCores.Run.Honest.enterAll P n e).via (F.runPorts ∅ C').pass = (MoulinCores.Run.Honest.enterAll P n e).via (handOn id) :=
    via_foldlM (fun _ _ => by rw [via_map, via_map, via_call, via_call]; rfl) _ _
  simp only [drive, via_bind, all]
  rw [via_forM (b := handOn id) (fun _ => by rw [via_call, via_call]; rfl), via_foldlM (b := handOn id) fun e r => by
    simp only [MoulinCores.Run.Honest.roundOf, via_bind, via_call, all, via_pure]; rfl]
  congr! 6
  rw [via_pure, via_pure, via_forM (b := handOn id) fun _ => by rw [via_call, via_call]; rfl]
/-- Calls of the engine leave the memory. -/
theorem law_engine (m : (F.setting ∅ C').Acts α) (s f) : lawWith (step Cs X cap H g key υ hash) (m.via fun z => ask' (.inr (.engine z))) (s, f) =
    (lawWith (host X.profile matching hash) (m.via (F.runPorts ∅ C').pass) f).map fun r => (r.1, s, r.2) := by
  induction m using Prog.induction_do generalizing f with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    simp only [via_bind, via_call]
    rw [lawWith_seq, lawWith_seq, ask', askOn, lawWith_call, step, step_turn, turn, plain_map, plain_port, lawWith_map, PMF.map_comp, PMF.bind_map,
      PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem store_fold : let v (i : Slot F.R × Entry) : F.words.R := coefficient key i.2
    univ.toList.foldl (fun (t : (F.setting ∅ C').Store) i => t.put (.ring 16) i (v i) (F.words.pts.fill (F.words.slot i.1) C'.1 (v i) 0)) (fun _ _ => none) =
      storeOf key.2 0 := by letI := exactDraws; exact Quiet.fold_store key.2 0
theorem step_fix (k) (hs : ¬ s.fixed) (hf : f.known = none) : step Cs X cap H g key υ hash (.inr (.fix k)) (s, f) =
    .pure ((), { s with fixed := True }, { f with known := some fun _ rid => withRounds (k.src rid) (υ rid) }) := by
  rw [step, step_turn, turn, if_neg hs, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  rw [MoulinCores.Run.Honest.host, adversary, hf]
  exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
theorem step_draw (j) (hk : s.desk.book.key ≠ none) (hf : f.known.isSome) : step Cs X cap H g key υ hash (.inr (.draw j)) (s, f) =
    (unif F.Dg).map fun a => (some a, { s with salts := update s.salts j (s.salts j + 1) },
      { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store }) := by
  rw [step, step_turn, turn, if_neg hk, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  rw [MoulinCores.Run.Honest.host, user, if_pos ⟨notMem_empty _, hf⟩, fixed_map, show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
  simp only [PMF.map_comp]; rfl
variable (X) in
/-- The record of a new name. -/
def fresh (f : (F.setting ∅ C').Func) (o : F.Order) : (F.setting ∅ C').Record :=
  let y : (F.setting ∅ C').Request := ⟨o.program (X.layout o), o.fresh, fun _ c => c.elim⟩
  ⟨.inl o, y, fun k c => ((y.prog.reads k c).bind fun _ => ((f.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0, f.store.at none,
    fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
theorem step_start {j} (ho : o.toOrder.Fits) (hs : f.salt j = some (o.fresh j)) (hn : ∀ i, (f.stood j (.ring 16) i).isSome)
    (hk : s.fixed ∧ s.desk.book.key ≠ none) {B} (hB : (f.records (hash (.name (.inl o)))).getD (fresh X f o) = B) (hx : B.x = .inl o) (hp : B.priv j = none) :
    let rid := hash (.name (.inl o))
    step Cs X cap H g key υ hash (.inr (.start j (.inl o))) (s, f) = .pure (some (rid, f.count j),
      Home.file { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (rid, o))) } rid o,
      { f with salt := update f.salt j none, records := update f.records rid (some { B with priv := update B.priv j (some ()) })
               stand := put f.stand j (f.count j) (.joined rid) }) := by
  intro rid
  have fits : Request.Fits (G := F.setting ∅ C') ⟨o.program (X.layout o), o.fresh, fun _ c => c.elim⟩ j (f.salt j) ()
      (fun g k o => if f.holds j g then ((f.made g).bind (· k o)).bind (·.1) else none) (f.stood j) := by
    refine ⟨mem_univ _, hs, trivial, fun k l h => ?_, fun k x => x.elim, fun k x => x.elim⟩
    cases k with
    | ring n => obtain rfl : n = 16 := h.2; exact hn l
    | _ => exact l.elim
  rw [step, step_turn, turn, if_pos hk, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  simp only [MoulinCores.Run.Honest.host, user, Rules.profile, if_pos ho, if_pos fits]
  subst hB
  exact (congrArg _ ((congrArg _ (congrArg PMF.pure (if_pos ⟨hx, hp⟩))).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)

/-- **An honest batch passes on the functionality.** Under all fixed functions, hidden streams and pieces `υ_U`, each helper has passed with its points of the true
values, with zero at `C⁺`. -/
theorem meet_prepare {all} (ok : F.Ok) (rules : X.Ok) (ht : KeyTest key.2) {x : OutsideTables.Order p} (fits : x.Fits) (d t) :
    Meet all (lawWith (step Cs X cap H g key υ hash) (prepare X x d) ({}, start t)) fun e => ∃ salt, let o : F.Order := ⟨x, salt⟩; let rid : F.Dg := hash (.name (.inl o))
      e.1 = (some key.pub, o, rid) ∧ Done key o rid e.2.1 ∧ Passed X (F.runPorts ∅ C') (host X.profile matching hash) key o rid
        (Setting.pick (G := F.setting ∅ C') (t rid) (withRounds (fun _ => (default, 0)) (υ rid))) 0 e.2.2 := by
  have loop (v : Slot F.R × Entry → F.words.R) (y : Slot F.R × Entry → p.Helper → F.words.R) (l : List (Slot F.R × Entry)) (f : (F.setting ∅ C').Func) : lawWith (host X.profile matching hash)
      (l.forM fun i => (F.runPorts ∅ C').store i (v i) (y i)) f = .pure ((), { f with store := l.foldl (fun t i => t.put (.ring 16) i (v i) (y i)) f.store }) := by
    induction l generalizing f with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  rw [prepare, lawWith_seq, askOn, lawWith_call, show step Cs X cap H g key υ hash _ _ = _ from step_key ht (loop ..), PMF.pure_bind, lawWith_seq, askOn, lawWith_call]
  erw [store_fold]
  dsimp only
  rw [step_fix _ not_false rfl, PMF.pure_bind]
  dsimp only
  generalize hs : ({ keyed F key with fixed := True } : F.Home) = s₀
  generalize hf : ({ ({ start t with store := storeOf key.2 0 } : (F.setting ∅ C').Func) with known := some _ } : (F.setting ∅ C').Func) = f₀
  have k₀ : s₀.desk.book.key ≠ none := by subst hs; nofun
  have k₁ : s₀.fixed := by subst hs; trivial
  have k₂ : f₀.known.isSome := by subst hf; rfl
  have k₃ (l) : (f₀.store (.ring 16) l).isSome := by subst hf; rfl
  refine (foldSet (Inv := fun D (u : p.Helper → F.Dg) r => ∃ a b d e, r = ({ s₀ with salts := a }, { f₀ with count := b, salt := d, stood := e }) ∧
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
  let o : F.Order := ⟨x, salt⟩; let rid : F.Dg := hash (.name (.inl o)); let P := o.program (X.layout o)
  let B (D : Finset p.Helper) : (F.setting ∅ C').Record := { fresh X f₀ o with priv := fun j => if j ∈ D then some () else none }
  have ne : (univ : Finset p.Helper).Nonempty := card_pos.1 (by have := ok.majority; rw [card_univ, Fintype.card_fin]; omega)
  refine (foldSet (Inv := fun D (u : F.Dg) r => (D.Nonempty → u = rid) ∧ ∃ ru W c sl' re st,
      r = ({ s₀ with salts := sa, runs := ru, desk := W, clash := c }, { f₀ with count := co, salt := sl', stood := so, records := re, stand := st }) ∧
      (¬ c ∧ (W = (keyed F key).desk ∧ D = ∅ ∨ W = filed key o rid)) ∧
      (∀ j ∉ D, sl' j = sl j) ∧ (re rid).getD (fresh X f₀ o) = B D ∧ (D.Nonempty → re rid ≠ none) ∧ ∀ j ∈ D, ru j 1 = some (rid, o) ∧ st j 1 = .joined rid)
    (fun D j u r _ hj hD ⟨_, ru, W, c, sl', re, st, hr, a₀, a₁, a₂, _, a₄⟩ => ?gc)
    ⟨fun h => absurd h not_nonempty_empty, s₀.runs, s₀.desk, s₀.clash, sl, f₀.records, f₀.stand, rfl, by subst hs; exact ⟨id, .inl ⟨rfl, rfl⟩⟩, fun _ _ => rfl,
      by subst hf; rfl, fun h => absurd h not_nonempty_empty, by simp⟩).seq fun ⟨u, r⟩ ⟨hu, ru, W, c, sl', re, st, hr, a₀, _, a₂, a₃, a₄⟩ => ?gd
  case gc =>
    subst hr
    have := i j; rw [if_pos hj] at this
    refine .fmap (.call ?_)
    rw [step_start (o := o) (B := B D) fits (by exact (a₁ j hD).trans this.2.2.1) (by exact fun l => this.2.2.2 ▸ k₃ l)
      (by refine ⟨k₁, ?_⟩; rcases a₀.2 with ⟨rfl, -⟩ | rfl <;> nofun) (by exact a₂) rfl (if_neg hD)]
    obtain ⟨c', hc, fl⟩ := file_eq (o := o) (rid := rid) (s := { s₀ with salts := sa, runs := update ru j (update (ru j) (sa j) (some (rid, o))), desk := W, clash := c })
      (a₀.2.imp_left (·.1)) a₀.1
    refine .pure ⟨fun _ => rfl, _, _, c', _, _, _, congrArg (·, _) fl, ⟨hc, .inr rfl⟩, fun l hl => ?_, ?_, fun _ => by simp [rid, o], fun l hl => ?_⟩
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
  obtain rfl : W = filed key o rid := a₀.2.resolve_left fun z => ne.ne_empty z.2
  have rec' : re rid = some (B univ) := by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (a₃ ne)
    rw [hz] at a₂ ⊢; exact congrArg some a₂
  have gd := ((programGood p F ∅ C' X ok rules).1.good (.inl o) _ (if_pos fits)).1
  set f₁ : (F.setting ∅ C').Func := { f₀ with count := co, salt := sl', stood := so, records := re, stand := st } with hf₁
  set h := (B univ).hand (f₁.streams P rid) with hh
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
  have dr := drivesRun _ X.profile matching hash P (fun _ _ => 0) rid d 1 id f₁ (B univ) (fun _ => ()) all rfl gd.shape gd.meets rfl rfl
    ⟨⟨rec', rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, id, rfl⟩, fun j hj => ⟨if_pos hj, (a₄ j hj).2⟩, by subst hf; rfl⟩ hV (fun _ _ => trivial)
    (fun _ _ l => absurd l ((programGood p F ∅ C' X ok rules).2 o).2) (fun e tr _ r _ _ _ x => ?_) fun _ x S term ws cut b hx => ?_
  · refine Meet.seq (Φ := fun x => x.2.1 = { s₀ with salts := sa, runs := ru, desk := filed key o rid, clash := c } ∧
      ∀ j ∈ univ, x.2.2.stand j 1 = .passed (resultOf P rid h (P.run h (fun _ => ()) x.1 P.depth) d j))
      (by erw [law_engine, via_drive]; exact .map (dr.mono fun _ _ z => ⟨rfl, z⟩)) fun ⟨out, s₃, f₃⟩ ⟨e₃, ps⟩ => .ret ⟨salt, rfl, ?_, ?_, h, out,
        fun a => resultOf P rid h (P.run h (fun _ => ()) out P.depth) d a, ?_, fair, fun a => ⟨?_, fun k n => ?_⟩⟩
    · dsimp only at e₃ ⊢
      subst e₃ hs
      exact done_of a₀.1 fun a => (a₄ a (mem_univ _)).1
    · erw [lawWith_call]; rfl
    · subst hf; rfl
    · erw [lawWith_call]
      rw [MoulinCores.Run.Honest.host, user, ps a (mem_univ _)]; rfl
    · simp only [resultOf, Option.map_map]; rfl
  · by_cases u : o.Has (Spot.square (F := F) x).item
    · have role : P.role (.square x) = .opened _ (MoulinCores.Run.squared (rootWire x)) .fixed := if_pos u
      simp only [Program.pub, role, Program.before]
      split_ifs
      · rw [tr _ (.inr ⟨_, _, _, role⟩)]
        simp only [Program.truth, Program.masked, role]
        exact (congrArg (fun y => parity ((F.words.kind x.size).pr y)) (sub_zero _)).trans ((congrArg parity (Wired.rd_squared _ _ _ x)).trans (Witness.square_even _))
      · simp [parity]
    · have role : P.role (.square x) = .idle := if_neg u
      simp [Program.pub, role, parity]
  · simp only [P, Order.program, Order.role] at hx
    split_ifs at hx
    cases x <;> cases hx

end OutsideTables.Run.Honest
