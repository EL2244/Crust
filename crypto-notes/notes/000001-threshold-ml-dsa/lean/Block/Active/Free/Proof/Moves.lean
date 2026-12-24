import Block.Active.Free.Statement
import Block.Active.Free.Proof.Twin
import Block.Active.Keyed.Proof.Screen
/-! # One move in the game with the command and in the game without it -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinUnaided.Active.Keyed (Fine any)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin Z.n}
open MoulinBlock.EngineWire.Keyed (good Noted)
open MoulinBlock.Active.Keyed (answer lite)

abbrev U (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) := Unkeyed (heard Q T L n) T.suite
def low {O : Type} {RO : O → Type} {S : Scheme τ O RO} : Event S → Bool | .step _ k .. => decide (k < 2 ^ 80) | .corrupt _ => true
def cutLog {O : Type} {RO : O → Type} {S : Scheme τ O RO} (w : Log S) : Log S := ⟨w.pub, w.events.filter low⟩
def cutState (s : (U Q T L n).State) : (U Q T L n).State := ((s.1.1, s.1.2 ∩ Set.Iio (2 ^ 80)), s.2)
def cut (g : State Q T L n) : State Q T L n := ⟨cutLog g.log, fun i => cutState (g.state i), opened g.shared.1, g.shared.2⟩
abbrev joined (z : (heard Q T L n).Shared) : Set ℕ := z.2.1.1.joined
/-- The steps under labels from 2^80 on are commands to take up a block, under the first u of these labels. -/
def High {O : Type} {RO : O → Type} {S : Scheme τ O RO} (u : ℕ) (w : Log S) : Prop :=
  ∀ i k x o l, .step i k x o l ∈ w.events → 2 ^ 80 ≤ k → k < 2 ^ 80 + u ∧ ∃ c old, x = .inl (.other (.coin c old))
structure Holds (u : ℕ) (w : Known T σ) (g : State Q T L n) : Prop where
  bad : ∀ i, g.log.Corrupt i ↔ i ∈ C
  eng : Noted w.runs w.nonces w.moved g.shared.1.1.2
  high : High u g.log
  cap : (attempts fun c => ∃ i k, g.log.Started i k c).encard ≤ Q.attempts
  took : ∀ c y, w.runs[c]? = some y → (cited y.1 y.2).isSome → c ∈ joined g.shared.1

section
variable {O : Type} {RO : O → Type} {S : Scheme τ O RO} {w : Log S}
theorem corrupt_cut : (cutLog w).Corrupt = w.Corrupt := funext fun i => propext (by simp [Log.Corrupt, cutLog, low])
theorem started_cut {i k t} : (cutLog w).Started i k t ↔ w.Started i k t ∧ k < 2 ^ 80 := by simp [Log.Started, cutLog, low]
theorem noted_cut {i k y} : (cutLog w).Noted i k y ↔ w.Noted i k y ∧ k < 2 ^ 80 := by
  simp only [Log.Noted, cutLog, low, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨x, o, l, h, m⟩ => ⟨⟨x, o, l, h.1, m⟩, h.2⟩, fun ⟨⟨x, o, l, h, m⟩, q⟩ => ⟨x, o, l, ⟨h, q⟩, m⟩⟩
theorem High.low {u} (h : High u w) {i k t} (s : w.Started i k t) (nc : ∀ c old, t ≠ .other (.coin c old)) : k < 2 ^ 80 := by
  obtain ⟨o, l, m⟩ := s
  refine lt_of_not_ge fun q => ?_
  obtain ⟨-, c, old, e⟩ := h _ _ _ _ _ m q
  exact nc c old (Sum.inl.inj e)
theorem High.started {u} (h : High u w) {i k t} (nc : ∀ c old, t ≠ .other (.coin c old)) : (cutLog w).Started i k t ↔ w.Started i k t :=
  started_cut.trans ⟨And.left, fun s => ⟨s, h.low s nc⟩⟩
end
theorem started_plain {w : Log (U Q T L n)} {i k t} : (plain w).Started i k t ↔ w.Started i k t := by
  simp only [Log.Started, plain, List.mem_map]
  constructor
  · rintro ⟨o, l, e, m, q⟩
    rcases e with ⟨_, _, _ | _, o', _⟩ | _ <;> cases q
    exact ⟨_, _, m⟩
  · rintro ⟨o, l, m⟩; exact ⟨_, _, _, m, rfl⟩
theorem allows_iff {w : Log (U Q T L n)} {i k x} : (wired (board Q T L n)).allows w i k x ↔
    (attempts fun c => x = .inl c ∨ ∃ i k, w.Started i k c).encard ≤ Q.attempts := by
  show (attempts fun c => x.map id (·.1) = .inl c ∨ ∃ i k, (plain w).Started i k c).encard ≤ _ ↔ _
  refine (congrArg (fun s : Set _ => s.encard ≤ _) (Set.ext fun y => exists₃_congr fun _ _ _ => or_congr ?_ (exists₂_congr fun _ _ => started_plain))).to_iff
  cases x <;> simp

/-! ## The resources -/
theorem ideal_twin (bad c) (x : Want Q T.engine) (hx : ∀ y, x ≠ .engine y) (z : (heard Q T L n).Shared) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2 = opened r'.2 ∧ r'.2.1 = z.1 ∧ joined z ⊆ joined r'.2)
      ((heard Q T L n).ideal bad c x (opened z)) ((heard Q T L n).ideal bad c x z) := by
  rcases x with ⟨sid, t, new⟩ | _ | _ | y | sid
  · refine Twin.map (Twin.via _ ?_)
    cases c with
    | none => exact .ret ⟨rfl, rfl, rfl, subset_rfl⟩
    | some i =>
      show Twin _ (Option.elim (z.2.1.1.may bad i sid t new) _ _) (Option.elim (z.2.1.1.may bad i sid t new) _ _)
      cases z.2.1.1.may bad i sid t new with
      | none => exact .ret ⟨rfl, rfl, rfl, subset_rfl⟩
      | some N => exact (Twin.refl _).bind fun _ _ e => e ▸ .ret ⟨rfl, rfl, rfl, subset_rfl⟩
  · exact .ret ⟨rfl, rfl, rfl, subset_rfl⟩
  · exact .ret ⟨rfl, rfl, rfl, subset_rfl⟩
  · exact absurd rfl (hx y)
  · refine .ret ⟨rfl, ?_, rfl, ?_⟩
    · simp only [opened, Prep.join]
      split_ifs
      · rw [Set.insert_eq_of_mem (Set.mem_univ _)]
      · rfl
    · show _ ⊆ Prep.joined (ite _ _ _)
      split_ifs; exacts [Set.subset_insert _ _, subset_rfl]
def wide (z : Store Z C R) : Store Z C R := (({ z.1.1 with joined := Set.univ }, z.1.2), z.2)
theorem enrol_wide (b : Prep) (sid t) : enrol Q false C { b with joined := Set.univ } sid t = { enrol Q false C b sid t with joined := Set.univ } ∧
    (enrol Q false C b sid t).joined = b.joined := by
  have nm (b : Prep) (bad N) : Prep.name { b with joined := Set.univ } Q bad sid t N = { b.name Q bad sid t N with joined := Set.univ } ∧
      (b.name Q bad sid t N).joined = b.joined := by
    have tossed : Prep.Tossed { b with joined := Set.univ } sid t = b.Tossed sid t := by cases t <;> rfl
    simp only [Prep.name, tossed]
    split_ifs <;> exact ⟨rfl, rfl⟩
  exact ⟨congrArg (fun x : Prep => { x with coins := b.coins }) (nm { b with coins := _ } _ _).1, (nm { b with coins := _ } _ _).2⟩
def entering (J : Set ℕ) (v : ℕ × Entry) (t : Job Z C R) : Prop := t.kind matches .batch .. → v.1 ∈ J
theorem store_twin {J : Set ℕ} (y) (z z' : Store Z C R) (o : good (F := face Q Z C R) (fun _ _ => True) (entering J) y) (h : z = wide z' ∧ z'.1.1.joined = J) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2 = wide r'.2 ∧ r'.2.1.1.joined = J) (onStore Q y z) (onStore Q y z') := by
  obtain ⟨rfl, h⟩ := h
  rcases y with y | y
  swap; · exact .ask fun _ => .ret ⟨rfl, rfl, h⟩
  refine Twin.via _ ?_
  rcases y with y | _ | ⟨v, e⟩
  · rcases y with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩
    · exact .ask fun _ => .ret ⟨rfl, rfl, h⟩
    · exact .ret ⟨rfl, rfl, h⟩
    · exact .ret ⟨rfl, rfl, h⟩
    · exact .ret ⟨rfl, rfl, h⟩
    · exact .ite .rfl (fun _ => .draw fun _ => .ret ⟨rfl, rfl, h⟩) fun _ => .ret ⟨rfl, rfl, h⟩
    all_goals exact .ret ⟨rfl, rfl, h⟩
  · exact .draw fun _ => .ret ⟨rfl, rfl, h⟩
  · have w := enrol_wide (Q := Q) (C := C) z'.1.1 (named v e.t).sid (taskOf (named v e.t).key (Layout.coinOf e.told) e.t)
    refine .ite ⟨fun _ b => h ▸ o b, fun _ _ => Set.mem_univ _⟩ (fun _ => .ite (and_congr .rfl ?_) (fun _ => .draw fun f => .ret ⟨rfl, ?_, w.2.trans h⟩)
      fun _ => .ret ⟨rfl, rfl, h⟩) fun _ => .ret ⟨rfl, rfl, h⟩
    · exact (congrArg (fun b : Prep => (b.named (named v e.t).sid).isSome = true) w.1).to_iff
    · exact congrArg (fun b : Prep => (({ b with drawn := update z'.1.1.drawn (named v e.t).sid (some f) }, _), _)) w.1
variable {u : ℕ} {w : Known T σ} {g : State Q T L n}
theorem engine_twin (c y) {P : EngineWire.Asking _ T.engine y × EngineWire.Whole T.engine → Prop}
    (h : Fine (good (F := face Q Z C R) (fun _ _ => True) (entering (joined g.shared.1))) any P
      (EngineWire.Named.lines T.wider (rules n) L g.shared.1.1.1 y g.shared.1.1.2)) (hy : isBase Q T.engine y = false) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2 = cut r'.2 ∧ (r' = (none, g) ∨ ∃ a, r'.1 = some (some a) ∧ r'.2.log = g.log ∧ P (a, r'.2.shared.1.1.2) ∧
      joined r'.2.shared.1 = joined g.shared.1)) (answer (.ideal c (.inl (.engine y))) (cut g)) (answer (.ideal c (.inl (.engine y))) g) := by
  refine .ite (by rw [show (cut g).log.Corrupt = _ from corrupt_cut]) (fun _ => Twin.map (Twin.map (Twin.via _ (.ite .rfl (fun b => ?_) fun _ => Twin.map ?_))))
    fun _ => .ret ⟨rfl, rfl, .inl rfl⟩
  · rw [hy] at b; cases b
  refine (Twin.serve (I := fun z z' => z = wide z' ∧ z'.1.1.joined = joined g.shared.1) store_twin (.refl _) h ⟨rfl, rfl⟩).mono ?_
  rintro ⟨r, z⟩ ⟨_, z'⟩ ⟨rfl, p, e₁, e⟩
  obtain rfl : z = wide z' := e₁
  exact ⟨rfl, rfl, .inr ⟨_, rfl, rfl, p, e⟩⟩
theorem Holds.next (I : Holds u w g) {w' : Known T σ} {g' : State Q T L n} (l : g'.log = g.log) (e : Noted w'.runs w'.nonces w'.moved g'.shared.1.1.2)
    (j : joined g.shared.1 ⊆ joined g'.shared.1) (r : w'.runs = w.runs) : Holds u w' g' :=
  ⟨l ▸ I.bad, e, l ▸ I.high, l ▸ I.cap, fun c y a b => j (I.took c y (r ▸ a) b)⟩
abbrev Kept (u : ℕ) (w : Known T σ) {β : Type} (r r' : β × State Q T L n) : Prop := r.1 = r'.1 ∧ r.2 = cut r'.2 ∧ Holds u w r'.2
theorem other_twin (I : Holds u w g) (c) (y : Want Q T.engine ⊕ T.suite.Prim)
    (hy : match y with | .inl (.engine (.inl (.start ..))) | .inl (.engine (.inl (.begin ..))) | .inl (.engine (.inl (.reply ..)))
                       | .inl (.engine (.inl (.pass ..))) => False | _ => True) :
    Twin (Kept u w) (answer (.ideal c y) (cut g)) (answer (.ideal c y) g) := by
  have eng (y) (b) (h) : Twin (Kept u w) (answer (.ideal c (.inl (.engine y))) (cut g)) (answer (.ideal c (.inl (.engine y))) g) :=
    (engine_twin c y (EngineWire.Keyed.lines_other I.eng y h) b).mono fun r r' q =>
      ⟨q.1, q.2.1, q.2.2.elim (· ▸ I) fun ⟨_, _, l, e, p⟩ => I.next l e p.superset rfl⟩
  have cond : (∀ i ∈ c, (cut g).log.Corrupt i) ↔ ∀ i ∈ c, g.log.Corrupt i := by rw [show (cut g).log.Corrupt = _ from corrupt_cut]
  have want (x : Want Q T.engine) (hx : ∀ y, x ≠ .engine y) : Twin (Kept u w) (answer (.ideal c (.inl x)) (cut g)) (answer (.ideal c (.inl x)) g) := by
    refine .ite cond (fun _ => Twin.map (Twin.map (Twin.via _ ?_))) fun _ => .ret ⟨rfl, rfl, I⟩
    rw [show (cut g).log.Corrupt = _ from corrupt_cut]
    refine (ideal_twin _ c x hx _).mono ?_
    rintro ⟨r, z⟩ ⟨_, z'⟩ ⟨rfl, e₁, e, j⟩
    obtain rfl : z = opened z' := e₁
    exact ⟨rfl, rfl, I.next rfl ((show z'.1 = _ from e) ▸ I.eng) j rfl⟩
  rcases y with (_ | _ | _ | ((_ | _ | _ | _ | _ | _ | _) | _) | _) | y
  iterate 3 exact want _ nofun
  · exact .ite cond (fun _ => .ret ⟨rfl, rfl, I⟩) fun _ => .ret ⟨rfl, rfl, I⟩
  iterate 4 exact hy.elim
  iterate 3 exact eng _ rfl trivial
  · exact want _ nofun
  · refine .ite cond (fun _ => Twin.map (Twin.map ?_)) fun _ => .ret ⟨rfl, rfl, I⟩
    rw [show (cut g).log.Corrupt = _ from corrupt_cut]
    exact (Twin.refl _).mono fun _ _ e => e ▸ ⟨rfl, rfl, I.next rfl I.eng subset_rfl rfl⟩

/-! ## Steps -/
theorem machine_twin (i k x b) (hk : k < 2 ^ 80) (s : (U Q T L n).State) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2 = cutState r'.2) ((U Q T L n).step i k x b (cutState s)) ((U Q T L n).step i k x b s) := by
  have one (x) : Twin (fun r r' => r.1 = r'.1 ∧ r.2 = (r'.2.1, r'.2.2 ∩ Set.Iio (2 ^ 80))) (stepping Q T.engine i k x (cutState s).1) (stepping Q T.engine i k x s.1) :=
    .ite (and_congr .rfl (not_congr ⟨And.left, fun h => ⟨h, hk⟩⟩)) (fun _ => .ret ⟨rfl, rfl⟩) fun _ => (Twin.refl _).bind fun _ _ e => e ▸
      .ite .rfl (fun _ => Twin.map ((Twin.refl _).mono fun _ _ e => e ▸ ⟨rfl, congrArg (_, ·) (Set.insert_inter_of_mem (show k ∈ Set.Iio (2 ^ 80) from hk)).symm⟩)) fun _ => .ret ⟨rfl, rfl⟩
  refine (Twin.refl _).bind ?_
  rintro ⟨ok, l⟩ _ rfl
  refine (((one _).via _).served _ _).bind ?_
  rintro ⟨⟨y, m⟩, a⟩ ⟨⟨_, m'⟩, _⟩ ⟨⟨rfl, e₁⟩, rfl⟩
  obtain rfl : m = (m'.1, m'.2 ∩ Set.Iio (2 ^ 80)) := e₁
  exact (Twin.refl _).bind fun _ _ e => e ▸ .ret ⟨rfl, rfl⟩
def quiet : Opened (τ := τ) (Ora (Z.setup C R)) T.suite ⊕ Want Q T.engine ⊕ T.suite.Prim → Prop | .inr (.inl (.engine _)) => False | _ => True
theorem machine_quiet (i k x b) (s : (U Q T L n).State) : Fine quiet any (fun _ => True) ((U Q T L n).step i k x b s) := by
  have code {β : Type} (p : T.suite.Code β) : Fine (quiet (Q := Q)) any (fun _ => True)
      ((heard Q T L n).code T.suite (RO' := OpenedAns (τ := τ) (Ora.Ans _) T.suite) p) :=
    Fine.via (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) (Fine.all (ok := fun _ => True) (fun _ => trivial) p)
  have one (x) : Fine (fun | .inl (.inr (.engine _)) => False | _ => True) any (fun _ => True) (stepping Q T.engine i k x s.1) := by
    refine .ite (fun _ => trivial) fun _ => Fine.bind (P := fun _ => True) ?_ fun _ _ => .ite (fun _ => Fine.map (Fine.via (may := any) (fun y _ => ?_)
      (Fine.all (ok := fun _ => True) (fun _ => trivial) _))) fun _ => trivial
    · cases asked x; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
    · rcases y with (_ | _ | _ | _ | _) | _ <;> first | exact ⟨trivial, fun _ _ => trivial⟩ | trivial
  refine (code _).bind fun u _ => (Fine.serve (ok := fun | .inl (.inr (.engine _)) => False | _ => True) (may := any) (I := fun _ => True) (P := fun _ => True)
    (fun y t o _ => ?_) (Fine.via (may := any) (fun y o => ?_) (one _)) trivial).bind fun _ _ => (code _).bind fun _ _ => trivial
  · rcases y with (_ | _ | _ | _ | _ | _) | _ <;> first | exact ⟨o, fun _ _ => ⟨trivial, trivial⟩⟩ | exact ⟨trivial, fun _ _ => ⟨trivial, trivial⟩⟩ | exact ⟨trivial, trivial⟩
  · rcases y with (_ | _ | _ | _ | _ | _) | _ <;> exact ⟨o, fun _ _ => trivial⟩
theorem Holds.step (I : Holds u w g) {i k x o l s z u'} (a : (wired (board Q T L n)).allows g.log i k x) (le : u ≤ u')
    (hk : 2 ^ 80 ≤ k → k < 2 ^ 80 + u' ∧ ∃ c old, x = .inl (.other (.coin c old))) (e : z.1.1 = g.shared.1.1) (j : joined g.shared.1 ⊆ joined z.1) :
    Holds u' w ⟨g.log.add (.step i k x o l), s, z⟩ := by
  refine ⟨fun j => .trans (by simp [Log.Corrupt, Log.add]) (I.bad j), e ▸ I.eng, fun i' k' x' o' l' m q => ?_,
    (Set.encard_le_encard ?_).trans (allows_iff.1 a), fun c y a b => j (I.took c y a b)⟩
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact hk q
    · exact (I.high _ _ _ _ _ m q).imp_left fun h => by omega
  · rintro y ⟨h, S, msg, i', k', o', l', m⟩
    rcases List.mem_cons.1 m with m | m
    · cases m; exact ⟨h, S, msg, .inl rfl⟩
    · exact ⟨h, S, msg, .inr ⟨i', k', o', l', m⟩⟩
theorem step_twin (I : Holds u w g) (i k x) (hk : k < 2 ^ 80) : Twin (Kept u w) (answer (.step i k x) (cut g)) (answer (.step i k x) g) := by
  have cor : (cut g).log.Corrupt = g.log.Corrupt := corrupt_cut
  refine .ite (and_congr (by rw [cor]) (and_congr ?_ (imp_congr_right fun _ => forall_congr' fun t => not_congr ?_))) (fun c => .draw fun b => ?_) fun _ => .ret ⟨rfl, rfl, I⟩
  · rw [allows_iff, allows_iff]
    refine (congrArg (fun s : Set _ => s.encard ≤ _) (Set.ext fun y => exists₃_congr fun _ _ _ => or_congr_right (exists₂_congr fun _ _ => ?_))).to_iff
    exact I.high.started nofun
  · exact started_cut.trans (and_iff_left hk)
  show Twin _ (Prog.serve _ _ _ >>= _) (Prog.serve _ _ _ >>= _)
  rw [cor]
  refine (Twin.serve (I := fun (z z' : (U Q T L n).Shared) => z = (opened z'.1, z'.2) ∧ z'.1.1 = g.shared.1.1 ∧ joined g.shared.1 ⊆ joined z'.1) ?_
    (machine_twin i k x b hk _) (machine_quiet i k x b _) ⟨rfl, rfl, subset_rfl⟩).bind ?_
  · rintro (y | y | y) _ z o ⟨rfl, e, j⟩
    · exact .ask fun _ => .ret ⟨rfl, rfl, e, j⟩
    · refine Twin.map (Twin.via _ ((ideal_twin _ _ y (by rintro _ rfl; exact o) z.1).mono ?_))
      rintro ⟨r, z₀⟩ ⟨_, z'⟩ ⟨rfl, e₁, e', j'⟩
      obtain rfl : z₀ = opened z' := e₁
      exact ⟨rfl, rfl, e'.trans e, j.trans j'⟩
    · exact Twin.map ((Twin.refl _).mono fun _ _ q => q ▸ ⟨rfl, rfl, e, j⟩)
  rintro ⟨⟨y, s₀⟩, z₀⟩ ⟨⟨_, s⟩, z⟩ ⟨⟨rfl, e₁⟩, -, e₂, e, j⟩
  obtain rfl : s₀ = cutState s := e₁
  obtain rfl : z₀ = (opened z.1, z.2) := e₂
  refine .ret ⟨rfl, ?_, I.step c.2.1 le_rfl (fun q => absurd hk (not_lt.2 q)) e j⟩
  simp only [cut, cutLog, Log.add]
  rw [List.filter_cons_of_pos (by simpa [low] using hk)]
  congr 1
  funext j'
  by_cases q : j' = i
  · subst q; simp only [update_self]
  · simp only [update, dif_neg q]
/-- The command to take up a block, at an honest party under the next free label. -/
theorem join_step (I : Holds u w g) {i} (hi : i ∉ C) (c old) : ∃ y g', answer (.step i (2 ^ 80 + u) (.inl (.other (.coin c old)))) g =
    .draw (.pure ()) (fun _ => .ret (some y, g')) ∧ cut g' = cut g ∧ Holds (u + 1) w g' ∧
    (y.2 ≠ [] ↔ ((g.state i).1.1.stored old).isSome) ∧ (y.2 ≠ [] → c ∈ joined g'.shared.1) := by
  have al : (wired (board Q T L n)).allows g.log i (2 ^ 80 + u) (.inl (.other (.coin c old))) := by
    refine allows_iff.2 ((Set.encard_le_encard ?_).trans I.cap)
    rintro y ⟨h, S, msg, q | q⟩
    · cases q
    · exact ⟨h, S, msg, q⟩
  have nb : ¬ g.log.Corrupt i := fun q => hi ((I.bad i).1 q)
  have cond : ¬ g.log.Corrupt i ∧ (wired (board Q T L n)).allows g.log i (2 ^ 80 + u) (.inl (.other (.coin c old))) ∧
      ((Sum.inl (.other (.coin c old)) : Command τ ⊕ (U Q T L n).In).isLeft → ∀ t, ¬ g.log.Started i (2 ^ 80 + u) t) :=
    ⟨nb, al, fun _ t ⟨_, _, m⟩ => lt_irrefl _ (I.high _ _ _ _ _ m (Nat.le_add_right ..)).1⟩
  have s₁ (m : Machine × Set ℕ) (k) : stepping Q T.engine i k (.inl (.other (.coin c old))) m = if (m.1.stored old).isSome then
      .ask (.inl (.inr (.join c))) fun _ => .ret ((none, [.token ()]), m.1, insert k m.2) else .ret ((none, []), m.1, insert k m.2) := by
    rw [stepping, if_neg (by simp)]
    refine (if_pos trivial).trans ?_
    show _ <$> Prog.via (pass Q T.engine) (m.1.start i k (.other (.coin c old))) = _
    rw [Block.Machine.start]
    split <;> rfl
  have same {d : DecidableEq τ.Id} (o l) (z : (U Q T L n).Shared) (e : (opened z.1, z.2) = (opened g.shared.1, g.shared.2)) : cut ⟨g.log.add (.step i (2 ^ 80 + u) (.inl (.other (.coin c old))) o l),
      @update _ _ d g.state i (((g.state i).1.1, insert (2 ^ 80 + u) (g.state i).1.2), (g.state i).2), z⟩ = cut g := by
    simp only [cut, cutLog, Log.add]
    rw [List.filter_cons_of_neg (by simp [low]), e]
    congr 1
    funext j
    by_cases q : j = i
    · subst q; simp only [update_self, cutState]; rw [Set.insert_inter_of_notMem (by simp)]
    · exact congrArg cutState (update_of_ne q ..)
  have hk : 2 ^ 80 ≤ 2 ^ 80 + u → 2 ^ 80 + u < 2 ^ 80 + (u + 1) ∧ ∃ c' old', (Sum.inl (.other (.coin c old)) : Command τ ⊕ (U Q T L n).In) = .inl (.other (.coin c' old')) :=
    fun _ => ⟨by omega, _, _, rfl⟩
  have eq : answer (.step i (2 ^ 80 + u) (.inl (.other (.coin c old)))) g = _ := if_pos cond
  rw [eq]
  show ∃ y g', Prog.draw _ (fun b => Prog.bind (Prog.serve _ (Prog.bind (Prog.serve _ (Prog.via _ (stepping Q T.engine i (2 ^ 80 + u) (.inl (.other (.coin c old))) (g.state i).1)) _) _) _) _) = _ ∧ _
  rw [s₁]
  have ex : ∃ j ∈ some i, ¬ g.log.Corrupt j := ⟨i, rfl, nb⟩
  split_ifs with st
  · refine ⟨((none, []), [.token ()]), _, rfl, same _ _ _ ?_, I.step al (Nat.le_succ _) hk rfl ?_, by simp [st], fun _ => ?_⟩
    · simp only [if_pos ex]; rfl
    · show _ ⊆ Prep.joined (ite _ _ _); rw [if_pos ex]; exact Set.subset_insert _ _
    · show _ ∈ Prep.joined (ite _ _ _); rw [if_pos ex]; exact Set.mem_insert _ _
  · exact ⟨((none, []), []), _, rfl, same _ _ _ rfl, I.step al (Nat.le_succ _) hk rfl subset_rfl, by simp [st], fun q => absurd rfl q⟩
end MoulinBlock.Active.Free
